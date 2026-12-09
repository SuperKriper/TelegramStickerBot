import asyncio
import html
import logging
import os
import sqlite3
import threading
import time
import uuid
from io import BytesIO
from pathlib import Path

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramBadRequest
from aiogram.filters import Command, CommandObject, CommandStart
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (
    BufferedInputFile,
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputSticker,
    LabeledPrice,
    Message,
    PreCheckoutQuery,
)
from aiogram.utils.keyboard import InlineKeyboardBuilder
from dotenv import load_dotenv
from PIL import Image, ImageDraw, ImageFilter, ImageOps

try:
    from rembg import new_session, remove as rembg_remove
except ImportError:
    new_session = None
    rembg_remove = None

BASE_DIR = Path(__file__).resolve().parent
load_dotenv(BASE_DIR / ".env")

BOT_TOKEN = os.getenv("BOT_TOKEN")
REMBG_MODEL = os.getenv("REMBG_MODEL", "u2netp")
DB_PATH = BASE_DIR / "bot_data.db"

MAX_PACK_TITLE_LEN = 64  # Лимит Telegram на название пака
FREE_MAX_STICKERS = 10   # Лимит стикеров в паке без PRO-паков
PRO_MAX_STICKERS = 30    # Лимит стикеров в паке с PRO-паками
DEFAULT_EMOJI = "🔥"
REFERRAL_BONUS_PACKS = 1

# Список админов с доступом к /test_pro и /grant_pro
ADMIN_IDS = {
    1841125509,  # Основной админ
    1346640046,  # <-- Раскомментируй и впиши Telegram ID второго админа (узнать через /myid)
}

# Тарифы в Telegram Stars
SUB_PLANS = {
    "packs_50": {
        "title": "Подписка «50 паков без подписи»",
        "description": "50 стикерпаков без рекламной подписи бота (до 10 стикеров в паке).",
        "label": "50 паков без подписи",
        "stars": 75,
        "clean_packs": 50,
        "pro_packs": 0,
    },
    "packs_70_max": {
        "title": "Подписка «70 паков + до 30 стикеров»",
        "description": "70 стикерпаков без подписи бота и расширенный лимит до 30 стикеров в каждом паке.",
        "label": "70 PRO-паков (до 30 стикеров)",
        "stars": 125,
        "clean_packs": 0,
        "pro_packs": 70,
    },
}

router = Router()

# Черновик загружаемых фото (хранится в памяти только во время сборки пака)
draft_photos: dict[int, list[str]] = {}

# Кэш сессии rembg
_rembg_session = None
_rembg_lock = threading.Lock()


# --- БАЗА ДАННЫХ (SQLITE) ---
def _db() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    return conn


def init_db() -> None:
    with _db() as conn:
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS users (
                user_id INTEGER PRIMARY KEY,
                remove_bg INTEGER NOT NULL DEFAULT 1,
                white_border INTEGER NOT NULL DEFAULT 1,
                drop_shadow INTEGER NOT NULL DEFAULT 1,
                hide_watermark INTEGER NOT NULL DEFAULT 0,
                pro_until INTEGER NOT NULL DEFAULT 0,
                free_clean_packs INTEGER NOT NULL DEFAULT 0,
                pro_packs_left INTEGER NOT NULL DEFAULT 0,
                referred_by INTEGER,
                ref_rewarded INTEGER NOT NULL DEFAULT 0,
                created_at INTEGER NOT NULL
            );

            CREATE TABLE IF NOT EXISTS packs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL,
                title TEXT NOT NULL,
                stickers_count INTEGER NOT NULL,
                url TEXT NOT NULL,
                created_at INTEGER NOT NULL
            );

            CREATE TABLE IF NOT EXISTS payments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL,
                plan TEXT NOT NULL,
                stars INTEGER NOT NULL,
                charge_id TEXT NOT NULL,
                created_at INTEGER NOT NULL
            );
            """
        )
        # Автомиграция уже существующей базы bot_data.db
        cols = {row["name"] for row in conn.execute("PRAGMA table_info(users)").fetchall()}
        if "free_clean_packs" not in cols:
            conn.execute("ALTER TABLE users ADD COLUMN free_clean_packs INTEGER NOT NULL DEFAULT 0")
        if "pro_packs_left" not in cols:
            conn.execute("ALTER TABLE users ADD COLUMN pro_packs_left INTEGER NOT NULL DEFAULT 0")


def ensure_user(user_id: int, referred_by: int | None = None) -> None:
    now = int(time.time())
    with _db() as conn:
        row = conn.execute("SELECT user_id FROM users WHERE user_id = ?", (user_id,)).fetchone()
        if row is None:
            valid_ref = referred_by if (referred_by and referred_by != user_id) else None
            conn.execute(
                "INSERT INTO users (user_id, referred_by, created_at) VALUES (?, ?, ?)",
                (user_id, valid_ref, now),
            )


def get_user_row(user_id: int) -> sqlite3.Row:
    ensure_user(user_id)
    with _db() as conn:
        return conn.execute("SELECT * FROM users WHERE user_id = ?", (user_id,)).fetchone()


def get_clean_packs(user_id: int) -> int:
    """Обычные паки без подписи (до 10 стикеров): тариф 50 паков + реферальные бонусы."""
    return int(get_user_row(user_id)["free_clean_packs"])


def get_pro_packs(user_id: int) -> int:
    """PRO-паки (без подписи + до 30 стикеров): тариф 70 паков."""
    return int(get_user_row(user_id)["pro_packs_left"])


def get_total_clean_packs(user_id: int) -> int:
    return get_clean_packs(user_id) + get_pro_packs(user_id)


def can_hide_watermark(user_id: int) -> bool:
    return get_total_clean_packs(user_id) > 0


def get_max_stickers_limit(user_id: int) -> int:
    return PRO_MAX_STICKERS if get_pro_packs(user_id) > 0 else FREE_MAX_STICKERS


def add_clean_packs(user_id: int, count: int) -> int:
    ensure_user(user_id)
    with _db() as conn:
        conn.execute(
            "UPDATE users SET free_clean_packs = free_clean_packs + ?, hide_watermark = 1 WHERE user_id = ?",
            (count, user_id),
        )
        row = conn.execute("SELECT free_clean_packs FROM users WHERE user_id = ?", (user_id,)).fetchone()
    return int(row["free_clean_packs"])


def add_pro_packs(user_id: int, count: int) -> int:
    ensure_user(user_id)
    with _db() as conn:
        conn.execute(
            "UPDATE users SET pro_packs_left = pro_packs_left + ?, hide_watermark = 1 WHERE user_id = ?",
            (count, user_id),
        )
        row = conn.execute("SELECT pro_packs_left FROM users WHERE user_id = ?", (user_id,)).fetchone()
    return int(row["pro_packs_left"])


def reset_pro_packs(user_id: int) -> None:
    ensure_user(user_id)
    has_clean = get_clean_packs(user_id) > 0
    with _db() as conn:
        conn.execute(
            "UPDATE users SET pro_packs_left = 0, hide_watermark = ? WHERE user_id = ?",
            (1 if has_clean else 0, user_id),
        )


def consume_pack_quota(user_id: int, stickers_count: int, hide_watermark: bool) -> str | None:
    """
    Списывает 1 пак после успешного создания набора:
    - больше 10 стикеров -> списывает 1 PRO-пак (заодно покрывает и скрытие подписи).
    - до 10 стикеров и скрыта подпись -> сначала списывает обычный чистый пак, иначе PRO-пак.
    Возвращает 'pro', 'clean' или None (если ничего не списано).
    """
    ensure_user(user_id)
    clean_left = get_clean_packs(user_id)
    pro_left = get_pro_packs(user_id)
    consumed: str | None = None

    with _db() as conn:
        if stickers_count > FREE_MAX_STICKERS and pro_left > 0:
            conn.execute(
                "UPDATE users SET pro_packs_left = MAX(0, pro_packs_left - 1) WHERE user_id = ?",
                (user_id,),
            )
            consumed = "pro"
        elif hide_watermark:
            if clean_left > 0:
                conn.execute(
                    "UPDATE users SET free_clean_packs = MAX(0, free_clean_packs - 1) WHERE user_id = ?",
                    (user_id,),
                )
                consumed = "clean"
            elif pro_left > 0:
                conn.execute(
                    "UPDATE users SET pro_packs_left = MAX(0, pro_packs_left - 1) WHERE user_id = ?",
                    (user_id,),
                )
                consumed = "pro"

        row = conn.execute(
            "SELECT free_clean_packs, pro_packs_left FROM users WHERE user_id = ?",
            (user_id,),
        ).fetchone()
        if int(row["free_clean_packs"]) == 0 and int(row["pro_packs_left"]) == 0:
            conn.execute("UPDATE users SET hide_watermark = 0 WHERE user_id = ?", (user_id,))

    return consumed


def get_settings(user_id: int) -> dict[str, bool]:
    row = get_user_row(user_id)
    return {
        "remove_bg": bool(row["remove_bg"]),
        "white_border": bool(row["white_border"]),
        "drop_shadow": bool(row["drop_shadow"]),
        "hide_watermark": bool(row["hide_watermark"]),
    }


def toggle_setting(user_id: int, key: str) -> None:
    if key not in {"remove_bg", "white_border", "drop_shadow", "hide_watermark"}:
        return
    cfg = get_settings(user_id)
    new_val = 0 if cfg[key] else 1
    with _db() as conn:
        conn.execute(f"UPDATE users SET {key} = ? WHERE user_id = ?", (new_val, user_id))


def save_pack(user_id: int, title: str, count: int, url: str) -> None:
    with _db() as conn:
        conn.execute(
            "INSERT INTO packs (user_id, title, stickers_count, url, created_at) VALUES (?, ?, ?, ?, ?)",
            (user_id, title, count, url, int(time.time())),
        )


def get_user_packs(user_id: int) -> list[sqlite3.Row]:
    with _db() as conn:
        return conn.execute(
            "SELECT title, stickers_count, url FROM packs WHERE user_id = ? ORDER BY id DESC LIMIT 30",
            (user_id,),
        ).fetchall()


def save_payment(user_id: int, plan: str, stars: int, charge_id: str) -> None:
    with _db() as conn:
        conn.execute(
            "INSERT INTO payments (user_id, plan, stars, charge_id, created_at) VALUES (?, ?, ?, ?, ?)",
            (user_id, plan, stars, charge_id, int(time.time())),
        )


def reward_referrer_if_needed(user_id: int) -> tuple[int, int] | None:
    """Начисляет пригласившему +1 стикерпак без подписи за первый собранный пак друга."""
    row = get_user_row(user_id)
    referrer_id = row["referred_by"]
    if not referrer_id or row["ref_rewarded"]:
        return None
    with _db() as conn:
        conn.execute("UPDATE users SET ref_rewarded = 1 WHERE user_id = ?", (user_id,))
    total_clean = add_clean_packs(int(referrer_id), REFERRAL_BONUS_PACKS)
    return int(referrer_id), total_clean


def get_referral_count(user_id: int) -> int:
    with _db() as conn:
        row = conn.execute(
            "SELECT COUNT(*) AS cnt FROM users WHERE referred_by = ? AND ref_rewarded = 1",
            (user_id,),
        ).fetchone()
    return int(row["cnt"])


# --- REMBG + PILLOW ---
def get_rembg_session():
    global _rembg_session
    if new_session is None:
        return None
    with _rembg_lock:
        if _rembg_session is None:
            logging.info("Загружаю модель удаления фона: %s", REMBG_MODEL)
            _rembg_session = new_session(REMBG_MODEL)
            logging.info("Модель %s успешно загружена", REMBG_MODEL)
    return _rembg_session


def build_pack_title(user_title: str, bot_username: str, user_id: int) -> tuple[str, bool, bool]:
    """
    Собирает итоговое название пака с учётом баланса чистых паков и лимита 64 символа.
    Возвращает: (итоговое_название, была_ли_обрезка, скрыта_ли_подпись).
    """
    cfg = get_settings(user_id)
    hide_wm = cfg["hide_watermark"] and can_hide_watermark(user_id)

    clean_title = " ".join(user_title.split()) or "Мой пак"
    if hide_wm:
        trimmed = clean_title[:MAX_PACK_TITLE_LEN].rstrip()
        return trimmed, len(clean_title) > MAX_PACK_TITLE_LEN, True

    suffix = f" СДЕЛАТЬ СТИКЕРПАК ПО ФОТО @{bot_username}"
    max_user_len = max(1, MAX_PACK_TITLE_LEN - len(suffix))
    was_trimmed = len(clean_title) > max_user_len
    trimmed = clean_title[:max_user_len].rstrip() or "Пак"
    return f"{trimmed}{suffix}", was_trimmed, False


def _fit_to_max_side(img: Image.Image, target_side: int) -> Image.Image:
    w, h = img.size
    if w >= h:
        new_w = target_side
        new_h = max(1, min(target_side, round(h * (target_side / w))))
    else:
        new_h = target_side
        new_w = max(1, min(target_side, round(w * (target_side / h))))
    return img.resize((new_w, new_h), Image.Resampling.LANCZOS)


def _apply_drop_shadow(
    layer: Image.Image,
    offset: tuple[int, int] = (0, 6),
    blur_radius: float = 8.0,
    opacity: float = 0.35,
) -> Image.Image:
    shadow_alpha = layer.getchannel("A").point(lambda p: int(p * opacity))
    shadow_alpha = shadow_alpha.filter(ImageFilter.GaussianBlur(radius=blur_radius))

    black = Image.new("RGBA", layer.size, (0, 0, 0, 255))
    black.putalpha(shadow_alpha)

    shadow = Image.new("RGBA", layer.size, (0, 0, 0, 0))
    shadow.paste(black, offset, black)
    return Image.alpha_composite(shadow, layer)


def _compose_cutout_sticker(
    img: Image.Image,
    white_border: bool,
    drop_shadow: bool,
    border_px: int = 14,
) -> Image.Image:
    bbox = img.getbbox()
    if bbox:
        img = img.crop(bbox)

    shadow_pad = 24 if drop_shadow else 0
    border_pad = (border_px + 6) if white_border else 0
    total_pad = border_pad + shadow_pad

    target_inner = max(64, 512 - total_pad * 2)
    img = _fit_to_max_side(img, target_inner)

    canvas_w = img.width + total_pad * 2
    canvas_h = img.height + total_pad * 2
    subject_layer = Image.new("RGBA", (canvas_w, canvas_h), (0, 0, 0, 0))
    subject_layer.paste(img, (total_pad, total_pad), img)

    sticker_layer = subject_layer
    if white_border:
        alpha = subject_layer.getchannel("A")
        core = alpha.point(lambda p: 255 if p >= 110 else 0)
        core = core.filter(ImageFilter.MinFilter(3)).filter(ImageFilter.MaxFilter(3))

        if core.getbbox():
            expanded = core.filter(ImageFilter.GaussianBlur(radius=border_px * 0.72))
            expanded = expanded.point(lambda p: 255 if p > 26 else 0)
            expanded = expanded.filter(ImageFilter.GaussianBlur(radius=1.4))
            expanded = expanded.point(
                lambda p: 0 if p < 85 else (255 if p > 170 else int((p - 85) * 255 / 85))
            )
            border_layer = Image.new("RGBA", (canvas_w, canvas_h), (255, 255, 255, 255))
            border_layer.putalpha(expanded)
            sticker_layer = Image.alpha_composite(border_layer, subject_layer)

    if drop_shadow:
        sticker_layer = _apply_drop_shadow(sticker_layer)

    final_bbox = sticker_layer.getbbox()
    if final_bbox:
        sticker_layer = sticker_layer.crop(final_bbox)
    return sticker_layer


def _compose_card_sticker(
    img: Image.Image,
    white_border: bool,
    drop_shadow: bool,
    border_px: int = 14,
    radius: int = 28,
) -> Image.Image:
    shadow_pad = 24 if drop_shadow else 0
    frame_px = border_px if white_border else 0
    total_pad = frame_px + shadow_pad

    target_inner = max(64, 512 - total_pad * 2)
    img = _fit_to_max_side(img, target_inner)

    photo_mask = Image.new("L", img.size, 0)
    ImageDraw.Draw(photo_mask).rounded_rectangle(
        [0, 0, img.width - 1, img.height - 1],
        radius=radius,
        fill=255,
    )
    rounded_photo = Image.new("RGBA", img.size, (0, 0, 0, 0))
    rounded_photo.paste(img, (0, 0), photo_mask)

    canvas_w = img.width + total_pad * 2
    canvas_h = img.height + total_pad * 2
    sticker_layer = Image.new("RGBA", (canvas_w, canvas_h), (0, 0, 0, 0))

    if white_border:
        ImageDraw.Draw(sticker_layer).rounded_rectangle(
            [
                shadow_pad,
                shadow_pad,
                shadow_pad + img.width + frame_px * 2 - 1,
                shadow_pad + img.height + frame_px * 2 - 1,
            ],
            radius=radius + frame_px,
            fill=(255, 255, 255, 255),
        )

    sticker_layer.paste(rounded_photo, (total_pad, total_pad), rounded_photo)

    if drop_shadow:
        sticker_layer = _apply_drop_shadow(sticker_layer)

    final_bbox = sticker_layer.getbbox()
    if final_bbox:
        sticker_layer = sticker_layer.crop(final_bbox)
    return sticker_layer


def prepare_sticker_webp(
    raw_bytes: bytes,
    remove_bg: bool,
    white_border: bool,
    drop_shadow: bool,
) -> bytes:
    img = Image.open(BytesIO(raw_bytes))
    img = ImageOps.exif_transpose(img).convert("RGBA")

    if remove_bg and rembg_remove is not None:
        work_img = img.copy()
        work_img.thumbnail((1024, 1024), Image.Resampling.LANCZOS)

        cut = rembg_remove(work_img, session=get_rembg_session()).convert("RGBA")
        cleaned_alpha = cut.getchannel("A").point(lambda p: 0 if p < 25 else p)
        cut.putalpha(cleaned_alpha)

        if cut.getbbox() is not None:
            img = cut

    has_transparency = img.getchannel("A").getextrema()[0] < 250

    if has_transparency:
        img = _compose_cutout_sticker(img, white_border=white_border, drop_shadow=drop_shadow)
    else:
        img = _compose_card_sticker(img, white_border=white_border, drop_shadow=drop_shadow)

    img = _fit_to_max_side(img, 512)

    data = b""
    for quality in (90, 82, 72, 60, 48):
        out = BytesIO()
        img.save(out, format="WEBP", quality=quality, method=6)
        data = out.getvalue()
        if len(data) <= 500_000:
            return data
    return data


# --- СОСТОЯНИЯ (FSM) ---
class CreatePackStates(StatesGroup):
    waiting_for_title = State()
    waiting_for_photos = State()


# --- КЛАВИАТУРЫ ---
def main_menu_kb() -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text="🎨 Создать стикерпак", callback_data="menu:create"))
    kb.row(
        InlineKeyboardButton(text="📦 Мои паки", callback_data="menu:packs"),
        InlineKeyboardButton(text="⚙️ Настройки", callback_data="menu:settings"),
    )
    kb.row(
        InlineKeyboardButton(text="⭐️ Подписка / Тарифы", callback_data="menu:pro"),
        InlineKeyboardButton(text="👥 Пригласить друга", callback_data="menu:ref"),
    )
    return kb.as_markup()


def back_to_menu_kb(text: str = "🔙 В главное меню") -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text=text, callback_data="menu:main"))
    return kb.as_markup()


def settings_kb(user_id: int) -> InlineKeyboardMarkup:
    cfg = get_settings(user_id)
    bg_status = "🟢 Вкл" if cfg["remove_bg"] else "⚪️ Выкл"
    border_status = "🟢 Вкл" if cfg["white_border"] else "⚪️ Выкл"
    shadow_status = "🟢 Вкл" if cfg["drop_shadow"] else "⚪️ Выкл"

    total_clean = get_total_clean_packs(user_id)
    if total_clean > 0:
        wm_status = f"🟢 Скрыта (ост. {total_clean})" if cfg["hide_watermark"] else f"⚪️ Показана (ост. {total_clean})"
    else:
        wm_status = "🔒 Подписка / бонус"

    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text=f"✂️ Удаление фона: {bg_status}", callback_data="toggle:remove_bg"))
    kb.row(InlineKeyboardButton(text=f"⬜️ Белая обводка: {border_status}", callback_data="toggle:white_border"))
    kb.row(InlineKeyboardButton(text=f"🌑 Мягкая тень: {shadow_status}", callback_data="toggle:drop_shadow"))
    kb.row(InlineKeyboardButton(text=f"🏷 Подпись бота: {wm_status}", callback_data="toggle:hide_watermark"))
    kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))
    return kb.as_markup()


def photo_upload_kb(count: int, max_stickers: int) -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    if count > 0:
        kb.row(
            InlineKeyboardButton(
                text=f"✅ Собрать стикерпак ({count}/{max_stickers} шт.)",
                callback_data="pack:finish",
            )
        )
    kb.row(InlineKeyboardButton(text="❌ Отмена", callback_data="menu:main"))
    return kb.as_markup()


def pro_kb(user_id: int) -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    p50 = SUB_PLANS["packs_50"]
    p70 = SUB_PLANS["packs_70_max"]

    kb.row(
        InlineKeyboardButton(
            text=f"⭐️ {p50['stars']} Stars — 50 паков без подписи",
            callback_data="buy:packs_50",
        )
    )
    kb.row(
        InlineKeyboardButton(
            text=f"🔥 {p70['stars']} Stars — 70 паков + до 30 стикеров",
            callback_data="buy:packs_70_max",
        )
    )
    if can_hide_watermark(user_id):
        kb.row(InlineKeyboardButton(text="⚙️ Перейти в настройки", callback_data="menu:settings"))
    kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))
    return kb.as_markup()


async def safe_edit(callback: CallbackQuery, text: str, reply_markup: InlineKeyboardMarkup) -> None:
    try:
        await callback.message.edit_text(text=text, reply_markup=reply_markup)
    except TelegramBadRequest:
        pass
    await callback.answer()


# --- ГЛАВНОЕ МЕНЮ И СЛУЖЕБНЫЕ КОМАНДЫ ---
MAIN_TEXT = (
    "👋 <b>Привет! Я бесплатно делаю стикерпаки из любых фото.</b>\n\n"
    "✂️ Вырезаю фон нейросетью, ⬜️ добавляю ровную белую обводку и 🌑 мягкую тень.\n"
    f"В обычном режиме — до <b>{FREE_MAX_STICKERS} стикеров</b> в паке, "
    f"с подпиской «Максимум» — до <b>{PRO_MAX_STICKERS} стикеров</b> и без подписи бота.\n\n"
    "Выбирай, с чего начнём:"
)


@router.message(CommandStart())
async def cmd_start(message: Message, command: CommandObject, state: FSMContext) -> None:
    await state.clear()
    uid = message.from_user.id
    draft_photos.pop(uid, None)

    referred_by = None
    if command.args and command.args.startswith("ref_"):
        ref_raw = command.args[4:]
        if ref_raw.isdigit():
            referred_by = int(ref_raw)

    ensure_user(uid, referred_by=referred_by)
    await message.answer(MAIN_TEXT, reply_markup=main_menu_kb())


@router.message(Command("myid"))
async def cmd_myid(message: Message) -> None:
    await message.answer(f"Твой Telegram ID: <code>{message.from_user.id}</code>")


@router.message(Command("test_pro"), F.from_user.id.in_(ADMIN_IDS))
async def cmd_test_pro(message: Message) -> None:
    uid = message.from_user.id
    if get_pro_packs(uid) > 0:
        reset_pro_packs(uid)
        await message.answer(
            f"🧪 <b>Тест-режим:</b> PRO-паки сброшены.\n"
            f"Текущий лимит: <b>{get_max_stickers_limit(uid)} стикеров/пак</b>."
        )
    else:
        total = add_pro_packs(uid, 70)
        await message.answer(
            f"🧪 <b>Тест-режим:</b> начислено <b>70 PRO-паков</b> (всего: {total}).\n"
            f"Подпись бота скрыта, лимит стикеров в паке: <b>до {PRO_MAX_STICKERS} шт.</b>"
        )


@router.message(Command("grant_pro"), F.from_user.id.in_(ADMIN_IDS))
async def cmd_grant_pro(message: Message, command: CommandObject) -> None:
    parts = (command.args or "").split()
    if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
        await message.answer(
            "Формат: <code>/grant_pro USER_ID КОЛ_ВО</code>\n"
            "Выдаёт PRO-паки (без подписи + до 30 стикеров). Ноль сбрасывает PRO-паки.\n"
            "Пример: <code>/grant_pro 123456789 70</code>"
        )
        return

    target_id = int(parts[0])
    amount = int(parts[1])
    if amount == 0:
        reset_pro_packs(target_id)
        await message.answer(f"✅ PRO-паки пользователя <code>{target_id}</code> сброшены.")
        return

    total = add_pro_packs(target_id, amount)
    await message.answer(
        f"✅ Пользователю <code>{target_id}</code> добавлено <b>+{amount} PRO-паков</b> (всего: {total})."
    )


@router.callback_query(F.data == "menu:main")
async def cb_main_menu(callback: CallbackQuery, state: FSMContext) -> None:
    await state.clear()
    draft_photos.pop(callback.from_user.id, None)
    await safe_edit(callback, MAIN_TEXT, main_menu_kb())


# --- СОЗДАНИЕ СТИКЕРПАКА (FSM) ---
@router.callback_query(F.data == "menu:create")
async def cb_create_pack(callback: CallbackQuery, state: FSMContext) -> None:
    uid = callback.from_user.id
    draft_photos[uid] = []
    await state.set_state(CreatePackStates.waiting_for_title)
    max_stickers = get_max_stickers_limit(uid)
    text = (
        "🎨 <b>Новый стикерпак</b>\n\n"
        f"Текущий лимит: до <b>{max_stickers} стикеров</b> в этом паке.\n"
        "Придумай и отправь название для набора (например: <i>Мемы с котом</i>)."
    )
    await safe_edit(callback, text, back_to_menu_kb("❌ Отмена"))


@router.message(CreatePackStates.waiting_for_title, F.text)
async def process_pack_title(message: Message, state: FSMContext) -> None:
    uid = message.from_user.id
    me = await message.bot.get_me()
    raw_title = message.text
    full_title, was_trimmed, hide_wm = build_pack_title(raw_title, me.username, uid)
    max_stickers = get_max_stickers_limit(uid)

    draft_photos[uid] = []
    await state.update_data(title=full_title, raw_title=raw_title, hide_wm=hide_wm)
    await state.set_state(CreatePackStates.waiting_for_photos)

    trim_note = "\n<i>(Название сокращено под лимит Telegram в 64 символа)</i>" if was_trimmed else ""
    if hide_wm:
        promo_note = (
            f"\n<i>✨ Пак создаётся без подписи бота (доступно чистых паков: {get_total_clean_packs(uid)}).</i>"
        )
    else:
        promo_note = (
            "\n<i>💡 Убрать подпись и увеличить лимит до 30 стикеров можно в разделе «⭐️ Подписка / Тарифы».</i>"
        )

    text = (
        f"🔥 Итоговое название пака:\n<b>{html.escape(full_title)}</b>"
        f"{trim_note}{promo_note}\n\n"
        f"Теперь отправляй фото — можно загрузить до <b>{max_stickers} шт.</b> "
        "(по одному, пачкой или файлами PNG/JPG).\n"
        "Как закончишь — жми <b>«Собрать стикерпак»</b>."
    )
    await message.answer(text, reply_markup=photo_upload_kb(0, max_stickers))


@router.message(CreatePackStates.waiting_for_photos, F.photo | F.document)
async def process_photo(message: Message, state: FSMContext) -> None:
    uid = message.from_user.id

    if message.photo:
        file_id = message.photo[-1].file_id
    elif message.document and (message.document.mime_type or "").startswith("image/"):
        file_id = message.document.file_id
    else:
        await message.answer("⚠️ Пришли именно <b>фотографию</b> или картинку (PNG/JPG).")
        return

    max_stickers = get_max_stickers_limit(uid)
    photos = draft_photos.setdefault(uid, [])
    if len(photos) >= max_stickers:
        extra_tip = (
            f"\n<i>Чтобы добавлять до {PRO_MAX_STICKERS} стикеров в один пак, подключи тариф «70 паков + до 30 стикеров».</i>"
            if max_stickers == FREE_MAX_STICKERS
            else ""
        )
        await message.answer(
            f"⚠️ Достигнут лимит в <b>{max_stickers} стикеров</b> для этого пака.{extra_tip}\n"
            "Нажми <b>«Собрать стикерпак»</b>:",
            reply_markup=photo_upload_kb(len(photos), max_stickers),
        )
        return

    photos.append(file_id)
    count = len(photos)
    data = await state.get_data()
    title = data.get("title", "Без названия")

    text = (
        f"📸 <b>Фото #{count} из {max_stickers} добавлено</b>\n"
        f"Пак: <b>{html.escape(title)}</b>\n\n"
        "Кидай следующее или жми сборку:"
    )
    await message.answer(text, reply_markup=photo_upload_kb(count, max_stickers))


@router.message(CreatePackStates.waiting_for_photos)
async def process_not_photo(message: Message) -> None:
    await message.answer("⚠️ Пришли именно <b>фотографию</b> (не текстом и не стикером).")


@router.callback_query(F.data == "pack:finish")
async def cb_finish_pack(callback: CallbackQuery, state: FSMContext) -> None:
    uid = callback.from_user.id
    data = await state.get_data()
    title = data.get("title", "Мой пак")
    raw_title = data.get("raw_title", title)
    hide_wm = bool(data.get("hide_wm", False))
    photo_ids = draft_photos.pop(uid, [])

    if not photo_ids:
        await callback.answer("Сначала отправь хотя бы одно фото!", show_alert=True)
        return

    await state.clear()
    await callback.answer()

    me = await callback.bot.get_me()

    # Перепроверяем актуальные квоты перед самой сборкой
    max_stickers = get_max_stickers_limit(uid)
    if len(photo_ids) > max_stickers:
        photo_ids = photo_ids[:max_stickers]

    if hide_wm and not can_hide_watermark(uid):
        title, _, hide_wm = build_pack_title(raw_title, me.username, uid)

    cfg = get_settings(uid)
    first_load_note = (
        "\n<i>Первый запуск нейросети может занять несколько секунд...</i>"
        if cfg["remove_bg"] and rembg_remove is not None and _rembg_session is None
        else ""
    )
    status_msg = await callback.message.edit_text(
        f"⏳ <b>Вырезаю фон и собираю стикеры...</b>\nОбработано: 0 из {len(photo_ids)}{first_load_note}"
    )

    pack_name = f"p_{uuid.uuid4().hex[:10]}_by_{me.username.lower()}"

    processed_stickers: list[bytes] = []
    try:
        for idx, file_id in enumerate(photo_ids, start=1):
            logging.info("Фото %s/%s: скачиваю из Telegram...", idx, len(photo_ids))
            buf = BytesIO()
            await callback.bot.download(file_id, destination=buf)

            logging.info("Фото %s/%s: запускаю обработку (rembg + Pillow)...", idx, len(photo_ids))
            webp_bytes = await asyncio.to_thread(
                prepare_sticker_webp,
                buf.getvalue(),
                cfg["remove_bg"],
                cfg["white_border"],
                cfg["drop_shadow"],
            )
            logging.info("Фото %s/%s: готово (%s байт)", idx, len(photo_ids), len(webp_bytes))
            processed_stickers.append(webp_bytes)

            try:
                await status_msg.edit_text(
                    f"⏳ <b>Вырезаю фон и собираю стикеры...</b>\nОбработано: {idx} из {len(photo_ids)}"
                )
            except TelegramBadRequest:
                pass
    except Exception as exc:
        logging.exception("Ошибка на этапе обработки фото")
        await status_msg.edit_text(
            f"❌ <b>Ошибка обработки фото:</b>\n<code>{html.escape(str(exc))}</code>",
            reply_markup=back_to_menu_kb(),
        )
        return

    try:
        await status_msg.edit_text("📤 <b>Загружаю стикерпак в Telegram...</b>")
    except TelegramBadRequest:
        pass

    try:
        first_sticker = InputSticker(
            sticker=BufferedInputFile(processed_stickers[0], filename="sticker_1.webp"),
            format="static",
            emoji_list=[DEFAULT_EMOJI],
        )
        await callback.bot.create_new_sticker_set(
            user_id=uid,
            name=pack_name,
            title=title,
            stickers=[first_sticker],
        )

        for idx, webp_bytes in enumerate(processed_stickers[1:], start=2):
            next_sticker = InputSticker(
                sticker=BufferedInputFile(webp_bytes, filename=f"sticker_{idx}.webp"),
                format="static",
                emoji_list=[DEFAULT_EMOJI],
            )
            await callback.bot.add_sticker_to_set(
                user_id=uid,
                name=pack_name,
                sticker=next_sticker,
            )
    except Exception as exc:
        logging.exception("Ошибка создания стикерпака")
        await status_msg.edit_text(
            f"❌ <b>Не удалось создать стикерпак.</b>\nТехническая причина: <code>{html.escape(str(exc))}</code>",
            reply_markup=back_to_menu_kb(),
        )
        return

    # Списываем 1 пак из баланса только после успешного создания набора
    consumed = consume_pack_quota(uid, len(processed_stickers), hide_wm)
    quota_note = ""
    if consumed == "pro":
        quota_note = f"\n🔥 Списан 1 PRO-пак (осталось PRO-паков: <b>{get_pro_packs(uid)}</b>)."
    elif consumed == "clean":
        quota_note = f"\n✨ Списан 1 чистый пак (осталось чистых паков: <b>{get_clean_packs(uid)}</b>)."

    pack_url = f"https://t.me/addstickers/{pack_name}"
    save_pack(uid, title, len(processed_stickers), pack_url)

    # Проверяем реферальный бонус за первый собранный пак друга
    reward = reward_referrer_if_needed(uid)
    if reward:
        referrer_id, total_clean = reward
        try:
            await callback.bot.send_message(
                referrer_id,
                f"🎁 <b>Твой друг собрал первый стикерпак!</b>\n"
                f"Тебе начислен <b>+{REFERRAL_BONUS_PACKS} стикерпак без подписи бота</b> "
                f"(всего чистых паков: <b>{total_clean}</b>).",
            )
        except Exception:
            pass

    bg_note = ""
    if cfg["remove_bg"] and rembg_remove is None:
        bg_note = "\n<i>⚠️ Библиотека rembg не установлена — стикеры собраны без удаления фона.</i>"

    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text="➕ Добавить стикерпак в Telegram", url=pack_url))
    kb.row(InlineKeyboardButton(text="🎨 Создать ещё один", callback_data="menu:create"))
    kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))

    await status_msg.edit_text(
        f"🎉 <b>Стикерпак готов!</b>\n\n"
        f"Название: <b>{html.escape(title)}</b>\n"
        f"Стикеров внутри: <b>{len(processed_stickers)}</b>\n"
        f"Ссылка: {pack_url}{quota_note}{bg_note}",
        reply_markup=kb.as_markup(),
    )

    try:
        created_set = await callback.bot.get_sticker_set(pack_name)
        if created_set.stickers:
            await callback.message.answer_sticker(created_set.stickers[0].file_id)
    except Exception:
        pass


# --- МОИ ПАКИ ---
@router.callback_query(F.data == "menu:packs")
async def cb_my_packs(callback: CallbackQuery) -> None:
    packs = get_user_packs(callback.from_user.id)
    if not packs:
        text = "📦 <b>У тебя пока нет стикерпаков.</b>\n\nЖми «Создать стикерпак», чтобы сделать первый."
        kb = InlineKeyboardBuilder()
        kb.row(InlineKeyboardButton(text="🎨 Создать стикерпак", callback_data="menu:create"))
        kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))
        await safe_edit(callback, text, kb.as_markup())
        return

    lines = [
        f'{i}. <a href="{p["url"]}"><b>{html.escape(p["title"])}</b></a> — {p["stickers_count"]} шт.'
        for i, p in enumerate(packs, 1)
    ]
    text = "📦 <b>Твои стикерпаки:</b>\n\n" + "\n".join(lines)
    await safe_edit(callback, text, back_to_menu_kb())


# --- НАСТРОЙКИ ОБРАБОТКИ ---
def _settings_text(user_id: int) -> str:
    bg_status = f"активен ({REMBG_MODEL})" if rembg_remove is not None else "не установлен (pip install rembg[cpu])"
    max_stickers = get_max_stickers_limit(user_id)
    return (
        "⚙️ <b>Настройки обработки фото</b>\n\n"
        f"Нейросеть вырезки фона: <code>{bg_status}</code>\n"
        f"Лимит стикеров в паке: <b>до {max_stickers} шт.</b>\n\n"
        "Параметры применяются к новым стикерам:"
    )


@router.callback_query(F.data == "menu:settings")
async def cb_settings(callback: CallbackQuery) -> None:
    uid = callback.from_user.id
    await safe_edit(callback, _settings_text(uid), settings_kb(uid))


@router.callback_query(F.data.startswith("toggle:"))
async def cb_toggle_setting(callback: CallbackQuery) -> None:
    key = callback.data.split(":", 1)[1]
    uid = callback.from_user.id

    if key == "hide_watermark" and not can_hide_watermark(uid):
        await callback.answer(
            "⭐️ Убрать подпись бота можно по подписке или пригласив друга (1 друг = 1 чистый стикерпак).",
            show_alert=True,
        )
        return

    toggle_setting(uid, key)
    await safe_edit(callback, _settings_text(uid), settings_kb(uid))


# --- ТАРИФЫ И ОПЛАТА TELEGRAM STARS ---
@router.callback_query(F.data == "menu:pro")
async def cb_pro(callback: CallbackQuery) -> None:
    uid = callback.from_user.id
    clean_left = get_clean_packs(uid)
    pro_left = get_pro_packs(uid)
    max_stickers = get_max_stickers_limit(uid)

    text = (
        "⭐️ <b>Подписки и тарифы</b>\n\n"
        f"• Твой лимит сейчас: <b>до {max_stickers} стикеров</b> в паке\n"
        f"• Паков без подписи (до {FREE_MAX_STICKERS} стикеров): <b>{clean_left}</b>\n"
        f"• PRO-паков (без подписи + до {PRO_MAX_STICKERS} стикеров): <b>{pro_left}</b>\n\n"
        "<b>Доступные пакеты (оплата в Telegram Stars):</b>\n"
        f"1️⃣ <b>50 паков без подписи</b> ({SUB_PLANS['packs_50']['stars']} Stars) — до {FREE_MAX_STICKERS} стикеров в паке, чистое название без @бота.\n"
        f"2️⃣ <b>70 PRO-паков</b> ({SUB_PLANS['packs_70_max']['stars']} Stars) — чистое название без @бота + расширенный лимит <b>до {PRO_MAX_STICKERS} стикеров</b> в каждом паке.\n\n"
        "<i>Все функции обработки фото (удаление фона, обводка, тень) бесплатны на любом тарифе.</i>"
    )
    await safe_edit(callback, text, pro_kb(uid))


@router.callback_query(F.data.startswith("buy:"))
async def cb_buy_plan(callback: CallbackQuery) -> None:
    plan_key = callback.data.split(":", 1)[1]
    plan = SUB_PLANS.get(plan_key)
    if not plan:
        await callback.answer("Тариф не найден.", show_alert=True)
        return

    await callback.answer()
    await callback.message.answer_invoice(
        title=plan["title"],
        description=plan["description"],
        payload=f"sub:{plan_key}",
        provider_token="",
        currency="XTR",
        prices=[LabeledPrice(label=plan["label"], amount=plan["stars"])],
    )


@router.pre_checkout_query()
async def on_pre_checkout(pre_checkout_query: PreCheckoutQuery) -> None:
    payload = pre_checkout_query.invoice_payload or ""
    if not payload.startswith("sub:") or payload.split(":", 1)[1] not in SUB_PLANS:
        await pre_checkout_query.answer(ok=False, error_message="Тариф не найден. Попробуй снова.")
        return
    await pre_checkout_query.answer(ok=True)


@router.message(F.successful_payment)
async def on_successful_payment(message: Message) -> None:
    payment = message.successful_payment
    payload = payment.invoice_payload or ""
    plan_key = payload.split(":", 1)[1] if payload.startswith("sub:") else ""
    plan = SUB_PLANS.get(plan_key)
    if not plan:
        return

    uid = message.from_user.id
    save_payment(uid, plan_key, payment.total_amount, payment.telegram_payment_charge_id)

    if plan["pro_packs"] > 0:
        total = add_pro_packs(uid, plan["pro_packs"])
        details = (
            f"Начислено: <b>+{plan['pro_packs']} PRO-паков</b> (всего: <b>{total}</b>).\n"
            f"Теперь можно создавать паки без подписи бота и добавлять <b>до {PRO_MAX_STICKERS} стикеров</b> в каждый."
        )
    else:
        total = add_clean_packs(uid, plan["clean_packs"])
        details = (
            f"Начислено: <b>+{plan['clean_packs']} паков без подписи</b> (всего: <b>{total}</b>).\n"
            "Подпись бота автоматически скрыта для новых стикерпаков."
        )

    await message.answer(
        f"🎉 <b>Оплата прошла успешно!</b>\n\n{details}",
        reply_markup=back_to_menu_kb(),
    )


# --- РЕФЕРАЛКА ---
@router.callback_query(F.data == "menu:ref")
async def cb_referral(callback: CallbackQuery) -> None:
    uid = callback.from_user.id
    me = await callback.bot.get_me()
    ref_link = f"https://t.me/{me.username}?start=ref_{uid}"
    invited = get_referral_count(uid)
    clean_left = get_clean_packs(uid)

    text = (
        "👥 <b>Приглашай друзей — убирай подпись бесплатно</b>\n\n"
        f"За каждого друга, который соберёт первый стикерпак, ты получишь "
        f"<b>+{REFERRAL_BONUS_PACKS} стикерпак без подписи бота</b> (до {FREE_MAX_STICKERS} стикеров).\n\n"
        f"Твоя ссылка:\n<code>{ref_link}</code>\n\n"
        f"Приглашено друзей: <b>{invited}</b>\n"
        f"Доступно чистых паков: <b>{clean_left}</b>"
    )
    await safe_edit(callback, text, back_to_menu_kb())


# --- ЗАПУСК ---
async def main() -> None:
    if not BOT_TOKEN:
        raise ValueError("Не найден BOT_TOKEN в файле .env")

    init_db()
    logging.basicConfig(level=logging.INFO)
    bot = Bot(token=BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()
    dp.include_router(router)

    await bot.delete_webhook(drop_pending_updates=True)
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())