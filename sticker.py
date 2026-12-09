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
from aiogram.filters import Command, CommandObject, CommandStart, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (
    BufferedInputFile,
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputSticker,
    KeyboardButton,
    LabeledPrice,
    Message,
    PreCheckoutQuery,
    ReplyKeyboardMarkup,
)
from aiogram.utils.keyboard import InlineKeyboardBuilder, ReplyKeyboardBuilder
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

# Переключатель подписок:
# False -> подписки скрыты: до 50 стикеров/эмодзи в паке, подпись снимается на 1 раз за каждого друга
# True  -> возвращаются тарифы Stars (75 / 125) и бесплатный лимит 5 стикерпаков + 5 эмодзи-паков
SUBSCRIPTIONS_ENABLED = False

# Тестовый режим оплаты (актуален только при SUBSCRIPTIONS_ENABLED = True)
TEST_ONE_STAR_MODE = False

# Аккаунт-владелец всех создаваемых ботом стикерпаков и эмодзи-паков.
# Пользователи не смогут менять название или докидывать элементы через @Stickers.
# Этот аккаунт должен хотя бы раз нажать /start в боте и не блокировать его.
PACK_OWNER_ID = int(os.getenv("PACK_OWNER_ID") or "1841125509")

MAX_PACK_TITLE_LEN = 64     # Лимит Telegram на название пака
OPEN_MAX_ITEMS = 50         # Лимит стикеров / эмодзи в одном паке при отключённых подписках
FREE_MAX_STICKER_PACKS = 5  # Бесплатный лимит стикерпаков (при включённых подписках)
FREE_MAX_EMOJI_PACKS = 5    # Бесплатный лимит эмодзи-паков (при включённых подписках)
FREE_MAX_ITEMS = 10         # Лимит в паке без безлимита (при включённых подписках)
PRO_MAX_ITEMS = 30          # Лимит в паке с безлимитом (при включённых подписках)
DEFAULT_EMOJI = "🔥"
REFERRAL_BONUS_PACKS = 1

PACK_TYPE_STICKER = "regular"
PACK_TYPE_EMOJI = "custom_emoji"

# Названия кнопок под строкой ввода текста
BTN_CREATE_STICKER = "🎨 Создать стикерпак"
BTN_CREATE_EMOJI = "😎 Создать эмодзи-пак"
BTN_MY_PACKS = "📦 Мои паки"
BTN_SETTINGS = "⚙️ Настройки"
BTN_PRO = "⭐️ Подписка / Тарифы"
BTN_REF = "👥 Пригласить друга"

# Список админов с доступом к /test_pro и /grant_pro
ADMIN_IDS = {
    1841125509,  # Основной админ
    # 987654321,  # <-- Раскомментируй и впиши Telegram ID второго админа (узнать через /myid)
}

# Единые тарифы в Telegram Stars (подхватятся автоматически, когда вернём SUBSCRIPTIONS_ENABLED = True)
SUB_PLANS = {
    "packs_25": {
        "title": "Подписка «25 паков без подписи»",
        "description": "25 стикерпаков или эмодзи-паков без рекламной подписи бота (до 10 шт. в паке).",
        "label": "25 паков без подписи",
        "stars": 75,
        "clean_packs": 25,
        "unlimited": False,
    },
    "unlimited": {
        "title": "Подписка «Безлимит + до 30 шт.»",
        "description": "Бесконечное число стикерпаков и эмодзи-паков без подписи бота + до 30 шт. в каждом паке.",
        "label": "Безлимит паков (стикеры + эмодзи)",
        "stars": 125,
        "clean_packs": 0,
        "unlimited": True,
    },
}

router = Router()

# Черновик загружаемых фото (хранится в памяти только во время сборки пака)
draft_photos: dict[int, list[str]] = {}

# Кэш сессии rembg
_rembg_session = None
_rembg_lock = threading.Lock()


# --- ПОМОЩНИКИ ДЛЯ ЦЕН И ТЕКСТОВ ---
def get_plan_stars(plan_key: str) -> int:
    return 1 if TEST_ONE_STAR_MODE else SUB_PLANS[plan_key]["stars"]


def pack_labels(pack_type: str) -> dict[str, str]:
    if pack_type == PACK_TYPE_EMOJI:
        return {
            "icon": "😎",
            "pack_nom": "эмодзи-пак",
            "pack_gen": "эмодзи-паков",
            "pack_acc": "эмодзи-пак",
            "items_gen": "эмодзи",
            "items_acc": "эмодзи",
            "new_title": "Новый эмодзи-пак",
        }
    return {
        "icon": "🎨",
        "pack_nom": "стикерпак",
        "pack_gen": "стикерпаков",
        "pack_acc": "стикерпак",
        "items_gen": "стикеров",
        "items_acc": "стикеры",
        "new_title": "Новый стикерпак",
    }


def free_limit_for_type(pack_type: str) -> int:
    return FREE_MAX_EMOJI_PACKS if pack_type == PACK_TYPE_EMOJI else FREE_MAX_STICKER_PACKS


def get_main_text() -> str:
    if SUBSCRIPTIONS_ENABLED:
        return (
            "👋 <b>Привет! Я делаю стикерпаки и премиум-эмодзи из любых фото.</b>\n\n"
            "✂️ Вырезаю фон нейросетью, ⬜️ добавляю ровную белую обводку и 🌑 мягкую тень.\n"
            f"Бесплатно доступно <b>{FREE_MAX_STICKER_PACKS} стикерпаков</b> и <b>{FREE_MAX_EMOJI_PACKS} эмодзи-паков</b> "
            f"(до {FREE_MAX_ITEMS} шт. в паке).\n"
            f"Единая подписка действует и на стикеры, и на эмодзи: <b>25 паков</b> или <b>♾️ безлимит</b> без подписи бота "
            f"и до <b>{PRO_MAX_ITEMS} шт.</b> в паке.\n\n"
            "Выбирай, с чего начнём:"
        )
    return (
        "👋 <b>Привет! Я бесплатно делаю стикерпаки и премиум-эмодзи из любых фото.</b>\n\n"
        "✂️ Вырезаю фон нейросетью, ⬜️ добавляю ровную белую обводку и 🌑 мягкую тень.\n"
        f"В одном наборе можно собрать до <b>{OPEN_MAX_ITEMS} стикеров или эмодзи</b>.\n"
        "🏷 Хочешь сделать пак без подписи бота? Пригласи друга — за каждого друга подпись снимается на <b>1 пак</b>.\n\n"
        "Выбирай, с чего начнём:"
    )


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
                free_packs_used INTEGER NOT NULL DEFAULT 0,
                free_emoji_packs_used INTEGER NOT NULL DEFAULT 0,
                has_unlimited INTEGER NOT NULL DEFAULT 0,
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
                pack_type TEXT NOT NULL DEFAULT 'regular',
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
        user_cols = {row["name"] for row in conn.execute("PRAGMA table_info(users)").fetchall()}
        if "free_clean_packs" not in user_cols:
            conn.execute("ALTER TABLE users ADD COLUMN free_clean_packs INTEGER NOT NULL DEFAULT 0")
        if "pro_packs_left" not in user_cols:
            conn.execute("ALTER TABLE users ADD COLUMN pro_packs_left INTEGER NOT NULL DEFAULT 0")
        if "free_packs_used" not in user_cols:
            conn.execute("ALTER TABLE users ADD COLUMN free_packs_used INTEGER NOT NULL DEFAULT 0")
        if "free_emoji_packs_used" not in user_cols:
            conn.execute("ALTER TABLE users ADD COLUMN free_emoji_packs_used INTEGER NOT NULL DEFAULT 0")
        if "has_unlimited" not in user_cols:
            conn.execute("ALTER TABLE users ADD COLUMN has_unlimited INTEGER NOT NULL DEFAULT 0")

        pack_cols = {row["name"] for row in conn.execute("PRAGMA table_info(packs)").fetchall()}
        if "pack_type" not in pack_cols:
            conn.execute("ALTER TABLE packs ADD COLUMN pack_type TEXT NOT NULL DEFAULT 'regular'")


def ensure_user(user_id: int) -> None:
    now = int(time.time())
    with _db() as conn:
        row = conn.execute("SELECT user_id FROM users WHERE user_id = ?", (user_id,)).fetchone()
        if row is None:
            conn.execute("INSERT INTO users (user_id, created_at) VALUES (?, ?)", (user_id, now))


def register_user(user_id: int, referred_by: int | None = None) -> tuple[int, int] | None:
    """
    Регистрирует нового пользователя.
    Если это новый пользователь и он пришёл по реферальной ссылке — сразу начисляет
    пригласившему +1 снятие подписи бота (на 1 стикерпак или эмодзи-пак).
    """
    now = int(time.time())
    with _db() as conn:
        row = conn.execute("SELECT user_id FROM users WHERE user_id = ?", (user_id,)).fetchone()
        if row is not None:
            return None

        valid_ref = referred_by if (referred_by and referred_by != user_id) else None
        if valid_ref is not None:
            ref_row = conn.execute("SELECT user_id FROM users WHERE user_id = ?", (valid_ref,)).fetchone()
            if ref_row is None:
                conn.execute("INSERT INTO users (user_id, created_at) VALUES (?, ?)", (valid_ref, now))

            conn.execute(
                "INSERT INTO users (user_id, referred_by, ref_rewarded, created_at) VALUES (?, ?, 1, ?)",
                (user_id, valid_ref, now),
            )
            conn.execute(
                "UPDATE users SET free_clean_packs = free_clean_packs + ?, hide_watermark = 1 WHERE user_id = ?",
                (REFERRAL_BONUS_PACKS, valid_ref),
            )
            ref_after = conn.execute(
                "SELECT free_clean_packs FROM users WHERE user_id = ?",
                (valid_ref,),
            ).fetchone()
            return valid_ref, int(ref_after["free_clean_packs"])

        conn.execute("INSERT INTO users (user_id, created_at) VALUES (?, ?)", (user_id, now))
        return None


def get_user_row(user_id: int) -> sqlite3.Row:
    ensure_user(user_id)
    with _db() as conn:
        return conn.execute("SELECT * FROM users WHERE user_id = ?", (user_id,)).fetchone()


def is_unlimited(user_id: int) -> bool:
    if not SUBSCRIPTIONS_ENABLED:
        return False
    return bool(get_user_row(user_id)["has_unlimited"])


def get_clean_packs(user_id: int) -> int:
    """Запас разовых снятий подписи бота (за приглашённых друзей + платные паки)."""
    return int(get_user_row(user_id)["free_clean_packs"])


def get_free_packs_left(user_id: int, pack_type: str = PACK_TYPE_STICKER) -> int:
    """Оставшиеся бесплатные паки для конкретного типа (при активных подписках)."""
    row = get_user_row(user_id)
    if pack_type == PACK_TYPE_EMOJI:
        return max(0, FREE_MAX_EMOJI_PACKS - int(row["free_emoji_packs_used"]))
    return max(0, FREE_MAX_STICKER_PACKS - int(row["free_packs_used"]))


def can_create_pack(user_id: int, pack_type: str) -> bool:
    if not SUBSCRIPTIONS_ENABLED:
        return True
    return (
        is_unlimited(user_id)
        or get_clean_packs(user_id) > 0
        or get_free_packs_left(user_id, pack_type) > 0
    )


def can_hide_watermark(user_id: int) -> bool:
    return is_unlimited(user_id) or get_clean_packs(user_id) > 0


def get_max_items_limit(user_id: int) -> int:
    if not SUBSCRIPTIONS_ENABLED:
        return OPEN_MAX_ITEMS
    return PRO_MAX_ITEMS if is_unlimited(user_id) else FREE_MAX_ITEMS


def add_clean_packs(user_id: int, count: int) -> int:
    ensure_user(user_id)
    with _db() as conn:
        conn.execute(
            "UPDATE users SET free_clean_packs = free_clean_packs + ?, hide_watermark = 1 WHERE user_id = ?",
            (count, user_id),
        )
        row = conn.execute("SELECT free_clean_packs FROM users WHERE user_id = ?", (user_id,)).fetchone()
    return int(row["free_clean_packs"])


def set_unlimited(user_id: int, enabled: bool) -> None:
    ensure_user(user_id)
    has_clean = get_clean_packs(user_id) > 0
    hide_wm = 1 if (enabled or has_clean) else 0
    with _db() as conn:
        conn.execute(
            "UPDATE users SET has_unlimited = ?, hide_watermark = ? WHERE user_id = ?",
            (1 if enabled else 0, hide_wm, user_id),
        )


def consume_pack_quota(user_id: int, pack_type: str, hide_watermark: bool) -> str:
    """
    Списывает квоту после успешного создания стикерпака или эмодзи-пака:
    - при активном безлимите ничего не списывается ('unlimited');
    - при отключённых подписках: если подпись скрыта, списывается 1 чистый реферальный пак ('clean'),
      иначе ничего не списывается ('open');
    - при включённых подписках: списывается чистый пак или бесплатный лимит из 5 ('free').
    """
    ensure_user(user_id)
    if is_unlimited(user_id):
        return "unlimited"

    clean_left = get_clean_packs(user_id)
    free_left = get_free_packs_left(user_id, pack_type)
    used_col = "free_emoji_packs_used" if pack_type == PACK_TYPE_EMOJI else "free_packs_used"

    with _db() as conn:
        if not SUBSCRIPTIONS_ENABLED:
            if hide_watermark and clean_left > 0:
                conn.execute(
                    "UPDATE users SET free_clean_packs = MAX(0, free_clean_packs - 1) WHERE user_id = ?",
                    (user_id,),
                )
                consumed = "clean"
            else:
                consumed = "open"
        else:
            if hide_watermark and clean_left > 0:
                conn.execute(
                    "UPDATE users SET free_clean_packs = MAX(0, free_clean_packs - 1) WHERE user_id = ?",
                    (user_id,),
                )
                consumed = "clean"
            elif free_left > 0:
                conn.execute(
                    f"UPDATE users SET {used_col} = {used_col} + 1 WHERE user_id = ?",
                    (user_id,),
                )
                consumed = "free"
            elif clean_left > 0:
                conn.execute(
                    "UPDATE users SET free_clean_packs = MAX(0, free_clean_packs - 1) WHERE user_id = ?",
                    (user_id,),
                )
                consumed = "clean"
            else:
                consumed = "free"

        row = conn.execute(
            "SELECT free_clean_packs, has_unlimited FROM users WHERE user_id = ?",
            (user_id,),
        ).fetchone()
        still_unlimited = SUBSCRIPTIONS_ENABLED and bool(row["has_unlimited"])
        if int(row["free_clean_packs"]) == 0 and not still_unlimited:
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


def save_pack(user_id: int, title: str, count: int, url: str, pack_type: str) -> None:
    with _db() as conn:
        conn.execute(
            "INSERT INTO packs (user_id, title, stickers_count, url, pack_type, created_at) "
            "VALUES (?, ?, ?, ?, ?, ?)",
            (user_id, title, count, url, pack_type, int(time.time())),
        )


def get_user_packs(user_id: int) -> list[sqlite3.Row]:
    with _db() as conn:
        return conn.execute(
            "SELECT title, stickers_count, url, pack_type FROM packs WHERE user_id = ? ORDER BY id DESC LIMIT 30",
            (user_id,),
        ).fetchall()


def save_payment(user_id: int, plan: str, stars: int, charge_id: str) -> None:
    with _db() as conn:
        conn.execute(
            "INSERT INTO payments (user_id, plan, stars, charge_id, created_at) VALUES (?, ?, ?, ?, ?)",
            (user_id, plan, stars, charge_id, int(time.time())),
        )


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
    Собирает итоговое название пака с учётом настроек и лимита 64 символа.
    Если подпись не скрыта, добавляет « создать стикеры @бот».
    Возвращает: (итоговое_название, была_ли_обрезка, скрыта_ли_подпись).
    """
    cfg = get_settings(user_id)
    hide_wm = cfg["hide_watermark"] and can_hide_watermark(user_id)

    clean_title = " ".join(user_title.split()) or "Мой пак"
    if hide_wm:
        trimmed = clean_title[:MAX_PACK_TITLE_LEN].rstrip()
        return trimmed, len(clean_title) > MAX_PACK_TITLE_LEN, True

    suffix = f" создать стикеры @{bot_username}"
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
    is_emoji: bool = False,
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

    if is_emoji:
        # Требование Telegram для статичных премиум-эмодзи: строго квадрат 100x100 px
        img = _fit_to_max_side(img, 100)
        canvas = Image.new("RGBA", (100, 100), (0, 0, 0, 0))
        offset_x = (100 - img.width) // 2
        offset_y = (100 - img.height) // 2
        canvas.paste(img, (offset_x, offset_y), img)
        img = canvas
        max_bytes = 64_000
    else:
        img = _fit_to_max_side(img, 512)
        max_bytes = 500_000

    data = b""
    for quality in (90, 82, 72, 60, 48):
        out = BytesIO()
        img.save(out, format="WEBP", quality=quality, method=6)
        data = out.getvalue()
        if len(data) <= max_bytes:
            return data
    return data


# --- СОСТОЯНИЯ (FSM) ---
class CreatePackStates(StatesGroup):
    waiting_for_title = State()
    waiting_for_photos = State()


# --- КЛАВИАТУРЫ (INLINE + НИЖНЯЯ ПАНЕЛЬ ПОД СТРОКОЙ ВВОДА) ---
def bottom_menu_kb() -> ReplyKeyboardMarkup:
    """Постоянные кнопки под строкой ввода текста."""
    kb = ReplyKeyboardBuilder()
    kb.row(
        KeyboardButton(text=BTN_CREATE_STICKER),
        KeyboardButton(text=BTN_CREATE_EMOJI),
    )
    kb.row(
        KeyboardButton(text=BTN_MY_PACKS),
        KeyboardButton(text=BTN_SETTINGS),
    )
    if SUBSCRIPTIONS_ENABLED:
        kb.row(
            KeyboardButton(text=BTN_PRO),
            KeyboardButton(text=BTN_REF),
        )
    else:
        kb.row(KeyboardButton(text=BTN_REF))
    return kb.as_markup(
        resize_keyboard=True,
        is_persistent=True,
        input_field_placeholder="Выбери действие или отправь фото...",
    )


def main_menu_kb() -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    kb.row(
        InlineKeyboardButton(text=BTN_CREATE_STICKER, callback_data=f"menu:create:{PACK_TYPE_STICKER}"),
        InlineKeyboardButton(text=BTN_CREATE_EMOJI, callback_data=f"menu:create:{PACK_TYPE_EMOJI}"),
    )
    kb.row(
        InlineKeyboardButton(text=BTN_MY_PACKS, callback_data="menu:packs"),
        InlineKeyboardButton(text=BTN_SETTINGS, callback_data="menu:settings"),
    )
    if SUBSCRIPTIONS_ENABLED:
        kb.row(
            InlineKeyboardButton(text=BTN_PRO, callback_data="menu:pro"),
            InlineKeyboardButton(text=BTN_REF, callback_data="menu:ref"),
        )
    else:
        kb.row(InlineKeyboardButton(text=BTN_REF, callback_data="menu:ref"))
    return kb.as_markup()


def back_to_menu_kb(text: str = "🔙 В главное меню") -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text=text, callback_data="menu:main"))
    return kb.as_markup()


def limit_reached_kb() -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    if SUBSCRIPTIONS_ENABLED:
        kb.row(InlineKeyboardButton(text=BTN_PRO, callback_data="menu:pro"))
    kb.row(InlineKeyboardButton(text="👥 Пригласить друга (+1 без подписи)", callback_data="menu:ref"))
    kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))
    return kb.as_markup()


def settings_kb(user_id: int) -> InlineKeyboardMarkup:
    cfg = get_settings(user_id)
    bg_status = "🟢 Вкл" if cfg["remove_bg"] else "⚪️ Выкл"
    border_status = "🟢 Вкл" if cfg["white_border"] else "⚪️ Выкл"
    shadow_status = "🟢 Вкл" if cfg["drop_shadow"] else "⚪️ Выкл"

    if is_unlimited(user_id):
        wm_status = "🟢 Скрыта (∞)" if cfg["hide_watermark"] else "⚪️ Показана (∞)"
    else:
        clean_left = get_clean_packs(user_id)
        if clean_left > 0:
            wm_status = f"🟢 Скрыта (ост. {clean_left})" if cfg["hide_watermark"] else f"⚪️ Показана (ост. {clean_left})"
        else:
            wm_status = "🔒 Подписка / бонус" if SUBSCRIPTIONS_ENABLED else "🔒 За друга"

    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text=f"✂️ Удаление фона: {bg_status}", callback_data="toggle:remove_bg"))
    kb.row(InlineKeyboardButton(text=f"⬜️ Белая обводка: {border_status}", callback_data="toggle:white_border"))
    kb.row(InlineKeyboardButton(text=f"🌑 Мягкая тень: {shadow_status}", callback_data="toggle:drop_shadow"))
    kb.row(InlineKeyboardButton(text=f"🏷 Подпись бота: {wm_status}", callback_data="toggle:hide_watermark"))
    kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))
    return kb.as_markup()


def photo_upload_kb(count: int, max_items: int, pack_type: str) -> InlineKeyboardMarkup:
    lbl = pack_labels(pack_type)
    kb = InlineKeyboardBuilder()
    if count > 0:
        kb.row(
            InlineKeyboardButton(
                text=f"✅ Собрать {lbl['pack_acc']} ({count}/{max_items} шт.)",
                callback_data="pack:finish",
            )
        )
    kb.row(InlineKeyboardButton(text="❌ Отмена", callback_data="menu:main"))
    return kb.as_markup()


def pro_kb(user_id: int) -> InlineKeyboardMarkup:
    kb = InlineKeyboardBuilder()
    stars_25 = get_plan_stars("packs_25")
    stars_unlim = get_plan_stars("unlimited")

    if SUBSCRIPTIONS_ENABLED and not is_unlimited(user_id):
        kb.row(
            InlineKeyboardButton(
                text=f"⭐️ {stars_25} Stars — 25 паков без подписи",
                callback_data="buy:packs_25",
            )
        )
        kb.row(
            InlineKeyboardButton(
                text=f"♾️ {stars_unlim} Stars — Безлимит + до {PRO_MAX_ITEMS} шт.",
                callback_data="buy:unlimited",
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


# --- ОБЩИЕ ФУНКЦИИ РЕНДЕРА ЭКРАНОВ ---
async def start_pack_flow(uid: int, pack_type: str, state: FSMContext) -> tuple[str, InlineKeyboardMarkup]:
    if pack_type not in {PACK_TYPE_STICKER, PACK_TYPE_EMOJI}:
        pack_type = PACK_TYPE_STICKER

    lbl = pack_labels(pack_type)
    free_max = free_limit_for_type(pack_type)

    if not can_create_pack(uid, pack_type):
        await state.clear()
        draft_photos.pop(uid, None)
        text = (
            f"🚫 <b>Бесплатный лимит ({free_max} {lbl['pack_gen']}) исчерпан.</b>\n\n"
            "Чтобы создавать новые стикерпаки и эмодзи-паки, выбери единую подписку "
            "(<b>25 паков</b> или <b>♾️ безлимит</b>) или пригласи друга — за каждого друга даётся "
            "<b>+1 чистый пак</b>."
        )
        return text, limit_reached_kb()

    draft_photos[uid] = []
    await state.set_state(CreatePackStates.waiting_for_title)
    await state.update_data(pack_type=pack_type)
    max_items = get_max_items_limit(uid)

    if not SUBSCRIPTIONS_ENABLED:
        clean_left = get_clean_packs(uid)
        quota_line = (
            f"Бонусных паков без подписи бота: <b>{clean_left}</b>\n" if clean_left > 0 else ""
        )
    elif is_unlimited(uid):
        quota_line = f"Доступно {lbl['pack_gen']}: <b>♾️ безлимит</b>\n"
    else:
        free_left = get_free_packs_left(uid, pack_type)
        clean_left = get_clean_packs(uid)
        quota_line = (
            f"Доступно: <b>{free_left}</b> бесплатных {lbl['pack_gen']}"
            + (f" + <b>{clean_left}</b> чистых паков" if clean_left > 0 else "")
            + "\n"
        )

    example = "Мои реакции" if pack_type == PACK_TYPE_EMOJI else "Мемы с котом"
    text = (
        f"{lbl['icon']} <b>{lbl['new_title']}</b>\n\n"
        f"{quota_line}"
        f"Лимит в паке: <b>до {max_items} {lbl['items_gen']}</b>\n\n"
        f"Придумай и отправь название для набора (например: <i>{example}</i>)."
    )
    return text, back_to_menu_kb("❌ Отмена")


def render_my_packs(uid: int) -> tuple[str, InlineKeyboardMarkup]:
    packs = get_user_packs(uid)
    if not packs:
        text = "📦 <b>У тебя пока нет наборов.</b>\n\nВыбери ниже, чтобы создать стикерпак или эмодзи-пак."
        kb = InlineKeyboardBuilder()
        kb.row(
            InlineKeyboardButton(text="🎨 Стикерпак", callback_data=f"menu:create:{PACK_TYPE_STICKER}"),
            InlineKeyboardButton(text="😎 Эмодзи-пак", callback_data=f"menu:create:{PACK_TYPE_EMOJI}"),
        )
        kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))
        return text, kb.as_markup()

    lines = []
    for i, p in enumerate(packs, 1):
        icon = "😎" if p["pack_type"] == PACK_TYPE_EMOJI else "🎨"
        lines.append(f'{i}. {icon} <a href="{p["url"]}"><b>{html.escape(p["title"])}</b></a> — {p["stickers_count"]} шт.')

    text = "📦 <b>Твои паки (🎨 стикеры / 😎 эмодзи):</b>\n\n" + "\n".join(lines)
    return text, back_to_menu_kb()


def render_settings(uid: int) -> tuple[str, InlineKeyboardMarkup]:
    bg_status = f"активен ({REMBG_MODEL})" if rembg_remove is not None else "не установлен (pip install rembg[cpu])"
    max_items = get_max_items_limit(uid)
    text = (
        "⚙️ <b>Настройки обработки фото</b>\n\n"
        f"Нейросеть вырезки фона: <code>{bg_status}</code>\n"
        f"Лимит в паке (стикеры / эмодзи): <b>до {max_items} шт.</b>\n\n"
        "Параметры применяются к новым наборам:"
    )
    return text, settings_kb(uid)


def render_pro(uid: int) -> tuple[str, InlineKeyboardMarkup]:
    if not SUBSCRIPTIONS_ENABLED:
        return (
            "🎉 <b>Сейчас бот работает полностью бесплатно без подписок!</b>\n\n"
            f"Можно собирать до <b>{OPEN_MAX_ITEMS} стикеров или эмодзи</b> в одном паке, "
            "а убрать подпись бота на один раз можно за приглашённого друга в разделе «👥 Пригласить друга».",
            back_to_menu_kb(),
        )

    unlimited = is_unlimited(uid)
    clean_left = get_clean_packs(uid)
    free_stickers_left = get_free_packs_left(uid, PACK_TYPE_STICKER)
    free_emoji_left = get_free_packs_left(uid, PACK_TYPE_EMOJI)
    max_items = get_max_items_limit(uid)
    stars_25 = get_plan_stars("packs_25")
    stars_unlim = get_plan_stars("unlimited")

    if unlimited:
        status_block = (
            "• Тариф: <b>♾️ Безлимит активен</b> (стикеры + эмодзи)\n"
            f"• Лимит в паке: <b>до {PRO_MAX_ITEMS} стикеров / эмодзи</b>\n"
            "• Подпись бота можно свободно скрывать в настройках."
        )
    else:
        status_block = (
            f"• Бесплатных стикерпаков: <b>{free_stickers_left} из {FREE_MAX_STICKER_PACKS}</b>\n"
            f"• Бесплатных эмодзи-паков: <b>{free_emoji_left} из {FREE_MAX_EMOJI_PACKS}</b>\n"
            f"• Чистых паков без подписи (стикеры / эмодзи): <b>{clean_left}</b>\n"
            f"• Текущий лимит в паке: <b>до {max_items} шт.</b>"
        )

    test_note = "\n🧪 <i>Сейчас включён тестовый режим оплаты: 1 Star.</i>\n" if TEST_ONE_STAR_MODE else ""

    text = (
        "⭐️ <b>Подписки и тарифы</b>\n"
        "<i>Единая подписка действует сразу и на стикерпаки, и на премиум-эмодзи.</i>\n"
        f"{test_note}\n"
        f"{status_block}\n\n"
        "<b>Доступные тарифы (оплата в Telegram Stars):</b>\n"
        f"1️⃣ <b>25 паков без подписи</b> ({stars_25} Stars) — 25 стикерпаков или эмодзи-паков без @бота (до {FREE_MAX_ITEMS} шт. в паке).\n"
        f"2️⃣ <b>♾️ Безлимит</b> ({stars_unlim} Stars) — бесконечное число стикерпаков и эмодзи-паков без @бота + <b>до {PRO_MAX_ITEMS} шт.</b> в каждом паке.\n\n"
        "<i>Удаление фона, белая обводка и мягкая тень доступны на любом тарифе.</i>"
    )
    return text, pro_kb(uid)


def render_referral(uid: int, bot_username: str) -> tuple[str, InlineKeyboardMarkup]:
    ref_link = f"https://t.me/{bot_username}?start=ref_{uid}"
    invited = get_referral_count(uid)
    clean_left = get_clean_packs(uid)

    text = (
        "👥 <b>Приглашай друзей — убирай подпись бота</b>\n\n"
        f"За каждого нового друга, который зайдёт в бота по твоей ссылке, "
        f"добавленный текст бота автоматически снимется на <b>{REFERRAL_BONUS_PACKS} стикерпак или эмодзи-пак</b>.\n\n"
        f"Твоя ссылка:\n<code>{ref_link}</code>\n\n"
        f"Приглашено друзей: <b>{invited}</b>\n"
        f"Доступно паков без подписи: <b>{clean_left}</b>"
    )
    return text, back_to_menu_kb()


# --- ГЛАВНОЕ МЕНЮ И СЛУЖЕБНЫЕ КОМАНДЫ ---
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

    reward = register_user(uid, referred_by=referred_by)
    if reward:
        referrer_id, total_clean = reward
        try:
            await message.bot.send_message(
                referrer_id,
                f"🎁 <b>По твоей ссылке зашёл новый друг!</b>\n"
                f"Подпись бота снимется на <b>+{REFERRAL_BONUS_PACKS} пак</b> "
                f"(доступно паков без подписи: <b>{total_clean}</b>).\n"
                "Следующий стикерпак или эмодзи-пак соберётся без рекламного текста автоматически.",
            )
        except Exception:
            pass

    await message.answer("⌨️ <b>Быстрое меню закреплено под строкой ввода 👇</b>", reply_markup=bottom_menu_kb())
    await message.answer(get_main_text(), reply_markup=main_menu_kb())


@router.message(Command("myid"))
async def cmd_myid(message: Message) -> None:
    await message.answer(f"Твой Telegram ID: <code>{message.from_user.id}</code>")


@router.message(Command("test_pro"), F.from_user.id.in_(ADMIN_IDS))
async def cmd_test_pro(message: Message) -> None:
    if not SUBSCRIPTIONS_ENABLED:
        await message.answer(
            "ℹ️ Подписки сейчас отключены (`SUBSCRIPTIONS_ENABLED = False`).\n"
            f"Чтобы протестировать снятие подписи на 1 пак, используй:\n"
            f"<code>/grant_pro {message.from_user.id} 1</code>"
        )
        return

    uid = message.from_user.id
    if is_unlimited(uid):
        set_unlimited(uid, False)
        await message.answer(
            f"🧪 <b>Тест-режим:</b> безлимит отключён.\n"
            f"Лимит в паке: <b>{get_max_items_limit(uid)} шт.</b>"
        )
    else:
        set_unlimited(uid, True)
        await message.answer(
            f"🧪 <b>Тест-режим:</b> активирован <b>♾️ Безлимит</b> (стикеры + эмодзи).\n"
            f"Подпись бота скрыта, лимит в паке: <b>до {PRO_MAX_ITEMS} шт.</b>"
        )


@router.message(Command("grant_pro"), F.from_user.id.in_(ADMIN_IDS))
async def cmd_grant_pro(message: Message, command: CommandObject) -> None:
    parts = (command.args or "").split()
    if len(parts) != 2 or not parts[0].isdigit():
        await message.answer(
            "Формат: <code>/grant_pro USER_ID ЗНАЧЕНИЕ</code>\n"
            "• <code>1</code> (любое число) — добавить разовых снятий подписи бота\n"
            "• <code>inf</code> — выдать безлимит (когда включены подписки)\n"
            "• <code>0</code> — отключить безлимит\n"
            f"Пример: <code>/grant_pro {message.from_user.id} 1</code>"
        )
        return

    target_id = int(parts[0])
    arg = parts[1].lower()

    if arg in {"inf", "unlim", "unlimited"}:
        set_unlimited(target_id, True)
        await message.answer(f"✅ Пользователю <code>{target_id}</code> выдан <b>♾️ Безлимит</b>.")
        return

    if not arg.isdigit():
        await message.answer("Второй аргумент должен быть числом (например, <code>1</code>, <code>0</code>) или <code>inf</code>.")
        return

    amount = int(arg)
    if amount == 0:
        set_unlimited(target_id, False)
        await message.answer(f"✅ Безлимит пользователя <code>{target_id}</code> отключён.")
        return

    total = add_clean_packs(target_id, amount)
    await message.answer(
        f"✅ Пользователю <code>{target_id}</code> добавлено <b>+{amount} чистых паков</b> (всего: {total})."
    )


# --- ОБРАБОТЧИКИ НИЖНИХ КНОПОК ПОД СТРОКОЙ ВВОДА ---
@router.message(StateFilter("*"), F.text == BTN_CREATE_STICKER)
async def msg_create_sticker(message: Message, state: FSMContext) -> None:
    text, kb = await start_pack_flow(message.from_user.id, PACK_TYPE_STICKER, state)
    await message.answer(text, reply_markup=kb)


@router.message(StateFilter("*"), F.text == BTN_CREATE_EMOJI)
async def msg_create_emoji(message: Message, state: FSMContext) -> None:
    text, kb = await start_pack_flow(message.from_user.id, PACK_TYPE_EMOJI, state)
    await message.answer(text, reply_markup=kb)


@router.message(StateFilter("*"), F.text == BTN_MY_PACKS)
async def msg_my_packs(message: Message, state: FSMContext) -> None:
    await state.clear()
    draft_photos.pop(message.from_user.id, None)
    text, kb = render_my_packs(message.from_user.id)
    await message.answer(text, reply_markup=kb)


@router.message(StateFilter("*"), F.text == BTN_SETTINGS)
async def msg_settings(message: Message, state: FSMContext) -> None:
    await state.clear()
    draft_photos.pop(message.from_user.id, None)
    text, kb = render_settings(message.from_user.id)
    await message.answer(text, reply_markup=kb)


@router.message(StateFilter("*"), F.text == BTN_PRO)
async def msg_pro(message: Message, state: FSMContext) -> None:
    await state.clear()
    draft_photos.pop(message.from_user.id, None)
    text, kb = render_pro(message.from_user.id)
    if not SUBSCRIPTIONS_ENABLED:
        await message.answer(text, reply_markup=bottom_menu_kb())
    else:
        await message.answer(text, reply_markup=kb)


@router.message(StateFilter("*"), F.text == BTN_REF)
async def msg_referral(message: Message, state: FSMContext) -> None:
    await state.clear()
    draft_photos.pop(message.from_user.id, None)
    me = await message.bot.get_me()
    text, kb = render_referral(message.from_user.id, me.username)
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data == "menu:main")
async def cb_main_menu(callback: CallbackQuery, state: FSMContext) -> None:
    await state.clear()
    draft_photos.pop(callback.from_user.id, None)
    await safe_edit(callback, get_main_text(), main_menu_kb())


# --- СОЗДАНИЕ СТИКЕРПАКА ИЛИ ЭМОДЗИ-ПАКА (FSM) ---
@router.callback_query(F.data.startswith("menu:create:"))
async def cb_create_pack(callback: CallbackQuery, state: FSMContext) -> None:
    pack_type = callback.data.split(":", 2)[2]
    text, kb = await start_pack_flow(callback.from_user.id, pack_type, state)
    await safe_edit(callback, text, kb)


@router.message(CreatePackStates.waiting_for_title, F.text)
async def process_pack_title(message: Message, state: FSMContext) -> None:
    uid = message.from_user.id
    data = await state.get_data()
    pack_type = data.get("pack_type", PACK_TYPE_STICKER)
    lbl = pack_labels(pack_type)
    free_max = free_limit_for_type(pack_type)

    if not can_create_pack(uid, pack_type):
        await state.clear()
        await message.answer(
            f"🚫 <b>Бесплатный лимит ({free_max} {lbl['pack_gen']}) исчерпан.</b>",
            reply_markup=limit_reached_kb(),
        )
        return

    me = await message.bot.get_me()
    raw_title = message.text
    full_title, was_trimmed, hide_wm = build_pack_title(raw_title, me.username, uid)
    max_items = get_max_items_limit(uid)

    draft_photos[uid] = []
    await state.update_data(title=full_title, raw_title=raw_title, hide_wm=hide_wm, pack_type=pack_type)
    await state.set_state(CreatePackStates.waiting_for_photos)

    trim_note = "\n<i>(Название сокращено под лимит Telegram в 64 символа)</i>" if was_trimmed else ""
    if hide_wm:
        if is_unlimited(uid):
            promo_note = "\n<i>✨ Пак создаётся без подписи бота.</i>"
        else:
            promo_note = (
                f"\n<i>✨ Сработает бонус за друга: пак создаётся без подписи бота "
                f"(доступно чистых паков: {get_clean_packs(uid)}).</i>"
            )
    elif SUBSCRIPTIONS_ENABLED:
        promo_note = (
            f"\n<i>💡 Бесплатных {lbl['pack_gen']} осталось: {get_free_packs_left(uid, pack_type)} из {free_max}. "
            "Убрать подпись и снять лимит можно в разделе «⭐️ Подписка / Тарифы».</i>"
        )
    else:
        promo_note = "\n<i>💡 Убрать подпись бота на один раз можно за приглашённого друга («👥 Пригласить друга»).</i>"

    text = (
        f"🔥 Итоговое название ({lbl['pack_nom']}):\n<b>{html.escape(full_title)}</b>"
        f"{trim_note}{promo_note}\n\n"
        f"Теперь отправляй фото — можно загрузить до <b>{max_items} шт.</b> "
        "(по одному, пачкой или файлами PNG/JPG).\n"
        f"Как закончишь — жми <b>«Собрать {lbl['pack_acc']}»</b>."
    )
    await message.answer(text, reply_markup=photo_upload_kb(0, max_items, pack_type))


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

    data = await state.get_data()
    pack_type = data.get("pack_type", PACK_TYPE_STICKER)
    lbl = pack_labels(pack_type)

    max_items = get_max_items_limit(uid)
    photos = draft_photos.setdefault(uid, [])
    if len(photos) >= max_items:
        extra_tip = (
            f"\n<i>Чтобы добавлять до {PRO_MAX_ITEMS} {lbl['items_gen']} в один пак, подключи тариф «♾️ Безлимит».</i>"
            if SUBSCRIPTIONS_ENABLED and max_items == FREE_MAX_ITEMS
            else ""
        )
        await message.answer(
            f"⚠️ Достигнут лимит в <b>{max_items} {lbl['items_gen']}</b> для этого пака.{extra_tip}\n"
            f"Нажми <b>«Собрать {lbl['pack_acc']}»</b>:",
            reply_markup=photo_upload_kb(len(photos), max_items, pack_type),
        )
        return

    photos.append(file_id)
    count = len(photos)
    title = data.get("title", "Без названия")

    text = (
        f"📸 <b>Фото #{count} из {max_items} добавлено</b>\n"
        f"{lbl['icon']} Пак: <b>{html.escape(title)}</b>\n\n"
        "Кидай следующее или жми сборку:"
    )
    await message.answer(text, reply_markup=photo_upload_kb(count, max_items, pack_type))


@router.message(CreatePackStates.waiting_for_photos)
async def process_not_photo(message: Message) -> None:
    await message.answer("⚠️ Пришли именно <b>фотографию</b> (не текстом и не стикером).")


@router.callback_query(F.data == "pack:finish")
async def cb_finish_pack(callback: CallbackQuery, state: FSMContext) -> None:
    uid = callback.from_user.id
    data = await state.get_data()
    pack_type = data.get("pack_type", PACK_TYPE_STICKER)
    is_emoji = pack_type == PACK_TYPE_EMOJI
    lbl = pack_labels(pack_type)
    free_max = free_limit_for_type(pack_type)

    title = data.get("title", "Мой пак")
    raw_title = data.get("raw_title", title)
    hide_wm = bool(data.get("hide_wm", False))
    photo_ids = draft_photos.pop(uid, [])

    if not photo_ids:
        await callback.answer("Сначала отправь хотя бы одно фото!", show_alert=True)
        return

    await state.clear()

    if not can_create_pack(uid, pack_type):
        await safe_edit(
            callback,
            f"🚫 <b>Лимит {lbl['pack_gen']} исчерпан ({free_max} из {free_max}).</b>\n\n"
            "Выбери подписку в тарифах или пригласи друга, чтобы продолжить.",
            limit_reached_kb(),
        )
        return

    await callback.answer()
    me = await callback.bot.get_me()

    # Перепроверяем актуальные квоты перед самой сборкой
    max_items = get_max_items_limit(uid)
    if len(photo_ids) > max_items:
        photo_ids = photo_ids[:max_items]

    if hide_wm and not can_hide_watermark(uid):
        title, _, hide_wm = build_pack_title(raw_title, me.username, uid)

    cfg = get_settings(uid)
    first_load_note = (
        "\n<i>Первый запуск нейросети может занять несколько секунд...</i>"
        if cfg["remove_bg"] and rembg_remove is not None and _rembg_session is None
        else ""
    )
    status_msg = await callback.message.edit_text(
        f"⏳ <b>Вырезаю фон и собираю {lbl['items_acc']}...</b>\n"
        f"Обработано: 0 из {len(photo_ids)}{first_load_note}"
    )

    prefix = "e" if is_emoji else "p"
    pack_name = f"{prefix}_{uuid.uuid4().hex[:10]}_by_{me.username.lower()}"

    processed_items: list[bytes] = []
    try:
        for idx, file_id in enumerate(photo_ids, start=1):
            logging.info("Фото %s/%s (%s): скачиваю из Telegram...", idx, len(photo_ids), pack_type)
            buf = BytesIO()
            await callback.bot.download(file_id, destination=buf)

            logging.info("Фото %s/%s (%s): запускаю обработку...", idx, len(photo_ids), pack_type)
            webp_bytes = await asyncio.to_thread(
                prepare_sticker_webp,
                buf.getvalue(),
                cfg["remove_bg"],
                cfg["white_border"],
                cfg["drop_shadow"],
                is_emoji,
            )
            logging.info("Фото %s/%s (%s): готово (%s байт)", idx, len(photo_ids), pack_type, len(webp_bytes))
            processed_items.append(webp_bytes)

            try:
                await status_msg.edit_text(
                    f"⏳ <b>Вырезаю фон и собираю {lbl['items_acc']}...</b>\n"
                    f"Обработано: {idx} из {len(photo_ids)}"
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

    total_items = len(processed_items)
    try:
        await status_msg.edit_text(f"📤 <b>Загружаю {lbl['pack_acc']} в Telegram...</b>")
    except TelegramBadRequest:
        pass

    try:
        first_item = InputSticker(
            sticker=BufferedInputFile(processed_items[0], filename="item_1.webp"),
            format="static",
            emoji_list=[DEFAULT_EMOJI],
        )
        await callback.bot.create_new_sticker_set(
            user_id=PACK_OWNER_ID,
            name=pack_name,
            title=title,
            stickers=[first_item],
            sticker_type=pack_type,
        )

        for idx, webp_bytes in enumerate(processed_items[1:], start=2):
            next_item = InputSticker(
                sticker=BufferedInputFile(webp_bytes, filename=f"item_{idx}.webp"),
                format="static",
                emoji_list=[DEFAULT_EMOJI],
            )
            await callback.bot.add_sticker_to_set(
                user_id=PACK_OWNER_ID,
                name=pack_name,
                sticker=next_item,
            )
            if total_items > 10 and (idx % 5 == 0 or idx == total_items):
                try:
                    await status_msg.edit_text(
                        f"📤 <b>Загружаю {lbl['pack_acc']} в Telegram...</b>\n"
                        f"Загружено: {idx} из {total_items}"
                    )
                except TelegramBadRequest:
                    pass
    except Exception as exc:
        logging.exception("Ошибка создания набора (%s)", pack_type)
        await status_msg.edit_text(
            f"❌ <b>Не удалось создать {lbl['pack_acc']}.</b>\n"
            f"Техническая причина: <code>{html.escape(str(exc))}</code>",
            reply_markup=back_to_menu_kb(),
        )
        return

    # Списываем квоту только после успешного создания набора
    consumed = consume_pack_quota(uid, pack_type, hide_wm)
    if consumed == "unlimited" and SUBSCRIPTIONS_ENABLED:
        quota_note = "\n♾️ Безлимитный тариф активен."
    elif consumed == "clean":
        quota_note = f"\n✨ Списано 1 снятие подписи (осталось чистых паков: <b>{get_clean_packs(uid)}</b>)."
    elif consumed == "free":
        quota_note = (
            f"\n📦 Бесплатных {lbl['pack_gen']} осталось: "
            f"<b>{get_free_packs_left(uid, pack_type)} из {free_max}</b>."
        )
    else:
        quota_note = ""

    pack_url = (
        f"https://t.me/addemoji/{pack_name}"
        if is_emoji
        else f"https://t.me/addstickers/{pack_name}"
    )
    save_pack(uid, title, total_items, pack_url, pack_type)

    bg_note = ""
    if cfg["remove_bg"] and rembg_remove is None:
        bg_note = "\n<i>⚠️ Библиотека rembg не установлена — набор собран без удаления фона.</i>"

    emoji_note = (
        "\n<i>ℹ️ Отправлять премиум-эмодзи в чаты могут пользователи с Telegram Premium "
        "(без подписки их можно тестировать в «Избранном»).</i>"
        if is_emoji
        else ""
    )

    kb = InlineKeyboardBuilder()
    kb.row(InlineKeyboardButton(text=f"➕ Добавить {lbl['pack_acc']} в Telegram", url=pack_url))
    kb.row(InlineKeyboardButton(text=f"{lbl['icon']} Создать ещё {lbl['pack_acc']}", callback_data=f"menu:create:{pack_type}"))
    kb.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="menu:main"))

    ready_title = "Эмодзи-пак готов!" if is_emoji else "Стикерпак готов!"
    inside_label = "Эмодзи внутри" if is_emoji else "Стикеров внутри"

    await status_msg.edit_text(
        f"🎉 <b>{ready_title}</b>\n\n"
        f"Название: <b>{html.escape(title)}</b>\n"
        f"{inside_label}: <b>{total_items}</b>\n"
        f"Ссылка: {pack_url}{quota_note}{emoji_note}{bg_note}",
        reply_markup=kb.as_markup(),
    )

    if not is_emoji:
        try:
            created_set = await callback.bot.get_sticker_set(pack_name)
            if created_set.stickers:
                await callback.message.answer_sticker(created_set.stickers[0].file_id)
        except Exception:
            pass


# --- МОИ ПАКИ (INLINE) ---
@router.callback_query(F.data == "menu:packs")
async def cb_my_packs(callback: CallbackQuery) -> None:
    text, kb = render_my_packs(callback.from_user.id)
    await safe_edit(callback, text, kb)


# --- НАСТРОЙКИ ОБРАБОТКИ (INLINE) ---
@router.callback_query(F.data == "menu:settings")
async def cb_settings(callback: CallbackQuery) -> None:
    text, kb = render_settings(callback.from_user.id)
    await safe_edit(callback, text, kb)


@router.callback_query(F.data.startswith("toggle:"))
async def cb_toggle_setting(callback: CallbackQuery) -> None:
    key = callback.data.split(":", 1)[1]
    uid = callback.from_user.id

    if key == "hide_watermark" and not can_hide_watermark(uid):
        alert_text = (
            "⭐️ Убрать подпись бота можно по подписке или пригласив друга (1 друг = 1 чистый пак)."
            if SUBSCRIPTIONS_ENABLED
            else "👥 Пригласи друга по своей ссылке — подпись бота снимется на 1 стикерпак или эмодзи-пак."
        )
        await callback.answer(alert_text, show_alert=True)
        return

    toggle_setting(uid, key)
    text, kb = render_settings(uid)
    await safe_edit(callback, text, kb)


# --- ТАРИФЫ И ОПЛАТА TELEGRAM STARS (АКТИВНЫ ПРИ SUBSCRIPTIONS_ENABLED = True) ---
@router.callback_query(F.data == "menu:pro")
async def cb_pro(callback: CallbackQuery) -> None:
    text, kb = render_pro(callback.from_user.id)
    await safe_edit(callback, text, kb)


@router.callback_query(F.data.startswith("buy:"))
async def cb_buy_plan(callback: CallbackQuery) -> None:
    if not SUBSCRIPTIONS_ENABLED:
        await callback.answer("Сейчас бот работает бесплатно без подписок!", show_alert=True)
        return

    uid = callback.from_user.id
    plan_key = callback.data.split(":", 1)[1]
    plan = SUB_PLANS.get(plan_key)
    if not plan:
        await callback.answer("Тариф не найден.", show_alert=True)
        return

    if is_unlimited(uid):
        await callback.answer("♾️ У тебя уже активен безлимитный тариф!", show_alert=True)
        return

    stars_amount = get_plan_stars(plan_key)
    await callback.answer()
    await callback.message.answer_invoice(
        title=plan["title"],
        description=plan["description"],
        payload=f"sub:{plan_key}",
        provider_token="",
        currency="XTR",
        prices=[LabeledPrice(label=plan["label"], amount=stars_amount)],
    )


@router.pre_checkout_query()
async def on_pre_checkout(pre_checkout_query: PreCheckoutQuery) -> None:
    if not SUBSCRIPTIONS_ENABLED:
        await pre_checkout_query.answer(ok=False, error_message="Подписки сейчас отключены — бот бесплатный.")
        return

    payload = pre_checkout_query.invoice_payload or ""
    plan_key = payload.split(":", 1)[1] if payload.startswith("sub:") else ""
    if plan_key not in SUB_PLANS:
        await pre_checkout_query.answer(ok=False, error_message="Тариф не найден. Попробуй снова.")
        return
    if is_unlimited(pre_checkout_query.from_user.id):
        await pre_checkout_query.answer(ok=False, error_message="У тебя уже активен безлимитный тариф.")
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

    if plan["unlimited"]:
        set_unlimited(uid, True)
        details = (
            "Активирован <b>♾️ Безлимит</b> на стикеры и премиум-эмодзи!\n"
            f"Теперь можно создавать бесконечное число наборов без подписи бота и добавлять <b>до {PRO_MAX_ITEMS} шт.</b> в каждый."
        )
    else:
        total = add_clean_packs(uid, plan["clean_packs"])
        details = (
            f"Начислено: <b>+{plan['clean_packs']} чистых паков без подписи</b> (всего: <b>{total}</b>).\n"
            "Их можно тратить на любые стикерпаки и эмодзи-паки, подпись бота скрыта автоматически."
        )

    await message.answer(
        f"🎉 <b>Оплата прошла успешно!</b>\n\n{details}",
        reply_markup=back_to_menu_kb(),
    )


# --- РЕФЕРАЛКА (INLINE) ---
@router.callback_query(F.data == "menu:ref")
async def cb_referral(callback: CallbackQuery) -> None:
    me = await callback.bot.get_me()
    text, kb = render_referral(callback.from_user.id, me.username)
    await safe_edit(callback, text, kb)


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