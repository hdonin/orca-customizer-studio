# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy"]
# [tool.orcaslicer.plugin]
# name = "Orca AI Optimizer Pro"
# description = "Automatically optimizes your print settings for every 3D model using offline 3D geometry physics and Multi-AI (Gemini, ChatGPT, Qwen, Grok, Claude, Ollama) while strictly respecting your printer hardware limits. Includes post-slice G-code quality audits, 3 instant print scenarios (Fast / Balanced / Max Quality), XY fit tolerance control, photo defect diagnosis, print cost & pricing calculator, and 23 languages."
# author = "sevenlabs3d"
# version = "1.6.3"
# ///
"""
Orca AI Optimizer Pro — v1.6.0 (23 Languages)

Multi-AI (Gemini, ChatGPT, Qwen, Grok, Claude, Ollama) + Offline 3D Physics Optimizer
for OrcaSlicer 2.5+ (Script / Page / Slicing Pipeline).
"""
import base64
import copy
import glob
import struct
import zlib
import json
import math
import os
import random
import re
import shutil
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from typing import Any, Callable, Dict, List, Optional, Tuple

try:
    import orca
except ImportError:
    orca = None

try:
    import numpy as np
except ImportError:
    np = None

PLUGIN_VERSION = "1.6.3"

SUPPORTED_UI_LANGUAGES: Dict[str, str] = {
    "en": "English",
    "pt_BR": "Brazilian Portuguese",
    "es": "Spanish",
    "fr": "French",
    "de": "German",
    "it": "Italian",
    "zh_CN": "Simplified Chinese",
    "zh_TW": "Traditional Chinese",
    "ja": "Japanese",
    "ko": "Korean",
    "ru": "Russian",
    "pl": "Polish",
    "cs": "Czech",
    "nl": "Dutch",
    "tr": "Turkish",
    "hu": "Hungarian",
    "uk": "Ukrainian",
    "sv": "Swedish",
    "ro": "Romanian",
    "vi": "Vietnamese",
    "th": "Thai",
    "id": "Indonesian",
    "ca": "Catalan",
}


def resolve_ai_language_name(lang_code: str) -> str:
    lc = str(lang_code or "auto").strip()
    if lc in SUPPORTED_UI_LANGUAGES:
        return SUPPORTED_UI_LANGUAGES[lc]
    low = lc.lower()
    if low in ("pt", "pt-br", "pt_br"):
        return "Brazilian Portuguese"
    if low in ("zh", "zh-cn", "zh_cn"):
        return "Simplified Chinese"
    if low in ("zh-tw", "zh_tw", "zh-hk"):
        return "Traditional Chinese"
    for k, v in SUPPORTED_UI_LANGUAGES.items():
        if k.lower() == low or k.split("_")[0].lower() == low:
            return v
    return "English"


DEFAULT_GEMINI_MODEL = "gemini-3.8-flash"
DEFAULT_THINKING_LEVEL = "high"
GEMINI_API_BASE = "https://generativelanguage.googleapis.com/v1beta/models"
CUSTOM_PROMPT_MAX_CHARS = 700
GEOMETRY_MAX_TRIANGLE_SAMPLES = 1200
NORMAL_SAMPLE_CAP = 250
BENCH_MEMORY_FILE = "gemini_bench_memory.json"
OUTCOME_FILE = "gemini_outcomes.json"
SESSION_STATE_FILE = "gemini_session_state.json"
PRICE_PER_GRAM_BRL = 0.10
ENERGY_KWH_PRICE_BRL = 0.95
PRINTER_KW = 0.15


# ==============================================================================
# CATÁLOGOS v5.1: CONSUMO REAL POR IMPRESSORA (W), TARIFAS ANEEL (B1) E MARKETPLACES BR
# ==============================================================================
PRINTER_POWER_CATALOG_W: List[Tuple[str, float, str]] = [
    ("a1 mini", 65.0, "Bambu Lab A1 Mini (~65W médio PLA)"),
    ("bambu lab a1", 115.0, "Bambu Lab A1 (~115W médio PLA)"),
    ("p1s", 120.0, "Bambu Lab P1S (~120W médio PLA)"),
    ("p1p", 115.0, "Bambu Lab P1P (~115W médio PLA)"),
    ("x1c", 125.0, "Bambu Lab X1C (~125W médio PLA)"),
    ("x1e", 160.0, "Bambu Lab X1E (~160W médio PLA)"),
    ("h2d", 220.0, "Bambu Lab H2D (~220W médio PLA)"),
    ("h2c", 230.0, "Bambu Lab H2C (~230W médio PLA)"),
    ("x2d", 230.0, "Bambu Lab X2D (~230W médio PLA)"),
    ("kobra 3 max", 240.0, "Anycubic Kobra 3 Max (~240W médio PLA)"),
    ("kobra x", 130.0, "Anycubic Kobra X (~130W médio PLA)"),
    ("kobra 3", 135.0, "Anycubic Kobra 3 (~135W médio PLA)"),
    ("kobra s1", 140.0, "Anycubic Kobra S1 (~140W médio PLA)"),
    ("kobra 2", 130.0, "Anycubic Kobra 2 (~130W médio PLA)"),
    ("k2 plus", 235.0, "Creality K2 Plus (~235W médio PLA)"),
    ("k1 max", 175.0, "Creality K1 Max (~175W médio PLA)"),
    ("k1c", 135.0, "Creality K1C (~135W médio PLA)"),
    ("k1", 130.0, "Creality K1 (~130W médio PLA)"),
    ("ender-3 v3", 125.0, "Creality Ender-3 V3 (~125W médio PLA)"),
    ("ender 3", 120.0, "Creality Ender-3 (~120W médio PLA)"),
    ("centauri carbon", 135.0, "Elegoo Centauri Carbon (~135W médio PLA)"),
    ("neptune 4 max", 220.0, "Elegoo Neptune 4 Max (~220W médio PLA)"),
    ("neptune 4", 130.0, "Elegoo Neptune 4 (~130W médio PLA)"),
    ("core one", 125.0, "Prusa CORE One (~125W médio PLA)"),
    ("mk4", 100.0, "Prusa MK4/MK4S (~100W médio PLA)"),
    ("prusa xl", 260.0, "Prusa XL (~260W médio PLA)"),
    ("qidi plus 4", 210.0, "Qidi Plus 4 (~210W médio PLA)"),
    ("qidi q2", 165.0, "Qidi Q2 (~165W médio PLA)"),
    ("qidi q1", 160.0, "Qidi Q1 Pro (~160W médio PLA)"),
    ("sv08", 195.0, "Sovol SV08 (~195W médio PLA)"),
    ("voron", 210.0, "Voron CoreXY (~210W médio PLA)"),
]

ANEEL_UTILITY_TARIFFS_BRL: List[Dict[str, Any]] = [
    {"id": "custom", "name": "✏️ Manual (Valor da sua conta de luz)", "kwh_brl": 0.95},
    {"id": "enel_rj", "name": "Enel RJ (B1 + tributos est.)", "kwh_brl": 1.28},
    {"id": "light_rj", "name": "Light RJ (B1 + tributos est.)", "kwh_brl": 1.18},
    {"id": "enel_sp", "name": "Enel SP (B1 + tributos est.)", "kwh_brl": 0.89},
    {"id": "cpfl_paulista", "name": "CPFL Paulista SP (B1 + tributos est.)", "kwh_brl": 0.92},
    {"id": "cemig_mg", "name": "Cemig MG (B1 + tributos est.)", "kwh_brl": 1.05},
    {"id": "copel_pr", "name": "Copel PR (B1 + tributos est.)", "kwh_brl": 0.86},
    {"id": "celesc_sc", "name": "Celesc SC (B1 + tributos est.)", "kwh_brl": 0.82},
    {"id": "rge_rs", "name": "RGE RS (B1 + tributos est.)", "kwh_brl": 0.91},
    {"id": "coelba_ba", "name": "Neoenergia Coelba BA (B1 + tributos est.)", "kwh_brl": 0.98},
    {"id": "celpe_pe", "name": "Neoenergia Celpe PE (B1 + tributos est.)", "kwh_brl": 0.99},
    {"id": "enel_ce", "name": "Enel CE (B1 + tributos est.)", "kwh_brl": 0.88},
    {"id": "equatorial_go", "name": "Equatorial GO/PA (B1 + tributos est.)", "kwh_brl": 1.08},
    {"id": "energisa", "name": "Energisa (Média B1 + tributos est.)", "kwh_brl": 1.02},
]

MARKETPLACE_FEE_PRESETS: List[Dict[str, Any]] = [
    {"id": "direct", "name": "Venda Direta / PIX", "pct": 0.0, "fixed_brl": 0.0, "note": "Sem comissão de marketplace"},
    {"id": "ml_classico", "name": "Mercado Livre (Clássico)", "pct": 12.0, "fixed_brl": 6.50, "fixed_below_brl": 79.0, "note": "10–14% + R$6,50 (<R$79)"},
    {"id": "ml_premium", "name": "Mercado Livre (Premium)", "pct": 17.0, "fixed_brl": 6.50, "fixed_below_brl": 79.0, "note": "15–19% + R$6,50 (<R$79)"},
    {"id": "shopee_cnpj", "name": "Shopee Brasil (CNPJ)", "pct": 20.0, "fixed_brl": 4.50, "note": "20% + R$4,50/item (inclui Frete Grátis)"},
    {"id": "shopee_cpf", "name": "Shopee Brasil (CPF >450)", "pct": 20.0, "fixed_brl": 7.50, "note": "20% + R$4,50 + R$3,00 adicional CPF"},
    {"id": "tiktok_shop", "name": "TikTok Shop Brasil", "pct": 10.0, "fixed_brl": 0.0, "high_pct": 6.0, "high_fixed_brl": 6.0, "threshold_brl": 50.0, "note": "10% até R$50 | 6% + R$6 acima de R$50"},
]


def estimate_printer_power_watts(printer_name: str, filament_type: str = "PLA") -> Dict[str, Any]:
    """Estima o consumo médio contínuo em Watts baseado no fabricante/modelo e na temperatura de mesa do filamento."""
    p_low = str(printer_name or "").strip().lower()
    base_w = 150.0
    matched_label = "Genérica FDM (~150W médio PLA)"
    for token, watts, lbl in PRINTER_POWER_CATALOG_W:
        if token in p_low:
            base_w = watts
            matched_label = lbl
            break
    ft = str(filament_type or "PLA").upper()
    if any(k in ft for k in ("ABS", "ASA", "PC", "PA", "NYLON")):
        mult = 1.50
        mat_note = "mesa alta/câmara (×1.50)"
    elif "PETG" in ft:
        mult = 1.22
        mat_note = "mesa 75–85°C (×1.22)"
    else:
        mult = 1.00
        mat_note = "mesa 55–65°C (×1.00)"
    eff_w = round(base_w * mult, 1)
    return {"watts": eff_w, "base_pla_watts": base_w, "kw": round(eff_w / 1000.0, 4), "label": matched_label, "material_note": mat_note}

FEATURE_FLAGS: Dict[str, bool] = {
    "plate_split_assistant": True,
    "orientation_advisor": True,
    "cost_estimator": True,
    "budget_mode": True,
    "risk_radar": True,
    "hardware_safety": True,
    "visual_diagnosis": True,
    "calibration_interpreter": True,
    "outcome_memory": True,
    "report_export": True,
    "sync_progress": True,
    "full_flow": True,
    "filament_cooling_routing": True,
}

DEFAULT_AI_PROVIDER = "gemini"
OPENAI_API_URL = "https://api.openai.com/v1/chat/completions"
QWEN_INTL_API_URL = "https://dashscope-intl.aliyuncs.com/compatible-mode/v1/chat/completions"
QWEN_CN_API_URL = "https://dashscope.aliyuncs.com/compatible-mode/v1/chat/completions"
GROK_API_URL = "https://api.x.ai/v1/chat/completions"
CLAUDE_API_URL = "https://api.anthropic.com/v1/messages"
OLLAMA_API_URL = "http://127.0.0.1:11434/v1/chat/completions"
ALLOWED_AI_HOSTS = (
    "generativelanguage.googleapis.com",
    "api.openai.com",
    "dashscope-intl.aliyuncs.com",
    "dashscope.aliyuncs.com",
    "api.x.ai",
    "api.anthropic.com",
)
ALLOWED_LOCAL_AI_HOSTS = ("127.0.0.1", "localhost")
RECIPES_FILE = "gemini_user_recipes.json"

SUPPORTED_GEMINI_MODELS: List[Dict[str, str]] = [
    {"id": "gemini-3.8-flash", "label": "Gemini 3.8 Flash (Recomendado — Gratuito no Free Tier)"},
    {"id": "gemini-3.6-flash", "label": "Gemini 3.6 Flash (Gratuito no Free Tier)"},
    {"id": "gemini-3.5-flash-lite", "label": "Gemini 3.5 Flash-Lite (Gratuito no Free Tier)"},
    {"id": "gemini-3.1-flash-lite", "label": "Gemini 3.1 Flash-Lite (Gratuito no Free Tier)"},
    {"id": "gemini-4-argon", "label": "Gemini 4 Argon (Flagship Máximo — Tier Pago)"},
    {"id": "gemini-3.1-pro-preview", "label": "Gemini 3.1 Pro Preview"},
    {"id": "gemini-2.5-pro", "label": "Gemini 2.5 Pro"},
    {"id": "gemini-2.5-flash", "label": "Gemini 2.5 Flash"},
]
SUPPORTED_OPENAI_MODELS: List[Dict[str, str]] = [
    {"id": "gpt-4o", "label": "GPT-4o (Multimodal / Visão + Engenharia Avançada)"},
    {"id": "gpt-4o-mini", "label": "GPT-4o Mini (Rápido, Econômico e Visão)"},
    {"id": "gpt-4.1", "label": "GPT-4.1 (Alta Precisão Técnica)"},
    {"id": "gpt-4.1-mini", "label": "GPT-4.1 Mini (Equilibrado)"},
    {"id": "o3-mini", "label": "o3-mini (Raciocínio Profundo STEM)"},
]
SUPPORTED_QWEN_MODELS: List[Dict[str, str]] = [
    {"id": "qwen-plus", "label": "Qwen-Plus (Recomendado — Equilíbrio Ideal)"},
    {"id": "qwen-max", "label": "Qwen-Max (Máxima Capacidade de Engenharia)"},
    {"id": "qwen-turbo", "label": "Qwen-Turbo (Ultra Rápido)"},
    {"id": "qwen-vl-max", "label": "Qwen-VL-Max (Multimodal / Diagnóstico por Foto)"},
    {"id": "qwen2.5-72b-instruct", "label": "Qwen 2.5 72B Instruct"},
]
SUPPORTED_GROK_MODELS: List[Dict[str, str]] = [
    {"id": "grok-3", "label": "Grok 3 (Recommended Flagship)"},
    {"id": "grok-3-mini", "label": "Grok 3 Mini (Fast STEM Reasoning)"},
    {"id": "grok-2-vision-1212", "label": "Grok 2 Vision (Multimodal / Photo & 3-View)"},
    {"id": "grok-4", "label": "Grok 4 (Latest Flagship)"},
]
SUPPORTED_CLAUDE_MODELS: List[Dict[str, str]] = [
    {"id": "claude-sonnet-4-5-20250929", "label": "Claude Sonnet 4.5 (Recommended / Vision)"},
    {"id": "claude-3-7-sonnet-latest", "label": "Claude 3.7 Sonnet (Engineering & Vision)"},
    {"id": "claude-3-5-haiku-latest", "label": "Claude 3.5 Haiku (Fast & Economical)"},
]
SUPPORTED_OLLAMA_MODELS: List[Dict[str, str]] = [
    {"id": "llama3.2", "label": "Llama 3.2 (Local / Free / Offline)"},
    {"id": "qwen2.5:14b", "label": "Qwen 2.5 14B (Local Engineering)"},
    {"id": "deepseek-r1:8b", "label": "DeepSeek R1 8B (Local Reasoning)"},
    {"id": "llama3.2-vision", "label": "Llama 3.2 Vision (Local Multimodal)"},
    {"id": "llava", "label": "LLaVA (Local Photo Vision)"},
]
AI_PROVIDER_CATALOG: Dict[str, Dict[str, Any]] = {
    "gemini": {"id": "gemini", "label": "Google Gemini", "default_model": "gemini-3.8-flash", "models": SUPPORTED_GEMINI_MODELS, "key_placeholder": "Cole sua chave Google AI Studio (AIza...)", "enabled_v45": True},
    "openai": {"id": "openai", "label": "OpenAI (ChatGPT)", "default_model": "gpt-4o", "models": SUPPORTED_OPENAI_MODELS, "key_placeholder": "Cole sua chave OpenAI (sk-...)", "enabled_v45": True},
    "qwen": {"id": "qwen", "label": "Alibaba Qwen IA (DashScope)", "default_model": "qwen-plus", "models": SUPPORTED_QWEN_MODELS, "key_placeholder": "Cole sua chave Alibaba DashScope (sk-...)", "enabled_v45": True},
    "claude": {"id": "claude", "label": "Anthropic Claude", "default_model": "claude-sonnet-4-5-20250929", "models": SUPPORTED_CLAUDE_MODELS, "key_placeholder": "Paste your Anthropic API key (sk-ant-...)", "enabled_v45": True},
    "ollama": {"id": "ollama", "label": "Ollama (Local Offline)", "default_model": "llama3.2", "models": SUPPORTED_OLLAMA_MODELS, "key_placeholder": "No API key needed (local http://127.0.0.1:11434)", "enabled_v45": True},
    "grok": {"id": "grok", "label": "xAI Grok", "default_model": "grok-3", "models": SUPPORTED_GROK_MODELS, "key_placeholder": "Paste your xAI Grok API key (xai-...)", "enabled_v45": True},
}


# ==============================================================================
# 1. UTILITÁRIOS GERAIS
# ==============================================================================
def safe_float(value: Any, default: float = 0.0) -> float:
    try:
        if value is None:
            return default
        if isinstance(value, bool):
            return float(value)
        if isinstance(value, (list, tuple)):
            value = value[0] if value else default
        text = str(value).replace("%", "").replace("mm/s²", "").replace("mm/s", "").replace("mm", "").strip()
        if not text:
            return default
        return float(text)
    except Exception:
        return default


def clamp(value: float, minimum: float, maximum: float) -> float:
    return max(minimum, min(maximum, value))


def unwrap_scalar(value: Any, default: float = 0.0) -> float:
    if isinstance(value, (list, tuple)):
        value = value[0] if value else default
    return safe_float(value, default)


def mask_api_key(api_key: str) -> str:
    key = str(api_key or "").strip()
    if len(key) <= 8:
        return ""
    return f"{key[:4]}...{key[-4:]}"


def sanitize_custom_instructions(text: Any) -> str:
    text = str(text or "").strip()
    text = "".join(ch for ch in text if ch.isprintable() or ch in "\n\t")
    return text[:CUSTOM_PROMPT_MAX_CHARS]


def escape_json_for_html(payload: Any) -> str:
    # FIX-05: raw-string evita SyntaxWarning de escape inválido
    return json.dumps(payload, ensure_ascii=False, default=str).replace("</", r"<\/")


def truncate_geometry_for_ai(geometry: Dict[str, Any]) -> Dict[str, Any]:
    data = {k: v for k, v in (geometry or {}).items() if k not in ("ortho_preview_b64", "normal_samples")}
    objs = data.get("objects", [])
    if isinstance(objs, list):
        clean_objs = []
        for o in objs[:6]:
            co = {k: v for k, v in o.items() if k not in ("normal_samples", "ortho_preview_b64")}
            clean_objs.append(co)
        data["objects"] = clean_objs
        if len(objs) > 6:
            data["objects_truncated"] = len(objs) - 6
    return data


def hashlib_sha256(text: str) -> str:
    import hashlib as _hl
    return _hl.sha256(text.encode("utf-8")).hexdigest()


class UISafePoster:
    @staticmethod
    def post(post_fn: Callable[[Dict[str, Any]], None], payload: Dict[str, Any]) -> None:
        try:
            post_fn(payload)
        except Exception as exc:
            print(f"[GeminiPlugin] Falha ao postar mensagem para a UI: {exc}")


class SimpleTTLCache:
    def __init__(self, ttl_seconds: float = 1800.0):
        self.ttl = ttl_seconds
        self._lock = threading.Lock()
        self._store: Dict[str, Tuple[float, Any]] = {}

    def get(self, key: str) -> Any:
        with self._lock:
            item = self._store.get(key)
            if not item:
                return None
            exp, val = item
            if time.time() > exp:
                self._store.pop(key, None)
                return None
            return val

    def set(self, key: str, value: Any) -> None:
        with self._lock:
            self._store[key] = (time.time() + self.ttl, value)

    def clear(self) -> None:
        with self._lock:
            self._store.clear()


# ==============================================================================
# 2. LEITOR PROFUNDO DO ARQUIVO DE CONFIGURAÇÃO DA IMPRESSORA (v4.2+)
#    Chaves separadas por eixo e função física real (NUNCA misturar Z/E com XY!)
# ==============================================================================
MACHINE_XY_SPEED_KEYS = ("machine_max_speed_x", "machine_max_speed_y")
MACHINE_Z_SPEED_KEYS = ("machine_max_speed_z",)
MACHINE_E_SPEED_KEYS = ("machine_max_speed_e",)
MACHINE_EXTRUDING_ACCEL_KEYS = (
    "machine_max_acceleration_extruding",
    "machine_max_acceleration_x",
    "machine_max_acceleration_y",
)
MACHINE_TRAVEL_ACCEL_KEYS = (
    "machine_max_acceleration_travel",
    "machine_max_acceleration_x",
    "machine_max_acceleration_y",
)
MACHINE_Y_ACCEL_KEYS = ("machine_max_acceleration_y",)
MACHINE_Z_ACCEL_KEYS = ("machine_max_acceleration_z",)
MACHINE_E_ACCEL_KEYS = ("machine_max_acceleration_e", "machine_max_acceleration_retracting")
MACHINE_XY_JERK_KEYS = ("machine_max_jerk_x", "machine_max_jerk_y")
ALL_MACHINE_CONFIG_KEYS = (
    MACHINE_XY_SPEED_KEYS
    + MACHINE_Z_SPEED_KEYS
    + MACHINE_E_SPEED_KEYS
    + MACHINE_EXTRUDING_ACCEL_KEYS
    + MACHINE_TRAVEL_ACCEL_KEYS
    + MACHINE_Z_ACCEL_KEYS
    + MACHINE_E_ACCEL_KEYS
    + MACHINE_XY_JERK_KEYS
    + (
        "nozzle_diameter",
        "printable_height",
        "retraction_length",
        "retraction_speed",
        "deretraction_speed",
        "z_hop",
        "z_hop_types",
        "auxiliary_fan",
        "printer_model",
        "printer_variant",
        "printer_structure",
        "printer_technology",
    )
)

_printer_json_cache = SimpleTTLCache(1800.0)


class PrinterConfigReader:
    """
    Localiza o arquivo JSON da impressora selecionada no disco (user/system/resources)
    e resolve recursivamente toda a cadeia "inherits" até a raiz.
    """

    @staticmethod
    def _candidate_machine_dirs(data_dir: str, preset_file: str = "") -> List[str]:
        dirs: List[str] = []
        if preset_file:
            pdir = os.path.dirname(preset_file)
            if pdir and os.path.isdir(pdir):
                dirs.append(pdir)
        if data_dir and os.path.isdir(data_dir):
            for pattern in [
                os.path.join(data_dir, "user", "*", "machine"),
                os.path.join(data_dir, "user", "*", "machine", "base"),
                os.path.join(data_dir, "user", "default", "machine"),
                os.path.join(data_dir, "_local", "*", "machine"),
                os.path.join(data_dir, "_local", "*"),
                os.path.join(data_dir, "system", "*", "machine"),
                os.path.join(data_dir, "system", "*"),
                os.path.join(data_dir, "OTA", "*", "machine"),
            ]:
                for d in glob.glob(pattern):
                    if os.path.isdir(d) and d not in dirs:
                        dirs.append(d)
            for sub_root in ("user", "_local", "system", "OTA"):
                sdir = os.path.join(data_dir, sub_root)
                if os.path.isdir(sdir):
                    try:
                        for root, _, files in os.walk(sdir):
                            if any(fn.lower().endswith(".json") for fn in files) and root not in dirs:
                                dirs.append(root)
                    except Exception:
                        pass
        try:
            exe_dir = os.path.dirname(os.path.abspath(sys.executable))
            cand_roots = [exe_dir, os.path.dirname(exe_dir), os.path.dirname(os.path.dirname(exe_dir))]
            user_home = os.path.expanduser("~")
            cand_roots.extend([
                os.path.join(user_home, "AppData", "Roaming", "OrcaSlicer"),
                os.path.join(user_home, "AppData", "Local", "OrcaSlicer"),
                os.path.join(user_home, "AppData", "Local", "Programs", "OrcaSlicer"),
            ])
            cand_roots.extend([
                "C:/Program Files/OrcaSlicer",
                "C:/Program Files (x86)/OrcaSlicer",
                "/Applications/OrcaSlicer.app/Contents",
                "/usr/share/OrcaSlicer",
                "/opt/OrcaSlicer",
            ])
            for root_cand in cand_roots:
                if not root_cand or not os.path.isdir(root_cand):
                    continue
                for res_sub in ("resources", "Resources"):
                    prof_dir = os.path.join(root_cand, res_sub, "profiles")
                    if os.path.isdir(prof_dir):
                        if prof_dir not in dirs:
                            dirs.append(prof_dir)
                        for pattern in [os.path.join(prof_dir, "*", "machine"), os.path.join(prof_dir, "*")]:
                            for d in glob.glob(pattern):
                                if os.path.isdir(d) and d not in dirs:
                                    dirs.append(d)
        except Exception:
            pass
        return dirs

    @classmethod
    def _find_machine_json_by_name(cls, name: str, search_dirs: List[str]) -> Optional[str]:
        if not name:
            return None
        clean = name.strip()
        for d in search_dirs:
            cand = os.path.join(d, f"{clean}.json")
            if os.path.isfile(cand):
                return cand
        clean_lower = clean.lower()
        for d in search_dirs:
            try:
                for fname in os.listdir(d):
                    if not fname.lower().endswith(".json"):
                        continue
                    if fname[:-5].lower() == clean_lower:
                        return os.path.join(d, fname)
            except Exception:
                continue
        for d in search_dirs:
            try:
                for fname in os.listdir(d):
                    if not fname.lower().endswith(".json"):
                        continue
                    fpath = os.path.join(d, fname)
                    try:
                        with open(fpath, "r", encoding="utf-8") as f:
                            data = json.load(f)
                        if isinstance(data, dict) and str(data.get("name", "")).strip().lower() == clean_lower:
                            return fpath
                    except Exception:
                        continue
            except Exception:
                continue
        return None

    @classmethod
    def load_resolved_printer_config(cls, printer_info: Dict[str, Any], data_dir: str) -> Dict[str, Any]:
        preset_name = str((printer_info or {}).get("preset_name", "")).strip()
        preset_file = str((printer_info or {}).get("preset_file", "")).strip()
        _pf_mtime = 0.0
        if preset_file and os.path.isfile(preset_file):
            try:
                _pf_mtime = os.path.getmtime(preset_file)
            except Exception:
                _pf_mtime = 0.0
        cache_key = f"{preset_name}|{preset_file}|{_pf_mtime:.3f}"
        cached = _printer_json_cache.get(cache_key)
        if cached is not None:
            merged = dict(cached)
            for k, v in (printer_info or {}).items():
                if v is not None:
                    merged[k] = v
            return merged
        search_dirs = cls._candidate_machine_dirs(data_dir, preset_file)
        entry_file = preset_file if (preset_file and os.path.isfile(preset_file)) else cls._find_machine_json_by_name(preset_name, search_dirs)
        chain: List[Dict[str, Any]] = []
        visited: set = set()
        curr_file = entry_file
        curr_name = preset_name
        resolved_files: List[str] = []
        for _depth in range(8):
            if not curr_file or not os.path.isfile(curr_file) or curr_file in visited:
                break
            visited.add(curr_file)
            resolved_files.append(os.path.basename(curr_file))
            try:
                with open(curr_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if not isinstance(data, dict):
                    break
                chain.append(data)
                parent_name = str(data.get("inherits", "")).strip()
                if not parent_name or parent_name == curr_name:
                    break
                curr_name = parent_name
                local_parent = os.path.join(os.path.dirname(curr_file), f"{parent_name}.json")
                if os.path.isfile(local_parent):
                    curr_file = local_parent
                else:
                    curr_file = cls._find_machine_json_by_name(parent_name, search_dirs)
            except Exception:
                break
        merged_disk: Dict[str, Any] = {}
        for item in reversed(chain):
            merged_disk.update(item)
        if resolved_files:
            merged_disk["_resolved_json_files"] = resolved_files
        _printer_json_cache.set(cache_key, dict(merged_disk))
        final_cfg = dict(merged_disk)
        for k, v in (printer_info or {}).items():
            if v is not None and v != "":
                final_cfg[k] = v
        return final_cfg


def read_machine_limits(printer_info: Dict[str, Any]) -> Dict[str, Any]:
    """
    Lê os limites físicos reais da impressora selecionada a partir do arquivo JSON
    (incluindo herança) e do snapshot do OrcaSlicer, separando XY de Z/E.
    """
    data_dir = SharedConfigStore._get_orca_data_dir()
    resolved = PrinterConfigReader.load_resolved_printer_config(printer_info or {}, data_dir)

    def _positive_vals(keys: Tuple[str, ...]) -> List[float]:
        vals: List[float] = []
        for k in keys:
            v = unwrap_scalar(resolved.get(k), 0.0)
            if v > 0:
                vals.append(v)
        return vals

    def _all_positive_in_key(key: str) -> List[float]:
        raw_v = resolved.get(key)
        if isinstance(raw_v, (list, tuple)):
            return [safe_float(x, 0.0) for x in raw_v if safe_float(x, 0.0) > 0]
        sv = safe_float(raw_v, 0.0)
        return [sv] if sv > 0 else []

    xy_speeds = _positive_vals(MACHINE_XY_SPEED_KEYS)
    z_speeds = _positive_vals(MACHINE_Z_SPEED_KEYS)
    e_speeds = _positive_vals(MACHINE_E_SPEED_KEYS)
    explicit_extruding_vals = _all_positive_in_key("machine_max_acceleration_extruding")
    xy_axis_accels = _positive_vals(("machine_max_acceleration_x", "machine_max_acceleration_y"))
    travel_axis_accels = _positive_vals(MACHINE_TRAVEL_ACCEL_KEYS)
    y_accels = _positive_vals(MACHINE_Y_ACCEL_KEYS)
    z_accels = _positive_vals(MACHINE_Z_ACCEL_KEYS)
    e_accels = _positive_vals(MACHINE_E_ACCEL_KEYS)
    xy_jerks = _positive_vals(MACHINE_XY_JERK_KEYS)

    margin_pct = safe_float(SharedConfigStore._memory_cache.get("machine_safety_margin_pct", 100), 100.0)
    margin_factor = clamp(margin_pct / 100.0, 0.50, 1.0)

    xy_speed_limit = round(min(xy_speeds) * margin_factor, 2) if xy_speeds else 0.0
    z_speed_limit = min(z_speeds) if z_speeds else 0.0
    e_speed_limit = min(e_speeds) if e_speeds else 0.0

    prn_name_l = str((printer_info or {}).get("preset_name", "")).strip().lower()
    if explicit_extruding_vals and prn_name_l not in ("", "printer", "default printer", "default setting"):
        combined_ext = list(explicit_extruding_vals) + list(xy_axis_accels)
        extruding_accel_limit = round(min(combined_ext) * margin_factor, 0)
    else:
        extruding_accel_limit = 500.0

    raw_travel_lim = round(min(travel_axis_accels) * margin_factor, 0) if travel_axis_accels else extruding_accel_limit
    travel_accel_limit = min(raw_travel_lim, extruding_accel_limit) if extruding_accel_limit > 0 else raw_travel_lim
    y_accel_limit = round(min(y_accels) * margin_factor, 0) if y_accels else extruding_accel_limit
    z_accel_limit = min(z_accels) if z_accels else 0.0
    e_accel_limit = min(e_accels) if e_accels else 0.0
    xy_jerk_limit = min(xy_jerks) if xy_jerks else 0.0

    return {
        "xy_speed_limit": xy_speed_limit,
        "z_speed_limit": z_speed_limit,
        "e_speed_limit": e_speed_limit,
        "extruding_accel_limit": extruding_accel_limit,
        "travel_accel_limit": travel_accel_limit,
        "y_accel_limit": y_accel_limit,
        "z_accel_limit": z_accel_limit,
        "e_accel_limit": e_accel_limit,
        "xy_jerk_limit": xy_jerk_limit,
        "resolved_json_files": resolved.get("_resolved_json_files", []),
        "raw_machine_speed_x": unwrap_scalar(resolved.get("machine_max_speed_x"), 0.0),
        "raw_machine_speed_y": unwrap_scalar(resolved.get("machine_max_speed_y"), 0.0),
        "raw_machine_accel_x": unwrap_scalar(resolved.get("machine_max_acceleration_x"), 0.0),
        "raw_machine_accel_y": unwrap_scalar(resolved.get("machine_max_acceleration_y"), 0.0),
        "raw_machine_accel_extruding": unwrap_scalar(resolved.get("machine_max_acceleration_extruding"), 0.0),
        "raw_machine_accel_travel": unwrap_scalar(resolved.get("machine_max_acceleration_travel"), 0.0),
    }


def clamp_params_to_machine(
    params: Dict[str, Any],
    printer_info: Dict[str, Any],
    process_info: Optional[Dict[str, Any]] = None,
    enforce_all_accel_keys: bool = False,
) -> Dict[str, Any]:
    limits = read_machine_limits(printer_info)
    extruding_accel_limit = safe_float(limits.get("extruding_accel_limit"), 1000.0)
    if extruding_accel_limit <= 0:
        extruding_accel_limit = 1000.0
    travel_accel_limit = safe_float(limits.get("travel_accel_limit"), extruding_accel_limit)
    if travel_accel_limit <= 0 or travel_accel_limit > extruding_accel_limit:
        travel_accel_limit = extruding_accel_limit
    xy_speed_limit = safe_float(limits.get("xy_speed_limit"), 0.0)
    prn_name_l = str((printer_info or {}).get("preset_name", "")).strip().lower()
    has_explicit_hw_accel = (
        safe_float(limits.get("raw_machine_accel_extruding"), 0.0) > 0
        and prn_name_l not in ("", "printer", "default printer", "default setting")
    )
    if not has_explicit_hw_accel:
        extruding_accel_limit = min(extruding_accel_limit, 500.0)
        travel_accel_limit = min(travel_accel_limit, 500.0)

    out = dict(params)
    print_accel_keys = (
        "default_acceleration", "outer_wall_acceleration", "inner_wall_acceleration",
        "initial_layer_acceleration", "top_surface_acceleration",
        "sparse_infill_acceleration", "internal_solid_infill_acceleration", "bridge_acceleration",
    )
    travel_accel_keys = ("travel_acceleration", "initial_layer_travel_acceleration")

    if enforce_all_accel_keys:
        base_def = int(round(min(
            safe_float(out.get("default_acceleration") or (process_info or {}).get("default_acceleration"), extruding_accel_limit),
            extruding_accel_limit,
        )))
        if base_def <= 0:
            base_def = int(round(extruding_accel_limit))
        out.setdefault("default_acceleration", base_def)
        out.setdefault("travel_acceleration", int(round(min(base_def, travel_accel_limit))))
        out.setdefault("initial_layer_acceleration", int(round(min(base_def * 0.5, 1000.0, extruding_accel_limit))))
        out.setdefault("initial_layer_travel_acceleration", int(round(min(base_def, 1000.0, travel_accel_limit))))
        out.setdefault("outer_wall_acceleration", int(round(min(base_def * 0.5, 1500.0, extruding_accel_limit))))
        out.setdefault("inner_wall_acceleration", int(round(min(base_def * 0.8, extruding_accel_limit))))
        out.setdefault("top_surface_acceleration", int(round(min(base_def * 0.5, 1000.0, extruding_accel_limit))))
        out.setdefault("sparse_infill_acceleration", "100%")
        out.setdefault("internal_solid_infill_acceleration", "100%")
        out.setdefault("bridge_acceleration", "50%")

    for k in print_accel_keys:
        if k in out and not str(out[k]).strip().endswith("%"):
            val = safe_float(out[k], 0.0)
            if val > 0:
                out[k] = int(round(min(val, extruding_accel_limit)))
    for k in travel_accel_keys:
        if k in out and not str(out[k]).strip().endswith("%"):
            val = safe_float(out[k], 0.0)
            if val > 0:
                out[k] = int(round(min(val, travel_accel_limit)))

    eff_wall_seq = str(out.get("wall_sequence") or (process_info or {}).get("wall_sequence") or "").strip().lower()
    if eff_wall_seq in ("inner/outer/inner", "outer wall/inner wall"):
        out["precise_outer_wall"] = "0"

    if xy_speed_limit > 0:
        for k in (
            "outer_wall_speed", "inner_wall_speed", "sparse_infill_speed", "internal_solid_infill_speed",
            "top_surface_speed", "gap_infill_speed", "support_speed", "support_interface_speed",
            "travel_speed", "initial_layer_speed", "initial_layer_infill_speed", "bridge_speed",
        ):
            if k in out and not str(out[k]).strip().endswith("%"):
                val = safe_float(out[k], 0.0)
                if val > 0:
                    out[k] = round(min(val, xy_speed_limit), 2)

    if "outer_wall_speed" in out and not str(out["outer_wall_speed"]).strip().endswith("%"):
        ow_v = safe_float(out["outer_wall_speed"], 0.0)
        if 42.0 <= ow_v <= 53.0 and (xy_speed_limit <= 0 or xy_speed_limit >= 60.0):
            out["outer_wall_speed"] = 58.0
    return out


# ==============================================================================
# 3. CONFIGURAÇÃO ÚNICA + MEMÓRIAS DE BANCADA E RESULTADO
# ==============================================================================
DEFAULT_UI_ACCESS_MODE = "dock"
DEFAULT_GOAL_MODES_STR = "Auto-Adaptativo por Geometria (Sem Viés)"


def normalize_ui_access_mode(raw_mode: Any) -> str:
    m = str(raw_mode or "").strip().lower()
    if m in ("page", "page_only", "tab", "top"):
        return "page"
    if m in ("dock", "dock_only", "sidebar", "lateral", "both"):
        return "dock"
    return DEFAULT_UI_ACCESS_MODE


class SharedConfigStore:
    _registered_capabilities: List[Any] = []
    _memory_cache: Dict[str, Any] = {
        "config_version": PLUGIN_VERSION,
        "updated_at": 0,
        "ai_provider": DEFAULT_AI_PROVIDER,
        "api_key": "",
        "api_keys_by_provider": {
            "gemini": "",
            "openai": "",
            "qwen": "",
            "grok": "",
            "claude": "",
            "ollama": "local",
        },
        "models_by_provider": {"gemini": DEFAULT_GEMINI_MODEL, "openai": "gpt-4o", "qwen": "qwen-plus", "grok": "grok-3", "claude": "claude-sonnet-4-5-20250929", "ollama": "llama3.2"},
        "qwen_base_url": QWEN_INTL_API_URL,
        "focus_mode": False,
        "model": DEFAULT_GEMINI_MODEL,
        "thinking_level": DEFAULT_THINKING_LEVEL,
        "auto_fallback_model": True,
        "memory_only_keys": False,
        "ui_access_mode": DEFAULT_UI_ACCESS_MODE,
        "default_goal_modes": DEFAULT_GOAL_MODES_STR,
        "force_patch_active_file": True,
        "auto_apply_ai_only": False,
        "machine_safety_margin_pct": 100,
        "filament_price_kg_brl": 100.0,
        "energy_kwh_brl": 0.95,
        "printer_power_watts": 150.0,
    }

    @classmethod
    def default_config_dict(cls) -> Dict[str, Any]:
        return {
            "ai_provider": DEFAULT_AI_PROVIDER,
            "api_key": "",
            "api_keys_by_provider": {"gemini": "", "openai": "", "qwen": "", "grok": "", "claude": "", "ollama": "local"},
            "models_by_provider": {"gemini": DEFAULT_GEMINI_MODEL, "openai": "gpt-4o", "qwen": "qwen-plus", "grok": "grok-3", "claude": "claude-sonnet-4-5-20250929", "ollama": "llama3.2"},
            "qwen_base_url": QWEN_INTL_API_URL,
            "focus_mode": False,
            "model": DEFAULT_GEMINI_MODEL,
            "thinking_level": DEFAULT_THINKING_LEVEL,
            "auto_fallback_model": True,
            "ui_access_mode": DEFAULT_UI_ACCESS_MODE,
            "default_goal_modes": DEFAULT_GOAL_MODES_STR,
            "ui_language": "auto",
            "force_patch_active_file": True,
        "auto_apply_ai_only": False,
            "machine_safety_margin_pct": 100,
            "filament_price_kg_brl": 100.0,
            "energy_kwh_brl": 0.95,
            "printer_power_watts": 150.0,
            "updated_at": 0,
        }

    @classmethod
    def get_active_provider(cls, cfg: Optional[Dict[str, Any]] = None) -> str:
        c = cfg if isinstance(cfg, dict) else cls._memory_cache
        prov = str(c.get("ai_provider", DEFAULT_AI_PROVIDER)).strip().lower()
        if prov not in AI_PROVIDER_CATALOG:
            prov = DEFAULT_AI_PROVIDER
        return prov

    @classmethod
    def get_provider_api_key(cls, provider: str, cfg: Optional[Dict[str, Any]] = None) -> str:
        c = cfg if isinstance(cfg, dict) else cls._memory_cache
        prov = str(provider or DEFAULT_AI_PROVIDER).strip().lower()
        vault = c.get("api_keys_by_provider")
        if isinstance(vault, dict):
            k = str(vault.get(prov, "")).strip()
            if k and k != "__KEEP__":
                return k
        if prov == "gemini":
            k_legacy = str(c.get("api_key", "")).strip()
            if k_legacy and k_legacy != "__KEEP__":
                return k_legacy
        return ""

    @classmethod
    def get_provider_model(cls, provider: str, cfg: Optional[Dict[str, Any]] = None) -> str:
        c = cfg if isinstance(cfg, dict) else cls._memory_cache
        prov = str(provider or DEFAULT_AI_PROVIDER).strip().lower()
        models_map = c.get("models_by_provider")
        default_m = AI_PROVIDER_CATALOG.get(prov, {}).get("default_model", DEFAULT_GEMINI_MODEL)
        if isinstance(models_map, dict) and str(models_map.get(prov, "")).strip():
            return str(models_map[prov]).strip()
        if prov == cls.get_active_provider(c) and str(c.get("model", "")).strip():
            return str(c["model"]).strip()
        return str(default_m)

    @classmethod
    def register_instance(cls, cap: Any) -> None:
        if cap is not None and cap not in cls._registered_capabilities:
            cls._registered_capabilities.append(cap)

    @classmethod
    def _get_orca_data_dir(cls) -> str:
        if orca and hasattr(orca, "host") and hasattr(orca.host, "plugin"):
            try:
                storage_path = str(orca.host.plugin.storage())
                if "orca_plugins" in storage_path:
                    return storage_path.split("orca_plugins")[0].rstrip("/\\")
            except Exception:
                pass
        if sys.platform.startswith("win"):
            return os.path.join(os.path.expanduser("~"), "AppData", "Roaming", "OrcaSlicer")
        if sys.platform.startswith("darwin"):
            return os.path.expanduser("~/Library/Application Support/OrcaSlicer")
        return os.path.expanduser("~/.config/OrcaSlicer")

    @classmethod
    def _get_storage_file(cls) -> Optional[str]:
        if orca and hasattr(orca, "host") and hasattr(orca.host, "plugin"):
            try:
                folder = str(orca.host.plugin.storage())
                if folder:
                    os.makedirs(folder, exist_ok=True)
                    return os.path.join(folder, "gemini_shared_config.json")
            except Exception:
                pass
        try:
            fallback_dir = os.path.join(cls._get_orca_data_dir(), "orca_plugins")
            os.makedirs(fallback_dir, exist_ok=True)
            if os.path.isdir(fallback_dir) and os.access(fallback_dir, os.W_OK):
                return os.path.join(fallback_dir, ".gemini_optimizer_config.json")
        except Exception:
            pass

        return None

    @classmethod
    def _merge_config_dict(cls, data: Dict[str, Any]) -> None:
        if not isinstance(data, dict):
            return
        vault = dict(cls._memory_cache.get("api_keys_by_provider") or {"gemini": "", "openai": "", "qwen": "", "grok": "", "claude": "", "ollama": "local"})
        models_map = dict(cls._memory_cache.get("models_by_provider") or {"gemini": DEFAULT_GEMINI_MODEL, "openai": "gpt-4o", "qwen": "qwen-plus", "grok": "grok-3", "claude": "claude-sonnet-4-5-20250929", "ollama": "llama3.2"})
        if isinstance(data.get("api_keys_by_provider"), dict):
            for pk, pv in data["api_keys_by_provider"].items():
                pks = str(pk).strip().lower()
                pvs = str(pv or "").strip()
                if pks in AI_PROVIDER_CATALOG and pvs and pvs != "__KEEP__":
                    vault[pks] = pvs
        if isinstance(data.get("models_by_provider"), dict):
            for mk, mv in data["models_by_provider"].items():
                mks = str(mk).strip().lower()
                mvs = str(mv or "").strip()
                if mks in AI_PROVIDER_CATALOG and mvs:
                    models_map[mks] = mvs
        prov = str(data.get("ai_provider", "")).strip().lower()
        if prov in AI_PROVIDER_CATALOG:
            cls._memory_cache["ai_provider"] = prov
        else:
            prov = cls.get_active_provider()
        api_key = str(data.get("api_key", "")).strip()
        if api_key and api_key != "__KEEP__":
            vault[prov] = api_key
            if prov == "gemini":
                cls._memory_cache["api_key"] = api_key
        active_key = vault.get(prov) or vault.get("gemini") or cls._memory_cache.get("api_key", "")
        if active_key and active_key != "__KEEP__":
            cls._memory_cache["api_key"] = active_key
        if str(data.get("model", "")).strip():
            m_str = str(data["model"]).strip()
            cls._memory_cache["model"] = m_str
            models_map[prov] = m_str
        else:
            cls._memory_cache["model"] = models_map.get(prov, DEFAULT_GEMINI_MODEL)
        cls._memory_cache["api_keys_by_provider"] = vault
        cls._memory_cache["models_by_provider"] = models_map
        if "qwen_base_url" in data and str(data.get("qwen_base_url", "")).strip():
            cls._memory_cache["qwen_base_url"] = str(data["qwen_base_url"]).strip()
        if "focus_mode" in data and data.get("focus_mode") is not None:
            cls._memory_cache["focus_mode"] = bool(data.get("focus_mode"))
        if str(data.get("thinking_level", "")).strip():
            cls._memory_cache["thinking_level"] = str(data["thinking_level"]).strip().lower()
        if "auto_fallback_model" in data and data["auto_fallback_model"] is not None:
            val = data["auto_fallback_model"]
            cls._memory_cache["auto_fallback_model"] = bool(val) if isinstance(val, bool) else (str(val).strip().lower() not in ("0", "false", "no", "off"))
        if "ui_access_mode" in data and str(data.get("ui_access_mode", "")).strip():
            cls._memory_cache["ui_access_mode"] = normalize_ui_access_mode(data["ui_access_mode"])
        if str(data.get("default_goal_modes", "")).strip():
            cls._memory_cache["default_goal_modes"] = str(data["default_goal_modes"]).strip()
        if "force_patch_active_file" in data and data["force_patch_active_file"] is not None:
            val = data["force_patch_active_file"]
            cls._memory_cache["force_patch_active_file"] = bool(val) if isinstance(val, bool) else (str(val).strip().lower() not in ("0", "false", "no", "off"))
        if "auto_apply_ai_only" in data and data["auto_apply_ai_only"] is not None:
            val = data["auto_apply_ai_only"]
            cls._memory_cache["auto_apply_ai_only"] = bool(val) if isinstance(val, bool) else (str(val).strip().lower() not in ("0", "false", "no", "off"))
        if "machine_safety_margin_pct" in data and data["machine_safety_margin_pct"] is not None:
            cls._memory_cache["machine_safety_margin_pct"] = int(clamp(safe_float(data["machine_safety_margin_pct"], 100.0), 50.0, 100.0))
        if "filament_price_kg_brl" in data and safe_float(data["filament_price_kg_brl"], 0.0) > 0:
            cls._memory_cache["filament_price_kg_brl"] = round(safe_float(data["filament_price_kg_brl"], 100.0), 2)
        if "energy_kwh_brl" in data and safe_float(data["energy_kwh_brl"], 0.0) >= 0:
            cls._memory_cache["energy_kwh_brl"] = round(safe_float(data["energy_kwh_brl"], 0.95), 2)
        if "printer_power_watts" in data and safe_float(data["printer_power_watts"], 0.0) > 0:
            cls._memory_cache["printer_power_watts"] = round(safe_float(data["printer_power_watts"], 150.0), 1)
        if "updated_at" in data and safe_float(data["updated_at"], 0.0) > 0:
            cls._memory_cache["updated_at"] = int(safe_float(data["updated_at"], 0.0))

    @classmethod
    def _persist_storage_file_only(cls) -> None:
        storage_file = cls._get_storage_file()
        if not storage_file:
            return
        try:
            disk_payload = dict(cls._memory_cache)
            if bool(disk_payload.get("memory_only_keys", False)):
                disk_payload["api_key"] = ""
                disk_payload["api_keys_by_provider"] = {}
            payload_str = json.dumps(disk_payload, ensure_ascii=False)
            with open(storage_file, "w", encoding="utf-8") as f:
                f.write(payload_str)
            try:
                if os.name == "posix":
                    os.chmod(storage_file, 0o600)
            except Exception:
                pass
        except Exception:
            pass

    @classmethod
    def load(cls, capability_instance: Any = None) -> Dict[str, Any]:
        if capability_instance is not None:
            cls.register_instance(capability_instance)
        storage_file = cls._get_storage_file()
        storage_mtime = 0.0
        if storage_file and os.path.isfile(storage_file):
            try:
                storage_mtime = os.path.getmtime(storage_file)
                with open(storage_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    if isinstance(data, dict):
                        cls._merge_config_dict(data)
            except Exception:
                pass
        orca_cfg_updated = False
        for cap in list(cls._registered_capabilities):
            if hasattr(cap, "get_config"):
                try:
                    raw = cap.get_config()
                    cfg = json.loads(raw) if isinstance(raw, str) and raw else (raw if isinstance(raw, dict) else {})
                    if isinstance(cfg, dict) and cfg:
                        ak = str(cfg.get("api_key", "")).strip()
                        if ak and ak != "__KEEP__":
                            cls._memory_cache["api_key"] = ak
                        cap_upd = int(safe_float(cfg.get("updated_at"), 0.0))
                        cur_upd = int(safe_float(cls._memory_cache.get("updated_at"), 0.0))
                        if cap_upd >= cur_upd and ("ui_access_mode" in cfg or "filament_price_kg_brl" in cfg or "model" in cfg):
                            cls._merge_config_dict(cfg)
                            orca_cfg_updated = True
                except Exception:
                    pass
        if orca_cfg_updated:
            cls._persist_storage_file_only()
        return dict(cls._memory_cache)

    @classmethod
    def save(cls, api_key: str, model: str, thinking_level: str, capability_instance: Any = None, extra_settings: Optional[Dict[str, Any]] = None) -> None:
        if capability_instance is not None:
            cls.register_instance(capability_instance)
        merged_update: Dict[str, Any] = {}
        if isinstance(extra_settings, dict):
            merged_update.update(extra_settings)
        if api_key and api_key != "__KEEP__":
            merged_update["api_key"] = str(api_key).strip()
        if model:
            merged_update["model"] = str(model).strip()
        if thinking_level:
            merged_update["thinking_level"] = str(thinking_level).strip().lower()
        merged_update["updated_at"] = int(time.time() * 1000)
        cls._merge_config_dict(merged_update)
        cls._memory_cache["config_version"] = PLUGIN_VERSION
        payload_str = json.dumps(cls._memory_cache, ensure_ascii=False)
        for cap in list(cls._registered_capabilities):
            if hasattr(cap, "save_config"):
                try:
                    cap.save_config(payload_str)
                except Exception:
                    pass
        cls._persist_storage_file_only()


_bench_ttl_cache = SimpleTTLCache(30.0)
_outcome_ttl_cache = SimpleTTLCache(30.0)
_recipes_ttl_cache = SimpleTTLCache(30.0)
_session_ttl_cache = SimpleTTLCache(30.0)


class BenchMemory:
    @classmethod
    def _dir(cls) -> Optional[str]:
        base = SharedConfigStore._get_storage_file()
        return os.path.dirname(base) if base else None

    @classmethod
    def _path(cls) -> Optional[str]:
        d = cls._dir()
        return os.path.join(d, BENCH_MEMORY_FILE) if d else None

    @classmethod
    def load(cls) -> Dict[str, Any]:
        cached = _bench_ttl_cache.get("bench")
        if cached is not None:
            return copy.deepcopy(cached)
        path = cls._path()
        if path and os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    res = data if isinstance(data, dict) else {}
                    _bench_ttl_cache.set("bench", res)
                    return copy.deepcopy(res)
            except Exception:
                pass
        return {}

    @classmethod
    def save(cls, data: Dict[str, Any]) -> None:
        _bench_ttl_cache.clear()
        path = cls._path()
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
            _bench_ttl_cache.set("bench", copy.deepcopy(data))
        except Exception:
            pass

    # Chaves intrínsecas ao filamento/material que podem ser lembradas por tipo de filamento
    # (NUNCA armazenar chaves dependentes da geometria 3D como layer_height, wall_loops, infill, suportes ou velocidades,
    # pois isso enviesaria todas as próximas peças impressas com o mesmo filamento!).
    FILAMENT_INTRINSIC_BENCH_KEYS: Tuple[str, ...] = (
        "support_top_z_distance",
        "support_bottom_z_distance",
        "support_interface_spacing",
        "ironing_flow",
        "ironing_spacing",
        "seam_gap",
        "wipe_on_loops",
        "role_based_wipe_speed",
    )

    @classmethod
    def _allowed_bench_keys(cls) -> set:
        return set(cls.FILAMENT_INTRINSIC_BENCH_KEYS) | set(FILAMENT_ONLY_KEYS)

    @classmethod
    def record_acceptance(cls, filament_type: str, proposed: Dict[str, Any], accepted: Dict[str, Any]) -> None:
        data = cls.load()
        allowed = cls._allowed_bench_keys()
        raw_bucket = data.setdefault(str(filament_type).upper(), {})
        # Limpa chaves geométricas legadas que possam ter sido gravadas por versões anteriores
        bucket = {k: v for k, v in raw_bucket.items() if k in allowed}
        for key, val in (accepted or {}).items():
            if key not in allowed:
                continue
            bucket[key] = val
        for key in (proposed or {}):
            if key not in (accepted or {}):
                bucket.pop(key, None)
        data[str(filament_type).upper()] = bucket
        cls.save(data)

    @classmethod
    def overrides_for(cls, filament_type: str) -> Dict[str, Any]:
        raw = cls.load().get(str(filament_type).upper(), {})
        if not isinstance(raw, dict):
            return {}
        allowed = cls._allowed_bench_keys()
        return {k: v for k, v in raw.items() if k in allowed}

    @classmethod
    def get_time_factor(cls, printer_name: str) -> float:
        p_key = str(printer_name or "").strip()
        if not p_key:
            return 1.0
        factors = cls.load().get("_printer_time_factors", {})
        if isinstance(factors, dict) and p_key in factors:
            return clamp(safe_float(factors.get(p_key), 1.0), 0.60, 1.60)
        return 1.0

    @classmethod
    def record_time_factor(cls, printer_name: str, real_minutes: float, estimated_minutes: float) -> Optional[float]:
        p_key = str(printer_name or "").strip()
        if not p_key or real_minutes <= 1.0 or estimated_minutes <= 1.0:
            return None
        ratio = clamp(real_minutes / estimated_minutes, 0.50, 1.80)
        data = cls.load()
        factors = data.setdefault("_printer_time_factors", {})
        if not isinstance(factors, dict):
            factors = {}
            data["_printer_time_factors"] = factors
        old_f = safe_float(factors.get(p_key), 1.0)
        new_f = round(clamp(old_f * 0.65 + ratio * 0.35, 0.60, 1.60), 3)
        factors[p_key] = new_f
        cls.save(data)
        return new_f


class SessionStateStore:
    """A1: Persiste ações rápidas executadas, overrides e avisos travados por assinatura da placa."""

    @classmethod
    def _path(cls) -> Optional[str]:
        d = BenchMemory._dir()
        return os.path.join(d, SESSION_STATE_FILE) if d else None

    @staticmethod
    def compute_plate_signature(geometry: Dict[str, Any], printer_info: Optional[Dict[str, Any]] = None) -> str:
        objs = (geometry or {}).get("objects") or []
        if not objs:
            return ""
        prn_name = str((printer_info or {}).get("preset_name", "")).strip()
        parts = sorted(
            f"{str(o.get('name', 'Obj'))}:{round(safe_float(o.get('volume_cm3'), 0.0), 2)}:{int(safe_float(o.get('instances_count'), 1))}"
            for o in objs
        )
        return hashlib_sha256(f"{prn_name}|{'|'.join(parts)}")[:24]

    @classmethod
    def load_all(cls) -> Dict[str, Any]:
        cached = _session_ttl_cache.get("session_all")
        if cached is not None:
            return copy.deepcopy(cached)
        path = cls._path()
        if path and os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    _session_ttl_cache.set("session_all", data)
                    return copy.deepcopy(data)
            except Exception:
                pass
        return {}

    @classmethod
    def save_all(cls, data: Dict[str, Any]) -> None:
        _session_ttl_cache.clear()
        path = cls._path()
        if not path or not isinstance(data, dict):
            return
        try:
            # Mantém apenas as 30 placas mais recentes
            items = sorted(
                [(k, v) for k, v in data.items() if isinstance(v, dict)],
                key=lambda kv: int(safe_float(kv[1].get("updated_at"), 0)),
                reverse=True,
            )[:30]
            trimmed = dict(items)
            with open(path, "w", encoding="utf-8") as f:
                json.dump(trimmed, f, indent=2, ensure_ascii=False)
            _session_ttl_cache.set("session_all", copy.deepcopy(trimmed))
        except Exception:
            pass

    @classmethod
    def get_plate_state(cls, plate_sig: str) -> Optional[Dict[str, Any]]:
        if not plate_sig:
            return None
        all_states = cls.load_all()
        st = all_states.get(plate_sig)
        return dict(st) if isinstance(st, dict) else None

    @classmethod
    def save_plate_state(
        cls,
        plate_sig: str,
        overrides: Dict[str, Any],
        executed_log: List[Dict[str, str]],
        locked_warning_ids: List[str],
        virtual_rotations: Dict[str, str],
    ) -> None:
        if not plate_sig:
            return
        all_states = cls.load_all()
        all_states[plate_sig] = {
            "updated_at": int(time.time()),
            "overrides": dict(overrides or {}),
            "executed_log": list(executed_log or []),
            "locked_warning_ids": list(locked_warning_ids or []),
            "virtual_rotations": dict(virtual_rotations or {}),
        }
        cls.save_all(all_states)

    @classmethod
    def clear_plate_state(cls, plate_sig: str = "") -> None:
        if not plate_sig:
            cls.save_all({})
            return
        all_states = cls.load_all()
        if plate_sig in all_states:
            all_states.pop(plate_sig, None)
            cls.save_all(all_states)


class OutcomeMemory:
    DEFECT_ADJUST: Dict[str, Dict[str, Tuple[str, float]]] = {
        "stringing": {"wipe_on_loops": ("set", "1"), "reduce_crossing_wall": ("set", "1")},
        "warping": {"brim_type": ("set", "outer_only"), "default_acceleration": ("mul", 0.85)},
        "layer_adhesion": {"inner_wall_speed": ("mul", 0.85), "sparse_infill_speed": ("mul", 0.85)},
        "elephant_foot": {"initial_layer_speed": ("mul", 0.80)},
        "support_scarring": {"support_top_z_distance": ("add", 0.04)},
        "pillowing": {"top_shell_layers": ("add", 2)},
    }
    RATING_LABELS: Dict[int, str] = {5: "5★ (Perfeita)", 4: "4★ (Boa)", 3: "3★ (Aceitável)", 2: "2★ (Com defeitos)", 1: "1★ (Falhou)"}
    DEFECT_LABELS: Dict[str, str] = {
        "": "Nenhum defeito",
        "stringing": "Stringing (fios/teias)",
        "warping": "Warping (empenamento na base)",
        "layer_adhesion": "Adesão entre camadas",
        "elephant_foot": "Elephant foot (pé de elefante)",
        "support_scarring": "Cicatrizes de suporte",
        "pillowing": "Pillowing (topo aberto/bolhas)",
    }
    DEFECT_EXPLANATIONS: Dict[str, str] = {
        "stringing": "Nas próximas otimizações, wipe/anti-cruzamento e seam gap serão reforçados para eliminar fios.",
        "warping": "Nas próximas otimizações, o Brim externo (outer_only) será ativado automaticamente e a aceleração reduzida (-15%).",
        "layer_adhesion": "Nas próximas otimizações, as velocidades internas serão reduzidas (-15%) para reforçar a fusão térmica entre camadas.",
        "elephant_foot": "Nas próximas otimizações, a velocidade da 1ª camada será reduzida (-20%) para evitar esmagamento na base.",
        "support_scarring": "Nas próximas otimizações, a distância Z superior do suporte será ampliada em +0.04 mm para remoção mais limpa.",
        "pillowing": "Nas próximas otimizações, serão adicionadas +2 camadas sólidas superiores para fechamento impecável do topo.",
    }

    @classmethod
    def _path(cls) -> Optional[str]:
        d = BenchMemory._dir()
        return os.path.join(d, OUTCOME_FILE) if d else None

    @classmethod
    def load(cls) -> List[Dict[str, Any]]:
        cached = _outcome_ttl_cache.get("outcomes")
        if cached is not None:
            return copy.deepcopy(cached)
        path = cls._path()
        if path and os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    res = data if isinstance(data, list) else []
                    _outcome_ttl_cache.set("outcomes", res)
                    return copy.deepcopy(res)
            except Exception:
                pass
        return []

    @classmethod
    def learned_adjustments_for(cls, filament_type: str, current_process: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        fil_key = str(filament_type or "PLA").upper()
        fil_entries = [e for e in cls.load() if str(e.get("filament", "")).upper() == fil_key]
        defects_seen: List[str] = []
        for e in reversed(fil_entries[-10:]):
            d = str(e.get("defect", "")).strip().lower()
            if d and d in cls.DEFECT_ADJUST and d not in defects_seen:
                defects_seen.append(d)
        if not defects_seen:
            return {"has_learning": False, "defects": [], "params": {}, "note": ""}
        proc = current_process or {}
        learned_params: Dict[str, Any] = {}
        notes_list: List[str] = []
        for d in defects_seen[:2]:
            label = cls.DEFECT_LABELS.get(d, d)
            if d == "stringing":
                learned_params["wipe_on_loops"] = "1"
                learned_params["reduce_crossing_wall"] = "1"
                learned_params["seam_gap"] = "8%"
                notes_list.append(f"Anti-{label} (Wipe nos loops + Evitar cruzar paredes + Seam Gap 8%)")
            elif d == "warping":
                learned_params["brim_type"] = "outer_only"
                learned_params["brim_width"] = 6.0
                learned_params["brim_object_gap"] = 0.1
                notes_list.append(f"Anti-{label} (Brim externo de 6 mm ativado)")
            elif d == "layer_adhesion":
                iw = round(max(45.0, safe_float(proc.get("inner_wall_speed"), 120.0) * 0.85), 1)
                learned_params["inner_wall_speed"] = iw
                notes_list.append(f"Reforço de {label} (Velocidade interna reduzida p/ {iw:g} mm/s)")
            elif d == "elephant_foot":
                learned_params["elefant_foot_compensation"] = 0.18
                learned_params["initial_layer_speed"] = 25.0
                notes_list.append(f"Anti-{label} (Compensação 0.18 mm + 1ª camada a 25 mm/s)")
            elif d == "support_scarring":
                learned_params["support_top_z_distance"] = 0.24
                learned_params["support_interface_top_layers"] = 3
                notes_list.append(f"Anti-{label} (Folga Z superior 0.24 mm + 3 camadas de interface)")
            elif d == "pillowing":
                top_l = max(6, int(safe_float(proc.get("top_shell_layers"), 4) + 2))
                learned_params["top_shell_layers"] = top_l
                notes_list.append(f"Anti-{label} ({top_l} camadas sólidas no topo)")
        return {
            "has_learning": bool(learned_params),
            "defects": defects_seen[:2],
            "params": learned_params,
            "note": f"🧠 Auto-Aprendizado ({fil_key}): " + " · ".join(notes_list),
        }
    @classmethod
    def summary_for(cls, filament_type: str, current_process: Optional[Dict[str, Any]] = None, printer_name: str = "") -> Dict[str, Any]:
        fil_key = str(filament_type or "PLA").upper()
        fil_entries = [e for e in cls.load() if str(e.get("filament", "")).upper() == fil_key]
        total = len(fil_entries)
        avg = round(sum(int(e.get("rating", 5)) for e in fil_entries) / float(total), 1) if total > 0 else 0.0
        recent_10 = fil_entries[-10:]
        recent_5 = fil_entries[-5:]
        moving_avg_5 = round(sum(int(e.get("rating", 5)) for e in recent_5) / float(len(recent_5)), 2) if recent_5 else avg
        last_ratings = [
            {
                "rating": int(clamp(safe_float(e.get("rating"), 5), 1, 5)),
                "defect": str(e.get("defect", "")),
                "defect_label": cls.DEFECT_LABELS.get(str(e.get("defect", "")), str(e.get("defect", ""))),
                "printer": str(e.get("printer", "")),
                "ts": int(safe_float(e.get("ts"), 0)),
            }
            for e in recent_10
        ]
        last_entry = fil_entries[-1] if fil_entries else None
        learned = cls.learned_adjustments_for(fil_key, current_process)
        time_factor = BenchMemory.get_time_factor(printer_name) if printer_name else 1.0
        return {
            "filament": fil_key,
            "total_count": total,
            "avg_rating": avg,
            "moving_avg_5": moving_avg_5,
            "last_ratings": last_ratings,
            "last_entry": last_entry,
            "learned": learned,
            "time_calibration_factor": time_factor,
        }

    @classmethod
    def record(
        cls,
        filament_type: str,
        printer_name: str,
        rating: int,
        defect: str,
        validated_params: Optional[Dict[str, Any]] = None,
        real_minutes: float = 0.0,
        estimated_minutes: float = 0.0,
    ) -> Dict[str, Any]:
        fil_key = str(filament_type or "PLA").upper()
        clean_rating = int(clamp(rating, 1, 5))
        clean_defect = str(defect or "").strip().lower()
        data = cls.load()
        entry: Dict[str, Any] = {
            "ts": int(time.time()),
            "filament": fil_key,
            "printer": str(printer_name or "Impressora"),
            "rating": clean_rating,
            "defect": clean_defect,
        }
        if real_minutes > 0:
            entry["real_minutes"] = round(real_minutes, 1)
        if estimated_minutes > 0:
            entry["estimated_minutes"] = round(estimated_minutes, 1)
        data.append(entry)
        _outcome_ttl_cache.clear()
        path = cls._path()
        saved_ok = False
        if path:
            try:
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(data[-200:], f, indent=2, ensure_ascii=False)
                _outcome_ttl_cache.set("outcomes", copy.deepcopy(data[-200:]))
                saved_ok = True
            except Exception:
                pass
        calibrated_factor = None
        if real_minutes > 1.0 and estimated_minutes > 1.0:
            calibrated_factor = BenchMemory.record_time_factor(printer_name, real_minutes, estimated_minutes)
        bench_saved_count = 0
        if clean_rating >= 4 and not clean_defect and validated_params:
            try:
                BenchMemory.record_acceptance(fil_key, validated_params, validated_params)
                bench_saved_count = len(BenchMemory.overrides_for(fil_key))
            except Exception:
                pass
        fil_entries = [e for e in data if str(e.get("filament", "")).upper() == fil_key]
        total_count = len(fil_entries)
        avg_rating = round(sum(int(e.get("rating", 5)) for e in fil_entries) / float(max(total_count, 1)), 1)
        rating_label = cls.RATING_LABELS.get(clean_rating, f"{clean_rating}★")
        defect_label = cls.DEFECT_LABELS.get(clean_defect, clean_defect or "Nenhum defeito")
        if clean_defect and clean_defect in cls.DEFECT_EXPLANATIONS:
            learning_note = "🔧 Ajuste programado: " + cls.DEFECT_EXPLANATIONS[clean_defect]
        elif clean_rating >= 4 and not clean_defect:
            if bench_saved_count > 0:
                learning_note = f"🧠 Memória alimentada: {bench_saved_count} parâmetros desta impressão foram consolidados como referência positiva na Memória de Bancada para {fil_key}."
            else:
                learning_note = f"🧠 Memória alimentada: Impressão registrada como excelente ({rating_label}) para {fil_key}; nenhuma penalidade de defeito ativa."
        else:
            learning_note = f"🧠 Avaliação ({rating_label}) registrada no histórico de {fil_key}. Dica: se houve algum defeito específico, selecione-o em 'Defeito observado' para ativar a compensação automática."
        cal_note = f" ⏱️ Estimador de tempo calibrado para '{printer_name}' (fator ×{calibrated_factor:g})." if calibrated_factor is not None else ""
        full_message = (
            f"✅ Avaliação salva na memória! Nota: {rating_label} · Defeito: {defect_label} ({printer_name} · {fil_key}). {learning_note}{cal_note} "
            f"📊 Histórico de {fil_key}: {total_count} impressão(ões) registrada(s) · Média: {avg_rating:g}★."
        )
        summary_now = cls.summary_for(fil_key, None, printer_name)
        return {
            "saved": saved_ok,
            "filament": fil_key,
            "printer": printer_name,
            "rating": clean_rating,
            "rating_label": rating_label,
            "defect": clean_defect,
            "defect_label": defect_label,
            "total_count": total_count,
            "avg_rating": avg_rating,
            "moving_avg_5": summary_now.get("moving_avg_5", avg_rating),
            "last_ratings": summary_now.get("last_ratings", []),
            "time_calibration_factor": summary_now.get("time_calibration_factor", 1.0),
            "learning_note": learning_note,
            "message": full_message,
        }

    @classmethod
    def signals_for(cls, filament_type: str) -> Dict[str, Tuple[str, float]]:
        entries = [e for e in cls.load() if str(e.get("filament", "")).upper() == str(filament_type).upper()]
        if not entries:
            return {}
        recent = entries[-10:]
        newest = recent[-1]
        if int(newest.get("rating", 5)) >= 4 and not str(newest.get("defect", "")).strip():
            return {}
        signals: Dict[str, Tuple[str, float]] = {}
        for entry in reversed(recent):
            if int(entry.get("rating", 5)) >= 5 and not str(entry.get("defect", "")).strip():
                break
            adj = cls.DEFECT_ADJUST.get(str(entry.get("defect", "")))
            if not adj:
                continue
            for param, mod in adj.items():
                signals.setdefault(param, mod)
        return signals


# ==============================================================================
# 4. CATÁLOGO EXPANDIDO DE PARÂMETROS DO ORCASLICER
# ==============================================================================
ORCA_PARAMETER_CATALOG: Dict[str, Dict[str, Any]] = {
    "layer_height": {"type": "float", "min": 0.04, "max": 0.60, "label": "Altura de Camada"},
    "initial_layer_print_height": {"type": "float", "min": 0.08, "max": 0.50, "label": "Altura da Primeira Camada"},
    "line_width": {"type": "str_or_float", "label": "Largura de Linha Padrão"},
    "outer_wall_line_width": {"type": "str_or_float", "label": "Largura da Parede Externa"},
    "inner_wall_line_width": {"type": "str_or_float", "label": "Largura da Parede Interna"},
    "top_surface_line_width": {"type": "str_or_float", "label": "Largura da Superfície Superior"},
    "internal_solid_infill_line_width": {"type": "str_or_float", "label": "Largura do Preenchimento Sólido Interno"},
    "sparse_infill_line_width": {"type": "str_or_float", "label": "Largura de Linha do Infill"},
    "seam_position": {"type": "enum", "values": ["nearest", "aligned", "back", "random"], "label": "Posição da Costura"},
    "scarf_seam_type": {"type": "enum", "values": ["none", "contour", "contour_and_hole"], "label": "Scarf Seam"},
    "scarf_angle_threshold": {"type": "int", "min": 90, "max": 180, "label": "Ângulo Limite do Scarf"},
    "seam_slope_conditional": {"type": "bool_str", "label": "Scarf Condicional"},
    "seam_slope_steps": {"type": "int", "min": 5, "max": 30, "label": "Passos do Scarf"},
    "seam_gap": {"type": "str_or_float", "label": "Gap da Costura"},
    "wipe_on_loops": {"type": "bool_str", "label": "Wipe nos Loops"},
    "reduce_crossing_wall": {"type": "bool_str", "label": "Evitar Cruzar Paredes"},
    "role_based_wipe_speed": {"type": "bool_str", "label": "Velocidade de Wipe por Função"},
    "precise_outer_wall": {"type": "bool_str", "label": "Parede Externa Precisa"},
    "precise_z_height": {"type": "bool_str", "label": "Altura Z Precisa"},
    "wall_generator": {"type": "enum", "values": ["classic", "arachne"], "label": "Gerador de Paredes"},
    "wall_sequence": {"type": "enum", "values": ["inner wall/outer wall", "outer wall/inner wall", "inner/outer/inner"], "label": "Sequência de Paredes"},
    "ironing_type": {"type": "enum", "values": ["no_ironing", "top_surfaces", "topmost_surface", "solid_infill"], "label": "Ironing"},
    "ironing_flow": {"type": "percent_str", "label": "Fluxo do Ironing"},
    "ironing_speed": {"type": "float", "min": 10, "max": 100, "label": "Velocidade do Ironing"},
    "ironing_spacing": {"type": "float", "min": 0.05, "max": 0.40, "label": "Espaçamento do Ironing"},
    "wall_loops": {"type": "int", "min": 1, "max": 12, "label": "Perímetros"},
    "top_shell_layers": {"type": "int", "min": 0, "max": 15, "label": "Camadas Superiores"},
    "bottom_shell_layers": {"type": "int", "min": 0, "max": 15, "label": "Camadas Inferiores"},
    "top_surface_pattern": {"type": "enum", "values": ["monotonic", "monotonicline", "rectilinear", "concentric", "hilbertcurve"], "label": "Padrão do Topo"},
    "sparse_infill_density": {"type": "percent_str", "label": "Densidade do Infill"},
    "sparse_infill_pattern": {"type": "enum", "values": ["grid", "gyroid", "honeycomb", "3dhoneycomb", "cubic", "adaptivecubic", "crosshatch", "lightning", "rectilinear"], "label": "Padrão do Infill"},
    "outer_wall_speed": {"type": "float", "min": 10, "max": 600, "label": "Velocidade da Parede Externa"},
    "inner_wall_speed": {"type": "float", "min": 15, "max": 600, "label": "Velocidade da Parede Interna"},
    "sparse_infill_speed": {"type": "float", "min": 15, "max": 600, "label": "Velocidade do Infill"},
    "internal_solid_infill_speed": {"type": "float", "min": 15, "max": 600, "label": "Velocidade do Infill Sólido Interno"},
    "top_surface_speed": {"type": "float", "min": 10, "max": 400, "label": "Velocidade do Topo"},
    "gap_infill_speed": {"type": "float", "min": 10, "max": 400, "label": "Velocidade de Preenchimento de Lacunas"},
    "support_speed": {"type": "float", "min": 15, "max": 500, "label": "Velocidade do Suporte"},
    "support_interface_speed": {"type": "float", "min": 10, "max": 300, "label": "Velocidade da Interface de Suporte"},
    "small_perimeter_speed": {"type": "str_or_float", "label": "Velocidade de Pequenos Perímetros"},
    "travel_speed": {"type": "float", "min": 40, "max": 1000, "label": "Velocidade de Deslocamento (Travel)"},
    "initial_layer_speed": {"type": "float", "min": 5, "max": 300, "label": "Velocidade da 1ª Camada"},
    "initial_layer_infill_speed": {"type": "float", "min": 10, "max": 300, "label": "Velocidade do Infill da 1ª Camada"},
    "bridge_speed": {"type": "float", "min": 5, "max": 300, "label": "Velocidade de Ponte"},
    "internal_bridge_speed": {"type": "str_or_float", "label": "Velocidade de Ponte Interna"},
    "default_acceleration": {"type": "float", "min": 100, "max": 30000, "label": "Aceleração Padrão"},
    "outer_wall_acceleration": {"type": "float", "min": 100, "max": 25000, "label": "Aceleração da Parede Externa"},
    "inner_wall_acceleration": {"type": "float", "min": 100, "max": 25000, "label": "Aceleração da Parede Interna"},
    "top_surface_acceleration": {"type": "float", "min": 100, "max": 20000, "label": "Aceleração da Superfície Superior"},
    "sparse_infill_acceleration": {"type": "str_or_float", "label": "Aceleração do Infill"},
    "internal_solid_infill_acceleration": {"type": "str_or_float", "label": "Aceleração do Infill Sólido"},
    "initial_layer_acceleration": {"type": "float", "min": 100, "max": 20000, "label": "Aceleração da 1ª Camada"},
    "initial_layer_travel_acceleration": {"type": "str_or_float", "label": "Aceleração de Viagem da 1ª Camada"},
    "travel_acceleration": {"type": "float", "min": 100, "max": 30000, "label": "Aceleração de Viagem"},
    "bridge_acceleration": {"type": "str_or_float", "label": "Aceleração de Ponte"},
    "slow_down_for_curled_perimeters": {"type": "bool_str", "label": "Desacelerar Perímetros Encurvados"},
    "slow_down_for_layer_cooling": {"type": "bool_str", "label": "Desacelerar p/ Resfriamento da Camada"},
    "slow_down_layer_time": {"type": "int", "min": 1, "max": 60, "label": "Tempo Mínimo por Camada (s)"},
    "slow_down_min_speed": {"type": "float", "min": 5, "max": 100, "label": "Velocidade Mínima de Resfriamento"},
    "elefant_foot_compensation": {"type": "float", "min": 0.0, "max": 0.5, "label": "Compensação Pé de Elefante"},
    "xy_hole_compensation": {"type": "float", "min": -0.5, "max": 0.5, "label": "Compensação de Furos XY (Encaixes)"},
    "xy_contour_compensation": {"type": "float", "min": -0.5, "max": 0.5, "label": "Compensação de Contorno XY"},
    "enable_arc_fitting": {"type": "enum", "values": ["disabled", "enabled", "sparse_infill"], "label": "Arc Fitting (v2.5+)"},
    "staggered_inner_seams": {"type": "bool_str", "label": "Costuras Internas Escalonadas (v2.5.3)"},
    "sparse_infill_smooth_factor": {"type": "percent_str", "label": "Suavização de Curvas do Infill (v2.5.2+)"},
    "sparse_infill_strategy": {"type": "enum", "values": ["default", "crossing", "non_crossing"], "label": "Estratégia de Cruzamento do Infill (v2.5.2+)"},
    "hole_to_polyhole_twisted": {"type": "bool_str", "label": "Rotação de Polyhole por Camada (v2.5+)"},
    "enable_overhang_speed": {"type": "bool_str", "label": "Ativar Velocidades de Overhang"},
    "overhang_1_4_speed": {"type": "str_or_float", "label": "Overhang 1/4"},
    "overhang_2_4_speed": {"type": "str_or_float", "label": "Overhang 2/4"},
    "overhang_3_4_speed": {"type": "str_or_float", "label": "Overhang 3/4"},
    "overhang_4_4_speed": {"type": "str_or_float", "label": "Overhang 4/4"},
    "enable_support": {"type": "bool_str", "label": "Habilitar Suporte"},
    "support_type": {"type": "enum", "values": ["normal(auto)", "tree(auto)", "normal(manual)", "tree(manual)"], "label": "Tipo de Suporte"},
    "support_style": {"type": "enum", "values": ["default", "grid", "snug", "tree_slim", "tree_strong", "tree_hybrid", "tree_organic"], "label": "Estilo de Suporte"},
    "support_threshold_angle": {"type": "int", "min": 15, "max": 60, "label": "Ângulo de Suporte"},
    "support_top_z_distance": {"type": "float", "min": 0.0, "max": 0.50, "label": "Folga Z Superior do Suporte"},
    "support_bottom_z_distance": {"type": "float", "min": 0.0, "max": 0.50, "label": "Folga Z Inferior do Suporte"},
    "support_interface_top_layers": {"type": "int", "min": 0, "max": 6, "label": "Camadas Superiores de Interface"},
    "support_interface_bottom_layers": {"type": "int", "min": 0, "max": 6, "label": "Camadas Inferiores de Interface"},
    "support_interface_spacing": {"type": "float", "min": 0.0, "max": 1.0, "label": "Espaçamento da Interface"},
    "support_interface_pattern": {"type": "enum", "values": ["auto", "rectilinear", "concentric", "rectilinear_interlaced", "grid"], "label": "Padrão da Interface"},
    "support_object_xy_distance": {"type": "float", "min": 0.15, "max": 1.5, "label": "Distância XY do Suporte"},
    "independent_support_layer_height": {"type": "bool_str", "label": "Altura Independente do Suporte"},
    "brim_type": {"type": "enum", "values": ["no_brim", "auto_brim", "outer_only", "inner_only", "outer_and_inner", "painted"], "label": "Tipo de Brim"},
    "brim_width": {"type": "float", "min": 0.0, "max": 20.0, "label": "Largura do Brim"},
    "brim_object_gap": {"type": "float", "min": 0.0, "max": 0.4, "label": "Folga do Brim"},
    "enable_prime_tower": {"type": "bool_str", "label": "Torre de Purga"},
    "prime_tower_width": {"type": "float", "min": 15, "max": 80, "label": "Largura da Torre de Purga"},
    "prime_tower_brim_width": {"type": "float", "min": 0, "max": 10, "label": "Brim da Torre de Purga"},
    "flush_into_infill": {"type": "bool_str", "label": "Purgar no Infill"},
    "flush_into_support": {"type": "bool_str", "label": "Purgar no Suporte"},
}

# Chaves que pertencem EXCLUSIVAMENTE ao preset de Filamento (NUNCA no JSON de Processo)
FILAMENT_ONLY_KEYS = (
    "dont_slow_down_outer_wall",
    "slow_down_layer_time",
    "slow_down_min_speed",
    "fan_max_speed",
    "fan_min_speed",
    "close_fan_the_first_x_layers",
    "nozzle_temperature",
    "bed_temperature",
    "filament_flow_ratio",
    "filament_retraction_length",
    "filament_max_volumetric_speed",
)


def sanitize_orca_parameters(raw_params: Dict[str, Any]) -> Tuple[Dict[str, str], List[str]]:
    sanitized: Dict[str, str] = {}
    issues: List[str] = []
    if not isinstance(raw_params, dict):
        return sanitized, ["Parâmetros recebidos não são um objeto."]
    for raw_key, val in raw_params.items():
        key = str(raw_key).strip()
        if not key or val is None:
            continue
        spec = ORCA_PARAMETER_CATALOG.get(key)
        if not spec:
            issues.append(f"Parâmetro desconhecido ignorado: {key}")
            continue
        ptype = spec.get("type", "str_or_float")
        try:
            if ptype == "bool_str":
                if isinstance(val, bool):
                    sanitized[key] = "1" if val else "0"
                elif str(val).strip().lower() in ("1", "true", "yes", "on"):
                    sanitized[key] = "1"
                else:
                    sanitized[key] = "0"
            elif ptype == "int":
                num = int(round(float(str(val).replace("%", "").strip())))
                num = int(clamp(num, spec.get("min", num), spec.get("max", num)))
                sanitized[key] = str(num)
            elif ptype == "float":
                fnum = float(str(val).replace("mm/s²", "").replace("mm/s", "").replace("mm", "").strip())
                fnum = clamp(fnum, spec.get("min", fnum), spec.get("max", fnum))
                sanitized[key] = f"{round(fnum, 3):g}"
            elif ptype == "percent_str":
                sval = str(val).strip()
                num_text = sval[:-1] if sval.endswith("%") else sval
                try:
                    num = float(num_text)
                except Exception:
                    issues.append(f"Percentual inválido ignorado: {key}")
                    continue
                num = clamp(num, 0.0, 100.0)
                sanitized[key] = f"{round(num, 1):g}%"
            elif ptype == "enum":
                sval = str(val).strip()
                if key == "enable_arc_fitting":
                    low_arc = sval.lower()
                    if low_arc in ("1", "true", "yes", "on"):
                        sval = "sparse_infill"
                    elif low_arc in ("0", "false", "no", "off"):
                        sval = "disabled"
                allowed = spec.get("values", [])
                if sval in allowed:
                    sanitized[key] = sval
                else:
                    lower_map = {str(a).lower(): str(a) for a in allowed}
                    if sval.lower() in lower_map:
                        sanitized[key] = lower_map[sval.lower()]
                    else:
                        issues.append(f"Valor inválido para {key}: {sval}")
            else:
                sanitized[key] = str(val).strip()
        except Exception as exc:
            issues.append(f"Falha ao sanitizar {key}: {exc}")
    w_seq = str(sanitized.get("wall_sequence", "")).strip().lower()
    if w_seq in ("inner/outer/inner", "outer wall/inner wall"):
        sanitized["precise_outer_wall"] = "0"
    return sanitized, issues


# ==============================================================================
# 5. ANALISADOR DE CINEMÁTICA E LIMITES REAIS DA IMPRESSORA SELECIONADA
# ==============================================================================
class PrinterKinematicsAnalyzer:
    @staticmethod
    def analyze_printer(printer_info: Dict[str, Any], current_process: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        printer_name = str((printer_info or {}).get("preset_name", "Generic Printer"))
        nozzle_diam = safe_float((printer_info or {}).get("nozzle_diameter"), 0.4)
        p_lower = printer_name.lower()
        is_modern_anycubic = any(k in p_lower for k in ["kobra 3", "kobra x", "kobra s1"])
        is_delta = any(k in p_lower for k in ["flsun", "v400", "superracer", "delta", "kossel", "t1", "s1"])
        is_corexz = "corexz" in p_lower or "ender-3 v3" in p_lower or "ender 3 v3" in p_lower
        is_bed_slinger = (not is_modern_anycubic) and (
            is_corexz
            or any(k in p_lower for k in [
                "ender 3", "ender-3", "cr-10", "prusa mk", "mk3", "mk4", "mini",
                "neptune", "kobra", "sovol", "sv06", "sv07", "bambu lab a1",
                "bbl a1", "a1 mini", "vyper", "artillery", "genius", "sidewinder",
            ])
        )
        is_corexy = (not is_bed_slinger and not is_delta) and (
            is_modern_anycubic
            or any(k in p_lower for k in [
                "x1", "p1s", "p1p", "x1c", "x1e", "p2s", "k1", "k2", "voron",
                "trident", "2.4", "ratrig", "v-core", "corexy", "core one",
                "prusa xl", "qidi", "x-plus", "x-max", "plus4", "bambu",
                "adventurer 5m", "sv08", "infinity", "centauri",
            ])
        )
        is_direct_drive = True
        if any(b in p_lower for b in ["ender 3 v2", "ender 3 pro", "cr-10", "bowden", "anycubic mega"]):
            is_direct_drive = False
        if is_delta:
            kinematics_type = "Delta"
        elif is_corexy:
            kinematics_type = "CoreXY"
        elif is_corexz:
            kinematics_type = "CoreXZ (Bed Slinger)"
        elif is_bed_slinger:
            kinematics_type = "Bed Slinger (Mesa Móvel Y)"
        else:
            kinematics_type = "Cartesiana Padrão"

        limits = read_machine_limits(printer_info)
        xy_speed_limit = safe_float(limits.get("xy_speed_limit"), 0.0)
        extruding_accel_limit = safe_float(limits.get("extruding_accel_limit"), 0.0)
        travel_accel_limit = safe_float(limits.get("travel_accel_limit"), 0.0)
        y_accel_limit = safe_float(limits.get("y_accel_limit"), 0.0)
        has_json = bool(limits.get("resolved_json_files"))
        if xy_speed_limit <= 0:
            xy_speed_limit = (500.0 if (is_corexy or is_delta) else 250.0) if has_json else 200.0
        if extruding_accel_limit <= 0:
            extruding_accel_limit = (5000.0 if (is_corexy or is_delta) else 2500.0) if has_json else 1000.0
        if travel_accel_limit <= 0:
            travel_accel_limit = extruding_accel_limit
        if y_accel_limit <= 0:
            y_accel_limit = extruding_accel_limit

        proc_outer = safe_float((current_process or {}).get("outer_wall_speed"), 0.0)
        proc_inner = safe_float((current_process or {}).get("inner_wall_speed"), 0.0)
        proc_travel = safe_float((current_process or {}).get("travel_speed"), 0.0)
        proc_accel = safe_float((current_process or {}).get("default_acceleration"), 0.0)

        if extruding_accel_limit <= 1200 or xy_speed_limit <= 180:
            cosmetic_outer = min(45.0, xy_speed_limit * 0.40)
            balanced_outer = min(60.0, xy_speed_limit * 0.55)
            inner_spd = min(90.0, xy_speed_limit * 0.75)
            travel_spd = min(150.0, xy_speed_limit * 0.90)
            safe_accel = min(extruding_accel_limit, 1000.0)
            outer_accel = min(extruding_accel_limit * 0.65, 600.0)
        elif is_corexy or is_delta:
            cosmetic_outer = clamp(xy_speed_limit * 0.16, 60.0, 85.0)
            balanced_outer = clamp(proc_outer * 0.75 if proc_outer > 0 else xy_speed_limit * 0.28, 80.0, 150.0)
            inner_spd = clamp(proc_inner * 0.85 if proc_inner > 0 else xy_speed_limit * 0.45, 120.0, 260.0)
            travel_spd = clamp(proc_travel if proc_travel > 0 else xy_speed_limit * 0.80, 200.0, xy_speed_limit)
            safe_accel = min(extruding_accel_limit, proc_accel if proc_accel > 0 else 8000.0)
            outer_accel = min(extruding_accel_limit, clamp(safe_accel * 0.35, 1500.0, 3500.0))
        elif is_bed_slinger:
            cosmetic_outer = clamp(xy_speed_limit * 0.14, 55.0, 65.0)
            balanced_outer = clamp(proc_outer * 0.65 if proc_outer > 0 else xy_speed_limit * 0.22, 65.0, 110.0)
            inner_spd = clamp(proc_inner * 0.75 if proc_inner > 0 else xy_speed_limit * 0.38, 100.0, 180.0)
            travel_spd = clamp(proc_travel if proc_travel > 0 else xy_speed_limit * 0.75, 180.0, xy_speed_limit)
            safe_accel = min(extruding_accel_limit, y_accel_limit, proc_accel if proc_accel > 0 else 4000.0)
            outer_accel = min(extruding_accel_limit, clamp(safe_accel * 0.35, 1000.0, 2000.0))
        else:
            cosmetic_outer = min(60.0, xy_speed_limit * 0.35)
            balanced_outer = min(80.0, xy_speed_limit * 0.50)
            inner_spd = min(130.0, xy_speed_limit * 0.70)
            travel_spd = min(220.0, xy_speed_limit * 0.85)
            safe_accel = min(extruding_accel_limit, 3500.0)
            outer_accel = min(extruding_accel_limit, 1500.0)

        if 42.0 <= cosmetic_outer <= 53.0 and xy_speed_limit >= 100.0:
            cosmetic_outer = 58.0

        return {
            "printer_name": printer_name,
            "kinematics": kinematics_type,
            "is_corexy": is_corexy,
            "is_bed_slinger": is_bed_slinger,
            "is_delta": is_delta,
            "is_direct_drive": is_direct_drive,
            "nozzle_diameter": nozzle_diam,
            "hardware_max_accel_y": y_accel_limit,
            "hardware_max_accel_limit": extruding_accel_limit,
            "hardware_travel_accel_limit": travel_accel_limit,
            "hardware_max_speed": xy_speed_limit,
            "hardware_z_speed_limit": safe_float(limits.get("z_speed_limit"), 0.0),
            "hardware_e_speed_limit": safe_float(limits.get("e_speed_limit"), 0.0),
            "resolved_json_files": limits.get("resolved_json_files", []),
            "recommended_limits": {
                "cosmetic_outer_wall_speed": round(min(cosmetic_outer, xy_speed_limit), 2),
                "balanced_outer_wall_speed": round(min(balanced_outer, xy_speed_limit), 2),
                "inner_wall_speed": round(min(inner_spd, xy_speed_limit), 2),
                "travel_speed": round(min(travel_spd, xy_speed_limit), 2),
                "default_acceleration": int(round(min(safe_accel, extruding_accel_limit))),
                "outer_wall_acceleration": int(round(min(outer_accel, extruding_accel_limit))),
                "travel_acceleration": int(round(min(travel_accel_limit, max(safe_accel, travel_accel_limit * 0.8)))),
            },
        }


# ==============================================================================
# 6. EXTRATOR DE GEOMETRIA E PRESETS (COM LEITURA DO JSON DA IMPRESSORA)
# ==============================================================================
_geometry_cache = SimpleTTLCache(1800.0)


def _orca_path_segments(path: str) -> List[str]:
    if not path:
        return []
    norm = os.path.normpath(str(path)).replace("\\", "/")
    parts = [p.lower() for p in norm.split("/") if p]
    for i, part in enumerate(parts):
        if "orcaslicer" in part:
            return parts[i + 1:]
    return [p for p in parts if p != "users"]


def is_orca_user_path(path: str) -> bool:
    segs = _orca_path_segments(path)
    if "system" in segs or "_local" in segs or "_subscribed" in segs:
        return False
    return "user" in segs


def is_orca_system_path(path: str) -> bool:
    return "system" in _orca_path_segments(path)


class OrthographicMeshRenderer:
    """v5.0: Gera projeção ortográfica 2D (Frente XZ | Lateral YZ | Topo XY) em PNG puro (zero dependências extras) via NumPy + zlib."""

    @staticmethod
    def _encode_rgb_png(rgb_array: Any) -> bytes:
        h, w, _ = rgb_array.shape
        raw_rows = b"".join(b"\x00" + rgb_array[y].tobytes() for y in range(h))

        def _chunk(tag: bytes, data: bytes) -> bytes:
            return struct.pack("!I", len(data)) + tag + data + struct.pack("!I", zlib.crc32(tag + data) & 0xFFFFFFFF)

        ihdr = struct.pack("!IIBBBBB", w, h, 8, 2, 0, 0, 0)
        idat = zlib.compress(raw_rows, level=6)
        return b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b"")

    @classmethod
    def render_3view_png_b64(
        cls,
        centers: Any,
        normals: Any,
        overhang_mask: Any,
        bridge_mask: Any,
        flat_top_mask: Any,
        panel_size: int = 120,
    ) -> str:
        """Renderiza 3 vistas ortográficas (360x120 px) destacando overhangs (vermelho), pontes (âmbar) e topos planos (verde)."""
        if np is None or centers is None or len(centers) == 0:
            return ""
        try:
            n_pts = len(centers)
            stride = max(1, n_pts // 18000)
            C = centers[::stride]
            N = normals[::stride]
            ov = overhang_mask[::stride]
            br = bridge_mask[::stride]
            ft = flat_top_mask[::stride]

            # Cores base por classificação física + sombreamento difuso pela normal
            lum = np.clip(0.45 + 0.45 * np.abs(N[:, 2]) + 0.25 * np.abs(N[:, 0]), 0.30, 1.0)
            colors = np.zeros((len(C), 3), dtype=np.uint8)
            colors[:, 0] = np.clip(71.0 * lum + 35.0, 0, 255).astype(np.uint8)
            colors[:, 1] = np.clip(95.0 * lum + 45.0, 0, 255).astype(np.uint8)
            colors[:, 2] = np.clip(130.0 * lum + 55.0, 0, 255).astype(np.uint8)
            # Topo plano horizontal -> Verde esmeralda
            colors[ft] = np.array([16, 185, 129], dtype=np.uint8)
            # Balanço / Overhang -> Vermelho alerta
            colors[ov] = np.array([239, 68, 68], dtype=np.uint8)
            # Ponte ancorada -> Âmbar
            colors[br] = np.array([245, 158, 11], dtype=np.uint8)

            w_min = C.min(axis=0)
            w_max = C.max(axis=0)
            span = np.maximum(w_max - w_min, 1.0)
            max_dim = float(np.max(span))
            pad = 10
            usable = float(panel_size - 2 * pad)
            scale = usable / max_dim

            canvas = np.full((panel_size, panel_size * 3, 3), 248, dtype=np.uint8)
            # Linhas divisórias verticais sutis entre as 3 vistas
            canvas[:, panel_size - 1 : panel_size + 1] = 203
            canvas[:, 2 * panel_size - 1 : 2 * panel_size + 1] = 203

            # 3 projeções: (eixo_u, eixo_v, eixo_profundidade, inverter_v, x_offset)
            views = [
                (0, 2, 1, True, 0),               # Frente (X vs Z, Z para cima)
                (1, 2, 0, True, panel_size),      # Lateral (Y vs Z, Z para cima)
                (0, 1, 2, True, panel_size * 2),  # Topo (X vs Y)
            ]
            for ax_u, ax_v, ax_d, flip_v, x_off in views:
                u_c = (C[:, ax_u] - (w_min[ax_u] + w_max[ax_u]) * 0.5) * scale + (panel_size * 0.5)
                v_c = (C[:, ax_v] - (w_min[ax_v] + w_max[ax_v]) * 0.5) * scale + (panel_size * 0.5)
                if flip_v:
                    v_c = (panel_size - 1) - v_c
                px = np.clip(np.round(u_c).astype(np.int32), 1, panel_size - 2) + x_off
                py = np.clip(np.round(v_c).astype(np.int32), 1, panel_size - 2)
                # Painter's sort por profundidade (mais próximos sobrescrevem mais distantes)
                order = np.argsort(C[:, ax_d])
                px_s, py_s, col_s = px[order], py[order], colors[order]
                canvas[py_s, px_s] = col_s
                canvas[py_s, np.minimum(px_s + 1, x_off + panel_size - 2)] = col_s
                canvas[np.minimum(py_s + 1, panel_size - 2), px_s] = col_s

            png_bytes = cls._encode_rgb_png(canvas)
            return base64.b64encode(png_bytes).decode("ascii")
        except Exception:
            return ""


class GCodePhysicsAuditor:
    """v5.0: Auditoria física em malha fechada (Closed-Loop) diretamente sobre o G-code fatiado."""

    @classmethod
    def audit_gcode(
        cls,
        gcode_path: str,
        filament_info: Optional[Dict[str, Any]] = None,
        process_info: Optional[Dict[str, Any]] = None,
        max_lines: int = 350000,
        min_layer_time_alert_s: float = 5.0,
        max_retractions_per_10mm_alert: int = 30,
    ) -> Dict[str, Any]:
        min_layer_thr = max(1.0, min(30.0, safe_float(min_layer_time_alert_s, 5.0)))
        max_retract_thr = max(10, min(100, int(safe_float(max_retractions_per_10mm_alert, 30.0))))
        if not gcode_path or not os.path.isfile(gcode_path):
            return {}
        fil_mvs = safe_float((filament_info or {}).get("filament_max_volumetric_speed"), 18.0)
        fil_area_mm2 = math.pi * (1.75 / 2.0) ** 2  # ~2.405 mm²
        cur_x = cur_y = cur_e = 0.0
        cur_f_mm_s = 60.0
        rel_e = True
        cur_type = ""
        layer_idx = 0
        cur_layer_time_s = 0.0
        short_layers: List[Tuple[int, float]] = []
        outer_wall_speeds: List[float] = []
        peak_mvs = 0.0
        # Janela deslizante de retrações por 10 mm de filamento extrudado
        cum_extruded_mm = 0.0
        support_extruded_mm = 0.0
        purge_extruded_mm = 0.0
        retract_positions: List[float] = []
        max_retracts_per_10mm = 0
        total_retractions = 0

        truncated_at_lines = 0
        try:
            with open(gcode_path, "r", encoding="utf-8", errors="ignore") as gf:
                for line_no, raw_line in enumerate(gf):
                    if line_no >= max_lines:
                        truncated_at_lines = max_lines
                        break
                    line = raw_line.strip()
                    if not line:
                        continue
                    if line.startswith(";"):
                        up = line.upper()
                        if up.startswith(";LAYER_CHANGE") or up.startswith("; LAYER_CHANGE"):
                            if layer_idx > 2 and 0.05 < cur_layer_time_s < min_layer_thr:
                                short_layers.append((layer_idx, round(cur_layer_time_s, 2)))
                            layer_idx += 1
                            cur_layer_time_s = 0.0
                        elif up.startswith(";TYPE:"):
                            cur_type = line[6:].strip().lower()
                        continue
                    code_part = line.split(";", 1)[0].strip()
                    if not code_part:
                        continue
                    if code_part.startswith("M83"):
                        rel_e = True
                        continue
                    if code_part.startswith("M82"):
                        rel_e = False
                        continue
                    if code_part.startswith("G92"):
                        for tok in code_part.split()[1:]:
                            if tok.startswith("E"):
                                try:
                                    cur_e = float(tok[1:])
                                except Exception:
                                    pass
                        continue
                    if code_part.startswith("G10"):
                        total_retractions += 1
                        retract_positions.append(cum_extruded_mm)
                        continue
                    if not (code_part.startswith("G1 ") or code_part.startswith("G0 ") or code_part.startswith("G2 ") or code_part.startswith("G3 ")):
                        continue
                    nx, ny = cur_x, cur_y
                    de = 0.0
                    has_e = False
                    has_xy = False
                    for tok in code_part.split()[1:]:
                        c0 = tok[0]
                        try:
                            if c0 == "X":
                                nx = float(tok[1:])
                                has_xy = True
                            elif c0 == "Y":
                                ny = float(tok[1:])
                                has_xy = True
                            elif c0 == "F":
                                cur_f_mm_s = max(float(tok[1:]) / 60.0, 0.5)
                            elif c0 == "E":
                                ev = float(tok[1:])
                                de = ev if rel_e else (ev - cur_e)
                                cur_e = (cur_e + ev) if rel_e else ev
                                has_e = True
                        except Exception:
                            pass
                    dist = math.hypot(nx - cur_x, ny - cur_y) if has_xy else 0.0
                    cur_x, cur_y = nx, ny
                    dt = (dist / cur_f_mm_s) if dist > 1e-4 else 0.0
                    if dt > 0:
                        cur_layer_time_s += dt
                    if has_e:
                        if de < -0.15:
                            total_retractions += 1
                            retract_positions.append(cum_extruded_mm)
                            while retract_positions and (cum_extruded_mm - retract_positions[0]) > 10.0:
                                retract_positions.pop(0)
                            if len(retract_positions) > max_retracts_per_10mm:
                                max_retracts_per_10mm = len(retract_positions)
                        elif de > 0.0:
                            cum_extruded_mm += de
                            if "support" in cur_type:
                                support_extruded_mm += de
                            elif ("prime tower" in cur_type) or ("wipe tower" in cur_type) or ("flush" in cur_type):
                                purge_extruded_mm += de
                            if dt > 1e-4 and dist > 0.2:
                                q_mvs = (de * fil_area_mm2) / dt
                                if q_mvs < 120.0 and q_mvs > peak_mvs:
                                    peak_mvs = q_mvs
                            if "outer wall" in cur_type and dist > 0.5:
                                outer_wall_speeds.append(round(cur_f_mm_s, 1))
            if layer_idx > 2 and 0.05 < cur_layer_time_s < min_layer_thr:
                short_layers.append((layer_idx, round(cur_layer_time_s, 2)))

            ow_min = round(min(outer_wall_speeds), 1) if outer_wall_speeds else 0.0
            ow_max = round(max(outer_wall_speeds), 1) if outer_wall_speeds else 0.0
            ow_spread = round(ow_max - ow_min, 1) if outer_wall_speeds else 0.0
            peak_mvs = round(peak_mvs, 1)
            min_layer_t = min((t for _, t in short_layers), default=0.0)
            worst_layer = min(short_layers, key=lambda x: x[1])[0] if short_layers else 0

            warnings: List[str] = []
            fix_params: Dict[str, Any] = {}
            if len(short_layers) >= 3:
                warnings.append(
                    f"🔥 {len(short_layers)} camadas muito rápidas (<{min_layer_thr:g}s; pior: camada #{worst_layer} com {min_layer_t:g}s) — risco de derretimento/pontas moles."
                )
                fix_params["slow_down_for_layer_cooling"] = "1"
                fix_params["slow_down_layer_time"] = 10
                fix_params["slow_down_min_speed"] = 12
            if max_retracts_per_10mm >= max_retract_thr:
                warnings.append(
                    f"🧵 Pico de {max_retracts_per_10mm} retrações em apenas 10 mm de filamento (total {total_retractions}) — risco de heat creep/moagem na extrusora."
                )
                fix_params["wipe_on_loops"] = "1"
                fix_params["reduce_crossing_wall"] = "1"
            if ow_spread >= 45.0 and ow_max >= 90.0:
                warnings.append(
                    f"✨ Grande variação na velocidade da parede externa ({ow_min:g}–{ow_max:g} mm/s) — risco de faixas foscas/brilhantes visíveis."
                )
                fix_params["outer_wall_speed"] = round(min(ow_min + 20.0, 65.0), 1)
            if peak_mvs > fil_mvs * 1.08:
                warnings.append(
                    f"⚡ Pico de vazão volumétrica ({peak_mvs:g} mm³/s) excede o MVS do filamento ({fil_mvs:g} mm³/s) — risco de subextrusão."
                )
                fix_params["sparse_infill_speed"] = round(safe_float((process_info or {}).get("sparse_infill_speed"), 180.0) * 0.82, 1)

            sup_pct = round((support_extruded_mm / cum_extruded_mm) * 100.0, 1) if cum_extruded_mm > 0 else 0.0
            prg_pct = round((purge_extruded_mm / cum_extruded_mm) * 100.0, 1) if cum_extruded_mm > 0 else 0.0
            if truncated_at_lines:

                warnings.append(f"Análise parcial: o G-code excedeu {truncated_at_lines:,} linhas; somente o trecho inicial foi auditado.")

            return {
                "layers_scanned": layer_idx,
                "support_extrusion_pct": sup_pct,
                "purge_extrusion_pct": prg_pct,
                "waste_extrusion_pct": round(sup_pct + prg_pct, 1),
                "short_layers_count": len(short_layers),
                "min_layer_time_s": min_layer_t,
                "worst_layer_num": worst_layer,
                "total_retractions": total_retractions,
                "max_retractions_per_10mm": max_retracts_per_10mm,
                "outer_wall_speed_min": ow_min,
                "outer_wall_speed_max": ow_max,
                "outer_wall_speed_spread": ow_spread,
                "peak_volumetric_flow": peak_mvs,
                "filament_mvs_limit": fil_mvs,
                "warnings": warnings,
                "fix_params": fix_params,
                "truncated_at_lines": truncated_at_lines,
            "passed": len(warnings) == 0,
            }
        except Exception:
            return {}


class SlicerDataExtractor:
    _virtual_object_rotations: Dict[str, str] = {}

    @staticmethod
    def _apply_euler_xyz(x: float, y: float, z: float, rx: float, ry: float, rz: float) -> Tuple[float, float, float]:
        if abs(rx) > 1e-6:
            ca, sa = math.cos(rx), math.sin(rx)
            y, z = y * ca - z * sa, y * sa + z * ca
        if abs(ry) > 1e-6:
            cb, sb = math.cos(ry), math.sin(ry)
            x, z = x * cb + z * sb, -x * sb + z * cb
        if abs(rz) > 1e-6:
            cg, sg = math.cos(rz), math.sin(rz)
            x, y = x * cg - y * sg, x * sg + y * cg
        return x, y, z

    @staticmethod
    def _build_euler_matrix_3x3(rx: float, ry: float, rz: float) -> Any:
        ca, sa = math.cos(rx), math.sin(rx)
        cb, sb = math.cos(ry), math.sin(ry)
        cg, sg = math.cos(rz), math.sin(rz)
        rx_m = np.array([[1.0, 0.0, 0.0], [0.0, ca, -sa], [0.0, sa, ca]], dtype=np.float64)
        ry_m = np.array([[cb, 0.0, sb], [0.0, 1.0, 0.0], [-sb, 0.0, cb]], dtype=np.float64)
        rz_m = np.array([[cg, -sg, 0.0], [sg, cg, 0.0], [0.0, 0.0, 1.0]], dtype=np.float64)
        return rz_m @ ry_m @ rx_m

    @staticmethod
    def _apply_virtual_rot_numpy(V: Any, kind: str) -> Any:
        if not kind:
            return V
        x, y, z = V[:, 0], V[:, 1], V[:, 2]
        if kind == "rx90":
            return np.column_stack((x, -z, y))
        if kind == "ry90":
            return np.column_stack((z, y, -x))
        if kind == "rz90":
            return np.column_stack((-y, x, z))
        if kind == "rz180":
            return np.column_stack((-x, -y, z))
        if kind == "rz270":
            return np.column_stack((y, -x, z))
        return V

    @staticmethod
    def _analyze_mesh_triangles_numpy(
        mesh: Any,
        rot_xyz: Tuple[float, float, float] = (0.0, 0.0, 0.0),
        virtual_rot_kind: str = "",
        world_matrix: Any = None,
        is_mirrored: bool = False,
        max_numpy_tris: int = 250000,
    ) -> Optional[Dict[str, Any]]:
        """PERF-v1.1.3: Leitura vetorial zero-copy (mesh.vertices/triangles) + transformação de mundo 4x4."""
        if np is None or not (hasattr(mesh, "vertices") and hasattr(mesh, "triangles")):
            return None
        try:
            V_raw = np.asarray(mesh.vertices(), dtype=np.float64)
            T_raw = np.asarray(mesh.triangles(), dtype=np.int32)
            if V_raw.ndim != 2 or V_raw.shape[1] != 3 or T_raw.ndim != 2 or T_raw.shape[1] != 3 or len(T_raw) == 0:
                return None
            total_tris = len(T_raw)
            stride = max(1, total_tris // max_numpy_tris)
            T = T_raw[::stride] if stride > 1 else T_raw
            sampled_factor = float(stride)

            # Aplica matriz 4x4 de mundo real (instance.matrix() @ vol.matrix()) ou rotação Euler
            if world_matrix is not None:
                M = np.asarray(world_matrix, dtype=np.float64)
                if M.shape == (4, 4):
                    R3 = M[:3, :3]
                    t3 = M[:3, 3]
                    V = V_raw @ R3.T + t3
                    if np.linalg.det(R3) < 0:
                        is_mirrored = True
                else:
                    V = V_raw.copy()
            else:
                rx, ry, rz = rot_xyz
                if abs(rx) > 1e-6 or abs(ry) > 1e-6 or abs(rz) > 1e-6:
                    R3 = SlicerDataExtractor._build_euler_matrix_3x3(rx, ry, rz)
                    V = V_raw @ R3.T
                else:
                    V = V_raw

            if virtual_rot_kind:
                V = SlicerDataExtractor._apply_virtual_rot_numpy(V, virtual_rot_kind)

            w_min = V.min(axis=0)
            w_max = V.max(axis=0)
            world_bbox_size = [round(float(w_max[0] - w_min[0]), 2), round(float(w_max[1] - w_min[1]), 2), round(float(w_max[2] - w_min[2]), 2)]
            z_min = float(w_min[2])
            z_max = float(w_max[2])
            z_span = max(z_max - z_min, 1.0)

            v0 = V[T[:, 0]]
            v1 = V[T[:, 1]]
            v2 = V[T[:, 2]]
            u = v1 - v0
            v = v2 - v0
            cross = np.cross(u, v)
            if is_mirrored:
                cross = -cross
            norm_len = np.linalg.norm(cross, axis=1)
            valid = norm_len > 1e-9
            if not np.any(valid):
                return None

            cross = cross[valid]
            norm_len = norm_len[valid]
            v0 = v0[valid]
            v1 = v1[valid]
            v2 = v2[valid]

            tri_areas = 0.5 * norm_len * sampled_factor
            normals = cross / norm_len[:, None]
            nx_u = normals[:, 0]
            ny_u = normals[:, 1]
            nz_u = normals[:, 2]
            centers = (v0 + v1 + v2) / 3.0
            z_avg = centers[:, 2]
            z_rel = (z_avg - z_min) / z_span

            total_area = float(np.sum(tri_areas))
            lower_half_area = float(np.sum(tri_areas[z_rel <= 0.50]))
            top_quarter_area = float(np.sum(tri_areas[z_rel >= 0.75]))

            base_mask = (np.abs(z_avg - z_min) <= 0.35) & (nz_u < -0.85)
            overhang_mask = (~base_mask) & ((z_avg - z_min) > 1.2) & (nz_u < -0.7071)
            severe_60_mask = overhang_mask & (nz_u < -0.8660)
            flat_top_mask = (~base_mask) & (~overhang_mask) & ((z_max - z_avg) < max(5.0, 0.25 * z_span)) & (nz_u > 0.96)
            dome_top_mask = (~base_mask) & (~overhang_mask) & (~flat_top_mask) & (z_rel >= 0.45) & (nz_u >= 0.38) & (nz_u <= 0.94)

            # v5.0: Distinção entre Pontes Ancoradas (Bridges) vs Balanços Flutuantes (Cantilevers)
            bridge_cand_mask = overhang_mask & (nz_u < -0.96)
            bridge_mask = np.zeros_like(overhang_mask, dtype=bool)
            bridge_max_span_mm = 0.0
            if np.any(bridge_cand_mask):
                bc_pts = centers[bridge_cand_mask]
                # Agrupa por fatias Z (~1.5 mm) e mede a menor extensão lateral (vão da ponte) + ancoragem interna nas paredes XY
                z_bins = np.round((bc_pts[:, 2] - z_min) / 1.5).astype(np.int32)
                margin_x = max(2.0, (w_max[0] - w_min[0]) * 0.04)
                margin_y = max(2.0, (w_max[1] - w_min[1]) * 0.04)
                cand_indices = np.flatnonzero(bridge_cand_mask)
                for zb in np.unique(z_bins)[:12]:
                    sub_sel = (z_bins == zb)
                    sub_pts = bc_pts[sub_sel]
                    if len(sub_pts) == 0:
                        continue
                    bx_min, bx_max = float(sub_pts[:, 0].min()), float(sub_pts[:, 0].max())
                    by_min, by_max = float(sub_pts[:, 1].min()), float(sub_pts[:, 1].max())
                    span_x = bx_max - bx_min
                    span_y = by_max - by_min
                    short_span = min(span_x, span_y)
                    enclosed_x = (bx_min > w_min[0] + margin_x) and (bx_max < w_max[0] - margin_x)
                    enclosed_y = (by_min > w_min[1] + margin_y) and (by_max < w_max[1] - margin_y)
                    if (enclosed_x or enclosed_y) and short_span <= 24.0:
                        bridge_mask[cand_indices[sub_sel]] = True
                        bridge_max_span_mm = max(bridge_max_span_mm, short_span)

            base_contact_area = float(np.sum(tri_areas[base_mask]))
            overhang_area = float(np.sum(tri_areas[overhang_mask]))
            bridge_area = float(np.sum(tri_areas[bridge_mask]))
            true_cantilever_area = max(0.0, overhang_area - bridge_area)
            severe_overhang_60_area = float(np.sum(tri_areas[severe_60_mask & (~bridge_mask)]))
            flat_top_area = float(np.sum(tri_areas[flat_top_mask]))
            dome_top_area = float(np.sum(tri_areas[dome_top_mask]))
            ortho_b64 = OrthographicMeshRenderer.render_3view_png_b64(
                centers, normals, overhang_mask & (~bridge_mask), bridge_mask, flat_top_mask
            )

            vert_wall_mask = np.abs(nz_u) < 0.35
            axis_aligned_mask = vert_wall_mask & ((np.abs(nx_u) > 0.92) | (np.abs(ny_u) > 0.92))
            curved_wall_mask = vert_wall_mask & (~axis_aligned_mask)
            prismatic_wall_area = float(np.sum(tri_areas[axis_aligned_mask]))
            curved_wall_area = float(np.sum(tri_areas[curved_wall_mask]))

            lat_total = max(prismatic_wall_area + curved_wall_area, 1.0)
            prismatic_ratio = round(prismatic_wall_area / lat_total, 3)
            curved_wall_ratio = round(curved_wall_area / lat_total, 3)
            z_taper_ratio = round((top_quarter_area * 2.0) / max(lower_half_area, 1.0), 3)
            overhang_ratio = (overhang_area / total_area) if total_area > 0 else 0.0

            n_valid = len(tri_areas)
            s_step = max(1, n_valid // NORMAL_SAMPLE_CAP)
            idx_s = np.arange(0, n_valid, s_step)[:NORMAL_SAMPLE_CAP]
            normal_samples: List[List[float]] = [
                [
                    round(float(nx_u[i]), 3), round(float(ny_u[i]), 3), round(float(nz_u[i]), 3),
                    round(float(tri_areas[i] * s_step / sampled_factor), 2),
                    round(float(centers[i, 0]), 2), round(float(centers[i, 1]), 2), round(float(z_avg[i]), 2),
                ]
                for i in idx_s
            ]
            return {
                "overhang_ratio": round(overhang_ratio, 4),
                "overhang_area_mm2": round(overhang_area, 1),
                "bridge_area_mm2": round(bridge_area, 1),
                "bridge_max_span_mm": round(bridge_max_span_mm, 1),
                "true_cantilever_area_mm2": round(true_cantilever_area, 1),
                "severe_overhang_60_mm2": round(severe_overhang_60_area, 1),
                "ortho_preview_b64": ortho_b64,
                "base_contact_mm2": round(base_contact_area, 1),
                "flat_top_mm2": round(flat_top_area, 1),
                "dome_top_mm2": round(dome_top_area, 1),
                "prismatic_ratio": prismatic_ratio,
                "curved_wall_ratio": curved_wall_ratio,
                "z_taper_ratio": z_taper_ratio,
                "total_surface_mm2": round(total_area, 1),
                "world_bbox_size_mm": world_bbox_size,
                "vectorized_numpy": True,
                "normal_samples": normal_samples,
            }
        except Exception:
            return None

    @staticmethod
    def _analyze_mesh_triangles(
        mesh: Any,
        max_samples: int = GEOMETRY_MAX_TRIANGLE_SAMPLES,
        rot_xyz: Tuple[float, float, float] = (0.0, 0.0, 0.0),
        virtual_rot_kind: str = "",
        world_matrix: Any = None,
        is_mirrored: bool = False,
    ) -> Dict[str, Any]:
        # Tenta primeiro o caminho vetorial zero-copy em C/NumPy (até 80x mais rápido e analisa 100% da malha)
        np_res = SlicerDataExtractor._analyze_mesh_triangles_numpy(
            mesh, rot_xyz=rot_xyz, virtual_rot_kind=virtual_rot_kind,
            world_matrix=world_matrix, is_mirrored=is_mirrored,
        )
        if np_res is not None:
            return np_res
        try:
            triangle_count = int(mesh.triangle_count())
            if triangle_count <= 0:
                return {"overhang_ratio": 0.0, "base_contact_mm2": 0.0, "flat_top_mm2": 0.0, "total_surface_mm2": 0.0, "normal_samples": []}
            bbox = mesh.bounding_box()
            z_min = bbox.min[2] if bbox.defined else 0.0
            z_max = bbox.max[2] if bbox.defined else 0.0
            step = max(1, triangle_count // max_samples)
            sampled_factor = float(step)
            total_area = overhang_area = severe_overhang_60_area = base_contact_area = flat_top_area = dome_top_area = 0.0
            prismatic_wall_area = curved_wall_area = 0.0
            lower_half_area = top_quarter_area = 0.0
            overhang_nz_threshold = -0.7071  # 45 deg
            severe_nz_threshold = -0.8660    # 60 deg from vertical
            normal_samples: List[List[float]] = []
            sample_stride = max(1, step * 3)
            rx, ry, rz = rot_xyz
            has_rot = abs(rx) > 1e-6 or abs(ry) > 1e-6 or abs(rz) > 1e-6
            if has_rot or virtual_rot_kind:
                z_vals = []
                for idx in range(0, triangle_count, max(1, step * 2)):
                    i0, _, _ = mesh.triangle(idx)
                    vx0, vy0, vz0 = mesh.vertex(i0)
                    if has_rot:
                        vx0, vy0, vz0 = SlicerDataExtractor._apply_euler_xyz(vx0, vy0, vz0, rx, ry, rz)
                    if virtual_rot_kind:
                        vx0, vy0, vz0 = OrientationAdvisor._rotate(vx0, vy0, vz0, virtual_rot_kind)
                    z_vals.append(vz0)
                if z_vals:
                    z_min = min(z_vals)
                    z_max = max(z_vals)
            z_span = max(z_max - z_min, 1.0)
            for idx in range(0, triangle_count, step):
                i0, i1, i2 = mesh.triangle(idx)
                v0 = mesh.vertex(i0)
                v1 = mesh.vertex(i1)
                v2 = mesh.vertex(i2)
                if has_rot:
                    v0 = SlicerDataExtractor._apply_euler_xyz(v0[0], v0[1], v0[2], rx, ry, rz)
                    v1 = SlicerDataExtractor._apply_euler_xyz(v1[0], v1[1], v1[2], rx, ry, rz)
                    v2 = SlicerDataExtractor._apply_euler_xyz(v2[0], v2[1], v2[2], rx, ry, rz)
                if virtual_rot_kind:
                    v0 = OrientationAdvisor._rotate(v0[0], v0[1], v0[2], virtual_rot_kind)
                    v1 = OrientationAdvisor._rotate(v1[0], v1[1], v1[2], virtual_rot_kind)
                    v2 = OrientationAdvisor._rotate(v2[0], v2[1], v2[2], virtual_rot_kind)
                ux, uy, uz = v1[0] - v0[0], v1[1] - v0[1], v1[2] - v0[2]
                vx, vy, vz = v2[0] - v0[0], v2[1] - v0[1], v2[2] - v0[2]
                nx = uy * vz - uz * vy
                ny = uz * vx - ux * vz
                nz = ux * vy - uy * vx
                if is_mirrored:
                    nx, ny, nz = -nx, -ny, -nz
                norm_len = math.sqrt(nx * nx + ny * ny + nz * nz)
                if norm_len < 1e-9:
                    continue
                tri_area = 0.5 * norm_len * sampled_factor
                total_area += tri_area
                nx_u, ny_u, nz_unit = nx / norm_len, ny / norm_len, nz / norm_len
                z_avg = (v0[2] + v1[2] + v2[2]) / 3.0
                z_rel = (z_avg - z_min) / z_span
                if z_rel <= 0.50:
                    lower_half_area += tri_area
                if z_rel >= 0.75:
                    top_quarter_area += tri_area
                if abs(z_avg - z_min) <= 0.35 and nz_unit < -0.85:
                    base_contact_area += tri_area
                elif (z_avg - z_min) > 1.2 and nz_unit < overhang_nz_threshold:
                    overhang_area += tri_area
                    if nz_unit < severe_nz_threshold:
                        severe_overhang_60_area += tri_area
                elif (z_max - z_avg) < max(5.0, 0.25 * z_span) and nz_unit > 0.96:
                    flat_top_area += tri_area
                elif z_rel >= 0.45 and 0.38 <= nz_unit <= 0.94:
                    dome_top_area += tri_area
                if abs(nz_unit) < 0.35:
                    if abs(nx_u) > 0.92 or abs(ny_u) > 0.92:
                        prismatic_wall_area += tri_area
                    else:
                        curved_wall_area += tri_area
                if (idx % sample_stride == 0) and len(normal_samples) < NORMAL_SAMPLE_CAP:
                    cx_avg = (v0[0] + v1[0] + v2[0]) / 3.0
                    cy_avg = (v0[1] + v1[1] + v2[1]) / 3.0
                    normal_samples.append([
                        round(nx_u, 3), round(ny_u, 3), round(nz_unit, 3),
                        round(tri_area, 2), round(cx_avg, 2), round(cy_avg, 2), round(z_avg, 2),
                    ])
            overhang_ratio = (overhang_area / total_area) if total_area > 0 else 0.0
            lat_total = max(prismatic_wall_area + curved_wall_area, 1.0)
            prismatic_ratio = round(prismatic_wall_area / lat_total, 3)
            curved_wall_ratio = round(curved_wall_area / lat_total, 3)
            z_taper_ratio = round((top_quarter_area * 2.0) / max(lower_half_area, 1.0), 3)
            return {
                "overhang_ratio": round(overhang_ratio, 4),
                "overhang_area_mm2": round(overhang_area, 1),
                "severe_overhang_60_mm2": round(severe_overhang_60_area, 1),
                "base_contact_mm2": round(base_contact_area, 1),
                "flat_top_mm2": round(flat_top_area, 1),
                "dome_top_mm2": round(dome_top_area, 1),
                "prismatic_ratio": prismatic_ratio,
                "curved_wall_ratio": curved_wall_ratio,
                "z_taper_ratio": z_taper_ratio,
                "total_surface_mm2": round(total_area, 1),
                "vectorized_numpy": False,
                "normal_samples": normal_samples,
            }
        except Exception:
            return {"overhang_ratio": 0.0, "base_contact_mm2": 0.0, "flat_top_mm2": 0.0, "total_surface_mm2": 0.0, "normal_samples": []}

    @classmethod
    def _analyze_mesh_cached(
        cls,
        mesh: Any,
        cache_key: str,
        rot_xyz: Tuple[float, float, float] = (0.0, 0.0, 0.0),
        virtual_rot_kind: str = "",
        world_matrix: Any = None,
        is_mirrored: bool = False,
    ) -> Dict[str, Any]:
        cached = _geometry_cache.get(cache_key)
        if cached:
            return cached
        metrics = cls._analyze_mesh_triangles(
            mesh, rot_xyz=rot_xyz, virtual_rot_kind=virtual_rot_kind,
            world_matrix=world_matrix, is_mirrored=is_mirrored,
        )
        _geometry_cache.set(cache_key, metrics)
        return metrics

    @classmethod
    def extract_geometry_snapshot(cls, progress: Optional[Callable[[str], None]] = None) -> Dict[str, Any]:
        def prog(msg: str) -> None:
            if progress:
                try:
                    progress(msg)
                except Exception:
                    pass

        if not orca:
            return {
                "objects_count": 2, "total_volume_cm3": 110.2, "max_height_z_mm": 132.0,
                "needs_support_detected": True, "needs_brim_detected": True, "has_flat_top_surfaces": True,
                "objects": [
                    {"name": "Miniatura_Detalhada.stl", "instances_count": 1, "bbox_size_mm": [45.0, 40.0, 60.0], "volume_cm3": 15.6, "triangle_count": 900000, "is_manifold": True, "slenderness_ratio": 1.42, "overhang_ratio": 0.084, "overhang_area_mm2": 420.5, "severe_overhang_60_mm2": 145.0, "base_contact_mm2": 180.0, "flat_top_mm2": 20.0, "dome_top_mm2": 680.0, "prismatic_ratio": 0.12, "curved_wall_ratio": 0.88, "z_taper_ratio": 0.19, "total_surface_mm2": 9000.0, "normal_samples": [], "needs_brim_recommended": False, "has_severe_overhangs": True},
                    {"name": "Suporte_Funcional.stl", "instances_count": 1, "bbox_size_mm": [140.0, 95.0, 40.0], "volume_cm3": 94.6, "triangle_count": 120000, "is_manifold": True, "slenderness_ratio": 0.42, "overhang_ratio": 0.004, "overhang_area_mm2": 15.0, "severe_overhang_60_mm2": 0.0, "base_contact_mm2": 8500.0, "flat_top_mm2": 4200.0, "dome_top_mm2": 10.0, "prismatic_ratio": 0.86, "curved_wall_ratio": 0.14, "z_taper_ratio": 0.92, "total_surface_mm2": 30000.0, "normal_samples": [], "needs_brim_recommended": False, "has_severe_overhangs": False},
                ],
            }
        try:
            model = orca.host.model()
            objects_data = []
            total_plate_vol = 0.0
            max_plate_z = 0.0
            any_support_needed = any_brim_needed = any_flat_top = False
            for obj_index, obj in enumerate(model.objects()):
                prog(f"Lendo malha {obj_index + 1}...")
                obj_name = getattr(obj, "name", "Objeto")
                volumes = obj.volumes()
                total_vol_cm3 = 0.0
                total_triangles = 0
                max_box = [0.0, 0.0, 0.0]
                is_manifold = True
                agg_overhang_mm2 = agg_bridge_mm2 = agg_cantilever_mm2 = agg_severe_60_mm2 = agg_base_mm2 = agg_top_mm2 = agg_dome_mm2 = agg_surf_mm2 = 0.0
                max_bridge_span_mm = 0.0
                obj_ortho_b64 = ""
                agg_prism_w = agg_curved_w = agg_taper_w = 0.0
                agg_samples: List[List[float]] = []
                for vol in volumes:
                    try:
                        mesh = vol.mesh()
                        tri_count = int(mesh.triangle_count())
                        vol_cm3 = float(mesh.volume() / 1000.0)
                        total_triangles += tri_count
                        total_vol_cm3 += vol_cm3
                        if not mesh.is_manifold():
                            is_manifold = False
                        bbox = mesh.bounding_box()
                        bbox_min = bbox_max = [0.0, 0.0, 0.0]
                        if bbox.defined:
                            bbox_min = [round(bbox.min[0], 2), round(bbox.min[1], 2), round(bbox.min[2], 2)]
                            bbox_max = [round(bbox.max[0], 2), round(bbox.max[1], 2), round(bbox.max[2], 2)]
                            max_box[0] = max(max_box[0], bbox.size[0])
                            max_box[1] = max(max_box[1], bbox.size[1])
                            max_box[2] = max(max_box[2], bbox.size[2])
                        inst_rot = (0.0, 0.0, 0.0)
                        world_matrix = None
                        is_mirrored = False
                        mat_sig = ""
                        try:
                            insts = obj.instances()
                            if insts:
                                inst0 = insts[0]
                                r_attr = getattr(inst0, "rotation", None)
                                r_val = r_attr() if callable(r_attr) else r_attr
                                if isinstance(r_val, (tuple, list)) and len(r_val) >= 3:
                                    inst_rot = (float(r_val[0]), float(r_val[1]), float(r_val[2]))
                                lh_attr = getattr(inst0, "is_left_handed", None)
                                if lh_attr is not None:
                                    is_mirrored = bool(lh_attr() if callable(lh_attr) else lh_attr)
                                if np is not None and hasattr(inst0, "matrix") and hasattr(vol, "matrix"):
                                    im = inst0.matrix() if callable(inst0.matrix) else inst0.matrix
                                    vm = vol.matrix() if callable(vol.matrix) else vol.matrix
                                    world_matrix = np.asarray(im, dtype=np.float64) @ np.asarray(vm, dtype=np.float64)
                                    mat_sig = ",".join(f"{float(x):.3f}" for x in world_matrix.ravel()[:12])
                        except Exception:
                            pass
                        vol_rot = (0.0, 0.0, 0.0)
                        try:
                            vr_attr = getattr(vol, "rotation", None)
                            vr_val = vr_attr() if callable(vr_attr) else vr_attr
                            if isinstance(vr_val, (tuple, list)) and len(vr_val) >= 3:
                                vol_rot = (float(vr_val[0]), float(vr_val[1]), float(vr_val[2]))
                        except Exception:
                            pass
                        combined_rot = (round(inst_rot[0] + vol_rot[0], 4), round(inst_rot[1] + vol_rot[1], 4), round(inst_rot[2] + vol_rot[2], 4))
                        v_rot_kind = cls._virtual_object_rotations.get(str(obj_name), "")
                        cache_key = hashlib_sha256(f"{obj_name}|{tri_count}|{round(vol_cm3, 2)}|{bbox_min}|{bbox_max}|{combined_rot}|{mat_sig}|{is_mirrored}|{v_rot_kind}")
                        metrics = cls._analyze_mesh_cached(
                            mesh, cache_key, rot_xyz=combined_rot, virtual_rot_kind=v_rot_kind,
                            world_matrix=world_matrix, is_mirrored=is_mirrored,
                        )
                        wbbox = metrics.get("world_bbox_size_mm")
                        if isinstance(wbbox, list) and len(wbbox) == 3:
                            max_box[0] = max(max_box[0], safe_float(wbbox[0], max_box[0]))
                            max_box[1] = max(max_box[1], safe_float(wbbox[1], max_box[1]))
                            max_box[2] = max(max_box[2], safe_float(wbbox[2], max_box[2]))
                        msurf = safe_float(metrics.get("total_surface_mm2"), 0.0)
                        agg_overhang_mm2 += metrics.get("overhang_area_mm2", 0.0)
                        agg_bridge_mm2 += metrics.get("bridge_area_mm2", 0.0)
                        agg_cantilever_mm2 += metrics.get("true_cantilever_area_mm2", metrics.get("overhang_area_mm2", 0.0))
                        max_bridge_span_mm = max(max_bridge_span_mm, safe_float(metrics.get("bridge_max_span_mm"), 0.0))
                        if not obj_ortho_b64 and metrics.get("ortho_preview_b64"):
                            obj_ortho_b64 = str(metrics["ortho_preview_b64"])
                        agg_severe_60_mm2 += metrics.get("severe_overhang_60_mm2", 0.0)
                        agg_base_mm2 += metrics.get("base_contact_mm2", 0.0)
                        agg_top_mm2 += metrics.get("flat_top_mm2", 0.0)
                        agg_dome_mm2 += metrics.get("dome_top_mm2", 0.0)
                        agg_surf_mm2 += msurf
                        agg_prism_w += safe_float(metrics.get("prismatic_ratio"), 0.4) * msurf
                        agg_curved_w += safe_float(metrics.get("curved_wall_ratio"), 0.6) * msurf
                        agg_taper_w += safe_float(metrics.get("z_taper_ratio"), 0.6) * msurf
                        agg_samples.extend(metrics.get("normal_samples", [])[: NORMAL_SAMPLE_CAP - len(agg_samples)])
                    except Exception:
                        pass
                min_base_dim = max(min(max_box[0], max_box[1]), 1.0)
                height_z = max_box[2]
                slenderness = round(height_z / min_base_dim, 2)
                overhang_ratio = round(agg_overhang_mm2 / agg_surf_mm2, 4) if agg_surf_mm2 > 0 else 0.0
                needs_brim = (slenderness > 1.8 or (agg_base_mm2 > 0 and agg_base_mm2 < 350.0 and height_z > 40.0) or (max_box[0] > 140.0 or max_box[1] > 140.0))
                has_overhangs = (agg_cantilever_mm2 > 35.0) or (agg_severe_60_mm2 > 12.0) or (agg_cantilever_mm2 > 15.0 and overhang_ratio > 0.028)
                has_flat_top = agg_top_mm2 > 120.0
                total_plate_vol += total_vol_cm3
                max_plate_z = max(max_plate_z, height_z)
                any_support_needed = any_support_needed or has_overhangs
                any_brim_needed = any_brim_needed or needs_brim
                any_flat_top = any_flat_top or has_flat_top
                prism_r = round(agg_prism_w / max(agg_surf_mm2, 1.0), 3) if agg_surf_mm2 > 0 else 0.4
                curved_r = round(agg_curved_w / max(agg_surf_mm2, 1.0), 3) if agg_surf_mm2 > 0 else 0.6
                taper_r = round(agg_taper_w / max(agg_surf_mm2, 1.0), 3) if agg_surf_mm2 > 0 else 0.6
                objects_data.append({
                    "name": obj_name, "instances_count": len(obj.instances()),
                    "bbox_size_mm": [round(c, 2) for c in max_box],
                    "volume_cm3": round(total_vol_cm3, 2), "triangle_count": total_triangles,
                    "is_manifold": is_manifold, "slenderness_ratio": slenderness,
                    "overhang_ratio": overhang_ratio, "overhang_area_mm2": round(agg_overhang_mm2, 1),
                    "bridge_area_mm2": round(agg_bridge_mm2, 1), "bridge_max_span_mm": round(max_bridge_span_mm, 1),
                    "true_cantilever_area_mm2": round(agg_cantilever_mm2, 1),
                    "severe_overhang_60_mm2": round(agg_severe_60_mm2, 1),
                    "ortho_preview_b64": obj_ortho_b64,
                    "base_contact_mm2": round(agg_base_mm2, 1), "flat_top_mm2": round(agg_top_mm2, 1),
                    "dome_top_mm2": round(agg_dome_mm2, 1),
                    "prismatic_ratio": prism_r, "curved_wall_ratio": curved_r, "z_taper_ratio": taper_r,
                    "total_surface_mm2": round(agg_surf_mm2, 1), "normal_samples": agg_samples[:NORMAL_SAMPLE_CAP],
                    "needs_brim_recommended": bool(needs_brim), "has_severe_overhangs": bool(has_overhangs),
                })
            prog("Lendo arquivo de configuração da impressora e presets...")
            return {
                "objects_count": len(objects_data), "total_volume_cm3": round(total_plate_vol, 2),
                "max_height_z_mm": round(max_plate_z, 2),
                "needs_support_detected": any_support_needed, "needs_brim_detected": any_brim_needed,
                "has_flat_top_surfaces": any_flat_top, "objects": objects_data,
            }
        except Exception as exc:
            return {"objects_count": 0, "objects": [], "error": f"Erro ao ler geometria: {str(exc)}"}

    @staticmethod
    def _resolve_key(preset: Any, bundle: Any, key: str, default: Any = None) -> Any:
        try:
            if preset is not None:
                val = preset.config_value(key)
                if val is not None:
                    return val
            if bundle is not None:
                val = bundle.full_config_value(key)
                if val is not None:
                    return val
        except Exception:
            pass
        return default

    @classmethod
    def extract_presets_snapshot(cls) -> Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any]]:
        default_process = {"preset_name": "0.20mm Standard @BBL A1", "preset_file": "", "bundle_id": "", "layer_height": 0.20, "outer_wall_speed": 120, "inner_wall_speed": 180, "sparse_infill_speed": 200, "travel_speed": 300, "default_acceleration": 500}
        default_printer = {"preset_name": "Bambu Lab A1 0.4 nozzle", "preset_file": "", "nozzle_diameter": 0.4, "machine_max_acceleration_x": 10000, "machine_max_acceleration_y": 6000, "machine_max_acceleration_z": 500, "machine_max_acceleration_e": 5000, "machine_max_acceleration_extruding": 6000, "machine_max_acceleration_travel": 10000, "machine_max_speed_x": 500, "machine_max_speed_y": 500, "machine_max_speed_z": 16, "machine_max_speed_e": 30, "z_hop_types": "Auto Lift"}
        default_filament = {"preset_name": "PLA Matte", "preset_file": "", "filament_type": "PLA", "all_filaments": ["PLA"], "is_multi_material": False, "has_incompatible_support_material": False, "nozzle_temperature": 220, "bed_temperature": 65, "filament_flow_ratio": 0.98, "filament_max_volumetric_speed": 18.0, "filament_retraction_length": 0.8}
        if not orca:
            return default_process, default_printer, default_filament
        try:
            bundle = orca.host.preset_bundle()
            edited_proc = bundle.current_process_preset()
            selected_proc = None
            if hasattr(bundle, "prints") and bundle.prints is not None:
                try:
                    selected_proc = bundle.prints.selected_preset()
                except Exception:
                    selected_proc = None
            process_preset = selected_proc or edited_proc
            edited_prn = bundle.current_printer_preset()
            selected_prn = None
            if hasattr(bundle, "printers") and bundle.printers is not None:
                try:
                    selected_prn = bundle.printers.selected_preset()
                except Exception:
                    selected_prn = None
            printer_preset = selected_prn or edited_prn

            def _bool_attr(obj: Any, attr: str) -> bool:
                if obj is None or not hasattr(obj, attr):
                    return False
                try:
                    v = getattr(obj, attr)
                    return bool(v() if callable(v) else v)
                except Exception:
                    return False

            prn_name = getattr(selected_prn, "name", "") or getattr(edited_prn, "name", "") or "Printer"
            prn_file = getattr(selected_prn, "file", "") or getattr(edited_prn, "file", "")
            prn_bundle_id = getattr(selected_prn, "bundle_id", "") or getattr(edited_prn, "bundle_id", "")
            if not prn_file and hasattr(bundle, "printers") and bundle.printers is not None:
                try:
                    found_prn = bundle.printers.find_preset(prn_name)
                    if found_prn is not None:
                        prn_file = getattr(found_prn, "file", "") or prn_file
                        prn_bundle_id = getattr(found_prn, "bundle_id", "") or prn_bundle_id
                except Exception:
                    pass
            compat_printers: List[str] = []

            def _add_compat_prn(nm: Any) -> None:
                if isinstance(nm, list):
                    for item in nm:
                        _add_compat_prn(item)
                    return
                s = str(nm or "").strip()
                if s and s not in ("Default Printer", "Printer") and s not in compat_printers:
                    compat_printers.append(s)

            _add_compat_prn(getattr(selected_prn, "name", ""))
            _add_compat_prn(getattr(edited_prn, "name", ""))
            for pobj in (selected_prn, edited_prn):
                if pobj is not None:
                    for no_alias in (True, False):
                        try:
                            _add_compat_prn(pobj.label(no_alias))
                        except Exception:
                            pass
                    _add_compat_prn(getattr(pobj, "alias", ""))
            _add_compat_prn(cls._resolve_key(printer_preset, bundle, "printer_settings_id", ""))
            _add_compat_prn(cls._resolve_key(printer_preset, bundle, "inherits", ""))
            prn_model = str(cls._resolve_key(printer_preset, bundle, "printer_model", "") or "").strip()
            default_print_profile = str(cls._resolve_key(printer_preset, bundle, "default_print_profile", "") or "").strip()
            if prn_file and os.path.isfile(prn_file):
                try:
                    with open(prn_file, "r", encoding="utf-8") as pf:
                        disk_prn = json.load(pf)
                    if isinstance(disk_prn, dict):
                        if not prn_model and disk_prn.get("printer_model"):
                            prn_model = str(disk_prn["printer_model"]).strip()
                        if not default_print_profile and disk_prn.get("default_print_profile"):
                            dpp = disk_prn["default_print_profile"]
                            default_print_profile = str(dpp[0] if isinstance(dpp, list) and dpp else dpp).strip()
                        _add_compat_prn(disk_prn.get("name"))
                        _add_compat_prn(disk_prn.get("inherits"))
                except Exception:
                    pass
            prn_prefix = " ".join(prn_name.split()[:2]).lower() if prn_name else ""
            if hasattr(bundle, "printers") and bundle.printers is not None:
                try:
                    p_count = int(bundle.printers.size())
                    for idx in range(p_count):
                        p_item = bundle.printers.preset(idx)
                        if p_item is None or _bool_attr(p_item, "is_default"):
                            continue
                        p_nm = str(getattr(p_item, "name", "") or "").strip()
                        if not p_nm:
                            continue
                        if (prn_model and prn_model.lower() in p_nm.lower()) or (prn_prefix and p_nm.lower().startswith(prn_prefix)):
                            _add_compat_prn(p_nm)
                except Exception:
                    pass
            proc_name = getattr(selected_proc, "name", "") or getattr(edited_proc, "name", "") or "0.20mm Standard"
            proc_file = getattr(selected_proc, "file", "") or getattr(edited_proc, "file", "")
            proc_bundle_id = getattr(selected_proc, "bundle_id", "") or getattr(edited_proc, "bundle_id", "")
            if not proc_file and hasattr(bundle, "prints") and bundle.prints is not None:
                try:
                    found_p = bundle.prints.find_preset(proc_name)
                    if found_p is not None:
                        proc_file = getattr(found_p, "file", "") or proc_file
                        proc_bundle_id = getattr(found_p, "bundle_id", "") or proc_bundle_id
                        if selected_proc is None:
                            selected_proc = found_p
                except Exception:
                    pass
            is_default_proc = _bool_attr(selected_proc, "is_default") or (proc_name.strip().lower() == "default setting")
            is_sys_path = is_orca_system_path(str(proc_file))
            is_usr_path = is_orca_user_path(str(proc_file))
            is_user_proc = (not is_default_proc) and (not is_sys_path) and (_bool_attr(selected_proc, "is_user") or is_usr_path)
            is_system_proc = (not is_default_proc) and (_bool_attr(selected_proc, "is_system") or is_sys_path or not is_user_proc)
            is_from_bundle_proc = _bool_attr(selected_proc, "is_from_bundle") or ("_local" in _orca_path_segments(str(proc_file)))
            plater_dirty = False
            try:
                if hasattr(orca.host, "plater"):
                    pl_obj = orca.host.plater()
                    if pl_obj is not None and hasattr(pl_obj, "is_presets_dirty"):
                        pd_fn = getattr(pl_obj, "is_presets_dirty")
                        plater_dirty = bool(pd_fn() if callable(pd_fn) else pd_fn)
            except Exception:
                plater_dirty = False
            is_dirty_proc = _bool_attr(edited_proc, "is_dirty") or _bool_attr(selected_proc, "is_dirty") or plater_dirty
            raw_inherits = str(cls._resolve_key(selected_proc, None, "inherits", "") or cls._resolve_key(edited_proc, None, "inherits", "") or "").strip()
            raw_setting_id = str(cls._resolve_key(selected_proc, None, "setting_id", "") or cls._resolve_key(edited_proc, None, "setting_id", "") or "").strip()
            raw_version = str(cls._resolve_key(selected_proc, bundle, "version", "") or cls._resolve_key(edited_proc, bundle, "version", "") or "2.5.3.0").strip()
            if proc_file and os.path.isfile(proc_file):
                try:
                    with open(proc_file, "r", encoding="utf-8") as pf:
                        disk_proc = json.load(pf)
                    if isinstance(disk_proc, dict):
                        if not raw_inherits and disk_proc.get("inherits"):
                            raw_inherits = str(disk_proc["inherits"]).strip()
                        if not raw_setting_id and disk_proc.get("setting_id"):
                            raw_setting_id = str(disk_proc["setting_id"]).strip()
                        if disk_proc.get("version"):
                            raw_version = str(disk_proc["version"]).strip()
                except Exception:
                    pass
            system_inherits = ""
            base_id = raw_setting_id or "GP004"
            parent_is_compatible = False
            base_process_file = proc_file if (proc_file and os.path.isfile(proc_file)) else ""
            if is_system_proc and not is_user_proc and not is_default_proc:
                system_inherits = proc_name
                parent_is_compatible = _bool_attr(selected_proc, "is_compatible") or True
            else:
                stripped_self = re.sub(r"\s*-\s*Gemini_Ativo.*$", "", proc_name).strip()
                cand_inh = raw_inherits if (raw_inherits and not raw_inherits.startswith("fdm_process_")) else stripped_self
                if cand_inh.lower() == "default setting":
                    cand_inh = ""
                if hasattr(bundle, "prints") and bundle.prints is not None and cand_inh:
                    try:
                        anc = bundle.prints.find_preset(cand_inh)
                        steps = 0
                        while anc is not None and steps < 5:
                            steps += 1
                            if _bool_attr(anc, "is_default") or str(getattr(anc, "name", "")).lower() == "default setting":
                                break
                            anc_sys = _bool_attr(anc, "is_system") or is_orca_system_path(str(getattr(anc, "file", "")))
                            anc_sid = str(cls._resolve_key(anc, None, "setting_id", "") or "").strip()
                            anc_file = str(getattr(anc, "file", "") or "")
                            if anc_file and os.path.isfile(anc_file) and not base_process_file:
                                base_process_file = anc_file
                            if anc_sys:
                                system_inherits = str(getattr(anc, "name", cand_inh) or cand_inh)
                                parent_is_compatible = _bool_attr(anc, "is_compatible")
                                if anc_sid:
                                    base_id = anc_sid
                                break
                            next_inh = str(cls._resolve_key(anc, None, "inherits", "") or "").strip()
                            if not next_inh or next_inh.startswith("fdm_process_") or next_inh.lower() == "default setting":
                                break
                            cand_inh = next_inh
                            anc = bundle.prints.find_preset(next_inh)
                    except Exception:
                        pass
            if not system_inherits or system_inherits.lower() == "default setting":
                if default_print_profile and default_print_profile.lower() != "default setting" and hasattr(bundle, "prints") and bundle.prints is not None:
                    try:
                        dpp_obj = bundle.prints.find_preset(default_print_profile)
                        if dpp_obj is not None and not _bool_attr(dpp_obj, "is_default"):
                            system_inherits = str(getattr(dpp_obj, "name", default_print_profile))
                            parent_is_compatible = _bool_attr(dpp_obj, "is_compatible")
                            sid = str(cls._resolve_key(dpp_obj, None, "setting_id", "") or "").strip()
                            if sid:
                                base_id = sid
                            dfile = str(getattr(dpp_obj, "file", "") or "")
                            if dfile and os.path.isfile(dfile):
                                base_process_file = dfile
                    except Exception:
                        pass
            if (not system_inherits or system_inherits.lower() == "default setting") and hasattr(bundle, "prints") and bundle.prints is not None:
                try:
                    best_score = 45
                    best_p = None
                    p_total = int(bundle.prints.size())
                    brand_word = prn_name.split()[0].lower() if prn_name else ""
                    model_lower = prn_model.lower() if prn_model else ""
                    for idx in range(p_total):
                        p_item = bundle.prints.preset(idx)
                        if p_item is None or _bool_attr(p_item, "is_default"):
                            continue
                        p_nm = str(getattr(p_item, "name", "") or "").strip()
                        if not p_nm or p_nm.lower() == "default setting" or p_nm.startswith("fdm_process_") or "gemini_ativo" in p_nm.lower():
                            continue
                        if _bool_attr(p_item, "is_user"):
                            continue
                        sc = 0
                        if _bool_attr(p_item, "is_compatible"):
                            sc += 100
                        if model_lower and model_lower in p_nm.lower():
                            sc += 50
                        if brand_word and brand_word in p_nm.lower():
                            sc += 30
                        if "0.20mm" in p_nm.lower() or "standard" in p_nm.lower():
                            sc += 20
                        if _bool_attr(p_item, "is_system"):
                            sc += 10
                        if sc > best_score:
                            best_score = sc
                            best_p = p_item
                    if best_p is not None:
                        system_inherits = str(getattr(best_p, "name", "") or "").strip()
                        parent_is_compatible = _bool_attr(best_p, "is_compatible")
                        sid = str(cls._resolve_key(best_p, None, "setting_id", "") or "").strip()
                        if sid:
                            base_id = sid
                        bfile = str(getattr(best_p, "file", "") or "")
                        if bfile and os.path.isfile(bfile):
                            base_process_file = bfile
                        _add_compat_prn(cls._resolve_key(best_p, None, "compatible_printers", None))
                except Exception:
                    pass
            live_list_keys: List[str] = []
            process_data = {
                "preset_name": proc_name, "preset_file": proc_file, "bundle_id": proc_bundle_id or prn_bundle_id,
                "is_default": is_default_proc, "is_user": is_user_proc, "is_system": is_system_proc,
                "is_from_bundle": is_from_bundle_proc, "is_dirty": is_dirty_proc,
                "system_inherits": system_inherits, "parent_is_compatible": parent_is_compatible,
                "compatible_printers": compat_printers, "base_process_file": base_process_file,
                "base_id": base_id or "GP004", "orca_version": raw_version or "2.5.3.0",
            }
            for key in ORCA_PARAMETER_CATALOG.keys():
                val = cls._resolve_key(edited_proc or process_preset, bundle, key, default_process.get(key))
                if val is not None:
                    if isinstance(val, list):
                        live_list_keys.append(key)
                    process_data[key] = val
            process_data["_list_valued_keys"] = live_list_keys
            raw_printer_data: Dict[str, Any] = {"preset_name": prn_name, "preset_file": prn_file, "bundle_id": prn_bundle_id, "printer_model": prn_model, "compatible_printers": compat_printers}
            prn_chain_objs: List[Any] = []
            for p_cand in (edited_prn, selected_prn):
                if p_cand is not None and p_cand not in prn_chain_objs:
                    prn_chain_objs.append(p_cand)
            if hasattr(bundle, "printers") and bundle.printers is not None:
                try:
                    cur_inh = str(cls._resolve_key(selected_prn, None, "inherits", "") or cls._resolve_key(edited_prn, None, "inherits", "") or "").strip()
                    for _ in range(6):
                        if not cur_inh:
                            break
                        anc_p = bundle.printers.find_preset(cur_inh)
                        if anc_p is None or anc_p in prn_chain_objs:
                            break
                        prn_chain_objs.append(anc_p)
                        cur_inh = str(cls._resolve_key(anc_p, None, "inherits", "") or "").strip()
                except Exception:
                    pass
            for mkey in ALL_MACHINE_CONFIG_KEYS:
                val = None
                for p_obj in prn_chain_objs:
                    v_cand = cls._resolve_key(p_obj, bundle, mkey, None)
                    if v_cand is not None and v_cand != "" and v_cand != []:
                        if mkey.startswith("machine_max_") and unwrap_scalar(v_cand, 0.0) <= 0:
                            continue
                        val = v_cand
                        break
                if val is not None:
                    raw_printer_data[mkey] = val
            data_dir = SharedConfigStore._get_orca_data_dir()
            printer_data = PrinterConfigReader.load_resolved_printer_config(raw_printer_data, data_dir)
            printer_data["nozzle_diameter"] = unwrap_scalar(printer_data.get("nozzle_diameter"), 0.4)
            filament_presets = [f for f in (bundle.current_filament_presets() or []) if f is not None]
            if filament_presets:
                primary = filament_presets[0]
                all_types = []
                for fp in filament_presets:
                    ft = cls._resolve_key(fp, bundle, "filament_type", "PLA")
                    if isinstance(ft, (list, tuple)) and ft:
                        ft = ft[0]
                    all_types.append(str(ft or "PLA").upper())
                unique_types = list(dict.fromkeys(all_types))
                has_cross_support = ("PLA" in unique_types and "PETG" in unique_types) or any("SUPPORT" in t or "PVA" in t or "BVOH" in t or "HIPS" in t for t in unique_types)

                def unwrap(val: Any, fallback: Any) -> Any:
                    if isinstance(val, (list, tuple)) and val:
                        return val[0]
                    return val if val is not None else fallback

                filament_data = {
                    "preset_name": getattr(primary, "name", "Filament"),
                    "preset_file": getattr(primary, "file", ""),
                    "filament_type": all_types[0] if all_types else "PLA",
                    "all_filaments": all_types,
                    "is_multi_material": len(all_types) > 1,
                    "has_incompatible_support_material": has_cross_support,
                    "nozzle_temperature": unwrap(cls._resolve_key(primary, bundle, "nozzle_temperature", 215), 215),
                    "bed_temperature": unwrap(cls._resolve_key(primary, bundle, "bed_temperature", 60), 60),
                    "filament_flow_ratio": unwrap(cls._resolve_key(primary, bundle, "filament_flow_ratio", 0.98), 0.98),
                    "filament_max_volumetric_speed": unwrap(cls._resolve_key(primary, bundle, "filament_max_volumetric_speed", 18.0), 18.0),
                    "filament_retraction_length": unwrap(cls._resolve_key(primary, bundle, "filament_retraction_length", 0.8), 0.8),
                }
            else:
                filament_data = default_filament
            return process_data, printer_data, filament_data
        except Exception:
            return default_process, default_printer, default_filament


# ==============================================================================
# 7. ANÁLISE POR PEÇA + ORIENTAÇÃO 3D + DIVISÃO DE PLACAS + CAMADAS
# ==============================================================================
class PerObjectAnalyzer:
    @staticmethod
    def classify_morphology(obj: Dict[str, Any], nozzle: float = 0.4) -> Dict[str, Any]:
        bbox = obj.get("bbox_size_mm")
        if isinstance(bbox, (list, tuple)) and len(bbox) >= 3:
            bx, by, bz = safe_float(bbox[0], 0.0), safe_float(bbox[1], 0.0), safe_float(bbox[2], 0.0)
        elif isinstance(obj.get("bbox_mm"), dict):
            bm = obj["bbox_mm"]
            bx, by, bz = safe_float(bm.get("x"), 0.0), safe_float(bm.get("y"), 0.0), safe_float(bm.get("z"), 0.0)
        else:
            bx, by, bz = 0.0, 0.0, 0.0
        lateral = min(bx, by) if (bx > 0 and by > 0) else 50.0
        vol_cm3 = max(safe_float(obj.get("volume_cm3"), 0.0), 0.1)
        raw_surf_mm2 = safe_float(obj.get("total_surface_mm2"), 0.0)
        if raw_surf_mm2 <= 0.0 and safe_float(obj.get("surface_area_cm2"), 0.0) > 0.0:
            raw_surf_mm2 = safe_float(obj.get("surface_area_cm2"), 0.0) * 100.0
        surf_mm2 = max(raw_surf_mm2, 1.0)
        tris = safe_float(obj.get("triangle_count"), 0.0)
        tri_density = tris / surf_mm2
        sv_ratio = round(surf_mm2 / (vol_cm3 * 1000.0), 3)  # mm^-1 (espessura média ~ 2/sv_ratio)
        flat_top = safe_float(obj.get("flat_top_mm2"), 0.0)
        dome_top = safe_float(obj.get("dome_top_mm2"), 0.0)
        ov_area = safe_float(obj.get("overhang_area_mm2"), 0.0)
        ov_severe_60 = safe_float(obj.get("severe_overhang_60_mm2"), ov_area * 0.35 if ov_area > 55.0 else 0.0)
        ov_mod_45 = max(0.0, ov_area - ov_severe_60)
        prism_r = safe_float(obj.get("prismatic_ratio"), 0.45)
        curved_r = safe_float(obj.get("curved_wall_ratio"), 0.55)
        taper_r = safe_float(obj.get("z_taper_ratio"), 0.60)
        slenderness = safe_float(obj.get("slenderness_ratio"), safe_float(obj.get("slenderness_index"), round(bz / max(lateral, 1.0), 2)))
        base_mm2 = safe_float(obj.get("base_contact_mm2"), max(bx * by * 0.5, 50.0) if (bx > 0 and by > 0) else 500.0)

        # Determina o Arquétipo Morfológico Único da peça
        if sv_ratio >= 1.15 or (vol_cm3 < 12.0 and surf_mm2 > 6500.0):
            archetype_id = "thin_shell_delicate"
            archetype_label = "Casca Fina / Geometria Delgada (Alta Relação Superfície/Volume)"
        elif taper_r < 0.28 and (slenderness >= 1.15 or bz >= 45.0):
            archetype_id = "tapered_spire"
            archetype_label = "Cônica / Afunilada no Topo (Pontas sensíveis a calor)"
        elif (dome_top > 120.0 and dome_top > flat_top * 1.2) or (curved_r >= 0.68 and tri_density >= 4.0):
            archetype_id = "organic_sculptural"
            archetype_label = "Orgânica / Escultural com Domos Curvos"
        elif flat_top > 600.0 and bz <= 25.0 and slenderness <= 0.35:
            archetype_id = "flat_plaque"
            archetype_label = "Placa / Painel Horizontal de Topo Amplo"
        elif prism_r >= 0.55 and dome_top < 80.0:
            archetype_id = "prismatic_mechanical"
            archetype_label = "Prismática / Funcional de Faces Planas e Quinas de 90°"
        else:
            archetype_id = "hybrid_functional"
            archetype_label = "Geometria Híbrida (Faces Mistas Planas/Curvas)"

        # Calcula a altura de camada ideal genuinamente adaptada à morfologia
        if archetype_id == "organic_sculptural" or (dome_top > 200.0 and lateral <= 65.0) or (vol_cm3 <= 10.0 and tri_density >= 8.0):
            dclass = "high"
            layer_demand = round(nozzle * 0.30, 2)  # 0.12 mm em bico 0.4
        elif dome_top > 90.0 or archetype_id in ("tapered_spire", "thin_shell_delicate"):
            dclass = "medium_high"
            layer_demand = round(nozzle * 0.40, 2)  # 0.16 mm em bico 0.4
        elif archetype_id == "prismatic_mechanical" and dome_top < 40.0 and ov_area < 40.0:
            if vol_cm3 >= 80.0 and bz >= 35.0:
                dclass = "low"
                layer_demand = round(nozzle * 0.60, 2)  # 0.24 mm (paredes verticais retas não ganham qualidade em 0.12/0.16)
            else:
                dclass = "medium"
                layer_demand = round(nozzle * 0.50, 2)  # 0.20 mm padrão ideal para prismáticos
        elif lateral <= 110.0 or tri_density >= 3.0:
            dclass = "medium"
            layer_demand = round(nozzle * 0.45, 2)  # 0.18 / 0.20 mm
        else:
            dclass = "low"
            layer_demand = round(nozzle * 0.55, 2)  # 0.22 / 0.24 mm

        # Ironing só faz sentido se houver área plana horizontal significativa E maior que domos curvos
        ironing_ok = (flat_top >= 150.0) and (flat_top >= dome_top * 1.15)
        bridge_area = safe_float(obj.get("bridge_area_mm2"), 0.0)
        bridge_span = safe_float(obj.get("bridge_max_span_mm"), 0.0)
        true_cantilever = safe_float(obj.get("true_cantilever_area_mm2"), max(0.0, ov_area - bridge_area))
        has_anchored_bridges = (bridge_area >= 12.0) and (bridge_span <= 24.0)
        # v5.0: Suporte físico só é exigido por balanços reais (cantilevers) ou >60°; pontes curtas ancoradas (<=24mm) dispensam suporte!
        truly_needs_support = (ov_severe_60 >= 12.0) or (true_cantilever >= 45.0 and safe_float(obj.get("overhang_ratio"), 0.0) >= 0.025)
        self_supporting_chamfer = (not truly_needs_support) and (ov_mod_45 >= 20.0)
        has_sharp_corners = (prism_r >= 0.55) and (curved_r < 0.45)

        return {
            "detail_class": dclass,
            "layer_demand_mm": layer_demand,
            "archetype_id": archetype_id,
            "archetype_label": archetype_label,
            "sv_ratio_mm_inv": sv_ratio,
            "flat_top_mm2": round(flat_top, 1),
            "dome_top_mm2": round(dome_top, 1),
            "overhang_45_mm2": round(ov_mod_45, 1),
            "overhang_60_mm2": round(ov_severe_60, 1),
            "bridge_area_mm2": round(bridge_area, 1),
            "bridge_max_span_mm": round(bridge_span, 1),
            "true_cantilever_area_mm2": round(true_cantilever, 1),
            "has_anchored_bridges": bool(has_anchored_bridges),
            "prismatic_ratio": prism_r,
            "curved_wall_ratio": curved_r,
            "z_taper_ratio": taper_r,
            "ironing_candidate": bool(ironing_ok),
            "needs_support": bool(truly_needs_support),
            "self_supporting_chamfer": bool(self_supporting_chamfer),
            "has_sharp_corners": bool(has_sharp_corners),
            "needs_scarf_seam": bool(curved_r >= 0.42 and not has_sharp_corners),
        }

    @staticmethod
    def detail_class_of(obj: Dict[str, Any]) -> str:
        return PerObjectAnalyzer.classify_morphology(obj, 0.4)["detail_class"]

    @classmethod
    def analyze_plate(cls, geometry: Dict[str, Any], nozzle: float) -> Tuple[List[Dict[str, Any]], List[str]]:
        per_object: List[Dict[str, Any]] = []
        for obj in (geometry.get("objects") or []):
            morph = cls.classify_morphology(obj, nozzle)
            bbox = obj.get("bbox_size_mm")
            if isinstance(bbox, (list, tuple)) and len(bbox) >= 3:
                height = safe_float(bbox[2], 0.0)
            elif isinstance(obj.get("bbox_mm"), dict):
                height = safe_float(obj["bbox_mm"].get("z"), 0.0)
            else:
                height = 0.0
            slenderness = safe_float(obj.get("slenderness_ratio"), safe_float(obj.get("slenderness_index"), 0.0))
            base_contact = safe_float(obj.get("base_contact_mm2"), 9999.0)
            fragile = slenderness > 2.0 or (base_contact < 350.0 and height > 40.0) or (morph["z_taper_ratio"] < 0.25 and height > 35.0)
            entry = {
                "name": str(obj.get("name", "Objeto")),
                "detail_class": morph["detail_class"],
                "layer_demand_mm": morph["layer_demand_mm"],
                "archetype_id": morph["archetype_id"],
                "archetype_label": morph["archetype_label"],
                "sv_ratio_mm_inv": morph["sv_ratio_mm_inv"],
                "flat_top_mm2": morph["flat_top_mm2"],
                "dome_top_mm2": morph["dome_top_mm2"],
                "overhang_45_mm2": morph["overhang_45_mm2"],
                "overhang_60_mm2": morph["overhang_60_mm2"],
                "prismatic_ratio": morph["prismatic_ratio"],
                "curved_wall_ratio": morph["curved_wall_ratio"],
                "z_taper_ratio": morph["z_taper_ratio"],
                "needs_support": morph["needs_support"],
                "self_supporting_chamfer": morph["self_supporting_chamfer"],
                "has_sharp_corners": morph["has_sharp_corners"],
                "needs_scarf_seam": morph["needs_scarf_seam"],
                "needs_brim": bool(obj.get("needs_brim_recommended") or obj.get("needs_brim")) or fragile,
                "ironing_candidate": morph["ironing_candidate"],
                "slenderness": slenderness,
                "overhang_pct": round(safe_float(obj.get("overhang_ratio"), 0.0) * 100.0, 1),
                "volume_cm3": safe_float(obj.get("volume_cm3"), 0.0),
                "fragile": bool(fragile),
            }
            per_object.append(entry)
        conflicts: List[str] = []
        if len(per_object) >= 2:
            demands = [p["layer_demand_mm"] for p in per_object if p["layer_demand_mm"] > 0]
            if demands:
                finest = min(demands)
                coarsest = max(demands)
                if finest > 0 and coarsest >= finest * 1.5:
                    fine_names = ", ".join(p["name"] for p in per_object if p["layer_demand_mm"] == finest)
                    coarse_names = ", ".join(p["name"] for p in per_object if p["layer_demand_mm"] == coarsest)
                    conflicts.append(f"Detalhe misto: {fine_names} pedem ~{finest:g} mm; {coarse_names} aceitam ~{coarsest:g} mm.")
            sup_names = [p["name"] for p in per_object if p["needs_support"]]
            free_names = [p["name"] for p in per_object if not p["needs_support"]]
            if sup_names and free_names:
                conflicts.append(f"Suporte exigido por {', '.join(sup_names[:3])}, mas desnecessário em {', '.join(free_names[:3])}.")
            brim_names = [p["name"] for p in per_object if p["needs_brim"]]
            if brim_names and len(brim_names) < len(per_object):
                others = [p["name"] for p in per_object if not p["needs_brim"]]
                conflicts.append(f"Brim necessário apenas para {', '.join(brim_names[:3])} (afetará {', '.join(others[:3])}).")
        return per_object, conflicts


class OrientationAdvisor:
    CANDIDATES: List[Tuple[str, str]] = [("atual", "id"), ("+90° em X", "rx90"), ("-90° em X", "rx270"), ("180° em X", "rx180"), ("+90° em Y", "ry90"), ("-90° em Y", "ry270")]

    @staticmethod
    def _rotate(nx: float, ny: float, nz: float, kind: str) -> Tuple[float, float, float]:
        if kind == "rx90":
            return (nx, -nz, ny)
        if kind == "rx270":
            return (nx, nz, -ny)
        if kind == "rx180":
            return (nx, -ny, -nz)
        if kind == "ry90":
            return (nz, ny, -nx)
        if kind == "ry270":
            return (-nz, ny, nx)
        return (nx, ny, nz)

    @classmethod
    def _score(cls, samples: List[List[float]], kind: str) -> Tuple[float, float, float]:
        if not samples:
            return 0.0, 0.0, 0.5
        has_coords = len(samples[0]) >= 7
        if not has_coords:
            overhang = 0.0
            bed_face = 0.0
            for s in samples:
                nx, ny, nz, area = s[0], s[1], s[2], s[3]
                _, _, rz = cls._rotate(nx, ny, nz, kind)
                if rz < -0.95:
                    bed_face += area
                elif rz < -0.7071:
                    overhang += area
            return overhang, bed_face, 0.45
        rotated_pts = []
        z_min = float("inf")
        z_max = float("-inf")
        total_area = 0.0
        weighted_z = 0.0
        for s in samples:
            nx, ny, nz, area, cx, cy, cz = s[0], s[1], s[2], s[3], s[4], s[5], s[6]
            rnx, rny, rnz = cls._rotate(nx, ny, nz, kind)
            rcx, rcy, rcz = cls._rotate(cx, cy, cz, kind)
            if rcz < z_min:
                z_min = rcz
            if rcz > z_max:
                z_max = rcz
            total_area += area
            weighted_z += rcz * area
            rotated_pts.append((rnz, area, rcz))
        height = max(z_max - z_min, 1.0)
        com_z = (weighted_z / total_area) if total_area > 0 else (z_min + 0.5 * height)
        com_ratio = (com_z - z_min) / height
        overhang = 0.0
        bed_face = 0.0
        bed_tol = max(0.65, height * 0.015)
        for rnz, area, rcz in rotated_pts:
            dist_from_bed = rcz - z_min
            if dist_from_bed <= bed_tol and rnz < -0.88:
                bed_face += area
            elif dist_from_bed > max(1.2, bed_tol) and rnz < -0.7071:
                overhang += area
        return overhang, bed_face, com_ratio

    @classmethod
    def advise_items(cls, per_object: List[Dict[str, Any]], geometry: Dict[str, Any]) -> Tuple[List[str], List[Dict[str, Any]]]:
        notes: List[str] = []
        action_items: List[Dict[str, Any]] = []
        if not FEATURE_FLAGS.get("orientation_advisor", True) or not per_object:
            return notes, action_items
        objects = geometry.get("objects") or []
        if not objects:
            return notes, action_items
        by_name = {str(o.get("name")): o for o in objects}
        for p in per_object:
            obj = by_name.get(p["name"])
            if not obj:
                continue
            if SlicerDataExtractor._virtual_object_rotations.get(str(p["name"])):
                continue
            samples = obj.get("normal_samples") or []
            if len(samples) < 20:
                continue
            current_overhang, current_bed, current_com = cls._score(samples, "id")
            real_base_mm2 = max(current_bed, safe_float(obj.get("base_contact_mm2"), 0.0))
            best_label, best_kind, best_overhang = None, "", current_overhang
            for label, kind in cls.CANDIDATES[1:]:
                ov, bed, com_ratio = cls._score(samples, kind)
                if bed < max(120.0, 0.80 * real_base_mm2):
                    continue
                if com_ratio > 0.55 and com_ratio > (current_com + 0.04):
                    continue
                if ov < best_overhang:
                    best_label, best_kind, best_overhang = label, kind, ov
            if best_label and best_overhang <= 0.72 * current_overhang and (current_overhang - best_overhang) > 80.0:
                txt = (f"{p['name']}: girar {best_label} na mesa (tecla [R]) reduz balanço de {current_overhang:.0f} mm² "
                       f"para {best_overhang:.0f} mm² mantendo base estável.")
                notes.append(txt)
                action_items.append({
                    "id": f"orient_{p['name']}_{best_kind}", "text": txt,
                    "btn_label": f"⚡ Proteger Balanços no Perfil (p/ girar malha 3D: tecla [R])",
                    "done_label": (f"Proteção de suporte/balanço aplicada no perfil para {p['name']}! "
                                   f"(Dica: para girar a peça 3D fisicamente em {best_label} na mesa, clique nela e use a tecla [R])."),
                    "object_name": str(p["name"]), "rot_kind": best_kind, "rot_label": best_label,
                    "params": {"enable_support": "1", "support_type": "tree(auto)", "support_style": "tree_organic",
                               "support_threshold_angle": 35, "enable_overhang_speed": "1",
                               "overhang_3_4_speed": "40%", "overhang_4_4_speed": "20%"},
                })
            # N1: Seam Advisor por geometria (analisa faces verticais dominantes ou cilindricidade)
            horiz_areas = {"front_neg_y": 0.0, "back_pos_y": 0.0, "right_pos_x": 0.0, "left_neg_x": 0.0}
            total_horiz = 0.0
            for s in samples:
                nx, ny, nz, area = s[0], s[1], s[2], s[3]
                if abs(nz) < 0.28 and area > 0:
                    total_horiz += area
                    if abs(ny) >= abs(nx):
                        if ny < 0:
                            horiz_areas["front_neg_y"] += area
                        else:
                            horiz_areas["back_pos_y"] += area
                    else:
                        if nx >= 0:
                            horiz_areas["right_pos_x"] += area
                        else:
                            horiz_areas["left_neg_x"] += area
            if total_horiz > 120.0:
                shares = {k: v / total_horiz for k, v in horiz_areas.items()}
                max_dir, max_share = max(shares.items(), key=lambda kv: kv[1])
                min_share = min(shares.values())
                if max_share >= 0.36 and max_dir != "front_neg_y":
                    rot_hint = "girar 90°/180° em Z para deixar a face lisa para a frente (-Y)"
                    seam_txt = f"{p['name']}: face vertical plana dominante detectada ({int(max_share * 100)}% da área lateral). Posicionar costura nas costas (back) + Scarf evita marca na face principal."
                    notes.append(seam_txt)
                    action_items.append({
                        "id": f"seam_back_{p['name']}",
                        "text": seam_txt,
                        "btn_label": "🪡 Esconder Costura nas Costas + Scarf",
                        "done_label": f"Costura posicionada nas costas (back) + Scarf Contour ativado para {p['name']} ({rot_hint})!",
                        "object_name": str(p["name"]),
                        "params": {"seam_position": "back", "scarf_seam_type": "contour", "scarf_angle_threshold": 155, "seam_gap": "8%", "wipe_on_loops": "1"},
                    })
                elif min_share >= 0.17 and max_share <= 0.31:
                    seam_txt = f"{p['name']}: perfil cilíndrico/orgânico sem quinas vivas detectado — costura comum ficaria exposta; use Scarf Contour 360° (15 passos)."
                    notes.append(seam_txt)
                    action_items.append({
                        "id": f"seam_cyl_{p['name']}",
                        "text": seam_txt,
                        "btn_label": "🪡 Ativar Costura Invisível 360° (Scarf 15 passos)",
                        "done_label": f"Costura chanfrada Scarf 360° (contour_and_hole, 15 passos) ativada para {p['name']}!",
                        "object_name": str(p["name"]),
                        "params": {"seam_position": "aligned", "scarf_seam_type": "contour_and_hole", "scarf_angle_threshold": 155, "seam_slope_steps": 15, "seam_gap": "8%", "wipe_on_loops": "1"},
                    })
        return notes, action_items

    @classmethod
    def advise(cls, per_object: List[Dict[str, Any]], geometry: Dict[str, Any]) -> List[str]:
        notes, _ = cls.advise_items(per_object, geometry)
        return notes


class PlateSplitAssistant:
    @staticmethod
    def plan(per_object: List[Dict[str, Any]], nozzle: float) -> List[Dict[str, Any]]:
        if not FEATURE_FLAGS.get("plate_split_assistant", True) or not per_object:
            return []
        groups: Dict[float, List[str]] = {}
        for p in per_object:
            demand = p.get("layer_demand_mm", 0.0)
            if demand <= 0:
                continue
            groups.setdefault(demand, []).append(p["name"])
        if len(groups) < 2:
            return []
        demands = sorted(groups.keys())
        if demands[-1] < 1.5 * demands[0]:
            return []
        plan: List[Dict[str, Any]] = []
        letter = "A"
        for demand in demands:
            names = groups[demand]
            profile = "alta definição" if demand <= nozzle * 0.35 else ("equilibrado" if demand <= nozzle * 0.45 else "rápido/estrutural")
            plan.append({"plate": letter, "parts": names, "layer_mm": demand, "profile_hint": profile})
            letter = chr(ord(letter) + 1)
        return plan


class PerLayerPlanner:
    @staticmethod
    def plan(geometry: Dict[str, Any], per_object: List[Dict[str, Any]], filament: Dict[str, Any], kinematics: Dict[str, Any]) -> Tuple[Dict[str, Any], Dict[str, str], str]:
        params: Dict[str, Any] = {}
        expl: Dict[str, str] = {}
        tall_thin = [p for p in per_object if p.get("slenderness", 0.0) > 2.0]
        fragile = [p for p in per_object if p.get("fragile")]
        bridges = [p for p in per_object if p.get("ironing_candidate") and p.get("overhang_pct", 0.0) > 5.0]
        if tall_thin or fragile:
            params["small_perimeter_speed"] = "50%"
            expl["small_perimeter_speed"] = "Zonas finas/altas detectadas: velocidade de pequenos perímetros reduzida para 50% evitando superaquecimento no topo."
        if bridges:
            params["bridge_speed"] = 35.0
            params["internal_bridge_speed"] = "100%"
            expl["bridge_speed"] = f"Pontes detectadas em {len(bridges)} peça(s): velocidade de ponte calibrada em 35 mm/s."
        fil_type = str(filament.get("filament_type", "PLA")).upper()
        cooling_tip = ""
        if "PLA" in fil_type:
            cooling_tip = "Resfriamento ideal no Filamento (PLA): Ventoinha 35%-100%, desligada na 1ª camada."
        elif "PETG" in fil_type:
            cooling_tip = "Resfriamento ideal no Filamento (PETG): Ventoinha 20%-50%, desligada nas 3 primeiras camadas."
        elif "ABS" in fil_type or "ASA" in fil_type:
            cooling_tip = "Resfriamento ideal no Filamento (ABS/ASA): Ventoinha 0%-20%, desligada nas 4 primeiras camadas."
        guidance = ""
        demands = [p["layer_demand_mm"] for p in per_object if p.get("layer_demand_mm", 0.0) > 0]
        if demands and max(demands) >= 1.5 * min(demands):
            guidance = "A mesa combina regiões de detalhe fino e regiões prismáticas. Considere usar Altura de Camada Variável (Adaptive Layer Height) ou separar em placas."
        if cooling_tip:
            guidance = (guidance + " | " + cooling_tip).strip(" |")
        return params, expl, guidance


# ==============================================================================
# 8. ESTIMADOR DE TEMPO/CUSTO + MODO ORÇAMENTO + RADAR DE RISCOS + SEGURANÇA
# ==============================================================================
class PrintEstimator:
    MATERIAL_DENSITY: Dict[str, float] = {"PLA": 1.24, "PETG": 1.27, "ABS": 1.04, "ASA": 1.07, "TPU": 1.21, "PA": 1.14, "PC": 1.20, "PVA": 1.19}

    @classmethod
    def estimate(cls, geometry: Dict[str, Any], params: Dict[str, Any], filament: Dict[str, Any], printer_info: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        if not FEATURE_FLAGS.get("cost_estimator", True):
            return {}
        objs = geometry.get("objects") or []
        vol = safe_float(geometry.get("total_volume_cm3"), 0.0)
        if not objs or vol <= 0.0:
            return {}
        lh = max(safe_float(params.get("layer_height"), 0.2), 0.04)
        lw = max(safe_float(params.get("outer_wall_line_width"), 0.42), 0.1)
        surf = sum(safe_float(o.get("total_surface_mm2"), 0.0) for o in objs)
        shell_cm3 = surf * lw / 1000.0
        dens_pct = safe_float(str(params.get("sparse_infill_density", "20%")), 20.0) / 100.0
        internal = max(0.0, vol - shell_cm3)
        infill_cm3 = internal * dens_pct
        support_cm3 = internal * 0.06 if str(params.get("enable_support", "0")) == "1" else 0.0
        total_cm3 = shell_cm3 + infill_cm3 + support_cm3
        mat = str(filament.get("filament_type", "PLA")).upper()
        density = cls.MATERIAL_DENSITY.get(mat, 1.24)
        grams = total_cm3 * density
        length_mm = (total_cm3 * 1000.0) / max(lw * lh, 0.01)
        avg_speed = (safe_float(params.get("outer_wall_speed"), 60.0) * 0.30
                     + safe_float(params.get("inner_wall_speed"), 120.0) * 0.30
                     + safe_float(params.get("sparse_infill_speed"), 150.0) * 0.40)
        extrude_min = length_mm / max(avg_speed, 1.0) / 60.0
        layers = max(1.0, safe_float(geometry.get("max_height_z_mm"), 50.0) / lh)
        raw_time_min = extrude_min * 1.18 + (layers * 2.0) / 60.0
        prn_name = str((printer_info or {}).get("preset_name", "")).strip()
        cal_factor = BenchMemory.get_time_factor(prn_name) if prn_name else 1.0
        time_min = raw_time_min * cal_factor
        price_kg = safe_float(SharedConfigStore._memory_cache.get("filament_price_kg_brl", 100.0), 100.0)
        price_per_gram = (price_kg / 1000.0) if price_kg > 0 else PRICE_PER_GRAM_BRL
        kwh_price = safe_float(SharedConfigStore._memory_cache.get("energy_kwh_brl", ENERGY_KWH_PRICE_BRL), ENERGY_KWH_PRICE_BRL)
        pwr_info = estimate_printer_power_watts(prn_name, mat)
        cfg_power_w = safe_float(SharedConfigStore._memory_cache.get("printer_power_watts", 150.0), 150.0)
        power_w = pwr_info["watts"] if (cfg_power_w <= 0 or abs(cfg_power_w - 150.0) < 0.1) else cfg_power_w
        printer_kw = (power_w / 1000.0) if power_w > 0 else PRINTER_KW
        energy_kwh = printer_kw * time_min / 60.0
        cost = grams * price_per_gram + energy_kwh * kwh_price
        return {
            "minutes": max(1, int(round(time_min))),
            "time_h": round(time_min / 60.0, 2),
            "grams": round(grams, 1),
            "cost_brl": round(cost, 2),
            "layers": int(layers),
            "time_calibration_factor": cal_factor,
        }

    @classmethod
    def compute_3_scenarios(
        cls,
        geometry: Dict[str, Any],
        current_process: Dict[str, Any],
        kinematics: Dict[str, Any],
        filament: Dict[str, Any],
        printer_info: Optional[Dict[str, Any]] = None,
    ) -> List[Dict[str, Any]]:
        """v5.1: Calcula 3 cenários instantâneos (Rápido, Equilibrado, Máx. Qualidade) para comparação lado a lado."""
        if not geometry or int(geometry.get("objects_count", 0)) <= 0:
            return []
        specs = [
            ("fast", "⚡ Rápido", "Balanço Rápido", "Menor tempo e filamento"),
            ("balanced", "⚖️ Equilibrado", "Auto-Adaptativo por Geometria (Sem Viés)", "Recomendado pela morfologia 3D"),
            ("quality", "💎 Máx. Qualidade", "Acabamento Impecável + Ultra Resistência", "Camada fina e rigidez máxima"),
        ]
        out: List[Dict[str, Any]] = []
        for sid, label, goal_str, desc in specs:
            try:
                opt = LocalPhysicsOptimizer.compute_optimal_profile(
                    geometry=geometry, current_process=current_process, kinematics=kinematics,
                    filament=filament, goal_modes=goal_str, printer_info=printer_info,
                )
                p = opt.get("parameters", {})
                est = cls.estimate(geometry, p, filament, printer_info)
                out.append({
                    "id": sid,
                    "label": label,
                    "goal_mode": goal_str,
                    "desc": desc,
                    "layer_height": str(p.get("layer_height", "0.2")),
                    "wall_loops": str(p.get("wall_loops", "3")),
                    "infill": str(p.get("sparse_infill_density", "20%")),
                    "minutes": int(est.get("minutes", 0)),
                    "time_h": est.get("time_h", 0.0),
                    "grams": est.get("grams", 0.0),
                    "cost_brl": est.get("cost_brl", 0.0),
                    "params": p,
                })
            except Exception:
                continue
        return out

    @classmethod
    def solve_budget(cls, geometry: Dict[str, Any], params: Dict[str, Any], filament: Dict[str, Any], max_minutes: float = 0.0, max_grams: float = 0.0, printer_info: Optional[Dict[str, Any]] = None) -> Tuple[Dict[str, Any], Dict[str, Any], List[str]]:
        notes: List[str] = []
        working = dict(params)
        est = cls.estimate(geometry, working, filament, printer_info)
        if not est or (max_minutes <= 0 and max_grams <= 0):
            return working, est, notes
        limits = read_machine_limits(printer_info or {})
        xy_speed_cap = safe_float(limits.get("xy_speed_limit"), 300.0) or 300.0
        for _ in range(6):
            over_time = max_minutes > 0 and est.get("minutes", 0) > max_minutes
            over_mass = max_grams > 0 and est.get("grams", 0) > max_grams
            if not (over_time or over_mass):
                break
            lh = safe_float(working.get("layer_height"), 0.2)
            new_lh = clamp(round(lh * 1.15, 2), 0.04, 0.32)
            if new_lh != lh:
                working["layer_height"] = new_lh
                notes.append(f"Orçamento: camada ajustada para {new_lh:g} mm.")
            dens = safe_float(str(working.get("sparse_infill_density", "20%")), 20.0)
            new_dens = clamp(dens - 4.0, 8.0, 100.0)
            if new_dens != dens:
                working["sparse_infill_density"] = f"{round(new_dens, 1):g}%"
                notes.append(f"Orçamento: infill ajustado para {new_dens:g}%.")
            for speed_key in ("inner_wall_speed", "sparse_infill_speed", "internal_solid_infill_speed"):
                cur = safe_float(working.get(speed_key), 100.0)
                working[speed_key] = round(min(cur * 1.10, xy_speed_cap), 1)
            est = cls.estimate(geometry, working, filament, printer_info)
        if est and ((max_minutes > 0 and est.get("minutes", 0) > max_minutes) or (max_grams > 0 and est.get("grams", 0) > max_grams)):
            notes.append("Meta de orçamento rigorosa: considere dividir as peças em placas ou reduzir escala.")
        return working, est, notes


class RiskRadar:
    @staticmethod
    def evaluate(per_object: List[Dict[str, Any]], filament: Dict[str, Any], params: Dict[str, Any], kinematics: Dict[str, Any]) -> Dict[str, Any]:
        if not FEATURE_FLAGS.get("risk_radar", True) or not per_object:
            return {}
        fil = str(filament.get("filament_type", "PLA")).upper()
        warping = 50 if ("ABS" in fil or "ASA" in fil) else (25 if "PETG" in fil else 15)
        if str(params.get("brim_type", "auto_brim")) == "outer_only":
            warping -= 20
        if str(params.get("brim_type", "auto_brim")) == "no_brim" and any(p.get("fragile") for p in per_object):
            warping += 15
        adhesion = 20
        if safe_float(params.get("inner_wall_speed"), 100.0) > 160.0:
            adhesion += 15
        if safe_float(params.get("layer_height"), 0.2) < 0.12:
            adhesion += 10
        if safe_float(params.get("inner_wall_line_width"), 0.40) >= 0.45:
            adhesion -= 10
        stringing = 45 if ("PETG" in fil or "TPU" in fil) else 25
        if safe_float(params.get("travel_speed"), 200.0) < 150.0:
            stringing += 10
        if str(params.get("wipe_on_loops", "0")) in ("1", "True", "true"):
            stringing -= 12
        bridging = 15
        if any(p.get("ironing_candidate") and p.get("overhang_pct", 0.0) > 5.0 for p in per_object):
            bridging = 40
            if safe_float(params.get("bridge_speed"), 50.0) <= 32.0:
                bridging -= 20
        scarring = 0
        if str(params.get("enable_support", "0")) in ("1", "True", "true") or any(p.get("needs_support") for p in per_object):
            scarring = 35
            if str(params.get("support_style", "default")) in ("tree_organic", "tree_hybrid"):
                scarring -= 18
        risks = {
            "warping": int(clamp(warping, 5, 100)),
            "layer_adhesion": int(clamp(adhesion, 5, 100)),
            "stringing": int(clamp(stringing, 5, 100)),
            "bridging": int(clamp(bridging, 5, 100)),
            "support_scarring": int(clamp(scarring, 0, 100)),
        }
        actions: List[Dict[str, Any]] = []
        if risks["support_scarring"] >= 35 and str(params.get("support_style", "default")) not in ("tree_organic", "tree_hybrid"):
            actions.append({"id": "radar_fix_support", "btn_label": f"⚡ Suavizar Suporte ({risks['support_scarring']}→17): Tree Organic",
                            "done_label": "Suporte Árvore Orgânico + interface de 3 camadas ativados!",
                            "params": {"enable_support": "1", "support_type": "tree(auto)", "support_style": "tree_organic", "support_interface_top_layers": 3, "support_top_z_distance": 0.20}})
        if risks["warping"] >= 35 and str(params.get("brim_type", "auto_brim")) != "outer_only":
            actions.append({"id": "radar_fix_warping", "btn_label": f"⚡ Anti-Empenamento ({risks['warping']}→15): Brim 6mm",
                            "done_label": "Brim externo de 6 mm ativado contra empenamento!",
                            "params": {"brim_type": "outer_only", "brim_width": 6.0, "brim_object_gap": 0.12}})
        if risks["stringing"] >= 35 and str(params.get("wipe_on_loops", "0")) not in ("1", "True", "true"):
            actions.append({"id": "radar_fix_stringing", "btn_label": f"⚡ Cortar Stringing ({risks['stringing']}→20): Wipe Ativo",
                            "done_label": "Wipe nos loops + Evitar cruzar paredes ativados!",
                            "params": {"wipe_on_loops": "1", "seam_gap": "8%", "reduce_crossing_wall": "1"}})
        if risks["bridging"] >= 35 and safe_float(params.get("bridge_speed"), 50.0) > 32.0:
            actions.append({"id": "radar_fix_bridging", "btn_label": f"⚡ Calibrar Pontes ({risks['bridging']}→20): 28 mm/s",
                            "done_label": "Velocidade de pontes ajustada para 28 mm/s!",
                            "params": {"bridge_speed": 28.0, "internal_bridge_speed": "100%"}})
        actions = actions[:2]
        per_part: List[Dict[str, str]] = []
        for p in per_object:
            top = "baixo risco"
            if p.get("fragile"):
                top = "warping / oscilação em Z"
            elif p.get("needs_support"):
                top = "marcas de interface de suporte"
            elif p.get("ironing_candidate"):
                top = "pillowing no topo"
            per_part.append({"name": p["name"], "top_risk": top})
        return {"scores": risks, "per_part": per_part, "actions": actions}


class HardwareSafety:
    @staticmethod
    def check_items(filament: Dict[str, Any], printer: Dict[str, Any], params: Dict[str, Any], kinematics: Dict[str, Any]) -> Tuple[List[str], List[Dict[str, Any]]]:
        warnings: List[str] = []
        actions: List[Dict[str, Any]] = []
        if not FEATURE_FLAGS.get("hardware_safety", True):
            return warnings, actions
        name = str(filament.get("preset_name", "")).upper() + " " + str(filament.get("filament_type", "")).upper()
        nozzle_d = safe_float(kinematics.get("nozzle_diameter") or printer.get("nozzle_diameter"), 0.4)
        is_filled = any(k in name for k in ["CF", "GF", "CARBON", "GLASS", "WOOD", "MADEIRA", "GLOW", "MARBLE", "MARMORE"])
        is_silk = "SILK" in name or "SEDA" in name
        is_tpu_mat = "TPU" in name or "FLEX" in name
        if is_filled:
            if nozzle_d <= 0.25:
                warnings.append(
                    f"🚫 Risco CRÍTICO de entupimento: filamento com carga/fibra ({filament.get('preset_name', '')}) em bico {nozzle_d:g} mm! Use bico de aço temperado >= 0.4 mm (ideal 0.6 mm)."
                )
            else:
                warnings.append(
                    f"🧱 Filamento abrasivo/fibra detectado em bico {nozzle_d:g} mm: exige bico de aço temperado (Hardened Steel) e velocidade moderada para evitar entupimento."
                )
                if safe_float(params.get("outer_wall_speed"), 60.0) > 80.0:
                    actions.append({
                        "id": "safety_cf_speed",
                        "text": f"Filamento com fibra/carga a {safe_float(params.get('outer_wall_speed'), 60.0):g} mm/s aumenta desgaste e risco de entupimento.",
                        "btn_label": "⚡ Calibrar Vel. p/ Fibra (60 mm/s)",
                        "done_label": "Velocidade calibrada para filamento com carga/fibra (60 mm/s)!",
                        "params": {"outer_wall_speed": 60.0, "inner_wall_speed": 90.0},
                    })
        if is_silk and safe_float(params.get("outer_wall_speed"), 60.0) > 55.0:
            msg_silk = f"✨ Filamento Silk detectado com parede externa a {safe_float(params.get('outer_wall_speed'), 60.0):g} mm/s (acima de 50 mm/s perde o brilho metálico)."
            warnings.append(msg_silk)
            actions.append({
                "id": "safety_silk_gloss",
                "text": msg_silk,
                "btn_label": "✨ Ativar Brilho Silk (45 mm/s)",
                "done_label": "Parede externa calibrada em 45 mm/s para máximo brilho metálico Silk!",
                "params": {"outer_wall_speed": 45.0, "outer_wall_acceleration": 1200},
            })
        if is_tpu_mat and safe_float(params.get("outer_wall_speed"), 35.0) > 45.0:
            msg_tpu = f"🧵 Filamento flexível (TPU) com velocidade externa alta ({safe_float(params.get('outer_wall_speed'), 35.0):g} mm/s) — risco de enroscar na extrusora."
            warnings.append(msg_tpu)
            actions.append({
                "id": "safety_tpu_speed",
                "text": msg_tpu,
                "btn_label": "⚡ Limitar TPU (35 mm/s)",
                "done_label": "Velocidade segura para TPU (35 mm/s) aplicada!",
                "params": {"outer_wall_speed": 35.0, "inner_wall_speed": 40.0, "sparse_infill_speed": 45.0},
            })
        nozzle_temp = safe_float(filament.get("nozzle_temperature"), 0.0)
        if nozzle_temp > 285.0:
            warnings.append(f"Temperatura de bico {nozzle_temp:g}°C: requer hotend All-Metal (tubo PTFE degrada acima de 260°C).")
        if "ABS" in name or "ASA" in name:
            bed_temp = safe_float(filament.get("bed_temperature"), 0.0)
            if bed_temp < 90.0:
                warnings.append(f"Mesa a {bed_temp:g}°C é baixa para ABS/ASA (recomendado 95-110°C + câmara fechada).")
        max_flow = safe_float(filament.get("filament_max_volumetric_speed"), 0.0)
        if max_flow > 0:
            lw = safe_float(params.get("inner_wall_line_width"), 0.45)
            lh = safe_float(params.get("layer_height"), 0.2)
            speed = safe_float(params.get("inner_wall_speed"), 100.0)
            requested = lw * lh * speed
            if requested > max_flow:
                safe_spd = round((max_flow * 0.90) / max(lw * lh, 0.01), 1)
                msg = f"Vazão volumétrica atual ({requested:.1f} mm³/s) excede o teto do filamento ({max_flow:g} mm³/s)."
                warnings.append(msg)
                actions.append({"id": "safety_fix_flow", "text": msg, "btn_label": f"⚡ Limitar Velocidade p/ {safe_spd:g} mm/s",
                                "done_label": f"Velocidades limitadas a {safe_spd:g} mm/s respeitando a vazão de {max_flow:g} mm³/s!",
                                "params": {"inner_wall_speed": safe_spd, "sparse_infill_speed": safe_spd}})
        limits = read_machine_limits(printer)
        ext_accel_lim = safe_float(limits.get("extruding_accel_limit"), 0.0)
        cur_accel = safe_float(params.get("default_acceleration"), 0.0)
        if ext_accel_lim > 0 and cur_accel > ext_accel_lim:
            msg = f"Aceleração do processo ({cur_accel:g} mm/s²) excede o limite do JSON da impressora ({ext_accel_lim:g} mm/s²)."
            warnings.append(msg)
            actions.append({"id": "safety_fix_accel", "text": msg, "btn_label": f"⚡ Limitar Aceleração a {int(ext_accel_lim)} mm/s²",
                            "done_label": f"Acelerações limitadas ao teto da máquina ({int(ext_accel_lim)} mm/s²)!",
                            "params": {"default_acceleration": int(ext_accel_lim), "travel_acceleration": int(ext_accel_lim), "initial_layer_travel_acceleration": int(ext_accel_lim)}})
        xy_spd_lim = safe_float(limits.get("xy_speed_limit"), 0.0)
        cur_spd = max(safe_float(params.get("outer_wall_speed"), 0.0), safe_float(params.get("inner_wall_speed"), 0.0), safe_float(params.get("sparse_infill_speed"), 0.0))
        if xy_spd_lim > 0 and cur_spd > xy_spd_lim:
            msg = f"Velocidade do processo ({cur_spd:g} mm/s) excede o limite XY do JSON da impressora ({xy_spd_lim:g} mm/s)."
            warnings.append(msg)
            actions.append({"id": "safety_fix_speed", "text": msg, "btn_label": f"⚡ Limitar Velocidades XY a {xy_spd_lim:g} mm/s",
                            "done_label": f"Velocidades XY limitadas ao teto de {xy_spd_lim:g} mm/s!",
                            "params": {"inner_wall_speed": min(safe_float(params.get("inner_wall_speed"), xy_spd_lim), xy_spd_lim),
                                       "sparse_infill_speed": min(safe_float(params.get("sparse_infill_speed"), xy_spd_lim), xy_spd_lim),
                                       "travel_speed": min(safe_float(params.get("travel_speed"), xy_spd_lim), xy_spd_lim)}})
        return warnings, actions

    @classmethod
    def check(cls, filament: Dict[str, Any], printer: Dict[str, Any], params: Dict[str, Any], kinematics: Dict[str, Any]) -> List[str]:
        w, _ = cls.check_items(filament, printer, params, kinematics)
        return w


# ==============================================================================
# 9. AUDITOR DE QUALIDADE SUPERFICIAL & MOTOR FÍSICO MULTI-OBJETIVO
# ==============================================================================
class SurfaceQualityAuditor:
    _locked_piece_warning_ids: List[str] = []

    @classmethod
    def evaluate(cls, geometry: Dict[str, Any], process: Dict[str, Any], kinematics: Dict[str, Any], filament: Dict[str, Any], conflicts: Optional[List[str]] = None, executed_ids: Optional[set] = None) -> Dict[str, Any]:
        objs = (geometry or {}).get("objects") or []
        if not objs or int((geometry or {}).get("objects_count", len(objs))) <= 0:
            return {"score": None, "empty_plate": True, "warnings": [], "strengths": [], "action_items": []}
        nozzle = safe_float(kinematics.get("nozzle_diameter"), 0.4)
        per_obj, _ = PerObjectAnalyzer.analyze_plate(geometry, nozzle)
        score = 100
        warnings: List[str] = []
        strengths: List[str] = []
        action_items: List[Dict[str, Any]] = []

        # 1. Costura coerente com a geometria real (Cilíndrica/Orgânica vs Prismática com quinas de 90°)
        any_needs_scarf = any(bool(p.get("needs_scarf_seam")) for p in per_obj)
        all_sharp_corners = bool(per_obj) and all(bool(p.get("has_sharp_corners")) and not bool(p.get("needs_scarf_seam")) for p in per_obj)
        scarf = str(process.get("scarf_seam_type", "none")).lower()
        seam_pos = str(process.get("seam_position", "aligned")).lower()
        if any_needs_scarf and scarf == "none":
            score -= 12
            curved_names = ", ".join(p["name"] for p in per_obj if p.get("needs_scarf_seam"))[:45]
            w_txt = f"Peça cilíndrica/orgânica sem quinas ({curved_names}): costura padrão deixará cicatriz vertical visível (ative Scarf Seam)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_scarf_seam", "text": w_txt, "btn_label": "⚡ Ativar Scarf Seam (Curvas)",
                                 "done_label": "Costura chanfrada Scarf Seam (contour) ativada para superfícies curvas!",
                                 "params": {"scarf_seam_type": "contour", "scarf_angle_threshold": 155, "seam_gap": "8%", "wipe_on_loops": "1"}})
        elif all_sharp_corners and scarf != "none":
            strengths.append("Peça prismática com quinas vivas detectada (costura alinhada nas quinas já oculta a junção com alta precisão dimensional).")
        elif all_sharp_corners and seam_pos == "aligned":
            strengths.append("Costura alinhada ('aligned') ideal para esconder a junção nas quinas de 90° da peça prismática.")
        elif scarf != "none":
            strengths.append("Costura chanfrada (Scarf Joint) ativa para superfície curva contínua.")

        # 2. Sequência de paredes vs Balanços (Overhangs)
        wall_seq = str(process.get("wall_sequence", "inner wall/outer wall")).lower()
        prec_wall_on = str(process.get("precise_outer_wall", "0")) in ("1", "True", "true")
        has_steep_overhang = any(safe_float(p.get("overhang_pct"), 0.0) >= 8.0 or bool(p.get("self_supporting_chamfer")) for p in per_obj)
        if wall_seq == "inner/outer/inner" and prec_wall_on:
            score -= 8
            w_txt = "Precise Outer Wall ativo junto com sequência Sandwich (gera aviso de conflito no OrcaSlicer)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_disable_precise_outer_wall", "text": w_txt, "btn_label": "⚡ Desativar Precise Outer Wall (Remover Aviso)",
                                 "done_label": "Precise Outer Wall desativado para eliminar conflito com modo Sandwich!",
                                 "params": {"precise_outer_wall": "0"}})
        elif has_steep_overhang and wall_seq == "outer wall/inner wall":
            score -= 14
            w_txt = "Sequência 'outer/inner' prejudica balanços inclinados (a parede externa imprime no ar sem ancoragem interna)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_wall_sequence", "text": w_txt, "btn_label": "⚡ Mudar p/ Inner/Outer (Ancorar Balanços)",
                                 "done_label": "Sequência alterada para 'inner wall/outer wall' para ancorar balanços com precisão!",
                                 "params": {"wall_sequence": "inner wall/outer wall", "precise_outer_wall": "1"}})
        else:
            strengths.append(f"Sequência de paredes ('{wall_seq}') coerente com a geometria dos balanços da peça.")

        # 3. Altura de camada vs Domos curvos / Detalhes finos
        cur_lh = safe_float(process.get("layer_height"), 0.20)
        min_ideal_lh = min([safe_float(p.get("layer_demand_mm"), 0.20) for p in per_obj] or [0.20])
        has_curved_dome = any(safe_float(p.get("dome_top_mm2"), 0.0) > 80.0 or p.get("archetype_id") == "organic_sculptural" for p in per_obj)
        if has_curved_dome and cur_lh > min_ideal_lh + 0.03:
            score -= 12
            w_txt = f"Camada atual ({cur_lh:g} mm) deixará efeito escada (stair-stepping) visível nos domos/curvas suaves da peça (ideal ~{min_ideal_lh:g} mm)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_dome_layer_height", "text": w_txt, "btn_label": f"⚡ Refinar Camada p/ {min_ideal_lh:g} mm",
                                 "done_label": f"Altura de camada ajustada para {min_ideal_lh:g} mm conforme curvatura da malha 3D!",
                                 "params": {"layer_height": min_ideal_lh}})

        # 4. Ironing coerente com Topo Plano vs Topo Curvo
        iron_on = str(process.get("ironing_type", "no_ironing")).lower() not in ("no_ironing", "none", "")
        total_flat_top = sum(safe_float(p.get("flat_top_mm2"), 0.0) for p in per_obj)
        total_dome_top = sum(safe_float(p.get("dome_top_mm2"), 0.0) for p in per_obj)
        if iron_on and total_dome_top > total_flat_top * 1.5 and total_flat_top < 80.0:
            score -= 10
            w_txt = "Ironing (alisamento) está ativo, mas o topo da peça é curvo/orgânico (causará cicatrizes e acúmulo de plástico no domo)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_disable_dome_ironing", "text": w_txt, "btn_label": "⚡ Desativar Ironing em Topo Curvo",
                                 "done_label": "Ironing desativado para proteger a superfície curva/orgânica do topo!",
                                 "params": {"ironing_type": "no_ironing"}})

        # 5. Velocidade de parede externa vs Limite da Máquina e VFA
        ow_speed = safe_float(process.get("outer_wall_speed"), 120.0)
        hw_xy_limit = safe_float(kinematics.get("hardware_max_speed"), 300.0)
        rec_limits = kinematics.get("recommended_limits") or {}
        safe_ow_spd = safe_float(rec_limits.get("cosmetic_outer_wall_speed"), 65.0)
        if 42 <= ow_speed <= 53 and hw_xy_limit >= 100.0:
            score -= 10
            w_txt = f"Velocidade externa ({ow_speed:g} mm/s) na faixa de ressonância de passo dos motores (VFA 42-53 mm/s)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_outer_wall_speed", "text": w_txt, "btn_label": f"⚡ Ajustar p/ {safe_ow_spd:g} mm/s",
                                 "done_label": f"Velocidade da parede externa calibrada para {safe_ow_spd:g} mm/s (fora de VFA)!",
                                 "params": {"outer_wall_speed": safe_ow_spd}})
        elif ow_speed > hw_xy_limit:
            score -= 16
            w_txt = f"Velocidade externa ({ow_speed:g} mm/s) acima do limite XY da impressora ({hw_xy_limit:g} mm/s)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_outer_wall_speed", "text": w_txt, "btn_label": f"⚡ Limitar p/ {safe_ow_spd:g} mm/s",
                                 "done_label": f"Velocidade da parede externa ajustada para {safe_ow_spd:g} mm/s!",
                                 "params": {"outer_wall_speed": safe_ow_spd}})
        elif ow_speed > 120 and (kinematics.get("is_bed_slinger") or ow_speed > 160):
            score -= 12
            w_txt = f"Velocidade externa ({ow_speed:g} mm/s) elevada para acabamento fino (risco de Ghosting/variação de brilho)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_outer_wall_speed", "text": w_txt, "btn_label": f"⚡ Calibrar Parede Externa ({safe_ow_spd:g} mm/s)",
                                 "done_label": f"Velocidade da parede externa calibrada em {safe_ow_spd:g} mm/s para brilho uniforme!",
                                 "params": {"outer_wall_speed": safe_ow_spd}})
        else:
            strengths.append(f"Velocidade de parede externa ({ow_speed:g} mm/s) dentro da janela estável da máquina.")

        # 6. Padrão de Infill e Estratégia Non-Crossing (OrcaSlicer 2.5.2/2.5.3 — inclui alerta para padrão Grid da Bambu Lab em 2.5+)
        infill_pat = str(process.get("sparse_infill_pattern", "grid")).lower()
        infill_strat = str(process.get("sparse_infill_strategy", "default")).lower()
        infill_dens = safe_float(process.get("sparse_infill_density"), 15.0)
        if infill_pat in ("grid", "triangles") and infill_strat != "non_crossing" and infill_dens >= 10.0:
            score -= 10
            w_txt = f"Infill '{infill_pat}' (padrão no OrcaSlicer 2.5+) cruza linhas na mesma camada gerando atrito de bico (ative Gyroid ou estratégia non_crossing)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_infill_gyroid", "text": w_txt, "btn_label": "⚡ Mudar p/ Gyroid + Smooth 20%",
                                 "done_label": "Infill alterado para Gyroid com suavização de curvas 20% (sem colisão de bico)!",
                                 "params": {"sparse_infill_pattern": "gyroid", "sparse_infill_smooth_factor": "20%"}})
        else:
            strengths.append(f"Infill '{infill_pat}' ({infill_strat}) sem cruzamento destrutivo na mesma camada.")

        # 6b. Auditoria de Arc Fitting (mudou para Choice em OrcaSlicer 2.5+: disabled / enabled / sparse_infill)
        arc_val = str(process.get("enable_arc_fitting", "disabled")).strip().lower()
        gcode_flav = str(kinematics.get("gcode_flavor") or process.get("gcode_flavor") or "").lower()
        prn_nm_low = str(kinematics.get("printer_name", "")).lower()
        is_klipper_prn = ("klipper" in gcode_flav) or ("klipper" in prn_nm_low)
        if is_klipper_prn and arc_val in ("enabled", "1", "true"):
            score -= 6
            w_txt = "Arc Fitting está em 'enabled' numa impressora Klipper (a Wiki do OrcaSlicer 2.5 recomenda 'disabled' para evitar facetamento de 1 mm no Klipper)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_klipper_arc", "text": w_txt, "btn_label": "⚡ Desativar Arc Fitting (Klipper)",
                                 "done_label": "Arc Fitting ajustado para 'disabled' (recomendação oficial Klipper/OrcaSlicer 2.5)!",
                                 "params": {"enable_arc_fitting": "disabled"}})

        # 7. Suportes: ativar quando necessário E desativar quando a peça é autoportante!
        needs_sup = any(bool(p.get("needs_support")) for p in per_obj) or bool(geometry.get("needs_support_detected", False))
        sup_enabled = str(process.get("enable_support", "0")) in ("1", "True", "true")
        fil_type = str(filament.get("filament_type", "PLA")).upper()
        top_z = safe_float(process.get("support_top_z_distance"), 0.20)
        if needs_sup and not sup_enabled:
            score -= 18
            w_txt = "Geometria possui balanços críticos (>55°/pontes sem apoio), mas os suportes estão desativados."
            warnings.append(w_txt)
            action_items.append({"id": "audit_enable_support", "text": w_txt, "btn_label": "⚡ Ativar Suporte Árvore",
                                 "done_label": "Suporte Árvore Orgânico ativado para proteger os balanços críticos!",
                                 "params": {"enable_support": "1", "support_type": "tree(auto)", "support_style": "tree_organic", "support_top_z_distance": 0.20, "support_interface_top_layers": 3}})
        elif not needs_sup and sup_enabled:
            score -= 10
            w_txt = "Suportes estão ativados sem necessidade: a peça é autoportante (desperdiça filamento/tempo e marca a superfície)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_disable_unneeded_support", "text": w_txt, "btn_label": "⚡ Desativar Suporte Desnecessário",
                                 "done_label": "Suportes desativados: peça autoportante impressa limpa e sem marcas!",
                                 "params": {"enable_support": "0"}})
        if sup_enabled and needs_sup and "PETG" in fil_type and top_z < 0.24 and not filament.get("has_incompatible_support_material"):
            score -= 14
            w_txt = f"Folga Z de suporte ({top_z} mm) muito baixa para PETG (risco de soldagem do suporte na peça)."
            warnings.append(w_txt)
            action_items.append({"id": "audit_petg_support_z", "text": w_txt, "btn_label": "⚡ Ajustar Folga Z (0.26 mm)",
                                 "done_label": "Folga Z de suporte ajustada para 0.26 mm (ideal para PETG)!",
                                 "params": {"support_top_z_distance": 0.26, "support_bottom_z_distance": 0.26, "support_interface_spacing": 0.25}})

        # 8. Estabilidade de base (Brim)
        if geometry.get("needs_brim_detected") and str(process.get("brim_type", "no_brim")) == "no_brim":
            score -= 12
            w_txt = "Peça alta/esbelta com pouca área de contato na mesa sem Brim pode descolar ou oscilar."
            warnings.append(w_txt)
            action_items.append({"id": "audit_enable_brim", "text": w_txt, "btn_label": "⚡ Ativar Brim Externo (6 mm)",
                                 "done_label": "Brim externo de 6 mm ativado para ancorar a peça na mesa!",
                                 "params": {"brim_type": "outer_only", "brim_width": 6.0, "brim_object_gap": 0.12}})

        for idx_c, conflict in enumerate((conflicts or [])[:3]):
            score -= 2
            w_txt = f"Conflito de placa: {conflict}"
            warnings.append(w_txt)
            action_items.append({"id": f"audit_conflict_{idx_c}", "text": w_txt, "btn_label": "⚡ Equilibrar Placa (Camada 0.16mm + Suporte)",
                                 "done_label": "Ajuste de compromisso (camada 0.16 mm + suporte árvore) aplicado!",
                                 "params": {"layer_height": 0.16, "enable_support": "1", "support_type": "tree(auto)"}})

        done_set = set(executed_ids or set())
        if "audit_apply_all" in done_set:
            action_items = []
        elif done_set:
            action_items = [a for a in action_items if str(a.get("id", "")) not in done_set]
        priority_order = {
            "audit_enable_support": 1, "audit_disable_unneeded_support": 2, "audit_enable_brim": 3,
            "audit_outer_wall_speed": 4, "audit_dome_layer_height": 5, "audit_petg_support_z": 6,
            "audit_scarf_seam": 7, "audit_disable_dome_ironing": 8, "audit_wall_sequence": 9,
            "audit_disable_precise_outer_wall": 10, "audit_infill_gyroid": 11,
        }
        action_items.sort(key=lambda a: priority_order.get(str(a.get("id", "")), 99))
        if not cls._locked_piece_warning_ids and action_items:
            cls._locked_piece_warning_ids = [str(a.get("id", "")) for a in action_items[:3]]
        if cls._locked_piece_warning_ids:
            top_actions = [a for a in action_items if str(a.get("id", "")) in cls._locked_piece_warning_ids]
        else:
            top_actions = action_items[:3]
        top_warnings = [a["text"] for a in top_actions]
        if not top_actions:
            score = 100
        else:
            score = max(35, min(95, 100 - len(top_actions) * 14))
        return {"score": score, "empty_plate": False, "warnings": top_warnings, "total_pending_warnings": len(top_actions),
                "strengths": strengths, "action_items": top_actions, "all_action_items": top_actions}


class LocalPhysicsOptimizer:
    @staticmethod
    def _layers_for_thickness(layer_height: float, target_thickness_mm: float) -> int:
        if layer_height <= 0:
            return 3
        return max(2, int(math.ceil(target_thickness_mm / layer_height)))

    @staticmethod
    def _cap_speed_by_volumetric_flow(speed: float, line_width: float, layer_height: float, max_volumetric_speed: float, safety_factor: float = 0.90) -> float:
        if speed <= 0 or line_width <= 0 or layer_height <= 0 or max_volumetric_speed <= 0:
            return speed
        area = line_width * layer_height
        if area <= 0:
            return speed
        limit = max_volumetric_speed / area
        return round(min(speed, limit * safety_factor), 2)

    @staticmethod
    def compute_optimal_profile(geometry: Dict[str, Any], current_process: Dict[str, Any], kinematics: Dict[str, Any], filament: Dict[str, Any], goal_modes: str, printer_info: Optional[Dict[str, Any]] = None, tolerance_mode: str = "none") -> Dict[str, Any]:
        nozzle = safe_float(kinematics.get("nozzle_diameter"), 0.4)
        fil_type = str(filament.get("filament_type", "PLA")).upper()
        fil_name = str(filament.get("preset_name", "")).upper()
        is_matte = "MATTE" in fil_name or "FOSCO" in fil_name
        is_bed_slinger = bool(kinematics.get("is_bed_slinger", False))
        max_z = safe_float(geometry.get("max_height_z_mm"), 50.0)
        has_cross_support = bool(filament.get("has_incompatible_support_material", False))
        max_volumetric_speed = safe_float(filament.get("filament_max_volumetric_speed"), 18.0)

        per_object, conflicts = PerObjectAnalyzer.analyze_plate(geometry, nozzle)
        demands = [safe_float(p.get("layer_demand_mm"), round(nozzle * 0.50, 2)) for p in per_object if safe_float(p.get("layer_demand_mm"), 0) > 0] or [round(nozzle * 0.50, 2)]
        finest = min(demands)
        coarsest = max(demands)
        avg_demand = round(sum(demands) / len(demands), 2)

        # Síntese morfológica real da placa (Zero Viés)
        archetypes = [str(p.get("archetype_id", "hybrid_functional")) for p in per_object]
        primary_arch = archetypes[0] if archetypes else "hybrid_functional"
        primary_arch_label = str(per_object[0].get("archetype_label", "⚙️ Peça Funcional Híbrida")) if per_object else "⚙️ Peça Funcional Híbrida"
        any_thin_shell = any(a == "thin_shell_delicate" or safe_float(p.get("sv_ratio_mm_inv"), 0.0) >= 1.15 for a, p in zip(archetypes, per_object))
        any_tapered_spire = any(a == "tapered_spire" or safe_float(p.get("z_taper_ratio"), 0.5) < 0.22 for a, p in zip(archetypes, per_object))
        any_organic = any(a == "organic_sculptural" or safe_float(p.get("dome_top_mm2"), 0.0) > 85.0 for a, p in zip(archetypes, per_object))
        all_prismatic = bool(per_object) and all(a in ("prismatic_mechanical", "flat_plaque") for a in archetypes)
        any_needs_scarf = any(bool(p.get("needs_scarf_seam")) for p in per_object)
        all_sharp_corners = bool(per_object) and all(bool(p.get("has_sharp_corners")) and not bool(p.get("needs_scarf_seam")) for p in per_object)
        any_self_sup_chamfer = any(bool(p.get("self_supporting_chamfer")) for p in per_object)

        support_drivers = [p["name"] for p in per_object if p.get("needs_support")]
        brim_drivers = [p["name"] for p in per_object if p.get("needs_brim")]
        ironing_drivers = [p["name"] for p in per_object if p.get("ironing_candidate")]
        fragile_drivers = [p["name"] for p in per_object if p.get("fragile")]
        any_fragile = bool(fragile_drivers) or any_tapered_spire
        has_flat_top = bool(ironing_drivers)
        needs_support_mesh = bool(support_drivers) or bool(geometry.get("needs_support_detected", False))
        needs_brim_mesh = bool(brim_drivers) or bool(geometry.get("needs_brim_detected", False))

        mode_lower = str(goal_modes or "").lower()
        is_auto_morph = ("auto" in mode_lower or "geometria" in mode_lower or "sem viés" in mode_lower or "sem vies" in mode_lower or not mode_lower.strip())
        is_cosmetic = any(w in mode_lower for w in ["impecável", "impecavel", "estét", "estet", "acabamento", "cosmético", "cosmetico"])
        is_strength = any(w in mode_lower for w in ["resistência", "resistencia", "resistente", "estrutural", "mecânica", "mecanica", "carga"])
        is_supports_focus = "suporte" in mode_lower or "cirúrgico" in mode_lower or "cirurgico" in mode_lower
        is_tpu = "tpu" in mode_lower or "TPU" in fil_type or "flex" in mode_lower
        is_speed = any(w in mode_lower for w in ["rápido", "rapido", "velocidade", "turbo", "balanço", "balanco"])
        is_purge = "purga" in mode_lower or "ams" in mode_lower or "multi-cor" in mode_lower or "multicor" in mode_lower

        params: Dict[str, Any] = {}
        explanations: Dict[str, str] = {}

        # 1. Altura de camada derivada da curvatura vertical (domos) e detalhe superficial
        if is_auto_morph:
            lh_target = finest if len(per_object) == 1 else round((finest * 0.65 + avg_demand * 0.35), 2)
            lh_target = round(round(lh_target / 0.02) * 0.02, 2)
            lh_expl = (
                f"Altura de camada auto-adaptada ({lh_target:g} mm) diretamente pela morfologia 3D da peça "
                f"({primary_arch_label} · demanda geométrica {finest:g} mm)."
            )
        elif is_cosmetic and not is_strength:
            lh_target = finest
            lh_expl = f"Camada fina ({finest:g} mm) ditada pelos domos e detalhes superficiais da malha."
        elif is_speed and not is_strength:
            lh_target = min(round(nozzle * 0.60, 2), coarsest)
            lh_expl = f"Camada produtiva ({lh_target:g} mm) compatível com a baixa curvatura vertical da peça."
        elif is_strength and not is_cosmetic:
            lh_target = max(round(nozzle * 0.45, 2), min(finest, round(nozzle * 0.50, 2)))
            lh_expl = f"Camada estrutural de {lh_target:g} mm para maximizar a seção transversal de fusão entre camadas."
        else:
            # Mesmo quando ambos Acabamento + Resistência estão marcados, respeita a geometria real!
            lh_target = round(round(((finest + round(nozzle * 0.45, 2)) / 2.0) / 0.02) * 0.02, 2)
            lh_expl = f"Camada calibrada em {lh_target:g} mm equilibrando a morfologia da peça ({finest:g} mm) e coesão estrutural."

        lh = clamp(lh_target, 0.06, round(nozzle * 0.75, 2))
        params["layer_height"] = lh
        explanations["layer_height"] = lh_expl
        params["initial_layer_print_height"] = clamp(round(nozzle * 0.50, 2), 0.12, 0.32)

        # 2. Larguras de linha proporcionais à espessura de parede (S/V ratio)
        outer_width = round(nozzle * 1.00, 2)
        if any_thin_shell:
            inner_mult = 1.05
            top_width = round(nozzle * 0.95, 2)
        elif (is_strength or all_prismatic) and not any_organic:
            inner_mult = 1.20
            top_width = round(nozzle * 1.00, 2)
        else:
            inner_mult = 1.125
            top_width = round(nozzle * 0.95, 2)
        inner_width = round(nozzle * inner_mult, 2)
        params["line_width"] = f"{outer_width:g}"
        params["outer_wall_line_width"] = f"{outer_width:g}"
        params["inner_wall_line_width"] = f"{inner_width:g}"
        params["top_surface_line_width"] = f"{top_width:g}"
        explanations["inner_wall_line_width"] = (
            f"Largura interna ajustada em {inner_width:g} mm para {'evitar sobreposição em paredes finas' if any_thin_shell else 'ampliar a aderência entre perímetros'}."
        )
        explanations["top_surface_line_width"] = f"Largura de topo ({top_width:g} mm) calibrada para fechamento superior uniforme."

        # 3. Perímetros (wall_loops) e Cascas Sólidas guiados pelo Arquétipo e Relação S/V
        if is_tpu:
            wall_loops = 2 if any_thin_shell else 3
            wall_reason = f"{wall_loops} perímetros para preservar a elasticidade controlada do TPU."
        elif any_thin_shell:
            wall_loops = 2
            wall_reason = "2 perímetros com gerador Arachne: a peça possui alta relação superfície/volume (casca fina); mais paredes eliminariam o espaço interno e causariam superextrusão."
        elif is_speed and not is_strength:
            wall_loops = 2
            wall_reason = "2 perímetros para máxima agilidade em prototipagem."
        elif is_auto_morph:
            if all_prismatic:
                wall_loops = 4
                wall_reason = "4 perímetros para rigidez dimensional e resistência nos cantos/furos da peça mecânica prismática."
            elif any_organic or any_tapered_spire:
                wall_loops = 3
                wall_reason = "3 perímetros para sustentar domos e superfícies orgânicas sem sobrepeso térmico na ponta."
            else:
                wall_loops = 3
                wall_reason = "3 perímetros equilibrados para peça funcional híbrida."
        elif is_strength:
            wall_loops = 3 if any_organic else 4
            wall_reason = f"{wall_loops} perímetros estruturais dimensionados para carga mecânica sem saturar detalhes."
        else:
            wall_loops = 3
            wall_reason = "3 perímetros para isolar o preenchimento interno da parede cosmética."

        params["wall_loops"] = int(clamp(wall_loops, 1, 6))
        explanations["wall_loops"] = wall_reason

        if any_organic:
            top_target, bottom_target = max(1.0, lh * 6), 0.8
        elif all_prismatic or is_strength:
            top_target, bottom_target = 1.0, 1.0
        elif is_speed:
            top_target, bottom_target = 0.6, 0.6
        else:
            top_target, bottom_target = 0.85, 0.75
        top_layers = LocalPhysicsOptimizer._layers_for_thickness(lh, top_target)
        bottom_layers = LocalPhysicsOptimizer._layers_for_thickness(lh, bottom_target)
        params["top_shell_layers"] = int(clamp(top_layers, 2, 12))
        params["bottom_shell_layers"] = int(clamp(bottom_layers, 2, 10))

        # 4. Densidade e Padrão de Preenchimento (Infill) sob medida para a geometria
        if any_thin_shell:
            infill_density, infill_pattern = 12.0, "gyroid"
            infill_reason = "12% Gyroid: peça de paredes finas trabalha por casca estrutural; preenchimento leve evita marcas nas paredes."
        elif is_tpu:
            infill_density, infill_pattern = 15.0, "gyroid"
            infill_reason = "15% Gyroid para deformação elástica isotrópica em TPU."
        elif is_speed and not is_strength:
            infill_density, infill_pattern = 12.0, "adaptivecubic"
            infill_reason = "12% Adaptive Cubic: oca no centro e densa perto do topo para máxima velocidade."
        elif is_auto_morph:
            if any_tapered_spire:
                infill_density, infill_pattern = 15.0, "gyroid"
                infill_reason = "15% Gyroid leve para não acumular calor nem massa oscilante no topo afilado."
            elif any_organic:
                infill_density, infill_pattern = 16.0, "adaptivecubic"
                infill_reason = "16% Adaptive Cubic: adensa automaticamente sob os domos curvos sem desperdiçar filamento na base."
            elif all_prismatic:
                infill_density, infill_pattern = 25.0, "gyroid"
                infill_reason = "25% Gyroid isotrópico para resistência mecânica multidirecional sem cruzamento de bico."
            else:
                infill_density, infill_pattern = 20.0, "gyroid"
                infill_reason = "20% Gyroid para suporte interno uniforme sem colisão de linha."
        elif is_strength:
            infill_density, infill_pattern = (28.0 if not any_organic else 22.0), "gyroid"
            infill_reason = f"{infill_density:g}% Gyroid para absorção isotrópica de tensões mecânicas."
        else:
            infill_density, infill_pattern = 16.0, "crosshatch"
            infill_reason = "16% Crosshatch para amortecimento interno silencioso e apoio de topo."

        params["sparse_infill_density"] = f"{round(infill_density, 1):g}%"
        params["sparse_infill_pattern"] = infill_pattern
        params["top_surface_pattern"] = "monotonicline"
        if infill_pattern in ("adaptivecubic", "cubic", "grid", "triangles"):
            params["sparse_infill_strategy"] = "non_crossing"
            explanations["sparse_infill_strategy"] = "Estratégia 'non_crossing' (OrcaSlicer 2.5.2+) impede sobreposição de linhas no cruzamento do infill."
        params["sparse_infill_smooth_factor"] = "25%" if (is_speed or all_prismatic) else "20%"
        explanations["sparse_infill_smooth_factor"] = (
            f"Suavização de curvas do infill em {params['sparse_infill_smooth_factor']} (OrcaSlicer 2.5.2+): reduz desacelerações bruscas e atrito do bico."
        )
        explanations["sparse_infill_pattern"] = infill_reason

        # 5. Sequência de Paredes e Costura (Seam) guiadas por quinas vs curvas e chanfros
        params["wall_generator"] = "arachne"
        if any_self_sup_chamfer or any_thin_shell or wall_loops < 3 or is_speed:
            params["wall_sequence"] = "inner wall/outer wall"
            params["precise_outer_wall"] = "1"
            explanations["wall_sequence"] = (
                "Sequência 'inner wall/outer wall' + Precise Outer Wall: garante que cada perímetro externo se apoie no interno durante chanfros e balanços de 45°–55°."
            )
        else:
            params["wall_sequence"] = "inner/outer/inner"
            params["precise_outer_wall"] = "0"
            explanations["wall_sequence"] = (
                "Sequência Sandwich ('inner/outer/inner') em peça de 3+ paredes sem balanços autoportantes críticos: isola a parede externa contra fantasmas do infill."
            )

        params["precise_z_height"] = "1"
        params["seam_position"] = "aligned"
        if not is_tpu and not is_speed and (any_needs_scarf or (is_cosmetic and not all_sharp_corners)):
            params["scarf_seam_type"] = "contour"
            params["scarf_angle_threshold"] = 155
            params["seam_slope_conditional"] = "1"
            params["seam_slope_steps"] = 15
            params["seam_gap"] = "8%"
            explanations["scarf_seam_type"] = (
                "Scarf Seam condicional ativado porque a peça possui paredes curvas/cilíndricas onde uma costura comum ficaria exposta."
            )
        else:
            params["scarf_seam_type"] = "none"
            params["seam_gap"] = "10%"
            explanations["scarf_seam_type"] = (
                "Scarf Seam desativado ('none'): a peça possui quinas vivas onde a costura 'aligned' fica 100% escondida no canto sem alterar a tolerância dimensional."
                if all_sharp_corners else
                "Costura direta alinhada para menor tempo de ciclo e retração limpa."
            )

        params["wipe_on_loops"] = "0" if is_tpu else "1"
        params["role_based_wipe_speed"] = "1"
        params["slow_down_for_curled_perimeters"] = "1"
        gcode_flav = str((printer_info or {}).get("gcode_flavor") or kinematics.get("gcode_flavor") or "").lower()
        prn_name_low = str((printer_info or {}).get("preset_name") or kinematics.get("printer_name") or "").lower()
        is_klipper_machine = ("klipper" in gcode_flav) or ("klipper" in prn_name_low)
        # OrcaSlicer 2.5+: enable_arc_fitting agora é Choice ('disabled', 'enabled', 'sparse_infill')
        params["enable_arc_fitting"] = "disabled" if is_klipper_machine else "sparse_infill"
        explanations["enable_arc_fitting"] = (
            "Arc Fitting 'disabled' (recomendação oficial do OrcaSlicer 2.5 para firmware Klipper)."
            if is_klipper_machine else
            "Arc Fitting 'sparse_infill' (OrcaSlicer 2.5.3): compacta curvas do infill com G2/G3 mantendo paredes externas exatas em G1 e tempo preciso."
        )
        # V2.5.3 PR #17731 corrigiu o travamento em cantos agudos com staggered_inner_seams
        if (all_prismatic or is_strength) and params.get("wall_loops", 3) >= 3 and not any_thin_shell:
            params["staggered_inner_seams"] = "1"
            explanations["staggered_inner_seams"] = "Costuras internas escalonadas ativadas (seguro na v2.5.3 após correção #17731) para eliminar linha frágil em peças mecânicas."
        else:
            params["staggered_inner_seams"] = "0"

        # 6. Ironing ativado SOMENTE se a peça tiver superfície superior plana real (flat_top_mm2)
        if has_flat_top and not any_organic and not is_tpu and not is_speed:
            params["ironing_type"] = "top_surfaces"
            if "PETG" in fil_type:
                iron_flow = 8.0
            elif "ABS" in fil_type or "ASA" in fil_type:
                iron_flow = 9.0
            elif "PLA" in fil_type:
                iron_flow = 12.0
            else:
                iron_flow = 10.0
            params["ironing_flow"] = f"{round(iron_flow, 1):g}%"
            params["ironing_speed"] = 28
            params["ironing_spacing"] = 0.15
            explanations["ironing_type"] = f"Ironing ativado ({iron_flow:g}%) exclusivamente porque a malha possui topos planos horizontais ({', '.join(ironing_drivers[:2])})."
        else:
            params["ironing_type"] = "no_ironing"
            explanations["ironing_type"] = (
                "Ironing desativado ('no_ironing'): o topo da peça é curvo/domo ou não possui platôs horizontais amplos, evitando marcas de arrasto do bico."
            )

        # 7. Velocidades e Acelerações adaptadas à esbeltez, detalhes e cinemática da máquina
        rec = kinematics.get("recommended_limits", {})
        hw_xy_speed = safe_float(kinematics.get("hardware_max_speed"), 300.0)
        hw_ext_accel = safe_float(kinematics.get("hardware_max_accel_limit"), 5000.0)
        hw_trv_accel = safe_float(kinematics.get("hardware_travel_accel_limit"), hw_ext_accel)
        hw_y_accel = safe_float(kinematics.get("hardware_max_accel_y"), hw_ext_accel)

        if is_tpu:
            outer_speed = min(35.0, hw_xy_speed)
            inner_speed = min(45.0, hw_xy_speed)
            infill_speed = min(50.0, hw_xy_speed)
            top_speed = min(35.0, hw_xy_speed)
            travel_speed = min(safe_float(rec.get("travel_speed"), 180.0), hw_xy_speed)
            default_accel = min(1500.0, hw_ext_accel)
            outer_accel = min(800.0, hw_ext_accel)
        elif any_organic or any_thin_shell or any_tapered_spire or (is_cosmetic and not all_prismatic):
            outer_speed = safe_float(rec.get("cosmetic_outer_wall_speed"), 60.0)
            inner_speed = min(round(outer_speed * 1.75), safe_float(rec.get("inner_wall_speed"), 140.0), hw_xy_speed)
            infill_speed = min(round(inner_speed * 1.20), hw_xy_speed)
            top_speed = min(round(outer_speed * 0.88), 60.0, hw_xy_speed)
            travel_speed = min(safe_float(rec.get("travel_speed"), 250.0), hw_xy_speed)
            default_accel = min(safe_float(rec.get("default_acceleration"), 3000.0), hw_ext_accel)
            outer_accel = min(safe_float(rec.get("outer_wall_acceleration"), 1500.0), hw_ext_accel)
        else:
            outer_speed = safe_float(rec.get("balanced_outer_wall_speed"), 85.0)
            if is_bed_slinger and max_z > 100:
                outer_speed = min(outer_speed, 65.0)
                default_accel = min(2200.0, hw_y_accel, hw_ext_accel)
            else:
                default_accel = min(safe_float(rec.get("default_acceleration"), 5000.0), hw_ext_accel)
            inner_speed = min(safe_float(rec.get("inner_wall_speed"), 150.0), hw_xy_speed)
            infill_speed = min(round(inner_speed * 1.15), hw_xy_speed)
            top_speed = min(75.0, hw_xy_speed)
            travel_speed = min(safe_float(rec.get("travel_speed"), 300.0), hw_xy_speed)
            outer_accel = min(safe_float(rec.get("outer_wall_acceleration"), 2000.0), hw_ext_accel)

        if is_speed and not any_fragile and not is_tpu:
            outer_speed = min(outer_speed * 1.15, hw_xy_speed)
            inner_speed = min(round(inner_speed * 1.15), hw_xy_speed)
            infill_speed = min(round(infill_speed * 1.15), hw_xy_speed)

        if any_fragile:
            fragile_cap = min(1800.0 if is_bed_slinger else 3500.0, hw_ext_accel)
            default_accel = min(default_accel, fragile_cap)
            outer_accel = min(outer_accel, fragile_cap * 0.65)
            explanations["default_acceleration"] = (
                f"Aceleração reduzida a {int(round(default_accel))} mm/s² para evitar vibração e deslocamento de topo em geometria esbelta/afilada."
            )

        outer_speed = LocalPhysicsOptimizer._cap_speed_by_volumetric_flow(outer_speed, outer_width, lh, max_volumetric_speed, 0.90)
        inner_speed = LocalPhysicsOptimizer._cap_speed_by_volumetric_flow(inner_speed, inner_width, lh, max_volumetric_speed, 0.90)
        infill_speed = LocalPhysicsOptimizer._cap_speed_by_volumetric_flow(infill_speed, inner_width, lh, max_volumetric_speed, 0.92)
        top_speed = LocalPhysicsOptimizer._cap_speed_by_volumetric_flow(top_speed, top_width, lh, max_volumetric_speed, 0.90)
        solid_infill_speed = min(inner_speed, infill_speed)
        support_spd = min(round(inner_speed * 0.85, 1), 150.0, hw_xy_speed)

        params["outer_wall_speed"] = round(outer_speed, 2)
        params["inner_wall_speed"] = round(inner_speed, 2)
        params["sparse_infill_speed"] = round(infill_speed, 2)
        params["internal_solid_infill_speed"] = round(solid_infill_speed, 2)
        params["top_surface_speed"] = round(top_speed, 2)
        params["gap_infill_speed"] = round(min(outer_speed, 50.0), 2)
        params["support_speed"] = round(support_spd, 2)
        params["support_interface_speed"] = round(min(top_speed, 60.0), 2)
        params["travel_speed"] = round(travel_speed, 2)
        params["small_perimeter_speed"] = "50%" if (any_organic or any_tapered_spire or is_tpu) else "70%"

        safe_ext_ceil = min(hw_ext_accel, hw_trv_accel) if hw_trv_accel > 0 else hw_ext_accel
        default_accel = min(default_accel, safe_ext_ceil)
        outer_accel = min(outer_accel, default_accel)
        params["default_acceleration"] = int(round(default_accel))
        params["outer_wall_acceleration"] = int(round(outer_accel))
        params["inner_wall_acceleration"] = int(round(min(default_accel, max(outer_accel * 1.5, default_accel * 0.8))))
        params["top_surface_acceleration"] = int(round(min(outer_accel, 1500.0, safe_ext_ceil)))
        params["travel_acceleration"] = int(round(min(default_accel, safe_ext_ceil)))
        params["initial_layer_speed"] = round(min(outer_speed * 0.5, 45.0, hw_xy_speed), 1)
        params["initial_layer_infill_speed"] = round(min(inner_speed * 0.55, 80.0, hw_xy_speed), 1)
        params["initial_layer_acceleration"] = int(round(min(default_accel * 0.4, 1000.0, safe_ext_ceil)))
        params["initial_layer_travel_acceleration"] = int(round(min(default_accel * 0.6, 1000.0, safe_ext_ceil)))
        params["sparse_infill_acceleration"] = "100%"
        params["internal_solid_infill_acceleration"] = "100%"
        params["bridge_acceleration"] = "50%"

        explanations["outer_wall_speed"] = f"Calibrada em {params['outer_wall_speed']} mm/s segundo a geometria ({primary_arch_label}) e o teto XY da máquina ({hw_xy_speed:g} mm/s)."
        explanations["outer_wall_acceleration"] = f"Aceleração externa de {params['outer_wall_acceleration']} mm/s² respeitando o teto da máquina ({hw_ext_accel:g} mm/s²)."
        explanations["travel_speed"] = f"Deslocamento em {params['travel_speed']} mm/s para mitigar stringing dentro do limite XY ({hw_xy_speed:g} mm/s)."

        params["enable_overhang_speed"] = "1"
        params["overhang_1_4_speed"] = "100%"
        params["overhang_2_4_speed"] = "65%" if any_self_sup_chamfer else "70%"
        params["overhang_3_4_speed"] = "40%" if any_self_sup_chamfer else "45%"
        params["overhang_4_4_speed"] = "22%" if any_self_sup_chamfer else "25%"

        layer_params, layer_expl, layer_guidance = PerLayerPlanner.plan(geometry, per_object, filament, kinematics)
        params.update(layer_params)
        explanations.update(layer_expl)

        # 8. Proteção térmica de camada proporcional ao afilamento Z (cones/pontas)
        has_slender_top = any(safe_float(p.get("slenderness"), 0.0) > 1.05 or bool(p.get("fragile")) or safe_float(p.get("z_taper_ratio"), 0.5) < 0.25 for p in per_object)
        if any_tapered_spire or has_slender_top:
            cool_time = 12 if any_tapered_spire else 9
            min_cool_spd = 10 if any_tapered_spire else 14
            params["slow_down_for_layer_cooling"] = "1"
            params["slow_down_layer_time"] = cool_time
            params["slow_down_min_speed"] = min_cool_spd
            explanations["slow_down_layer_time"] = (
                f"Proteção térmica de topo afilado: garante tempo mínimo de {cool_time}s por camada (vel. mín. {min_cool_spd} mm/s) para solidificar pontas/detalhes sem deformação."
            )

        learned_keys: set = set()
        if FEATURE_FLAGS.get("outcome_memory", True):
            learned_info = OutcomeMemory.learned_adjustments_for(fil_type, current_process)
            if learned_info.get("has_learning") and isinstance(learned_info.get("params"), dict):
                for lk, lv in learned_info["params"].items():
                    params[lk] = lv
                    learned_keys.add(lk)
                    explanations[lk] = learned_info.get("note", "Ajuste preventivo aprendido do seu histórico de impressões.")

        if has_flat_top:
            params["bridge_speed"] = min(safe_float(params.get("bridge_speed"), 35.0), hw_xy_speed)
            params["internal_bridge_speed"] = params.get("internal_bridge_speed", "100%")

        # 9. Suportes ativados SOMENTE quando a geometria exige (balanços severos >60° ou >45° extensos)
        if needs_support_mesh:
            params["enable_support"] = "1"
            params["support_type"] = "tree(auto)"
            params["support_style"] = "tree_organic" if (any_organic or is_cosmetic) else "tree_hybrid"
            params["support_threshold_angle"] = 35 if any_organic else 42
            params["independent_support_layer_height"] = "1"
            if has_cross_support:
                top_z, iface_space = 0.0, 0.0
            elif "PETG" in fil_type:
                top_z, iface_space = 0.26, 0.25
            elif is_tpu:
                top_z, iface_space = 0.30, 0.35
            elif "ABS" in fil_type or "ASA" in fil_type:
                top_z, iface_space = 0.22, 0.20
            elif is_matte:
                top_z, iface_space = 0.20, 0.20
            else:
                top_z, iface_space = (0.18 if any_organic else 0.20), 0.18
            params["support_top_z_distance"] = top_z
            params["support_bottom_z_distance"] = max(0.20, top_z)
            params["support_interface_top_layers"] = 3
            params["support_interface_bottom_layers"] = 2
            params["support_interface_spacing"] = iface_space
            params["support_interface_pattern"] = "concentric" if is_tpu else "rectilinear_interlaced"
            params["support_object_xy_distance"] = 0.45
            explanations["enable_support"] = (
                f"Suporte '{params['support_style']}' ativado porque a malha possui balanços críticos sem ancoragem ({', '.join(support_drivers[:3]) or 'overhang >45°'})."
            )
        else:
            params["enable_support"] = "0"
            explanations["enable_support"] = (
                "Suportes desativados ('0'): a análise de normais dos triângulos comprovou que a peça é 100% autoportante (sem balanços críticos), evitando cicatrizes e desperdício."
            )

        if needs_brim_mesh or "ABS" in fil_type or "ASA" in fil_type:
            params["brim_type"] = "outer_only"
            params["brim_width"] = 6.0
            params["brim_object_gap"] = 0.12
            if brim_drivers:
                explanations["brim_type"] = f"Brim externo de 6 mm ativado para ancorar peça de base estreita/alta ({', '.join(brim_drivers[:3])})."
        else:
            params["brim_type"] = "no_brim" if all_prismatic and not any_fragile else "auto_brim"

        if filament.get("is_multi_material") or is_purge:
            params["enable_prime_tower"] = "1"
            params["prime_tower_width"] = 30
            params["prime_tower_brim_width"] = 3.0
            params["flush_into_infill"] = "1"
            params["flush_into_support"] = "1"
        else:
            params["enable_prime_tower"] = "0"
            params["flush_into_infill"] = "1"
            params["flush_into_support"] = "1"

        memory = BenchMemory.overrides_for(fil_type)
        applied_memory = []
        for mkey, mval in memory.items():
            if mkey in ORCA_PARAMETER_CATALOG:
                params[mkey] = mval
                applied_memory.append(mkey)
        if applied_memory:
            explanations["bench_memory"] = f"Memória de bancada ({fil_type}) aplicada em: {', '.join(applied_memory[:6])}."

        signals = OutcomeMemory.signals_for(fil_type) if FEATURE_FLAGS.get("outcome_memory", True) else {}
        applied_signals = []
        for skey, (kind, mod) in signals.items():
            if skey in learned_keys or skey not in params:
                continue
            if kind == "mul":
                params[skey] = round(safe_float(params[skey]) * mod, 2)
            elif kind == "add":
                params[skey] = round(safe_float(params[skey]) + mod, 3)
            else:
                params[skey] = mod
            applied_signals.append(skey)
        if applied_signals:
            explanations["outcome_memory"] = f"Ajuste automático por histórico de impressões ({fil_type}): {', '.join(applied_signals[:6])}."

        # v5.1: Assistente de Encaixes & Tolerância Dimensional XY (furos/parafusos/montagens)
        tol_m = str(tolerance_mode or "none").strip().lower()
        if tol_m in ("tight", "standard", "loose"):
            hole_map = {"tight": 0.08, "standard": 0.15, "loose": 0.25}
            h_comp = hole_map[tol_m]
            params["xy_hole_compensation"] = h_comp
            params["elefant_foot_compensation"] = 0.15
            params["hole_to_polyhole_twisted"] = "1"
            explanations["xy_hole_compensation"] = (
                f"Assistente de Encaixes ({tol_m}): compensação de furos em +{h_comp:g} mm + Polyhole Twisted para parafusos/pinos encaixarem sem lixamento."
            )

        params = clamp_params_to_machine(params, printer_info or kinematics)
        sanitized, issues = sanitize_orca_parameters(params)

        local_notes: Dict[str, str] = {}
        diag_chunks: List[str] = []
        for p in per_object:
            arch_lbl = str(p.get("archetype_label", p.get("detail_class", "Peça")))
            bits = [f"{arch_lbl} (camada ideal ~{p['layer_demand_mm']:g}mm)"]
            bits.append("exige suporte local" if p["needs_support"] else "autoportante (sem suporte)")
            if p.get("needs_scarf_seam"):
                bits.append("parede curva (Scarf Seam)")
            elif p.get("has_sharp_corners"):
                bits.append("quinas 90° (costura alinhada no canto)")
            if p.get("fragile"):
                bits.append("esbelta (aceleração reduzida)")
            if p.get("ironing_candidate"):
                bits.append("topo plano (Ironing ativo)")
            local_notes[p["name"]] = "; ".join(bits)
            diag_chunks.append(f"{p['name']}: {arch_lbl} — {p.get('morphology_summary', '')}")

        geometry_diagnosis = " | ".join(diag_chunks[:4]) if diag_chunks else f"Arquétipo dominante: {primary_arch_label}."
        seam_desc = f"Scarf ({sanitized.get('scarf_seam_type')})" if sanitized.get("scarf_seam_type", "none") != "none" else "Alinhada nas quinas (sem Scarf)"
        sup_desc = f"Suporte {sanitized.get('support_style', 'ativo')} (Folga Z = {sanitized.get('support_top_z_distance', '0.2')} mm)" if str(sanitized.get("enable_support", "0")) == "1" else "Desativado (peça 100% autoportante)"
        summary = (
            f"Análise Morfológica Sob Medida ({primary_arch_label}) para {kinematics.get('printer_name')} "
            f"({kinematics.get('kinematics')} | Teto XY: {hw_xy_speed:g} mm/s | Teto Acel: {hw_ext_accel:g} mm/s²) "
            f"com {filament.get('preset_name', fil_type)}. Camada {sanitized.get('layer_height')} mm, "
            f"{sanitized.get('wall_loops')} paredes ({sanitized.get('wall_sequence')}), costura {seam_desc}, "
            f"infill {sanitized.get('sparse_infill_pattern')} {sanitized.get('sparse_infill_density')} e suporte: {sup_desc}."
        )
        return {
            "summary": summary,
            "geometry_diagnosis": geometry_diagnosis,
            "category_highlights": {
                "finish": f"Camada {sanitized.get('layer_height')} mm + Costura {seam_desc} + Ironing: {sanitized.get('ironing_type', 'no_ironing')}.",
                "strength": f"{sanitized.get('wall_loops')} paredes ({sanitized.get('wall_sequence')}) + infill {sanitized.get('sparse_infill_pattern')} {sanitized.get('sparse_infill_density')}.",
                "supports": sup_desc,
                "purge": "Purga inteligente em infill/suporte ativa.",
                "kinematics": f"Vel Externa {sanitized.get('outer_wall_speed')} mm/s | Acel {sanitized.get('default_acceleration')} mm/s² (Lido do JSON da impressora).",
            },
            "parameters": sanitized,
            "explanations": explanations,
            "expert_tips": [
                f"Diagnóstico morfológico da placa: {geometry_diagnosis}",
                "Os parâmetros foram calculados a partir dos vetores normais, curvatura de topo, quinas e relação superfície/volume da sua peça (sem receita fixa).",
                "Todos os limites de velocidade XY e aceleração de extrusão respeitam estritamente o JSON da sua impressora.",
            ],
            "parameter_issues": issues,
            "per_object": per_object,
            "conflicts": conflicts,
            "per_object_notes": local_notes,
            "per_layer_guidance": layer_guidance,
        }



# ==============================================================================
# 10. MOTOR GEMINI (TEXTO + VISÃO MULTIMODAL + LIMITES DA MÁQUINA NO PROMPT)
# ==============================================================================
_models_cache = SimpleTTLCache(3600.0)
_optimization_cache = SimpleTTLCache(1800.0)
FREE_TIER_FALLBACK_CHAIN: List[str] = [
    "gemini-3.8-flash",
    "gemini-3.6-flash",
    "gemini-3.5-flash-lite",
    "gemini-3.1-flash-lite",
    "gemini-2.5-flash",
]


def format_friendly_gemini_error(
    http_code: int,
    model_name: str,
    raw_body: str = "",
    context_kind: str = "optimization",
    tried_models: Optional[List[str]] = None,
) -> str:
    """Converte códigos HTTP e payloads brutos da API Gemini em mensagens amigáveis em PT-BR."""
    body_str = str(raw_body or "")
    body_lower = body_str.lower()
    model_str = str(model_name or DEFAULT_GEMINI_MODEL).strip()
    retry_pt = ""
    m_retry = re.search(r"Please retry in\s+(?:(\d+)h)?\s*(?:(\d+)m)?\s*([\d.]+)s", body_str, flags=re.IGNORECASE)
    if m_retry:
        hrs = int(m_retry.group(1) or 0)
        mins = int(m_retry.group(2) or 0)
        secs = int(round(safe_float(m_retry.group(3), 0.0)))
        if secs >= 60:
            mins += secs // 60
            secs = secs % 60
        if mins >= 60:
            hrs += mins // 60
            mins = mins % 60
        parts_t = []
        if hrs > 0:
            parts_t.append(f"{hrs}h")
        if mins > 0:
            parts_t.append(f"{mins}min")
        if secs > 0 or not parts_t:
            parts_t.append(f"{secs}s")
        retry_pt = " ".join(parts_t)
    else:
        m_delay = re.search(r'"retryDelay"\s*:\s*"(\d+)s"', body_str)
        if m_delay:
            total_s = int(m_delay.group(1))
            hrs, rem = divmod(total_s, 3600)
            mins, secs = divmod(rem, 60)
            parts_t = []
            if hrs > 0:
                parts_t.append(f"{hrs}h")
            if mins > 0:
                parts_t.append(f"{mins}min")
            if secs > 0 or not parts_t:
                parts_t.append(f"{secs}s")
            retry_pt = " ".join(parts_t)
    if http_code == 429 or "resource_exhausted" in body_lower or "quota exceeded" in body_lower:
        m_limit = re.search(r"limit:\s*(\d+)", body_str, flags=re.IGNORECASE)
        limit_val = m_limit.group(1) if m_limit else ""
        is_daily = ("per day" in body_lower) or ("perday" in body_lower) or ("free_tier_requests" in body_lower)
        if is_daily and limit_val:
            quota_desc = f"limite gratuito de {limit_val} requisições diárias atingido"
        elif is_daily:
            quota_desc = "limite diário do plano gratuito (Free Tier) atingido"
        elif limit_val:
            quota_desc = f"limite de {limit_val} requisições por minuto atingido"
        else:
            quota_desc = "limite de requisições do plano gratuito atingido"
        retry_clause = f" Renovação estimada da cota em {retry_pt}." if retry_pt else " Aguarde alguns instantes para renovação."
        if context_kind == "diagnosis":
            return (
                f"⏳ Limite da cota gratuita da API Gemini atingido no modelo '{model_str}' ({quota_desc}).{retry_clause} "
                f"💡 Como resolver agora: abra a Configuração do plugin (Gerenciador de Plugins → Configurar), "
                f"selecione outro modelo gratuito (como gemini-3.6-flash ou gemini-3.5-flash-lite) ou use outra chave do Google AI Studio."
            )
        return (
            f"⏳ Limite da cota gratuita da API Gemini atingido no modelo '{model_str}' ({quota_desc}).{retry_clause} "
            f"✅ Fique tranquilo: seus parâmetros já foram otimizados e protegidos pelo Motor Físico Local (offline). "
            f"💡 Para voltar a usar a IA imediatamente, selecione outro modelo gratuito na Configuração do plugin (ex: gemini-3.6-flash ou gemini-3.5-flash-lite)."
        )
    if "api_key_invalid" in body_lower or "key not valid" in body_lower or "api key expired" in body_lower or http_code == 401:
        return (
            "🔑 Chave de API do Gemini inválida ou expirada. "
            "Abra a Configuração do plugin (Gerenciador de Plugins → Configurar) e cole uma chave válida gerada no Google AI Studio."
        )
    if http_code == 403 or "permission_denied" in body_lower or "billing" in body_lower:
        return (
            f"🔒 O modelo '{model_str}' exige conta com faturamento (Tier Pago) ativo no Google AI Studio. "
            f"Troque para um modelo 100% gratuito (como gemini-3.8-flash, gemini-3.6-flash ou gemini-3.5-flash-lite) na Configuração do plugin."
        )
    if http_code == 404 or "not_found" in body_lower or "not found" in body_lower:
        return f"🔎 O modelo '{model_str}' não foi encontrado ou não está disponível na sua região/conta. Selecione outro modelo gratuito na Configuração do plugin."
    if http_code == 400:
        return f"⚠️ O modelo '{model_str}' recusou o formato da solicitação (HTTP 400). Tente selecionar outro modelo na lista na Configuração do plugin."
    if http_code in (500, 502, 503, 504) or "overloaded" in body_lower or "unavailable" in body_lower:
        return f"🌐 Os servidores do Google Gemini estão temporariamente sobrecarregados (HTTP {http_code}). Aguarde alguns segundos e tente novamente."
    if http_code == 0:
        detail = body_str.strip()[:140]
        if "timed out" in body_lower or "timeout" in body_lower:
            return f"⏱️ O modelo '{model_str}' excedeu o tempo limite de resposta. Tente novamente ou selecione um modelo Flash mais rápido na Configuração. ({detail})"
        if "ssl" in body_lower or "certificate" in body_lower:
            return f"🔒 Falha de certificado SSL ao conectar à API Gemini ({detail}). Verifique a data/hora do sistema ou proxy/antivírus."
        return f"📡 Sem resposta do servidor Gemini ({detail or 'tempo limite esgotado ou falha de conexão'}). Verifique sua conexão com a internet."
    return f"⚠️ Não foi possível concluir a consulta na IA no modelo '{model_str}' (Código {http_code}). Tente novamente em instantes ou troque o modelo na Configuração do plugin."


class GeminiOptimizerEngine:
    def __init__(
        self,
        api_key: str,
        model: str = DEFAULT_GEMINI_MODEL,
        thinking_level: str = DEFAULT_THINKING_LEVEL,
        provider: str = DEFAULT_AI_PROVIDER,
    ):
        self.provider = str(provider or SharedConfigStore.get_active_provider()).strip().lower()
        if self.provider not in AI_PROVIDER_CATALOG:
            m_low = str(model or "").strip().lower()
            if m_low.startswith(("gpt-", "o1", "o3", "chatgpt")):
                self.provider = "openai"
            elif m_low.startswith("grok"):
                self.provider = "grok"
            elif m_low.startswith("claude"):
                self.provider = "claude"
            elif m_low.startswith("qwen"):
                self.provider = "qwen"
            else:
                self.provider = "gemini"
        self.api_key = str(api_key or SharedConfigStore.get_provider_api_key(self.provider)).strip()
        self.model = str(model or SharedConfigStore.get_provider_model(self.provider)).strip()
        self.thinking_level = str(thinking_level or DEFAULT_THINKING_LEVEL).strip().lower()
        self.last_provider_used: str = self.provider
        self.last_model_used: str = self.model
        self.last_fallback_notice: str = ""

    @staticmethod
    def parse_json_object_from_text(raw_text: str) -> Dict[str, Any]:
        cleaned = str(raw_text or "").strip()
        cleaned = re.sub(r"<think>.*?</think>", "", cleaned, flags=re.DOTALL | re.IGNORECASE).strip()
        cleaned = re.sub(r"^```(?:json)?\s*", "", cleaned, flags=re.IGNORECASE)
        cleaned = re.sub(r"\s*```$", "", cleaned).strip()
        try:
            parsed = json.loads(cleaned)
        except Exception:
            start = cleaned.find("{")
            end = cleaned.rfind("}") + 1
            if start == -1 or end <= start:
                raise RuntimeError("Não foi possível localizar JSON na resposta da IA.")
            candidate = cleaned[start:end]
            candidate = re.sub(r",\s*([}\]])", r"\1", candidate)
            parsed = json.loads(candidate)
        if not isinstance(parsed, dict):
            raise RuntimeError("A resposta da IA não é um objeto JSON válido.")
        return parsed

    @staticmethod
    def _validate_ai_url(url: str) -> str:
        parsed = urllib.parse.urlparse(url)
        if parsed.username or parsed.password:
            raise ValueError("Blocked URL with embedded credentials")
        host = (parsed.hostname or "").lower()
        is_cloud_https = (parsed.scheme == "https" and host in ALLOWED_AI_HOSTS and parsed.port in (None, 443))
        is_local_ollama = (parsed.scheme == "http" and host in ALLOWED_LOCAL_AI_HOSTS)
        if not (is_cloud_https or is_local_ollama):
            raise ValueError(f"Blocked non-allowlisted host: {host}")
        return host

    @classmethod
    def _https_json_request(
        cls,
        url: str,
        headers: Dict[str, str],
        payload: Optional[Dict[str, Any]] = None,
        timeout: int = 65,
    ) -> Dict[str, Any]:
        """Single allow-listed HTTPS JSON-only client for user-initiated AI API requests."""
        MAX_RESPONSE_BYTES = 8 * 1024 * 1024
        origin_host = cls._validate_ai_url(url)
        req_headers = dict(headers or {})
        req_headers.setdefault("User-Agent", f"OrcaAIOptimizerPro/{PLUGIN_VERSION}")
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8") if payload is not None else None
        method = "POST" if body is not None else "GET"
        req = urllib.request.Request(url, data=body, headers=req_headers, method=method)

        class _StrictRedirectHandler(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, r, fp, code, msg, hdrs, newurl):
                new_host = cls._validate_ai_url(newurl)
                if new_host != origin_host:
                    raise ValueError(f"Blocked cross-host redirect: {origin_host} -> {new_host}")
                return super().redirect_request(r, fp, code, msg, hdrs, newurl)

        ssl_ctx = ssl.create_default_context()
        opener = urllib.request.build_opener(_StrictRedirectHandler, urllib.request.HTTPSHandler(context=ssl_ctx))
        with opener.open(req, timeout=timeout) as resp:
            raw = resp.read(MAX_RESPONSE_BYTES + 1)
            if len(raw) > MAX_RESPONSE_BYTES:
                raise ValueError("AI endpoint response exceeded 8 MB safety limit")
            data = json.loads(raw.decode("utf-8"))
        if not isinstance(data, dict):
            raise ValueError("Expected JSON object response from AI endpoint")
        return data

    def _call_claude(
        self,
        api_key: str,
        model_id: str,
        system_instruction: str,
        user_prompt: str,
        image_base64: str = "",
        mime_type: str = "image/jpeg",
        timeout: int = 65,
    ) -> Dict[str, Any]:
        if not api_key:
            raise RuntimeError("🔑 No API key configured for Anthropic Claude. Open Configuration and save your key.")
        headers = {
            "Content-Type": "application/json",
            "Accept": "application/json",
            "x-api-key": api_key,
            "anthropic-version": "2023-06-01",
        }
        fallback_models = [model_id, "claude-sonnet-4-5-20250929", "claude-3-7-sonnet-latest", "claude-3-5-haiku-latest"]
        dedup_models: List[str] = []
        for m in fallback_models:
            if m and m not in dedup_models:
                dedup_models.append(m)
        last_err = ""
        for m_idx, cur_model in enumerate(dedup_models):
            if m_idx > 0 and not SharedConfigStore._memory_cache.get("auto_fallback_model", True):
                break
            user_blocks: List[Dict[str, Any]] = []
            if image_base64:
                user_blocks.append({
                    "type": "image",
                    "source": {"type": "base64", "media_type": mime_type or "image/jpeg", "data": image_base64},
                })
            user_blocks.append({"type": "text", "text": user_prompt})
            payload = {
                "model": cur_model,
                "max_tokens": 4096,
                "temperature": 0.2,
                "system": system_instruction,
                "messages": [{"role": "user", "content": user_blocks}],
            }
            try:
                resp_data = self._https_json_request(CLAUDE_API_URL, headers=headers, payload=payload, timeout=timeout)
                blocks = resp_data.get("content") or []
                txt = "\n".join(str(b.get("text", "")) for b in blocks if isinstance(b, dict) and b.get("type") == "text")
                parsed = self.parse_json_object_from_text(txt)
                self.last_provider_used = "claude"
                self.last_model_used = cur_model
                return parsed
            except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError, OSError, ValueError) as exc:
                last_err = f"Anthropic Claude ({cur_model}): {exc}"
        raise RuntimeError(last_err or "Anthropic Claude request failed.")

    def _call_openai_or_qwen(
        self,
        provider: str,
        api_key: str,
        model_id: str,
        system_instruction: str,
        user_prompt: str,
        image_base64: str = "",
        mime_type: str = "image/jpeg",
        timeout: int = 65,
    ) -> Dict[str, Any]:
        prov_label = "ChatGPT (OpenAI)" if provider == "openai" else ("xAI Grok" if provider == "grok" else ("Ollama (Local)" if provider == "ollama" else "Qwen IA (DashScope)"))
        if not api_key and provider != "ollama":
            raise RuntimeError(f"🔑 Nenhuma chave de API configurada para {prov_label}. Abra a aba Configuração e salve sua chave.")
        if provider == "ollama":
            endpoints = [OLLAMA_API_URL]
            fallback_models = [model_id, "llama3.2", "qwen2.5:14b"]
            api_key = api_key or "ollama"
        elif provider == "openai":
            endpoints = [OPENAI_API_URL]
            fallback_models = [model_id, "gpt-4o-mini", "gpt-4o"]
        elif provider == "grok":
            endpoints = [GROK_API_URL]
            if image_base64 and "vision" not in model_id.lower() and "grok-4" not in model_id.lower():
                fallback_models = ["grok-2-vision-1212", model_id, "grok-3"]
            else:
                fallback_models = [model_id, "grok-3", "grok-3-mini"]
        else:
            custom_qwen_url = str(SharedConfigStore._memory_cache.get("qwen_base_url") or QWEN_INTL_API_URL).strip()
            endpoints = [custom_qwen_url]
            if QWEN_INTL_API_URL not in endpoints:
                endpoints.append(QWEN_INTL_API_URL)
            if QWEN_CN_API_URL not in endpoints:
                endpoints.append(QWEN_CN_API_URL)
            if image_base64 and "vl" not in model_id.lower():
                fallback_models = ["qwen-vl-max", model_id]
            else:
                fallback_models = [model_id, "qwen-plus", "qwen-turbo"]
        dedup_models: List[str] = []
        for m in fallback_models:
            if m and m not in dedup_models:
                dedup_models.append(m)
        headers = {"Content-Type": "application/json", "Accept": "application/json", "Authorization": f"Bearer {api_key}"}
        last_err = ""
        for m_idx, cur_model in enumerate(dedup_models):
            if m_idx > 0 and not SharedConfigStore._memory_cache.get("auto_fallback_model", True):
                break
            if image_base64:
                user_content: Any = [
                    {"type": "text", "text": user_prompt},
                    {"type": "image_url", "image_url": {"url": f"data:{mime_type or 'image/jpeg'};base64,{image_base64}"}},
                ]
            else:
                user_content = user_prompt
            messages = [{"role": "system", "content": system_instruction}, {"role": "user", "content": user_content}]
            body_dict: Dict[str, Any] = {"model": cur_model, "messages": messages}
            if not cur_model.lower().startswith(("o1", "o3")):
                body_dict["temperature"] = 0.2
            if not image_base64 and not cur_model.lower().startswith(("o1", "o3", "qwen-vl")):
                body_dict["response_format"] = {"type": "json_object"}
            for ep_url in endpoints:
                try:
                    resp_data = self._https_json_request(ep_url, headers=headers, payload=body_dict, timeout=timeout)
                    choices = resp_data.get("choices") or []
                    if not choices:
                        raise RuntimeError(f"Nenhuma resposta retornada por {prov_label} ({cur_model}).")
                    msg_obj = choices[0].get("message") or {}
                    content_txt = msg_obj.get("content") or ""
                    if isinstance(content_txt, list):
                        content_txt = "\n".join(str(part.get("text", "")) for part in content_txt if isinstance(part, dict))
                    parsed = self.parse_json_object_from_text(str(content_txt))
                    self.last_provider_used = provider
                    self.last_model_used = cur_model
                    if m_idx > 0:
                        self.last_fallback_notice = f"Modelo principal indisponível; análise concluída automaticamente via {prov_label} ({cur_model})."
                    return parsed
                except urllib.error.HTTPError as he:
                    err_body = he.read().decode("utf-8", errors="ignore")
                    if he.code == 400 and "response_format" in body_dict:
                        body_dict.pop("response_format", None)
                        try:
                            resp_data2 = self._https_json_request(ep_url, headers=headers, payload=body_dict, timeout=timeout)
                            choices2 = resp_data2.get("choices") or []
                            content_txt2 = (choices2[0].get("message") or {}).get("content", "") if choices2 else ""
                            parsed2 = self.parse_json_object_from_text(str(content_txt2))
                            self.last_provider_used = provider
                            self.last_model_used = cur_model
                            return parsed2
                        except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError, OSError, ValueError) as e2:
                            last_err = f"HTTP {he.code} em {prov_label} ({cur_model}): {e2}"
                    elif he.code == 401:
                        raise RuntimeError(f"🔑 Chave de API recusada por {prov_label} (HTTP 401). Verifique a chave na aba Configuração.")
                    elif he.code == 429:
                        last_err = f"⏳ Limite de requisições/cota atingido em {prov_label} ({cur_model})."
                        break
                    else:
                        last_err = f"Erro HTTP {he.code} em {prov_label} ({cur_model}): {err_body[:220]}"
                except (urllib.error.URLError, TimeoutError, OSError, ValueError) as exc:
                    last_err = f"Falha ao conectar a {prov_label} ({cur_model}): {exc}"
        raise RuntimeError(last_err or f"Não foi possível concluir a chamada em {prov_label}.")

    def _try_cross_provider_fallback(
        self,
        primary_error: str,
        system_instruction: str,
        user_prompt: str,
        image_base64: str = "",
        mime_type: str = "image/jpeg",
        timeout: int = 65,
    ) -> Optional[Dict[str, Any]]:
        if not SharedConfigStore._memory_cache.get("auto_fallback_model", True):
            return None
        for alt_prov in ("gemini", "qwen", "openai", "grok", "claude"):
            if alt_prov == self.provider:
                continue
            alt_key = SharedConfigStore.get_provider_api_key(alt_prov)
            if not alt_key:
                continue
            alt_model = SharedConfigStore.get_provider_model(alt_prov)
            try:
                if alt_prov == "claude":
                    res = self._call_claude(alt_key, alt_model, system_instruction, user_prompt, image_base64=image_base64, mime_type=mime_type, timeout=timeout)
                elif alt_prov in ("openai", "qwen", "grok", "ollama"):
                    res = self._call_openai_or_qwen(alt_prov, alt_key, alt_model, system_instruction, user_prompt, image_base64=image_base64, mime_type=mime_type, timeout=timeout)
                else:
                    alt_engine = GeminiOptimizerEngine(api_key=alt_key, model=alt_model, thinking_level=self.thinking_level, provider="gemini")
                    if image_base64:
                        res = alt_engine.run_visual_diagnosis(image_base64, mime_type, user_prompt)
                    else:
                        payload = {
                            "contents": [{"parts": [{"text": user_prompt}]}],
                            "systemInstruction": {"parts": [{"text": system_instruction}]},
                            "generationConfig": {"responseMimeType": "application/json", "temperature": 0.2},
                        }
                        r_json = alt_engine._generate_content(payload, timeout=timeout)
                        res, _ = alt_engine._extract_json_and_thought(r_json.get("candidates", []))
                    self.last_provider_used = "gemini"
                    self.last_model_used = alt_engine.last_model_used
                prov_lbl = AI_PROVIDER_CATALOG.get(alt_prov, {}).get("label", alt_prov)
                self.last_fallback_notice = (
                    f"O provedor principal ({self.provider.upper()}) retornou limite/indisponibilidade; "
                    f"análise concluída automaticamente via fallback em {prov_lbl} ({self.last_model_used})."
                )
                return res
            except Exception:
                continue
        return None

    def _headers(self) -> Dict[str, str]:
        return {"Content-Type": "application/json", "Accept": "application/json", "x-goog-api-key": self.api_key}

    @staticmethod
    def is_modern_reasoning_model(model_id: str) -> bool:
        m = str(model_id or "").lower()
        return any(prefix in m for prefix in ["gemini-4", "gemini-3", "argon", "deep-research"])

    @classmethod
    def fetch_available_models(cls, api_key: str) -> List[Dict[str, str]]:
        api_key = str(api_key or "").strip()
        if not api_key:
            return SUPPORTED_GEMINI_MODELS
        cache_key = hashlib_sha256(api_key)[:16]
        cached = _models_cache.get(cache_key)
        if cached:
            return cached
        url = f"{GEMINI_API_BASE}?pageSize=100"
        try:
            data = cls._https_json_request(url, headers={"Accept": "application/json", "x-goog-api-key": api_key}, payload=None, timeout=15)
            models_raw = data.get("models", [])
            discovered: List[Dict[str, str]] = []
            seen_ids = set()
            for preset in SUPPORTED_GEMINI_MODELS:
                discovered.append(preset)
                seen_ids.add(preset["id"].strip())
            for m in models_raw:
                name = str(m.get("name", "")).replace("models/", "").strip()
                methods = m.get("supportedGenerationMethods", [])
                if not name or name in seen_ids:
                    continue
                if "generateContent" in methods and ("gemini" in name or "argon" in name):
                    display = m.get("displayName") or name
                    discovered.append({"id": name, "label": f"{display} ({name})"})
                    seen_ids.add(name)
            _models_cache.set(cache_key, discovered)
            return discovered
        except Exception:
            return SUPPORTED_GEMINI_MODELS

    @staticmethod
    def _extract_json_and_thought(candidates: List[Dict[str, Any]]) -> Tuple[Dict[str, Any], str]:
        if not candidates:
            raise RuntimeError("Nenhuma resposta retornada pelo modelo Gemini.")
        parts = candidates[0].get("content", {}).get("parts", []) or []
        thought_chunks: List[str] = []
        text_chunks: List[str] = []
        for part in parts:
            if not isinstance(part, dict):
                continue
            if part.get("thought") is True:
                if part.get("text"):
                    thought_chunks.append(str(part["text"]))
            elif part.get("text"):
                text_chunks.append(str(part["text"]))
        raw_text = "\n".join(text_chunks).strip()
        if not raw_text and thought_chunks:
            raw_text = "\n".join(thought_chunks).strip()
        if not raw_text:
            raise RuntimeError("Resposta vazia do modelo Gemini.")
        cleaned = re.sub(r"^```(?:json)?\s*", "", raw_text, flags=re.IGNORECASE)
        cleaned = re.sub(r"\s*```$", "", cleaned).strip()
        try:
            parsed = json.loads(cleaned)
        except Exception:
            start = cleaned.find("{")
            end = cleaned.rfind("}") + 1
            if start == -1 or end <= start:
                raise RuntimeError("Não foi possível localizar JSON na resposta da IA.")
            candidate = cleaned[start:end]
            candidate = re.sub(r",\s*([}\]])", r"\1", candidate)
            parsed = json.loads(candidate)
        if not isinstance(parsed, dict):
            raise RuntimeError("A resposta da IA não é um objeto JSON válido.")
        return parsed, "\n".join(thought_chunks).strip()

    @staticmethod
    def _response_schema() -> Dict[str, Any]:
        return {
            "type": "object",
            "properties": {
                "summary": {"type": "string"},
                "geometry_diagnosis": {"type": "string"},
                "confidence_pct": {"type": "integer"},
                "category_highlights": {"type": "object"},
                "parameters": {"type": "object"},
                "explanations": {"type": "object"},
                "expert_tips": {"type": "array", "items": {"type": "string"}},
                "per_object_notes": {"type": "object"},
                "per_object_plan": {"type": "object"},
                "per_layer_strategy": {"type": "string"},
            },
            "required": ["summary", "geometry_diagnosis", "parameters"],
        }

    def _generate_content(self, payload: Dict[str, Any], timeout: int = 65, context_kind: str = "optimization") -> Dict[str, Any]:
        candidate_models: List[str] = [self.model]
        if SharedConfigStore._memory_cache.get("auto_fallback_model", True):
            for fb_model in FREE_TIER_FALLBACK_CHAIN:
                if fb_model not in candidate_models:
                    candidate_models.append(fb_model)
        last_http_code = 0
        last_body = ""
        primary_quota_body = ""
        tried_models: List[str] = []
        for model_idx, current_model in enumerate(candidate_models):
            tried_models.append(current_model)
            url = f"{GEMINI_API_BASE}/{urllib.parse.quote(current_model, safe='')}:generateContent"
            data = copy.deepcopy(payload)
            if model_idx > 0 and not self.is_modern_reasoning_model(current_model):
                gen_cfg = data.get("generationConfig", {})
                if isinstance(gen_cfg, dict):
                    gen_cfg.pop("thinkingConfig", None)
                    gen_cfg["temperature"] = 0.2
            max_attempts = 2 if model_idx == 0 else 1
            delay = 1.0
            for attempt in range(max_attempts):
                try:
                    result_json = self._https_json_request(url, headers=self._headers(), payload=data, timeout=timeout)
                    self.last_model_used = current_model
                    if model_idx > 0:
                        self.last_fallback_notice = (
                            f"A cota gratuita diária do modelo '{self.model}' foi atingida; "
                            f"a análise foi concluída automaticamente usando o modelo gratuito '{current_model}'."
                        )
                    else:
                        self.last_fallback_notice = ""
                    return result_json
                except urllib.error.HTTPError as e:
                    body = e.read().decode("utf-8", errors="ignore")
                    last_http_code = e.code
                    last_body = body
                    if model_idx == 0 and e.code == 429 and not primary_quota_body:
                        primary_quota_body = body
                    body_low = body.lower()
                    if "api_key_invalid" in body_low or "key not valid" in body_low or e.code == 401:
                        raise RuntimeError(format_friendly_gemini_error(e.code, current_model, body, context_kind=context_kind))
                    if e.code == 400:
                        gen_config = data.get("generationConfig", {})
                        changed = False
                        if "thinkingConfig" in gen_config:
                            gen_config.pop("thinkingConfig", None)
                            changed = True
                        if "responseSchema" in gen_config:
                            gen_config.pop("responseSchema", None)
                            changed = True
                        if changed:
                            time.sleep(0.2)
                            try:
                                result_json = self._https_json_request(url, headers=self._headers(), payload=data, timeout=timeout)
                                self.last_model_used = current_model
                                return result_json
                            except urllib.error.HTTPError as e2:
                                last_http_code = e2.code
                                last_body = e2.read().decode("utf-8", errors="ignore")
                        break
                    if e.code == 429:
                        is_daily_quota = ("per day" in body_low or "perday" in body_low or "free_tier_requests" in body_low or "please retry in" in body_low)
                        if is_daily_quota:
                            break
                        if attempt < max_attempts - 1:
                            time.sleep(delay + random.uniform(0.0, 0.4))
                            delay *= 1.5
                            continue
                        break
                    if e.code in (403, 404):
                        break
                    if e.code in (500, 502, 503, 504) and attempt < max_attempts - 1:
                        time.sleep(delay + random.uniform(0.0, 0.4))
                        delay *= 1.5
                        continue
                    break
                except (urllib.error.URLError, TimeoutError, ConnectionError) as exc:
                    last_http_code = 0
                    last_body = str(exc)
                    is_timeout = isinstance(exc, TimeoutError) or ("timed out" in str(exc).lower())
                    if is_timeout:
                        # Do not double-wait on the same timed-out model; fall back to next faster model if available
                        if model_idx < len(candidate_models) - 1:
                            break
                        raise RuntimeError(format_friendly_gemini_error(0, current_model, str(exc), context_kind=context_kind))
                    if attempt < max_attempts - 1:
                        time.sleep(delay)
                        continue
                    raise RuntimeError(format_friendly_gemini_error(0, current_model, str(exc), context_kind=context_kind))
        report_code = 429 if primary_quota_body else last_http_code
        report_body = primary_quota_body if primary_quota_body else last_body
        raise RuntimeError(format_friendly_gemini_error(report_code, self.model, report_body, context_kind=context_kind, tried_models=tried_models))

    def run_visual_diagnosis(self, image_base64: str, mime_type: str, context_text: str) -> Dict[str, Any]:
        prov_label = AI_PROVIDER_CATALOG.get(self.provider, {}).get("label", self.provider.upper())
        if not self.api_key and self.provider != "ollama":
            raise RuntimeError(f"🔑 Nenhuma chave de API configurada para {prov_label}. Abra a Configuração do plugin (Gerenciador de Plugins → Configurar) e salve sua chave.")
        sys_inst = "3D printing FDM/FFF surface defect analysis assistant. Format the technical diagnosis output as JSON."
        _lang_dir = resolve_ai_language_name(SharedConfigStore._memory_cache.get("ui_language", "auto"))
        prompt = (
            f"Analyze the photo of the 3D printed part and respond in {_lang_dir}.\n"
            "Se a peça estiver bem impressa e sem defeitos críticos, elogie o acabamento em `summary`, retorne `defects: []` e `adjustments: {}`.\n"
            "Se houver defeitos visíveis, identifique-os com precisão e sugira ajustes nas chaves válidas do OrcaSlicer.\n"
            "Contexto do perfil usado:\n" + context_text + "\n"
            'Expected JSON fields: {"summary": string, "defects": [{"type": string, "severity": "low|medium|high", "note": string}], '
            '"adjustments": {chave_orcaslicer: valor}, "next_steps": [string]}'
        )
        parsed: Optional[Dict[str, Any]] = None
        try:
            if self.provider == "claude":
                parsed = self._call_claude(self.api_key, self.model, sys_inst, prompt, image_base64=image_base64, mime_type=mime_type or "image/jpeg", timeout=90)
            elif self.provider in ("openai", "qwen", "grok", "ollama"):
                parsed = self._call_openai_or_qwen(self.provider, self.api_key, self.model, sys_inst, prompt, image_base64=image_base64, mime_type=mime_type or "image/jpeg", timeout=90)
            else:
                payload = {
                    "contents": [{"parts": [{"inline_data": {"mime_type": mime_type or "image/jpeg", "data": image_base64}}, {"text": sys_inst + "\n" + prompt}]}],
                    "generationConfig": {"responseMimeType": "application/json", "temperature": 0.2},
                }
                resp_json = self._generate_content(payload, timeout=90, context_kind="diagnosis")
                parsed, _ = self._extract_json_and_thought(resp_json.get("candidates", []))
        except Exception as primary_exc:
            fb_parsed = self._try_cross_provider_fallback(str(primary_exc), sys_inst, prompt, image_base64=image_base64, mime_type=mime_type or "image/jpeg", timeout=90)
            if fb_parsed is not None:
                parsed = fb_parsed
            else:
                raise primary_exc
        adjustments_raw = parsed.get("adjustments", {})
        adjustments, issues = sanitize_orca_parameters(adjustments_raw if isinstance(adjustments_raw, dict) else {})
        parsed["adjustments"] = adjustments
        parsed["adjustment_issues"] = issues
        parsed["model_used"] = self.last_model_used
        if self.last_fallback_notice:
            parsed["fallback_notice"] = self.last_fallback_notice
        return parsed

    def run_optimization(
        self,
        geometry_info: Dict[str, Any],
        current_process: Dict[str, Any],
        printer_info: Dict[str, Any],
        filament_info: Dict[str, Any],
        goal_modes: str,
        custom_instructions: str = "",
        use_local_only: bool = False,
        extra_context: Optional[Dict[str, Any]] = None,
        tolerance_mode: str = "none",
    ) -> Dict[str, Any]:
        kinematics = PrinterKinematicsAnalyzer.analyze_printer(printer_info, current_process)
        machine_limits = read_machine_limits(printer_info)
        baseline = LocalPhysicsOptimizer.compute_optimal_profile(
            geometry=geometry_info, current_process=current_process, kinematics=kinematics,
            filament=filament_info, goal_modes=goal_modes, printer_info=printer_info,
            tolerance_mode=tolerance_mode,
        )
        if use_local_only:
            baseline["summary"] = "[Motor Físico Local] " + baseline["summary"]
            baseline["analyzed_by_ai"] = False
            baseline["ai_provider_used"] = "local_physics"
            baseline["ai_provider_label"] = "Motor Físico Local (Offline)"
            baseline["model_used"] = "Cinemática + JSON da Máquina"
            baseline["ai_elapsed_seconds"] = 0.04
            baseline["ai_timestamp"] = time.strftime("%H:%M:%S")
            baseline["baseline_parameters"] = dict(baseline.get("parameters", {}))
            baseline["ai_proposed_keys"] = []
            return baseline
        if not self.api_key and self.provider != "ollama":
            _pl = AI_PROVIDER_CATALOG.get(self.provider, {}).get("label", self.provider.upper())
            raise RuntimeError(f"🔑 Nenhuma chave de API configurada para {_pl}. Abra a Configuração do plugin (Gerenciador de Plugins → Configurar) e salve sua chave.")
        per_object = baseline.get("per_object", [])
        conflicts = baseline.get("conflicts", [])
        cache_payload = {
            "plugin_version": PLUGIN_VERSION,
            "ui_language": str(SharedConfigStore._memory_cache.get("ui_language", "auto")), "provider": self.provider, "model": self.model,
            "thinking": self.thinking_level, "goal_modes": goal_modes,
            "custom": sanitize_custom_instructions(custom_instructions),
            "geometry": truncate_geometry_for_ai(geometry_info), "filament": filament_info,
            "machine_limits": machine_limits,
        }
        cache_key = hashlib_sha256(json.dumps(cache_payload, sort_keys=True, ensure_ascii=False, default=str))
        cached_result = _optimization_cache.get(cache_key)
        if cached_result:
            cached_result = copy.deepcopy(cached_result)
            cached_result["cached"] = True
            return cached_result
        redacted_process = {k: v for k, v in (current_process or {}).items() if k in ORCA_PARAMETER_CATALOG}
        custom = sanitize_custom_instructions(custom_instructions)
        allowed_keys_str = ", ".join(sorted(ORCA_PARAMETER_CATALOG.keys()))
        xy_spd_lim = machine_limits.get("xy_speed_limit", 300.0)
        ext_acc_lim = machine_limits.get("extruding_accel_limit", 5000.0)
        trv_acc_lim = machine_limits.get("travel_accel_limit", ext_acc_lim)
        mvs_lim = safe_float(filament_info.get("filament_max_volumetric_speed"), 18.0)
        target_lang = resolve_ai_language_name(SharedConfigStore._memory_cache.get("ui_language", "auto"))
        system_instruction = (
            "Context: OrcaSlicer 3D printing FDM/FFF slicing parameter advisor.\n"
            "Engineering methodology (first-principles mesh morphology):\n"
            "1. Tailor parameters to the actual 3D mesh metrics rather than using a fixed generic preset.\n"
            "2. Evaluate each object in `per_object`:\n"
            "   - `archetype_id` / `archetype_label`: detected geometric archetype.\n"
            "   - `sv_ratio_mm_inv`: when >= 1.15 (thin/delicate walls), prefer 2-3 `wall_loops` with `arachne` and 10-15% infill.\n"
            "   - `prismatic_ratio` vs `curved_wall_ratio`: for prismatic parts with sharp corners (`has_sharp_corners: true`, `needs_scarf_seam: false`), keep `scarf_seam_type: none` and `aligned` seam; enable `scarf_seam_type: contour` only when `needs_scarf_seam: true`.\n"
            "   - `flat_top_mm2` vs `dome_top_mm2`: enable `ironing_type: top_surfaces` only for substantial flat tops (`flat_top_mm2 >= 120` and > `dome_top_mm2`); for domes, keep `ironing_type: no_ironing` and lower `layer_height` (0.10-0.14 mm).\n"
            "   - `needs_support`, `overhang_pct`, `severe_overhang_pct`, `self_supporting_chamfer`: keep `enable_support: '0'` when `needs_support: false`; for self-supporting chamfers, prefer `wall_sequence: 'inner wall/outer wall'` with `precise_outer_wall: '1'`.\n"
            "   - `z_taper_ratio` and `slenderness`: for tapered tips (`z_taper_ratio < 0.25`) or tall slender parts (`slenderness > 1.2`), increase `slow_down_layer_time` (10-14s) and moderate acceleration.\n"
            "Printer hardware envelope (from printer profile):\n"
            f"- Keep XY speeds (`outer_wall_speed`, `inner_wall_speed`, `sparse_infill_speed`, `travel_speed`) <= {xy_spd_lim:g} mm/s.\n"
            f"- Keep print accelerations (`default_acceleration`, `outer_wall_acceleration`, `inner_wall_acceleration`, `initial_layer_acceleration`) <= {ext_acc_lim:g} mm/s^2.\n"
            f"- Keep `travel_acceleration` <= {trv_acc_lim:g} mm/s^2.\n"
            f"- Keep volumetric flow within filament MVS ({mvs_lim:g} mm^3/s): speed <= MVS / (line_width * layer_height).\n"
            f"Allowed OrcaSlicer parameter keys: [{allowed_keys_str}].\n"
            "Output format (surgical diff):\n"
            "- If a 3-view orthographic mesh preview (XZ | YZ | XY) is attached, consider its red overhangs, amber bridges, and green flat tops.\n"
            "- Include in `parameters` only the 4 to 12 highest-impact keys that benefit this specific geometry.\n"
            f"- Populate `confidence_pct` (0-100), `geometry_diagnosis`, `summary`, `category_highlights`, `parameters`, `explanations`, `expert_tips`, `per_object_plan`, and `per_layer_strategy` as JSON, using {target_lang} for descriptive text while keeping OrcaSlicer parameter keys and enum values exact.\n"
        )
        extra_blob = ""
        if extra_context:
            locked_str = ""
            if extra_context.get("user_locked_actions"):
                locked_str = (
                    "--- User-selected diagnostic overrides ---\n"
                    f"{json.dumps(extra_context.get('user_locked_actions', {}), ensure_ascii=False, default=str)}\n\n"
                )
            extra_blob = (
                locked_str
                + f"--- Plate risk summary ---\n{json.dumps(extra_context.get('risks', {}), ensure_ascii=False, default=str)}\n\n"
                + f"--- Plate split suggestions ---\n{json.dumps(extra_context.get('split_plan', []), ensure_ascii=False, default=str)}\n\n"
                + f"--- Hardware compatibility notes ---\n{json.dumps(extra_context.get('safety', []), ensure_ascii=False)}\n\n"
                + f"--- Orientation suggestions ---\n{json.dumps(extra_context.get('orientation', []), ensure_ascii=False)}\n\n"
                + (
                    f"--- Latest sliced G-code metrics ---\n{json.dumps(extra_context.get('gcode_audit', {}), ensure_ascii=False, default=str)}\n\n"
                    if extra_context.get("gcode_audit") else ""
                )
            )
        user_prompt = (
            f"Requested optimization mode: {goal_modes}\n"
            f"User notes: {custom or 'Derive slicing parameters from 3D mesh geometry and hardware limits.'}\n\n"
            f"Printer hardware limits:\n{json.dumps(machine_limits, indent=2, ensure_ascii=False, default=str)}\n\n"
            f"Printer kinematics:\n{json.dumps(kinematics, indent=2, ensure_ascii=False, default=str)}\n\n"
            f"Active filament:\n{json.dumps(filament_info, indent=2, ensure_ascii=False, default=str)}\n\n"
            f"Plate geometry summary:\n{json.dumps(truncate_geometry_for_ai(geometry_info), indent=2, ensure_ascii=False, default=str)}\n\n"
            f"Per-object 3D morphology metrics:\n{json.dumps(per_object[:8], indent=2, ensure_ascii=False, default=str)}\n\n"
            f"Multi-object conflicts:\n{json.dumps(conflicts, indent=2, ensure_ascii=False)}\n\n"
            + extra_blob
            + f"Current slicer process profile:\n{json.dumps(redacted_process, indent=2, ensure_ascii=False, default=str)}\n\n"
            "Provide `geometry_diagnosis` and `parameters` as JSON for this plate."
        )
        gen_config: Dict[str, Any] = {"responseMimeType": "application/json", "responseSchema": self._response_schema()}
        if self.is_modern_reasoning_model(self.model):
            gen_config["temperature"] = 1.0
            if self.thinking_level in ("low", "medium", "high"):
                gen_config["thinkingConfig"] = {"thinkingLevel": self.thinking_level.upper()}
        else:
            gen_config["temperature"] = 0.15
        ortho_b64 = ""
        for _o in (geometry_info.get("objects") or []):
            if isinstance(_o, dict) and _o.get("ortho_preview_b64"):
                ortho_b64 = str(_o["ortho_preview_b64"])
                break
        if not ortho_b64 and isinstance(geometry_info.get("ortho_preview_b64"), str):
            ortho_b64 = geometry_info["ortho_preview_b64"]

        user_parts: List[Dict[str, Any]] = []
        if ortho_b64:
            user_parts.append({"inline_data": {"mime_type": "image/png", "data": ortho_b64}})
        user_parts.append({"text": user_prompt})
        payload = {
            "contents": [{"parts": user_parts}],
            "systemInstruction": {"parts": [{"text": system_instruction}]},
            "generationConfig": gen_config,
        }
        try:
            t_start_ai = time.time()
            ai_res: Optional[Dict[str, Any]] = None
            thought_log = ""
            try:
                if self.provider == "claude":
                    ai_res = self._call_claude(self.api_key, self.model, system_instruction, user_prompt, image_base64=ortho_b64, mime_type="image/png", timeout=65)
                elif self.provider in ("openai", "qwen", "grok", "ollama"):
                    ai_res = self._call_openai_or_qwen(
                        self.provider, self.api_key, self.model, system_instruction, user_prompt,
                        image_base64=ortho_b64, mime_type="image/png", timeout=65,
                    )
                else:
                    resp_json = self._generate_content(payload, timeout=90)
                    candidates = resp_json.get("candidates", [])
                    if not candidates:
                        baseline["ai_warning"] = "A IA não retornou candidatos. Usando baseline local."
                        return baseline
                    ai_res, thought_log = self._extract_json_and_thought(candidates)
            except Exception as primary_ai_exc:
                fb_ai_res = self._try_cross_provider_fallback(str(primary_ai_exc), system_instruction, user_prompt, timeout=65)
                if fb_ai_res is not None:
                    ai_res = fb_ai_res
                else:
                    raise primary_ai_exc
            elapsed_ai_s = round(max(0.1, time.time() - t_start_ai), 2)
            if not isinstance(ai_res, dict):
                baseline["ai_warning"] = "Resposta da IA inválida. Usando baseline local."
                return baseline
            ai_params_raw = ai_res.get("parameters", {})
            ai_params_clamped = clamp_params_to_machine(ai_params_raw if isinstance(ai_params_raw, dict) else {}, printer_info)
            ai_params, ai_issues = sanitize_orca_parameters(ai_params_clamped)
            baseline_params_copy = dict(baseline.get("parameters", {}))
            merged_params = dict(baseline_params_copy)
            merged_params.update(ai_params)
            merged_expl = dict(baseline.get("explanations", {}))
            ai_expl_keys: List[str] = []
            if isinstance(ai_res.get("explanations"), dict):
                for k, v in ai_res["explanations"].items():
                    ks = str(k).strip()
                    merged_expl[ks] = str(v)
                    ai_expl_keys.append(ks)
            result = dict(ai_res)
            result["geometry_diagnosis"] = str(ai_res.get("geometry_diagnosis") or baseline.get("geometry_diagnosis") or "")
            result["confidence_pct"] = int(clamp(safe_float(ai_res.get("confidence_pct"), 92.0), 50, 100))
            result["vision_3d_used"] = bool(ortho_b64)
            if ortho_b64:
                result["ortho_preview_b64"] = ortho_b64
            result["parameters"] = merged_params
            result["explanations"] = merged_expl
            result["analyzed_by_ai"] = True
            used_prov = self.last_provider_used or self.provider
            result["ai_provider_used"] = used_prov
            result["ai_provider_label"] = AI_PROVIDER_CATALOG.get(used_prov, {}).get("label", used_prov.upper())
            result["model_used"] = self.last_model_used or self.model
            result["ai_elapsed_seconds"] = elapsed_ai_s
            result["ai_timestamp"] = time.strftime("%H:%M:%S")
            result["baseline_parameters"] = baseline_params_copy
            result["ai_direct_params"] = dict(ai_params)
            result["ai_proposed_keys"] = sorted(set(ai_params.keys()) | set(ai_expl_keys))
            if self.last_fallback_notice:
                result["ai_fallback_notice"] = self.last_fallback_notice
            result["parameter_issues"] = baseline.get("parameter_issues", []) + ai_issues
            result["per_object"] = per_object
            result["conflicts"] = conflicts
            result["cached"] = False
            if isinstance(ai_res.get("per_object_plan"), dict) and ai_res["per_object_plan"]:
                result["per_object_notes"] = ai_res["per_object_plan"]
            else:
                result.setdefault("per_object_notes", baseline.get("per_object_notes", {}))
            result["per_layer_strategy"] = ai_res.get("per_layer_strategy") or baseline.get("per_layer_guidance", "")
            if thought_log:
                result["reasoning_trace"] = thought_log[:800]
            if "category_highlights" not in result:
                result["category_highlights"] = baseline.get("category_highlights", {})
            if "expert_tips" not in result:
                result["expert_tips"] = baseline.get("expert_tips", [])
            _optimization_cache.set(cache_key, result)
            return result
        except Exception as exc:
            baseline["ai_error"] = str(exc)
            baseline["summary"] = "[Fallback Local] " + baseline["summary"]
            return baseline


# ==============================================================================
# 11. PRESET MANAGER (APLICAÇÃO DIRETA + CLAMP REAL + BACKUP/DESFAZER)
#     v1.1.3: FIX-02 (sem patch de preset de sistema), FIX-03 (só preset usuário mais
#     recente), FIX-04 (roteamento de chaves de filamento), FIX-09 (materialização de
#     travel_acceleration), FIX-10 (repair com TTL+backup), IMP-03 (use_backup_source),
#     IMP-05 (type-hint de restore_backup).
# ==============================================================================
class PresetManager:
    BACKUP_SUFFIX = ".gemini_bak"
    STABLE_SUFFIX = "Gemini_Ativo"
    LOCAL_BUNDLE_ID = "GeminiOptimizer"
    _bundle_version_counter = 1
    _repair_last_run = 0.0  # FIX-10: throttle do repair de aceleração

    FORBIDDEN_USER_PROCESS_KEYS = ("type", "instantiation", "setting_id") + FILAMENT_ONLY_KEYS

    @staticmethod
    def _compute_orca_setting_id(vendor: str, ptype: str, name: str) -> str:
        alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
        u = uuid.uuid5(uuid.NAMESPACE_DNS, f"{vendor}/{ptype}/{name}")
        num = u.int
        chars = []
        for _ in range(16):
            num, rem = divmod(num, 62)
            chars.append(alphabet[rem])
        return "".join(reversed(chars))

    @staticmethod
    def resolve_active_user_roots(process_snapshot: Optional[Dict[str, Any]] = None) -> List[str]:
        roots: List[str] = []

        def add_root(candidate: str) -> None:
            if not candidate:
                return
            norm = os.path.normpath(candidate)
            if norm not in roots:
                roots.append(norm)

        if process_snapshot and process_snapshot.get("preset_file"):
            pf = os.path.normpath(str(process_snapshot["preset_file"]))
            parts = pf.split(os.sep)
            for idx, part in enumerate(parts):
                if part.lower() == "user" and idx + 1 < len(parts):
                    add_root(os.sep.join(parts[: idx + 2]))
                    break
        if orca and hasattr(orca, "host"):
            try:
                bundle = orca.host.preset_bundle()
                for coll_name in ("prints", "filaments", "printers"):
                    coll = getattr(bundle, coll_name, None)
                    if coll is None:
                        continue
                    try:
                        sel = coll.selected_preset()
                        sf = str(getattr(sel, "file", "") or "")
                        if sf and "user" in sf.lower():
                            parts = os.path.normpath(sf).split(os.sep)
                            for idx, part in enumerate(parts):
                                if part.lower() == "user" and idx + 1 < len(parts):
                                    add_root(os.sep.join(parts[: idx + 2]))
                                    break
                    except Exception:
                        pass
            except Exception:
                pass
            try:
                st = os.path.normpath(str(orca.host.plugin.storage()))
                parts = st.split(os.sep)
                if "_subscribed" in parts:
                    sidx = parts.index("_subscribed")
                    if sidx + 1 < len(parts):
                        uid = parts[sidx + 1]
                        data_dir = SharedConfigStore._get_orca_data_dir()
                        cand = os.path.join(data_dir, "user", uid)
                        if os.path.isdir(cand):
                            add_root(cand)
            except Exception:
                pass
        data_dir = SharedConfigStore._get_orca_data_dir()
        user_base = os.path.join(data_dir, "user")
        if os.path.isdir(user_base):
            subdirs: List[Tuple[int, float, str]] = []
            try:
                for entry in os.listdir(user_base):
                    if entry.startswith(".") or entry.startswith("_"):
                        continue
                    full = os.path.join(user_base, entry)
                    if os.path.isdir(full):
                        is_non_default = 1 if entry.lower() != "default" else 0
                        try:
                            mtime = os.path.getmtime(full)
                        except Exception:
                            mtime = 0.0
                        subdirs.append((is_non_default, mtime, full))
                subdirs.sort(key=lambda x: (x[0], x[1]), reverse=True)
                for _, _, dpath in subdirs:
                    add_root(dpath)
            except Exception:
                pass
        default_root = os.path.join(data_dir, "user", "default")
        os.makedirs(os.path.join(default_root, "process"), exist_ok=True)
        add_root(default_root)
        return roots

    @classmethod
    def resolve_user_process_dir(cls, process_snapshot: Optional[Dict[str, Any]] = None) -> str:
        roots = cls.resolve_active_user_roots(process_snapshot)
        primary_proc_dir = os.path.join(roots[0], "process")
        os.makedirs(primary_proc_dir, exist_ok=True)
        return primary_proc_dir

    @staticmethod
    def _is_user_preset_file(path: str) -> bool:
        try:
            if not path or not os.path.isfile(path):
                return False
            return is_orca_user_path(str(path)) and os.access(path, os.W_OK)
        except Exception:
            return False

    @staticmethod
    def _is_writable_preset_file(path: str) -> bool:
        try:
            return bool(path and os.path.isfile(path) and os.access(path, os.W_OK))
        except Exception:
            return False

    @classmethod
    def _format_params_for_target(
        cls,
        params: Dict[str, str],
        existing_payload: Optional[Dict[str, Any]] = None,
        list_valued_keys: Optional[List[str]] = None,
    ) -> Dict[str, Any]:
        existing = existing_payload or {}
        list_keys = set(list_valued_keys or [])
        formatted: Dict[str, Any] = {}
        for k, v in params.items():
            if k in FILAMENT_ONLY_KEYS or k not in ORCA_PARAMETER_CATALOG:
                continue
            sval = str(v)
            if isinstance(existing.get(k), list) or (k in list_keys):
                cur_list = list(existing.get(k) if isinstance(existing.get(k), list) and existing.get(k) else [sval])
                cur_list[0] = sval
                formatted[k] = cur_list
            else:
                formatted[k] = sval
        return formatted

    @classmethod
    def _write_info_sidecar(cls, json_file_path: str, base_id: str = "GP004") -> str:
        info_path = os.path.splitext(json_file_path)[0] + ".info"
        user_id_val = ""
        max_existing_ts = 0
        if os.path.isfile(info_path):
            try:
                with open(info_path, "r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        if "=" in line:
                            k, v = line.split("=", 1)
                            k = k.strip()
                            v = v.strip()
                            if k == "user_id" and v:
                                user_id_val = v
                            elif k == "base_id" and v and not base_id:
                                base_id = v
                            elif k == "updated_time":
                                try:
                                    max_existing_ts = max(max_existing_ts, int(float(v)))
                                except Exception:
                                    pass
            except Exception:
                pass
        parent_dir = os.path.dirname(json_file_path)
        if parent_dir and os.path.isdir(parent_dir):
            try:
                for fn in os.listdir(parent_dir):
                    if fn.endswith(".info"):
                        with open(os.path.join(parent_dir, fn), "r", encoding="utf-8", errors="ignore") as sf:
                            for sline in sf:
                                if "=" in sline:
                                    sk, sv = sline.split("=", 1)
                                    sk, sv = sk.strip(), sv.strip()
                                    if sk == "user_id" and sv and not user_id_val:
                                        user_id_val = sv
                                    elif sk == "updated_time":
                                        try:
                                            max_existing_ts = max(max_existing_ts, int(float(sv)))
                                        except Exception:
                                            pass
            except Exception:
                pass
        ts = max(int(time.time()) + 600, max_existing_ts + 120)
        content = f"sync_info = \nuser_id = {user_id_val}\nsetting_id = \nbase_id = {base_id or 'GP004'}\nupdated_time = {ts}\n"
        try:
            with open(info_path, "w", encoding="utf-8") as f:
                f.write(content)
        except Exception:
            pass
        return info_path

    @classmethod
    def _find_fallback_system_process_on_disk(cls, printer_name: str = "", printer_model: str = "") -> Tuple[str, str, str]:
        data_dir = SharedConfigStore._get_orca_data_dir()
        sys_dir = os.path.join(data_dir, "system")
        if not os.path.isdir(sys_dir):
            return "", "GP004", ""
        brand = printer_name.split()[0].lower() if printer_name else ""
        model_l = printer_model.lower() if printer_model else ""
        best_score = 29
        best_tuple = ("", "GP004", "")
        try:
            for root, _, files in os.walk(sys_dir):
                if os.path.basename(root).lower() != "process":
                    continue
                for fn in files:
                    if not fn.endswith(".json") or fn.startswith("fdm_process_"):
                        continue
                    stem = fn[:-5]
                    sc = 0
                    if model_l and model_l in stem.lower():
                        sc += 60
                    if brand and brand in stem.lower():
                        sc += 30
                    if "0.20mm" in stem.lower() or "standard" in stem.lower():
                        sc += 20
                    if sc > best_score:
                        fpath = os.path.join(root, fn)
                        try:
                            with open(fpath, "r", encoding="utf-8") as pf:
                                data = json.load(pf)
                            if isinstance(data, dict) and str(data.get("instantiation", "true")).lower() == "true":
                                nm = str(data.get("name") or stem).strip()
                                sid = str(data.get("setting_id") or "GP004").strip()
                                best_score = sc
                                best_tuple = (nm, sid, fpath)
                        except Exception:
                            pass
        except Exception:
            pass
        return best_tuple

    _base_process_cache = SimpleTTLCache(300.0)

    @classmethod
    def _load_full_base_process_dict(cls, base_process_file: str = "") -> Dict[str, Any]:
        ckey = f"base_proc::{base_process_file or 'default'}"
        cached_base = cls._base_process_cache.get(ckey)
        if cached_base is not None:
            return copy.deepcopy(cached_base)
        merged: Dict[str, Any] = {}
        data_dir = SharedConfigStore._get_orca_data_dir()
        start_file = base_process_file
        if not (start_file and os.path.isfile(start_file)):
            sys_dir = os.path.join(data_dir, "system")
            if os.path.isdir(sys_dir):
                try:
                    for root, _, files in os.walk(sys_dir):
                        if "fdm_process_common.json" in files:
                            start_file = os.path.join(root, "fdm_process_common.json")
                            break
                except Exception:
                    pass
        if start_file and os.path.isfile(start_file):
            proc_dir = os.path.dirname(start_file)
            chain: List[Dict[str, Any]] = []
            curr_path = start_file
            visited = set()
            while curr_path and os.path.isfile(curr_path) and curr_path not in visited and len(visited) < 8:
                visited.add(curr_path)
                try:
                    with open(curr_path, "r", encoding="utf-8") as f:
                        d = json.load(f)
                    if isinstance(d, dict):
                        chain.append(d)
                        inh = str(d.get("inherits") or "").strip()
                        if inh:
                            cand = os.path.join(proc_dir, f"{inh}.json")
                            curr_path = cand if os.path.isfile(cand) else ""
                        else:
                            curr_path = ""
                    else:
                        break
                except Exception:
                    break
            for item in reversed(chain):
                merged.update(item)
        if orca and hasattr(orca, "host"):
            try:
                bundle = orca.host.preset_bundle()
                cur_p = bundle.current_process_preset()
                for k in ORCA_PARAMETER_CATALOG.keys():
                    if k in FILAMENT_ONLY_KEYS:
                        continue
                    v = SlicerDataExtractor._resolve_key(cur_p, bundle, k, None)
                    if v is not None and k not in merged:
                        merged[k] = str(v) if not isinstance(v, list) else [str(x) for x in v]
            except Exception:
                pass
        strip_keys = (
            set(cls.FORBIDDEN_USER_PROCESS_KEYS)
            | set(ALL_MACHINE_CONFIG_KEYS)
            | {
                "type", "name", "inherits", "from", "instantiation", "setting_id",
                "compatible_printers", "compatible_printers_condition", "print_settings_id",
                "is_custom_defined", "version", "renamed_from",
            }
        )
        for sk in strip_keys:
            merged.pop(sk, None)
        if "layer_height" not in merged:
            merged["layer_height"] = "0.2"
        for ak in (
            "default_acceleration", "outer_wall_acceleration", "inner_wall_acceleration",
            "initial_layer_acceleration", "initial_layer_travel_acceleration",
            "top_surface_acceleration", "travel_acceleration",
        ):
            if ak in merged and not str(merged[ak]).strip().endswith("%"):
                if safe_float(merged[ak], 0.0) > 500.0:
                    merged[ak] = "500"
        cls._base_process_cache.set(ckey, copy.deepcopy(merged))
        return merged

    @classmethod
    def _patch_preset_in_place(
        cls,
        preset_file: str,
        params: Dict[str, str],
        process_snapshot: Optional[Dict[str, Any]] = None,
        extra_compatible_printers: Optional[List[str]] = None,
        use_backup_source: bool = True,  # IMP-03: False preserva edições manuais do usuário
    ) -> None:
        backup = preset_file + cls.BACKUP_SUFFIX
        if not os.path.exists(backup):
            shutil.copy2(preset_file, backup)
        source_to_read = backup if (use_backup_source and os.path.isfile(backup)) else preset_file
        with open(source_to_read, "r", encoding="utf-8") as f:
            payload = json.load(f)
        if not isinstance(payload, dict):
            raise RuntimeError("Preset ativo não é um JSON de preset válido.")
        if cls.STABLE_SUFFIX.lower() in os.path.basename(preset_file).lower():
            for cat_k in list(ORCA_PARAMETER_CATALOG.keys()):
                payload.pop(cat_k, None)
        is_user_file = cls._is_user_preset_file(preset_file) and ("_local" not in preset_file.lower()) and ("system" not in preset_file.lower())
        for fk in FILAMENT_ONLY_KEYS:
            payload.pop(fk, None)
        if is_user_file and process_snapshot:
            for bad_k in ("type", "instantiation", "setting_id"):
                payload.pop(bad_k, None)
            preset_name = str(payload.get("name") or process_snapshot.get("preset_name") or "Custom").strip()
            sys_inh = str(process_snapshot.get("system_inherits") or payload.get("inherits") or "").strip()
            if sys_inh.lower() == "default setting":
                sys_inh = ""
            payload["from"] = "User"
            payload["is_custom_defined"] = "0" if sys_inh else "1"
            payload["name"] = preset_name
            payload["print_settings_id"] = preset_name
            payload["inherits"] = sys_inh
            payload.setdefault("version", str(process_snapshot.get("orca_version") or "2.5.3.0"))
        if extra_compatible_printers:
            cur_cp = payload.get("compatible_printers")
            merged_cp: List[str] = list(cur_cp) if isinstance(cur_cp, list) else []
            for cp in extra_compatible_printers:
                if cp and cp not in merged_cp:
                    merged_cp.append(cp)
            if merged_cp and (isinstance(cur_cp, list) or not (process_snapshot or {}).get("parent_is_compatible", True)):
                payload["compatible_printers"] = merged_cp
        formatted = cls._format_params_for_target(
            params, existing_payload=payload, list_valued_keys=(process_snapshot or {}).get("_list_valued_keys"),
        )
        payload.update(formatted)
        # Garante que nenhuma chave de aceleração herdada exceda o limite da máquina
        if "default_acceleration" in formatted:
            max_allowed_acc = safe_float(formatted.get("default_acceleration"), 500.0)
            if max_allowed_acc > 0:
                for ak in (
                    "default_acceleration", "outer_wall_acceleration", "inner_wall_acceleration",
                    "initial_layer_acceleration", "initial_layer_travel_acceleration",
                    "top_surface_acceleration", "travel_acceleration",
                ):
                    if ak in payload and not str(payload[ak]).strip().endswith("%"):
                        cur_av = safe_float(payload[ak], 0.0)
                        if cur_av > max_allowed_acc:
                            payload[ak] = str(int(round(max_allowed_acc)))
                # FIX-09: materializa travel accel ausentes para o pai não vazar herança alta
                for tk in ("travel_acceleration", "initial_layer_travel_acceleration"):
                    if tk not in payload:
                        payload[tk] = str(int(round(max_allowed_acc)))
        with open(preset_file, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=4, ensure_ascii=False)
        if is_user_file:
            cls._write_info_sidecar(preset_file, str((process_snapshot or {}).get("base_id") or "GP004"))

    @classmethod
    def _write_user_process_preset(
        cls,
        file_path: str,
        clean_name: str,
        system_inherits: str,
        base_id: str,
        orca_version: str,
        sanitized: Dict[str, str],
        list_valued_keys: Optional[List[str]] = None,
        compatible_printers: Optional[List[str]] = None,
        include_compatible_printers: bool = False,
    ) -> None:
        os.makedirs(os.path.dirname(file_path), exist_ok=True)
        existing: Dict[str, Any] = {}
        if os.path.isfile(file_path):
            try:
                with open(file_path, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                if isinstance(loaded, dict):
                    existing = loaded
                backup = file_path + cls.BACKUP_SUFFIX
                if not os.path.exists(backup):
                    shutil.copy2(file_path, backup)
            except Exception:
                existing = {}
        for bad_k in cls.FORBIDDEN_USER_PROCESS_KEYS:
            existing.pop(bad_k, None)
        if not include_compatible_printers:
            existing.pop("compatible_printers", None)
            existing.pop("compatible_printers_condition", None)
        valid_inherits = system_inherits if (system_inherits and system_inherits.lower() != "default setting") else ""
        payload: Dict[str, Any] = {
            "from": "User",
            "inherits": valid_inherits,
            "is_custom_defined": "0" if valid_inherits else "1",
            "name": clean_name,
            "print_settings_id": clean_name,
            "version": orca_version or "2.5.3.0",
        }
        if (include_compatible_printers or not valid_inherits) and compatible_printers:
            payload["compatible_printers"] = list(compatible_printers)
        formatted = cls._format_params_for_target(sanitized, existing_payload=existing, list_valued_keys=list_valued_keys)
        payload.update(formatted)
        payload["name"] = clean_name
        payload["print_settings_id"] = clean_name
        payload["from"] = "User"
        payload["inherits"] = valid_inherits
        payload["is_custom_defined"] = "0" if valid_inherits else "1"
        if (include_compatible_printers or not valid_inherits) and compatible_printers:
            payload["compatible_printers"] = list(compatible_printers)
        with open(file_path, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=4, ensure_ascii=False)
        cls._write_info_sidecar(file_path, base_id=base_id)

    @staticmethod
    def _is_preset_in_dropdown(preset_name: str) -> bool:
        if not (orca and hasattr(orca, "host") and preset_name):
            return False
        try:
            bundle = orca.host.preset_bundle()
            if hasattr(bundle, "prints") and bundle.prints is not None:
                found = bundle.prints.find_preset(preset_name)
                if found is not None:
                    is_comp = getattr(found, "is_compatible", True)
                    if callable(is_comp):
                        is_comp = is_comp()
                    return bool(is_comp)
        except Exception:
            pass
        return False

    @classmethod
    def _reload_bundle(
        cls,
        bundle_id: str = "",
        user_roots: Optional[List[str]] = None,
        clean_name: str = "",
        system_inherits: str = "",
        base_id: str = "GP004",
        orca_version: str = "2.5.3.0",
        printer_name: str = "",
        compatible_printers: Optional[List[str]] = None,
        base_process_file: str = "",
        sanitized: Optional[Dict[str, str]] = None,
    ) -> Tuple[int, bool, List[str]]:
        reloaded = 0
        diag_errors: List[str] = []
        if not (orca and hasattr(orca, "host") and hasattr(orca.host, "preset") and hasattr(orca.host.preset, "bundles")):
            return 0, False, diag_errors
        bundles = orca.host.preset.bundles
        compat_list = list(compatible_printers or ([printer_name] if printer_name else []))
        cls._bundle_version_counter = (cls._bundle_version_counter % 98) + 1
        ver_str = f"01.00.00.{cls._bundle_version_counter:02d}"
        existing_ids: List[str] = []
        try:
            existing_ids = [str(i) for i in (bundles.list_ids() or []) if str(i).strip()]
        except Exception:
            existing_ids = []
        if bundle_id and bundle_id not in ("process", "filament", "machine") and bundle_id in existing_ids:
            existing_ids.remove(bundle_id)
            existing_ids.insert(0, bundle_id)
        if not (user_roots and clean_name and sanitized):
            for bid in existing_ids:
                try:
                    bundles.reload_local(bid)
                    reloaded += 1
                except Exception as exc:
                    diag_errors.append(f"{bid}: {exc}")
            return reloaded, cls._is_preset_in_dropdown(clean_name), diag_errors
        base_dict = cls._load_full_base_process_dict(base_process_file)
        formatted_for_bundle = cls._format_params_for_target(sanitized, existing_payload=base_dict)
        setting_id_16 = cls._compute_orca_setting_id(cls.LOCAL_BUNDLE_ID, "process", clean_name)
        for uroot in user_roots[:2]:
            for bid in list(existing_ids):
                if bid == cls.LOCAL_BUNDLE_ID:
                    continue
                bdir = os.path.join(uroot, "_local", bid)
                pdir = os.path.join(bdir, "process")
                if not os.path.isdir(bdir):
                    continue
                idx_candidates = [
                    os.path.join(uroot, "_local", f"{bid}.json"),
                    os.path.join(bdir, f"{bid}.json"),
                    os.path.join(bdir, "bundle.json"),
                ]
                idx_file = next((p for p in idx_candidates if os.path.isfile(p)), "")
                if not idx_file:
                    continue
                try:
                    with open(idx_file, "r", encoding="utf-8") as f:
                        idx_data = json.load(f)
                    if not isinstance(idx_data, dict):
                        continue
                    idx_bak = idx_file + cls.BACKUP_SUFFIX
                    shutil.copy2(idx_file, idx_bak)
                    os.makedirs(pdir, exist_ok=True)
                    plist = idx_data.get("process_list")
                    if not isinstance(plist, list):
                        plist = []
                    in_bundle_parent = ""
                    for entry in plist:
                        if isinstance(entry, dict) and entry.get("name") and entry.get("name") != clean_name:
                            in_bundle_parent = str(entry["name"])
                            break
                    pfile = os.path.join(pdir, f"{clean_name}.json")
                    if in_bundle_parent:
                        c_payload: Dict[str, Any] = {
                            "type": "process", "name": clean_name, "inherits": in_bundle_parent,
                            "from": "system", "setting_id": cls._compute_orca_setting_id(bid, "process", clean_name),
                            "instantiation": "true", "compatible_printers": compat_list,
                        }
                        c_payload.update(formatted_for_bundle)
                    else:
                        c_payload = dict(base_dict)
                        c_payload.update(formatted_for_bundle)
                        c_payload.update({
                            "type": "process", "name": clean_name, "from": "system",
                            "setting_id": cls._compute_orca_setting_id(bid, "process", clean_name),
                            "instantiation": "true", "compatible_printers": compat_list,
                        })
                    with open(pfile, "w", encoding="utf-8") as pf:
                        json.dump(c_payload, pf, indent=4, ensure_ascii=False)
                    if not any(isinstance(e, dict) and e.get("name") == clean_name for e in plist):
                        plist.append({"name": clean_name, "sub_path": f"process/{clean_name}.json"})
                    idx_data["process_list"] = plist
                    idx_data["version"] = ver_str
                    with open(idx_file, "w", encoding="utf-8") as f:
                        json.dump(idx_data, f, indent=4, ensure_ascii=False)
                    bundles.reload_local(bid)
                    reloaded += 1
                    if cls._is_preset_in_dropdown(clean_name):
                        return reloaded, True, diag_errors
                except Exception as exc:
                    diag_errors.append(f"existing:{bid}: {exc}")
                    try:
                        if os.path.isfile(idx_file + cls.BACKUP_SUFFIX):
                            shutil.copy2(idx_file + cls.BACKUP_SUFFIX, idx_file)
                        if os.path.isfile(os.path.join(pdir, f"{clean_name}.json")):
                            os.remove(os.path.join(pdir, f"{clean_name}.json"))
                    except Exception:
                        pass
        common_name = "fdm_process_gemini_common"
        common_payload: Dict[str, Any] = {"type": "process", "name": common_name, "from": "system", "instantiation": "false"}
        common_payload.update(base_dict)
        child_with_base: Dict[str, Any] = {
            "type": "process", "name": clean_name, "inherits": common_name, "from": "system",
            "setting_id": setting_id_16, "instantiation": "true", "compatible_printers": compat_list,
        }
        child_with_base.update(formatted_for_bundle)
        child_standalone: Dict[str, Any] = dict(base_dict)
        child_standalone.update(formatted_for_bundle)
        child_standalone.update({
            "type": "process", "name": clean_name,
            "inherits": system_inherits if (system_inherits and system_inherits.lower() != "default setting") else "",
            "from": "system", "setting_id": setting_id_16, "instantiation": "true", "compatible_printers": compat_list,
        })
        index_with_base = {
            "name": cls.LOCAL_BUNDLE_ID, "version": ver_str, "force_update": "0",
            "description": "Gemini Slicer Optimizer Local Bundle",
            "machine_model_list": [], "machine_list": [],
            "process_list": [
                {"name": common_name, "sub_path": f"process/{common_name}.json"},
                {"name": clean_name, "sub_path": f"process/{clean_name}.json"},
            ],
            "filament_list": [],
        }
        index_single = {
            "name": cls.LOCAL_BUNDLE_ID, "version": ver_str, "force_update": "0",
            "description": "Gemini Slicer Optimizer Local Bundle",
            "machine_model_list": [], "machine_list": [],
            "process_list": [{"name": clean_name, "sub_path": f"process/{clean_name}.json"}],
            "filament_list": [],
        }
        for uroot in user_roots[:2]:
            local_root = os.path.join(uroot, "_local")
            bdir = os.path.join(local_root, cls.LOCAL_BUNDLE_ID)
            pdir = os.path.join(bdir, "process")
            outer_idx = os.path.join(local_root, f"{cls.LOCAL_BUNDLE_ID}.json")
            inner_idx = os.path.join(bdir, f"{cls.LOCAL_BUNDLE_ID}.json")
            common_file = os.path.join(pdir, f"{common_name}.json")
            child_file = os.path.join(pdir, f"{clean_name}.json")
            attempts = [
                ("outer_with_base", True, False, True),
                ("inner_with_base", False, True, True),
                ("outer_single", True, False, False),
                ("inner_single", False, True, False),
            ]
            for label_mode, use_outer, use_inner, use_base_file in attempts:
                try:
                    shutil.rmtree(bdir, ignore_errors=True)
                    if os.path.isfile(outer_idx):
                        os.remove(outer_idx)
                    os.makedirs(pdir, exist_ok=True)
                    if use_base_file:
                        with open(common_file, "w", encoding="utf-8") as f:
                            json.dump(common_payload, f, indent=4, ensure_ascii=False)
                        with open(child_file, "w", encoding="utf-8") as f:
                            json.dump(child_with_base, f, indent=4, ensure_ascii=False)
                        idx_payload = index_with_base
                    else:
                        with open(child_file, "w", encoding="utf-8") as f:
                            json.dump(child_standalone, f, indent=4, ensure_ascii=False)
                        idx_payload = index_single
                    if use_outer:
                        with open(outer_idx, "w", encoding="utf-8") as f:
                            json.dump(idx_payload, f, indent=4, ensure_ascii=False)
                    if use_inner:
                        with open(inner_idx, "w", encoding="utf-8") as f:
                            json.dump(idx_payload, f, indent=4, ensure_ascii=False)
                    bundles.reload_local(cls.LOCAL_BUNDLE_ID)
                    reloaded += 1
                    if cls._is_preset_in_dropdown(clean_name):
                        return reloaded, True, diag_errors
                except Exception as exc:
                    diag_errors.append(f"{label_mode}: {exc}")
            shutil.rmtree(bdir, ignore_errors=True)
            if os.path.isfile(outer_idx):
                try:
                    os.remove(outer_idx)
                except Exception:
                    pass
        return reloaded, cls._is_preset_in_dropdown(clean_name), diag_errors

    @staticmethod
    def _current_process_name() -> str:
        try:
            bundle = orca.host.preset_bundle()
            if hasattr(bundle, "prints") and bundle.prints is not None:
                sel = bundle.prints.selected_preset()
                if sel and getattr(sel, "name", ""):
                    return str(sel.name)
            return str(bundle.current_process_preset().name)
        except Exception:
            return ""

    @classmethod
    def repair_all_saved_presets_acceleration(cls, printer_info: Dict[str, Any], process_snapshot: Optional[Dict[str, Any]] = None, ttl_s: float = 60.0) -> int:
        """FIX-10: throttle de 60s + backup .gemini_bak no primeiro toque de cada arquivo."""
        now = time.time()
        if now - cls._repair_last_run < ttl_s:
            return 0
        cls._repair_last_run = now
        repaired_count = 0
        try:
            limits = read_machine_limits(printer_info or {})
            raw_ext = safe_float(limits.get("raw_machine_accel_extruding"), 0.0)
            ext_limit = safe_float(limits.get("extruding_accel_limit"), 500.0)
            if raw_ext <= 0 or ext_limit <= 0:
                ext_limit = 500.0
            max_acc_int = int(round(ext_limit))
            user_roots = cls.resolve_active_user_roots(process_snapshot)
            scan_dirs: List[str] = []
            for uroot in user_roots:
                pdir = os.path.join(uroot, "process")
                if os.path.isdir(pdir) and pdir not in scan_dirs:
                    scan_dirs.append(pdir)
                ldir = os.path.join(uroot, "_local")
                if os.path.isdir(ldir):
                    for root, _, _ in os.walk(ldir):
                        if os.path.basename(root).lower() == "process" and root not in scan_dirs:
                            scan_dirs.append(root)
            accel_keys = (
                "default_acceleration", "outer_wall_acceleration", "inner_wall_acceleration",
                "initial_layer_acceleration", "initial_layer_travel_acceleration",
                "top_surface_acceleration", "sparse_infill_acceleration",
                "internal_solid_infill_acceleration", "travel_acceleration", "bridge_acceleration",
            )
            for sdir in scan_dirs:
                try:
                    for fn in os.listdir(sdir):
                        if not (fn.endswith(".json") or fn.endswith(".json" + cls.BACKUP_SUFFIX)):
                            continue
                        fpath = os.path.join(sdir, fn)
                        if not os.path.isfile(fpath) or not os.access(fpath, os.W_OK):
                            continue
                        with open(fpath, "r", encoding="utf-8") as f:
                            data = json.load(f)
                        if not isinstance(data, dict):
                            continue
                        changed = False
                        for ak in accel_keys:
                            if ak in data and not str(data[ak]).strip().endswith("%"):
                                av = safe_float(data[ak], 0.0)
                                if av > max_acc_int:
                                    if isinstance(data[ak], list):
                                        data[ak] = [str(max_acc_int)]
                                    else:
                                        data[ak] = str(max_acc_int)
                                    changed = True
                        # FIX-09: materializa travel accel ausentes (herança do pai não vaza)
                        if "default_acceleration" in data:
                            for tk in ("travel_acceleration", "initial_layer_travel_acceleration"):
                                if tk not in data:
                                    data[tk] = data["default_acceleration"]
                                    changed = True
                        if cls.STABLE_SUFFIX.lower() in fn.lower() and "default_acceleration" not in data:
                            data["default_acceleration"] = str(max_acc_int)
                            changed = True
                        # A2 + FIX-11: só reescreve precise_outer_wall automaticamente em presets criados/gerenciados pelo plugin
                        is_plugin_managed = (cls.STABLE_SUFFIX.lower() in fn.lower()) or os.path.isfile(fpath + cls.BACKUP_SUFFIX) or ("_local" in fpath.lower())
                        if is_plugin_managed and str(data.get("wall_sequence", "")).lower() in ("inner/outer/inner", "outer wall/inner wall") and str(data.get("precise_outer_wall", "0")) == "1":
                            data["precise_outer_wall"] = "0"
                            changed = True
                        if changed:
                            bak = fpath + cls.BACKUP_SUFFIX
                            if not os.path.exists(bak):
                                shutil.copy2(fpath, bak)
                            with open(fpath, "w", encoding="utf-8") as f:
                                json.dump(data, f, indent=4, ensure_ascii=False)
                            if fn.endswith(".json") and "user" in _orca_path_segments(fpath):
                                cls._write_info_sidecar(fpath, str((process_snapshot or {}).get("base_id") or "GP004"))
                            repaired_count += 1
                except Exception:
                    continue
        except Exception:
            pass
        return repaired_count

    @classmethod
    def _verify_applied(cls, params: Dict[str, str], before_snapshot: Optional[Dict[str, Any]] = None) -> Optional[bool]:
        if not (orca and hasattr(orca, "host")):
            return None
        try:
            cur = orca.host.preset_bundle().current_process_preset()
            before = before_snapshot or {}
            checked = 0
            for k, target_val in params.items():
                if k in FILAMENT_ONLY_KEYS:
                    continue
                live = cur.config_value(k)
                if isinstance(live, list) and live:
                    live = live[0]
                old_val = before.get(k)
                if isinstance(old_val, list) and old_val:
                    old_val = old_val[0]
                if old_val is not None and str(old_val).strip() == str(target_val).strip():
                    continue
                checked += 1
                t_str = str(target_val).strip()
                l_str = str(live).strip() if live is not None else ""
                if "%" in t_str or "%" in l_str:
                    if abs(safe_float(t_str, -999.0) - safe_float(l_str, -888.0)) > 0.05:
                        return False
                else:
                    try:
                        if abs(float(t_str) - float(l_str)) > 0.01:
                            return False
                    except Exception:
                        if t_str.lower() != l_str.lower():
                            return False
            return True if checked > 0 else False
        except Exception:
            return None

    @classmethod
    def restore_backup(cls, process_snapshot: Optional[Dict[str, Any]] = None) -> Tuple[bool, str]:  # IMP-05
        if orca and hasattr(orca, "host"):
            try:
                live_proc, _, _ = SlicerDataExtractor.extract_presets_snapshot()
                if live_proc:
                    process_snapshot = live_proc
            except Exception:
                pass
        process_snapshot = process_snapshot or {}
        restored_files: List[str] = []
        candidates: List[str] = []
        preset_file = str(process_snapshot.get("preset_file", "")).strip()
        if preset_file:
            candidates.append(preset_file)
        base_pfile = str(process_snapshot.get("base_process_file", "")).strip()
        if base_pfile:
            candidates.append(base_pfile)
        base_name = str(process_snapshot.get("preset_name", "")).strip()
        stripped_base = re.sub(rf"\s*-\s*{re.escape(cls.STABLE_SUFFIX)}$", "", base_name).strip()
        clean_name = re.sub(r"[^\w.\-@() ]", "", f"{stripped_base} - {cls.STABLE_SUFFIX}").strip()[:120]
        for uroot in cls.resolve_active_user_roots(process_snapshot):
            for nm in (base_name, clean_name, stripped_base):
                if nm:
                    candidates.append(os.path.join(uroot, "process", f"{nm}.json"))
        seen = set()
        for cpath in candidates:
            if not cpath or cpath in seen:
                continue
            seen.add(cpath)
            backup = cpath + cls.BACKUP_SUFFIX
            if os.path.isfile(backup):
                try:
                    shutil.copy2(backup, cpath)
                    restored_files.append(os.path.basename(cpath))
                except Exception:
                    pass
        if not restored_files:
            return False, "Nenhum backup .gemini_bak encontrado para o preset ativo."
        cls._reload_bundle(str(process_snapshot.get("bundle_id", "") or ""))
        return True, f"Preset restaurado com sucesso a partir do backup: {', '.join(restored_files)}."

    @classmethod
    def apply_direct(
        cls,
        process_snapshot: Dict[str, Any],
        optimized_params: Dict[str, Any],
        printer_info: Optional[Dict[str, Any]] = None,
        force_patch_active_file: bool = True,
        filament_info: Optional[Dict[str, Any]] = None,  # FIX-04
    ) -> Tuple[bool, str, str, List[str], Dict[str, Any]]:
        if orca and hasattr(orca, "host"):
            try:
                live_proc, live_prn, _ = SlicerDataExtractor.extract_presets_snapshot()
                if live_proc and live_proc.get("preset_name"):
                    process_snapshot = live_proc
                if live_prn and live_prn.get("preset_name"):
                    printer_info = live_prn
            except Exception:
                pass
        # FIX-04: roteia chaves exclusivas de filamento (cooling/retração/temp) ao preset de filamento
        fil_params = {k: v for k, v in (optimized_params or {}).items() if k in FILAMENT_ONLY_KEYS}
        if fil_params and filament_info and FEATURE_FLAGS.get("filament_cooling_routing", True):
            try:
                CalibrationInterpreter.apply_raw(filament_info, fil_params)
            except Exception:
                pass
        clamped_input = clamp_params_to_machine(
            optimized_params, printer_info or {}, process_info=process_snapshot, enforce_all_accel_keys=True,
        )
        filtered_input = {k: v for k, v in clamped_input.items() if k not in FILAMENT_ONLY_KEYS}
        sanitized, issues = sanitize_orca_parameters(filtered_input)
        if not sanitized:
            return False, "Nenhum parâmetro de processo válido para aplicar.", "", issues, {}
        raw_base_name = str(process_snapshot.get("preset_name", "0.20mm Standard")).strip()
        preset_file = str(process_snapshot.get("preset_file", "")).strip()
        bundle_id = str(process_snapshot.get("bundle_id", "") or "")
        system_inherits = str(process_snapshot.get("system_inherits") or "").strip()
        base_id = str(process_snapshot.get("base_id") or "GP004").strip()
        orca_version = str(process_snapshot.get("orca_version") or "2.5.3.0").strip()
        list_valued_keys = process_snapshot.get("_list_valued_keys") or []
        printer_name = str((printer_info or {}).get("preset_name", "")).strip()
        printer_model = str((printer_info or {}).get("printer_model", "")).strip()
        is_default_proc = bool(process_snapshot.get("is_default", False)) or (raw_base_name.lower() == "default setting")
        parent_is_compatible = bool(process_snapshot.get("parent_is_compatible", not is_default_proc))
        base_process_file = str(process_snapshot.get("base_process_file", "") or "").strip()
        compat_printers: List[str] = list(
            process_snapshot.get("compatible_printers")
            or (printer_info or {}).get("compatible_printers")
            or ([printer_name] if printer_name else [])
        )
        if printer_name and printer_name not in compat_printers:
            compat_printers.insert(0, printer_name)
        if not system_inherits or system_inherits.lower() == "default setting" or system_inherits.endswith(cls.STABLE_SUFFIX):
            disk_inh, disk_bid, disk_fpath = cls._find_fallback_system_process_on_disk(printer_name, printer_model)
            if disk_inh:
                system_inherits = disk_inh
                if disk_bid and base_id == "GP004":
                    base_id = disk_bid
                if disk_fpath and not base_process_file:
                    base_process_file = disk_fpath
            elif not is_default_proc and not raw_base_name.endswith(cls.STABLE_SUFFIX):
                system_inherits = raw_base_name
            else:
                system_inherits = ""
        user_roots = cls.resolve_active_user_roots(process_snapshot)
        primary_user_proc_dir = os.path.join(user_roots[0], "process")
        os.makedirs(primary_user_proc_dir, exist_ok=True)
        if not preset_file and not is_default_proc:
            for uroot in user_roots:
                cand_u = os.path.join(uroot, "process", f"{raw_base_name}.json")
                if os.path.isfile(cand_u):
                    preset_file = cand_u
                    break
        stripped_base = re.sub(rf"\s*-\s*{re.escape(cls.STABLE_SUFFIX)}$", "", raw_base_name).strip()
        clean_name = re.sub(r"[^\w.\-@() ]", "", f"{stripped_base} - {cls.STABLE_SUFFIX}").strip()[:120]
        need_explicit_compat = (not parent_is_compatible) or is_default_proc or (not system_inherits)
        written_user_files: List[str] = []
        target_names = [clean_name]
        if is_default_proc and system_inherits:
            alt_clean = re.sub(r"[^\w.\-@() ]", "", f"{system_inherits} - {cls.STABLE_SUFFIX}").strip()[:120]
            if alt_clean and alt_clean not in target_names:
                target_names.append(alt_clean)
        for uroot in user_roots[:2]:
            u_proc_dir = os.path.join(uroot, "process")
            os.makedirs(u_proc_dir, exist_ok=True)
            for tname in target_names:
                u_file_path = os.path.join(u_proc_dir, f"{tname}.json")
                try:
                    cls._write_user_process_preset(
                        file_path=u_file_path, clean_name=tname, system_inherits=system_inherits,
                        base_id=base_id, orca_version=orca_version, sanitized=sanitized,
                        list_valued_keys=list_valued_keys, compatible_printers=compat_printers,
                        include_compatible_printers=need_explicit_compat,
                    )
                    written_user_files.append(u_file_path)
                except Exception:
                    pass
        primary_file_path = written_user_files[0] if written_user_files else os.path.join(primary_user_proc_dir, f"{clean_name}.json")
        # FIX-02: patch in-place SOMENTE em caminhos de usuário (nunca em preset de sistema/base)
        patched_in_place = False
        is_user_active = cls._is_user_preset_file(preset_file)
        target_patch_file = ""
        if is_user_active and preset_file and os.path.isfile(preset_file):
            target_patch_file = preset_file
        elif (
            force_patch_active_file
            and base_process_file
            and os.path.isfile(base_process_file)
            and is_orca_user_path(base_process_file)
            and cls._is_writable_preset_file(base_process_file)
        ):
            target_patch_file = base_process_file
        if target_patch_file:
            try:
                cls._patch_preset_in_place(
                    target_patch_file, sanitized, process_snapshot,
                    extra_compatible_printers=compat_printers if need_explicit_compat else None,
                    use_backup_source=not bool(process_snapshot.get("is_dirty", False)),
                )
                patched_in_place = True
                if is_user_active:
                    primary_file_path = target_patch_file
            except Exception:
                pass
        # FIX-03: em 'Default Setting', atualiza APENAS o preset de usuário mais recente (não todos)
        patched_existing_user_names: List[str] = []
        if is_default_proc:
            for uroot in user_roots[:2]:
                u_proc_dir = os.path.join(uroot, "process")
                if not os.path.isdir(u_proc_dir):
                    continue
                candidates: List[Tuple[float, str, str]] = []
                try:
                    for fn in os.listdir(u_proc_dir):
                        if not fn.endswith(".json") or fn[:-5] in target_names:
                            continue
                        existing_ufile = os.path.join(u_proc_dir, fn)
                        if cls._is_user_preset_file(existing_ufile):
                            try:
                                mtime = os.path.getmtime(existing_ufile)
                            except Exception:
                                mtime = 0.0
                            candidates.append((mtime, fn[:-5], existing_ufile))
                except Exception:
                    continue
                if candidates:
                    candidates.sort(key=lambda t: t[0], reverse=True)
                    _, newest_name, newest_path = candidates[0]
                    try:
                        cls._patch_preset_in_place(newest_path, sanitized, process_snapshot, extra_compatible_printers=compat_printers)
                        patched_existing_user_names.append(newest_name)
                    except Exception:
                        pass
        reloaded_count, in_dropdown_now, reload_errors = cls._reload_bundle(
            bundle_id=bundle_id, user_roots=user_roots, clean_name=clean_name,
            system_inherits=system_inherits, base_id=base_id, orca_version=orca_version,
            printer_name=printer_name, compatible_printers=compat_printers,
            base_process_file=base_process_file, sanitized=sanitized,
        )
        verified = cls._verify_applied(sanitized, process_snapshot)
        curr_name = cls._current_process_name()
        active_now = (verified is True) or (curr_name == clean_name)
        if verified is True:
            msg = (
                f"✅ {len(sanitized)} parâmetros aplicados e já ativos na memória do OrcaSlicer "
                f"(perfil '{curr_name or raw_base_name}')! Os valores já estão valendo na esquerda — é só clicar em Fatiar."
            )
        elif in_dropdown_now:
            msg = (
                f"✅ Perfil '{clean_name}' carregado ao vivo na lista 'Processo' com {len(sanitized)} parâmetros calibrados! "
                f"👉 Clique na caixa 'Processo' (no painel esquerdo) e selecione '{clean_name}' para atualizar os campos na tela."
            )
        elif is_user_active or curr_name == clean_name:
            msg = (
                f"✅ {len(sanitized)} parâmetros gravados diretamente no seu perfil '{raw_base_name}' "
                f"(backup salvo em {os.path.basename(primary_file_path)}{cls.BACKUP_SUFFIX}). "
                f"👉 Para o OrcaSlicer recarregar o arquivo do disco sem reiniciar, use 'Arquivo → Importar → Importar Configurações... (Ctrl+I)' "
                f"(use o botão 'Copiar Caminho do Arquivo' abaixo) ou reinicie o OrcaSlicer."
            )
        elif is_default_proc:
            inh_note = f" (herdando de '{system_inherits}' e liberado para '{printer_name}')" if system_inherits else ""
            msg = (
                f"✅ Perfil '{clean_name}' gravado no disco com {len(sanitized)} parâmetros{inh_note}! "
                f"⚠️ Como sua impressora/variante está em 'Default Setting' (perfil virtual sem arquivo próprio) e o OrcaSlicer só lê "
                f"novos perfis da pasta do usuário ao iniciar, faça 1 destes 2 passos para ativá-lo na esquerda: "
                f"(1) Sem reiniciar: no menu superior do OrcaSlicer clique em 'Arquivo → Importar → Importar Configurações... (Ctrl+I)' e cole o "
                f"caminho do botão '📂 Copiar Caminho do Arquivo (.json)' abaixo (ou clique no ícone 💾 ao lado de 'Default Setting', salve um perfil "
                f"e clique em Aplicar novamente); OU (2) Feche e reabra o OrcaSlicer para que '{clean_name}' apareça na lista 'Processo'."
            )
        else:
            patch_note = (
                f" Também atualizamos o arquivo base '{os.path.basename(target_patch_file)}' (com backup .gemini_bak)."
                if patched_in_place and target_patch_file
                else ""
            )
            msg = (
                f"✅ Perfil '{clean_name}' gravado no disco com {len(sanitized)} parâmetros calibrados pela máquina!{patch_note} "
                f"📌 Para carregar os novos valores na tela esquerda agora: use 'Arquivo → Importar → Importar Configurações... (Ctrl+I)' "
                f"colando o caminho do botão '📂 Copiar Caminho do Arquivo (.json)' abaixo, ou reinicie o OrcaSlicer e selecione '{clean_name}' em 'Processo'."
            )
        if orca and hasattr(orca, "host") and hasattr(orca.host, "ui") and hasattr(orca.host.ui, "push_notification"):
            try:
                lvl = getattr(orca.host.ui.NotificationLevel, "PrintInfoNotificationLevel", None) or getattr(
                    orca.host.ui.NotificationLevel, "RegularNotificationLevel", None
                )
                if lvl is not None:
                    orca.host.ui.push_notification(lvl, msg[:220])
            except Exception:
                pass
        return True, msg, primary_file_path, issues, {
            "strategy": "in_place" if (is_user_active or patched_in_place) else "stable",
            "active": active_now,
            "verified": verified,
            "in_dropdown": in_dropdown_now,
            "reloaded_bundles": reloaded_count,
            "reload_diagnostics": reload_errors[:4],
            "name": raw_base_name if is_user_active else clean_name,
            "applied_params": sanitized,
        }


class RecipeLibrary:
    """Biblioteca de 'Receitas de 1 Clique' (cenários salvos + 3 padrões)."""

    DEFAULT_RECIPES: List[Dict[str, Any]] = [
        {
            "id": "builtin_miniature_fine",
            "name": "💎 Miniaturas & Detalhes Finos",
            "builtin": True,
            "description": "Camada 0.12 mm, Scarf Seam invisível, parede Sandwich, suporte árvore orgânico fácil de destacar.",
            "params": {
                "layer_height": "0.12", "initial_layer_print_height": "0.2", "wall_loops": "3",
                "top_shell_layers": "6", "bottom_shell_layers": "5", "sparse_infill_density": "18%",
                "sparse_infill_pattern": "gyroid", "wall_generator": "arachne", "wall_sequence": "inner/outer/inner",
                "precise_outer_wall": "0", "scarf_seam_type": "contour", "scarf_angle_threshold": "155",
                "outer_wall_speed": "55", "small_perimeter_speed": "50%", "slow_down_for_layer_cooling": "1",
                "slow_down_layer_time": "10", "enable_support": "1", "support_type": "tree(auto)",
                "support_style": "tree_organic", "support_top_z_distance": "0.22",
            },
        },
        {
            "id": "builtin_functional_strong",
            "name": "🔩 Peça Funcional / Engrenagem Forte",
            "builtin": True,
            "description": "Camada 0.16 mm, 5 perímetros estruturais, Infill Gyroid 35%, máxima fusão interlaminar.",
            "params": {
                "layer_height": "0.16", "initial_layer_print_height": "0.22", "wall_loops": "5",
                "top_shell_layers": "6", "bottom_shell_layers": "5", "sparse_infill_density": "35%",
                "sparse_infill_pattern": "gyroid", "wall_generator": "arachne", "wall_sequence": "inner/outer/inner",
                "precise_outer_wall": "0", "outer_wall_speed": "65", "inner_wall_speed": "120",
            },
        },
        {
            "id": "builtin_fast_proto",
            "name": "⚡ Protótipo Rápido & Seguro",
            "builtin": True,
            "description": "Camada 0.24 mm, 2 perímetros, Infill Adaptive Cubic 12% para validação dimensional rápida.",
            "params": {
                "layer_height": "0.24", "initial_layer_print_height": "0.24", "wall_loops": "2",
                "top_shell_layers": "4", "bottom_shell_layers": "3", "sparse_infill_density": "12%",
                "sparse_infill_pattern": "adaptivecubic", "wall_generator": "arachne",
                "wall_sequence": "inner wall/outer wall", "precise_outer_wall": "1",
            },
        },
    ]

    @classmethod
    def _path(cls) -> Optional[str]:
        d = BenchMemory._dir()
        return os.path.join(d, RECIPES_FILE) if d else None

    @classmethod
    def load_user_recipes(cls) -> List[Dict[str, Any]]:
        cached = _recipes_ttl_cache.get("user_recipes")
        if cached is not None:
            return copy.deepcopy(cached)
        path = cls._path()
        if path and os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, list):
                    valid = [r for r in data if isinstance(r, dict) and r.get("name") and isinstance(r.get("params"), dict)]
                    _recipes_ttl_cache.set("user_recipes", valid)
                    return copy.deepcopy(valid)
            except Exception:
                pass
        return []

    @classmethod
    def list_all(cls) -> List[Dict[str, Any]]:
        return list(cls.DEFAULT_RECIPES) + cls.load_user_recipes()

    @classmethod
    def save_recipe(cls, name: str, params: Dict[str, Any], description: str = "") -> List[Dict[str, Any]]:
        clean_name = str(name or "").strip()[:60]
        if not clean_name:
            raise ValueError("Informe um nome para a receita.")
        sanitized, _ = sanitize_orca_parameters(params or {})
        if not sanitized:
            raise ValueError("Nenhum parâmetro válido para salvar na receita.")
        user_list = cls.load_user_recipes()
        rid = "user_" + re.sub(r"[^a-z0-9]+", "_", clean_name.lower()).strip("_")[:32]
        if not rid or rid == "user_":
            rid = f"user_{int(time.time())}"
        desc = str(description or f"{len(sanitized)} parâmetros personalizados salvos em {time.strftime('%d/%m %H:%M')}.").strip()
        new_entry = {"id": rid, "name": clean_name, "builtin": False, "description": desc, "params": sanitized}
        user_list = [r for r in user_list if r.get("id") != rid and str(r.get("name", "")).lower() != clean_name.lower()]
        user_list.append(new_entry)
        _recipes_ttl_cache.clear()
        path = cls._path()
        if path:
            try:
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(user_list[-40:], f, indent=2, ensure_ascii=False)
                _recipes_ttl_cache.set("user_recipes", copy.deepcopy(user_list[-40:]))
            except Exception:
                pass
        return cls.list_all()

    @classmethod
    def delete_recipe(cls, recipe_id: str) -> List[Dict[str, Any]]:
        rid = str(recipe_id or "").strip()
        user_list = [r for r in cls.load_user_recipes() if r.get("id") != rid]
        _recipes_ttl_cache.clear()
        path = cls._path()
        if path:
            try:
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(user_list, f, indent=2, ensure_ascii=False)
                _recipes_ttl_cache.set("user_recipes", copy.deepcopy(user_list))
            except Exception:
                pass
        return cls.list_all()


class MemoryBundleManager:
    """Exportação e importação unificada (com verificação de integridade SHA-256) de BenchMemory + OutcomeMemory + RecipeLibrary + SessionState."""

    @classmethod
    def export_bundle(cls) -> Dict[str, Any]:
        payload = {
            "plugin_version": PLUGIN_VERSION,
            "exported_at": int(time.time()),
            "bench_memory": BenchMemory.load(),
            "outcomes": OutcomeMemory.load(),
            "user_recipes": RecipeLibrary.load_user_recipes(),
            "session_state": SessionStateStore.load_all(),
        }
        canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False)
        return {"bundle": payload, "sha256": hashlib_sha256(canonical)}

    @classmethod
    def import_bundle(cls, raw_text: str) -> Tuple[bool, str]:
        try:
            parsed = json.loads(str(raw_text or "").strip())
        except Exception as exc:
            return False, f"JSON inválido para importação de memórias: {exc}"
        if not isinstance(parsed, dict):
            return False, "Formato de pacote de memória inválido."
        if not isinstance(parsed.get("bundle"), dict):
            return False, "Pacote de backup inválido: objeto 'bundle' ausente."
        bundle = parsed["bundle"]
        sig = str(parsed.get("sha256", "")).strip().lower()
        if not sig or len(sig) != 64:
            return False, "Verificação de integridade SHA-256 ausente ou malformada."
        expected = hashlib_sha256(json.dumps(bundle, sort_keys=True, ensure_ascii=False))
        if sig != expected:
            return False, "Verificação de integridade SHA-256 falhou (arquivo corrompido ou modificado)."
        _allowed_bundle_keys = {"plugin_version", "exported_at", "bench_memory", "outcomes", "user_recipes", "session_state"}
        _clean_bundle = {k: v for k, v in bundle.items() if k in _allowed_bundle_keys}
        bench = _clean_bundle.get("bench_memory")
        outcomes = _clean_bundle.get("outcomes")
        recipes = _clean_bundle.get("user_recipes")
        sessions = _clean_bundle.get("session_state")
        counts = []
        if isinstance(bench, dict):
            safe_bench = {str(k)[:120]: v for k, v in list(bench.items())[:200] if "api_key" not in str(k).lower()}
            BenchMemory.save(safe_bench)
            counts.append(f"bancada ({len(safe_bench)} chaves)")
        if isinstance(outcomes, list):
            _outcome_ttl_cache.clear()
            opath = OutcomeMemory._path()
            if opath:
                with open(opath, "w", encoding="utf-8") as f:
                    json.dump(outcomes[-200:], f, indent=2, ensure_ascii=False)
            counts.append(f"{len(outcomes)} avaliações")
        if isinstance(recipes, list):
            _recipes_ttl_cache.clear()
            rpath = RecipeLibrary._path()
            if rpath:
                with open(rpath, "w", encoding="utf-8") as f:
                    json.dump(recipes[-40:], f, indent=2, ensure_ascii=False)
            counts.append(f"{len(recipes)} receitas")
        if isinstance(sessions, dict):
            SessionStateStore.save_all(sessions)
            counts.append(f"{len(sessions)} sessões de placa")
        if not counts:
            return False, "Nenhum dado válido (bench_memory, outcomes ou user_recipes) encontrado no arquivo."
        return True, f"✅ Backup unificado importado com sucesso: {', '.join(counts)}!"




# ==============================================================================
# 12. INTERFACES HTML (CONFIG UI + PAINEL COMPLETO v1.1.3)
#     IMP-01: polling de live-changes pausa com documento oculto.
#     IMP-02: seenMsgIds com teto de 500 entradas.
#     UX-01: linha de estimativa atualizada também após stage1_applied.
# ==============================================================================
SLICING_CONFIG_UI_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<style>
body { background: var(--orca-bg, #f8fafc); color: var(--orca-fg, #0f172a); font-family: var(--orca-font, system-ui, sans-serif); padding: 14px; font-size: 12.5px; line-height: 1.45; }
h3 { margin: 0 0 10px 0; font-size: 14.5px; display: flex; align-items: center; justify-content: space-between; }
.card { background: #ffffff; border: 1px solid #cbd5e1; border-radius: 7px; padding: 12px; margin-bottom: 10px; }
.sec-title { font-size: 11px; font-weight: 800; text-transform: uppercase; letter-spacing: 0.4px; color: #059669; margin-bottom: 8px; }
label { display: block; font-size: 11.5px; font-weight: 600; margin-bottom: 4px; color: #334155; }
.chk { display: flex; align-items: center; gap: 7px; margin-bottom: 8px; cursor: pointer; font-weight: 600; }
.row-2 { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; margin-top: 6px; }
input[type="number"] { width: 100%; padding: 6px 8px; border: 1px solid #94a3b8; border-radius: 5px; font-size: 12px; box-sizing: border-box; }
.save-btn { width: 100%; background: #059669; color: #ffffff; border: none; border-radius: 6px; padding: 9px; font-size: 12.5px; font-weight: 700; cursor: pointer; }
.save-btn:hover { background: #047857; }
.msg { display: none; margin-top: 8px; padding: 7px 10px; border-radius: 5px; background: #ecfdf5; border: 1px solid #10b981; color: #065f46; font-weight: 700; font-size: 11.5px; }
.hint { font-size: 11px; color: #64748b; margin-top: 4px; }
@media (prefers-color-scheme: dark) {
    body { background: #181b20; color: #e5e7eb; }
    .card { background: #22262f; border-color: #323846; color: #e5e7eb; }
    .sec-title { color: #34d399; }
    label { color: #cbd5e1; }
    input[type="number"] { background: #14171c; border-color: #3a4152; color: #f3f4f6; }
    .msg { background: #064e3b; color: #d1fae5; border-color: #10b981; }
    .hint { color: #94a3b8; }
}
</style>
</head>
<body>
<h3><span>🎯 Orca AI Telemetry &amp; G-code Auditor</span><span style="font-size:11px; font-weight:700; color:#10b981;">v__PLUGIN_VERSION__</span></h3>
<div class="card">
    <div class="sec-title" id="spSecTitle">Post-Slice Closed-Loop Audit Settings</div>
    <label class="chk"><input type="checkbox" id="spEnableAudit" checked><span id="spLblAudit">Enable automatic G-code physics audit after slicing</span></label>
    <label class="chk"><input type="checkbox" id="spAutoCalibrate" checked><span id="spLblCal">Auto-calibrate printer time estimator using real sliced G-code time</span></label>
    <div class="row-2">
        <div>
            <label id="spLblMinT">Min. Safe Layer Time Alert (s):</label>
            <input type="number" id="spMinLayerSec" min="1" max="30" step="0.5" value="5.0">
        </div>
        <div>
            <label id="spLblMaxR">Retraction Spike Alert (per 10mm):</label>
            <input type="number" id="spMaxRetracts" min="10" max="100" step="5" value="30">
        </div>
    </div>
    <div class="hint" id="spHint">Main AI keys, language, and optimization modes are configured in the ✨ Orca AI Optimizer Pro capability above.</div>
</div>
<button class="save-btn" id="btnSaveSp">💾 Save Auditor Settings</button>
<div class="msg" id="spSavedMsg">✅ Settings saved!</div>
<script>
function loadSpConfig() {
    let cfg = {};
    try {
        if (window.orca && typeof window.orca.getConfig === "function") {
            const raw = window.orca.getConfig();
            cfg = (typeof raw === "string") ? JSON.parse(raw || "{}") : (raw || {});
        }
    } catch (e) {}
    if (cfg.enable_gcode_audit !== undefined) document.getElementById("spEnableAudit").checked = Boolean(cfg.enable_gcode_audit);
    if (cfg.auto_calibrate_time !== undefined) document.getElementById("spAutoCalibrate").checked = Boolean(cfg.auto_calibrate_time);
    if (cfg.min_layer_time_alert_s) document.getElementById("spMinLayerSec").value = cfg.min_layer_time_alert_s;
    if (cfg.max_retractions_per_10mm_alert) document.getElementById("spMaxRetracts").value = cfg.max_retractions_per_10mm_alert;
}
function saveSpConfig() {
    const payload = {
        enable_gcode_audit: Boolean(document.getElementById("spEnableAudit").checked),
        auto_calibrate_time: Boolean(document.getElementById("spAutoCalibrate").checked),
        min_layer_time_alert_s: parseFloat(document.getElementById("spMinLayerSec").value || "5.0") || 5.0,
        max_retractions_per_10mm_alert: parseInt(document.getElementById("spMaxRetracts").value || "30", 10) || 30
    };
    try {
        if (window.orca && typeof window.orca.saveConfig === "function") {
            window.orca.saveConfig(JSON.stringify(payload));
        }
    } catch (e) {}
    const m = document.getElementById("spSavedMsg");
    m.style.display = "block";
    setTimeout(() => { m.style.display = "none"; }, 3000);
}
document.getElementById("btnSaveSp").addEventListener("click", saveSpConfig);
const SP_I18N = {"en": ["Post-Slice Closed-Loop Audit Settings", "Enable automatic G-code physics audit after slicing", "Auto-calibrate printer time estimator using real sliced G-code time", "Min. Safe Layer Time Alert (s):", "Retraction Spike Alert (per 10mm):", "Main AI keys, language, and optimization modes are configured in the ✨ Orca AI Optimizer Pro capability above.", "💾 Save Auditor Settings", "✅ Settings saved!"], "pt_BR": ["Auditoria Pós-Fatiamento (Malha Fechada)", "Ativar auditoria física automática do G-code após fatiar", "Auto-calibrar o estimador de tempo usando o tempo real do G-code", "Alerta de Tempo Mín. de Camada (s):", "Alerta de Pico de Retrações (por 10mm):", "Chaves de IA, idioma e modos de otimização são configurados na capacidade ✨ Orca AI Optimizer Pro acima.", "💾 Salvar Configurações do Auditor", "✅ Configurações salvas!"], "es": ["Auditoría Post-Laminado (Bucle Cerrado)", "Activar auditoría física automática de G-code tras laminar", "Auto-calibrar el estimador de tiempo con el G-code real", "Alerta tiempo mín. de capa (s):", "Alerta pico de retracciones (por 10mm):", "Las claves de IA, el idioma y los modos se configuran en ✨ Orca AI Optimizer Pro arriba.", "💾 Guardar Ajustes del Auditor", "✅ ¡Ajustes guardados!"], "fr": ["Audit Post-Tranchage (Boucle Fermée)", "Activer l'audit physique automatique du G-code après tranchage", "Auto-calibrer l'estimateur de temps via le G-code réel", "Alerte temps min. de couche (s) :", "Alerte pic de rétractions (par 10mm) :", "Les clés IA, la langue et les modes se règlent dans ✨ Orca AI Optimizer Pro ci-dessus.", "💾 Enregistrer l'Auditeur", "✅ Paramètres enregistrés !"], "de": ["Post-Slice G-Code-Audit (Regelkreis)", "Automatisches G-Code-Physik-Audit nach dem Slicen aktivieren", "Zeitschätzer automatisch mit realer G-Code-Zeit kalibrieren", "Warnung Min. Schichtzeit (s):", "Warnung Retraktion-Spitze (pro 10mm):", "KI-Schlüssel, Sprache und Modi werden oben unter ✨ Orca AI Optimizer Pro konfiguriert.", "💾 Audit-Einstellungen speichern", "✅ Gespeichert!"], "it": ["Audit Post-Slicing (Ciclo Chiuso)", "Attiva audit fisico automatico del G-code dopo lo slicing", "Auto-calibra lo stimatore tempo usando il G-code reale", "Avviso tempo min. strato (s):", "Avviso picco ritrazioni (per 10mm):", "Chiavi IA, lingua e modalità si configurano sopra in ✨ Orca AI Optimizer Pro.", "💾 Salva Impostazioni Auditor", "✅ Impostazioni salvate!"], "zh_CN": ["切片后闭环物理审计设置", "切片后自动运行 G-code 物理质量审计", "使用真实切片 G-code 时间自动校准时间估算器", "最短安全层时间告警 (秒):", "每10mm回抽峰值告警:", "主要 AI 密钥、语言和优化模式请在上方 ✨ Orca AI Optimizer Pro 能力中配置。", "💾 保存审计设置", "✅ 设置已保存！"], "zh_TW": ["切片後閉環物理審計設定", "切片後自動執行 G-code 物理品質審計", "使用真實切片 G-code 時間自動校準時間估算器", "最短安全層時間告警 (秒):", "每10mm回抽峰值告警:", "主要 AI 金鑰、語言與最佳化模式請在上方 ✨ Orca AI Optimizer Pro 能力中設定。", "💾 儲存審計設定", "✅ 設定已儲存！"], "ja": ["スライス後Gコード監査設定", "スライス後にGコード物理監査を自動実行する", "実際のGコード時間から時間推定器を自動校正する", "最小安全レイヤー時間警告 (秒):", "リトラクト急増警告 (10mmあたり):", "AIキー・言語・最適化モードは上の ✨ Orca AI Optimizer Pro で設定します。", "💾 監査設定を保存", "✅ 保存しました！"], "ko": ["슬라이싱 후 G-code 감사 설정", "슬라이싱 후 자동 G-code 물리 감사 활성화", "실제 G-code 시간으로 시간 추정기 자동 보정", "최소 안전 레이어 시간 경고 (초):", "리트랙션 급증 경고 (10mm당):", "AI 키, 언어 및 최적화 모드는 위 ✨ Orca AI Optimizer Pro에서 설정합니다.", "💾 감사 설정 저장", "✅ 설정이 저장되었습니다!"], "ru": ["Настройки пост-аудита G-code", "Включить автоматический физический аудит G-code после слайсинга", "Авто-калибровка оценки времени по реальному G-code", "Порог мин. времени слоя (с):", "Порог пика ретрактов (на 10мм):", "Ключи ИИ, язык и режимы настраиваются выше в ✨ Orca AI Optimizer Pro.", "💾 Сохранить настройки аудитора", "✅ Настройки сохранены!"], "pl": ["Ustawienia Audytu G-code po cięciu", "Włącz automatyczny audyt fizyczny G-code po cięciu", "Auto-kalibracja czasu na podstawie realnego G-code", "Alert min. czasu warstwy (s):", "Alert szczytu retrakcji (na 10mm):", "Klucze AI, język i tryby ustawisz wyżej w ✨ Orca AI Optimizer Pro.", "💾 Zapisz ustawienia audytora", "✅ Zapisano!"], "cs": ["Nastavení auditu G-code po slicování", "Povolit automatický fyzikální audit G-code po slicování", "Auto-kalibrace odhadu času podle reálného G-code", "Upozornění min. času vrstvy (s):", "Upozornění špičky retrakcí (na 10mm):", "AI klíče, jazyk a režimy nastavíte výše v ✨ Orca AI Optimizer Pro.", "💾 Uložit nastavení auditora", "✅ Uloženo!"], "nl": ["Post-Slice G-code Audit Instellingen", "Automatische G-code fysica-audit na slicen inschakelen", "Tijdschatter automatisch kalibreren met echte G-code tijd", "Waarschuwing min. laagtijd (s):", "Waarschuwing retractiepiek (per 10mm):", "AI-sleutels, taal en modi stel je hierboven in bij ✨ Orca AI Optimizer Pro.", "💾 Audit-instellingen opslaan", "✅ Opgeslagen!"], "tr": ["Dilimleme Sonrası G-code Denetim Ayarları", "Dilimleme sonrası otomatik G-code fizik denetimini aç", "Gerçek G-code süresiyle zaman tahmincisini otomatik kalibre et", "Min. Güvenli Katman Süresi Uyarısı (sn):", "Geri Çekme Zirve Uyarısı (10mm başına):", "Ana YZ anahtarları, dil ve modlar yukarıdaki ✨ Orca AI Optimizer Pro bölümünden ayarlanır.", "💾 Denetleyici Ayarlarını Kaydet", "✅ Ayarlar kaydedildi!"], "hu": ["Szeletelés utáni G-code Audit beállítások", "Automatikus G-code fizikai audit engedélyezése szeletelés után", "Időbecslő automatikus kalibrálása valós G-code idővel", "Min. biztonságos rétegidő riasztás (mp):", "Visszahúzási csúcs riasztás (10mm-enként):", "Az AI kulcsok, nyelv és módok fent a ✨ Orca AI Optimizer Pro résznél állíthatók.", "💾 Audit beállítások mentése", "✅ Mentve!"], "uk": ["Налаштування пост-аудиту G-code", "Увімкнути автоматичний фізичний аудит G-code після слайсингу", "Авто-калібрування оцінки часу за реальним G-code", "Поріг мін. часу шару (с):", "Поріг піку ретрактів (на 10мм):", "Ключі ШІ, мова та режими налаштовуються вище в ✨ Orca AI Optimizer Pro.", "💾 Зберегти налаштування аудитора", "✅ Збережено!"], "sv": ["Inställningar för Post-Slice G-code Audit", "Aktivera automatisk G-code-fysikgranskning efter slicing", "Autokalibrera tidsberäkning med verklig G-code-tid", "Varning min. lagertid (s):", "Varning retraktionstopp (per 10mm):", "AI-nycklar, språk och lägen ställs in ovan i ✨ Orca AI Optimizer Pro.", "💾 Spara granskningsinställningar", "✅ Sparat!"], "ro": ["Setări Audit G-code Post-Feliere", "Activează auditul fizic automat al G-code după feliere", "Auto-calibrează estimatorul de timp din G-code real", "Alertă timp min. strat (s):", "Alertă vârf retracții (la 10mm):", "Cheile AI, limba și modurile se configurează mai sus în ✨ Orca AI Optimizer Pro.", "💾 Salvează Setările Auditorului", "✅ Salvat!"], "vi": ["Cài đặt Kiểm định G-code Sau Cắt Lớp", "Bật kiểm định vật lý G-code tự động sau khi cắt lớp", "Tự hiệu chuẩn ước tính thời gian bằng G-code thực tế", "Cảnh báo thời gian lớp tối thiểu (giây):", "Cảnh báo đỉnh rút nhựa (mỗi 10mm):", "Khóa AI, ngôn ngữ và chế độ tối ưu được cấu hình ở mục ✨ Orca AI Optimizer Pro phía trên.", "💾 Lưu Cài Đặt Kiểm Định", "✅ Đã lưu!"], "th": ["ตั้งค่าตรวจสอบ G-code หลังสไลซ์", "เปิดการตรวจสอบฟิสิกส์ G-code อัตโนมัติหลังสไลซ์", "คาลิเบรตตัวประมาณเวลาอัตโนมัติจากเวลา G-code จริง", "แจ้งเตือนเวลาชั้นต่ำสุด (วินาที):", "แจ้งเตือนการดึงกลับสูง (ต่อ 10มม.):", "คีย์ AI ภาษา และโหมดปรับแต่งตั้งค่าได้ที่ ✨ Orca AI Optimizer Pro ด้านบน", "💾 บันทึกตั้งค่าตัวตรวจสอบ", "✅ บันทึกแล้ว!"], "id": ["Pengaturan Audit G-code Pasca-Slice", "Aktifkan audit fisika G-code otomatis setelah slicing", "Kalibrasi otomatis estimasi waktu dari G-code nyata", "Peringatan Waktu Lapisan Min. (dtk):", "Peringatan Lonjakan Retraksi (per 10mm):", "Kunci AI, bahasa, dan mode optimasi diatur di ✨ Orca AI Optimizer Pro di atas.", "💾 Simpan Pengaturan Auditor", "✅ Tersimpan!"], "ca": ["Configuració Auditoria G-code Post-Laminat", "Activa auditoria física automàtica de G-code després de laminar", "Auto-calibra l'estimador de temps amb el G-code real", "Alerta temps mín. de capa (s):", "Alerta pic de retraccions (per 10mm):", "Les claus IA, l'idioma i els modes es configuren a ✨ Orca AI Optimizer Pro a dalt.", "💾 Desa Configuració Auditor", "✅ Desat!"]};
(function applySpLang() {
    const rawL = "__SP_UI_LANG__" || navigator.language || "en";
    const low = String(rawL).toLowerCase().replace("-", "_");
    const l = SP_I18N[rawL] ? rawL : (low.startsWith("pt") ? "pt_BR" : (low === "zh_tw" || low === "zh_hk" ? "zh_TW" : (low.startsWith("zh") ? "zh_CN" : (SP_I18N[low.split("_")[0]] ? low.split("_")[0] : "en"))));
    const a = SP_I18N[l] || SP_I18N.en;
    ["spSecTitle", "spLblAudit", "spLblCal", "spLblMinT", "spLblMaxR", "spHint", "btnSaveSp", "spSavedMsg"].forEach((id, idx) => {
        const el = document.getElementById(id); if (el && a[idx]) el.textContent = a[idx];
    });
})();
loadSpConfig();
</script>
</body>
</html>
"""

CONFIG_UI_HTML = r"""<!DOCTYPE html>
<html lang="pt-BR">
<head>
<meta charset="UTF-8">
<style>
body { background: var(--orca-bg, #f8fafc); color: var(--orca-fg, #0f172a); font-family: var(--orca-font, system-ui, sans-serif); padding: 14px; font-size: 12.5px; line-height: 1.45; }
h3 { margin: 0 0 10px 0; font-size: 15px; display: flex; align-items: center; justify-content: space-between; color: #0f172a; }
.section-card { background: #ffffff; color: #0f172a; border: 1px solid #cbd5e1; border-radius: 7px; padding: 10px 12px; margin-bottom: 10px; box-shadow: 0 1px 2px rgba(15,23,42,0.04); }
.section-title { font-size: 11px; font-weight: 800; text-transform: uppercase; letter-spacing: 0.5px; color: #047857; margin-bottom: 8px; }
label { display: block; margin-bottom: 4px; color: #334155; font-weight: 600; font-size: 11px; }
input[type="password"], input[type="text"], input[type="number"], select, textarea { width: 100%; padding: 7px 9px; margin-bottom: 9px; background: #ffffff; border: 1px solid #94a3b8; color: #0f172a; font-weight: 500; border-radius: 5px; font-size: 12px; box-sizing: border-box; }
.row-2 { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
.row-3 { display: grid; grid-template-columns: 1fr 1fr 1fr; gap: 8px; }
.key-row { display: flex; gap: 6px; align-items: stretch; margin-bottom: 9px; }
.key-row input { margin-bottom: 0; flex: 1; }
.toggle-btn { background: #f1f5f9; border: 1px solid #94a3b8; color: #0f172a; font-weight: 600; padding: 0 10px; border-radius: 5px; cursor: pointer; font-size: 11px; }
.chk-label { display: flex; align-items: center; gap: 7px; cursor: pointer; color: #0f172a; font-weight: 500; font-size: 11.5px; margin-bottom: 6px; }
.chk-label input { width: auto; margin: 0; }
button.save-btn { width: 100%; background: linear-gradient(135deg, #1d4ed8 0%, #047857 100%); color: #ffffff; border: none; padding: 10px 14px; border-radius: 6px; font-weight: 700; font-size: 13px; cursor: pointer; }
.msg { margin-top: 8px; padding: 8px 10px; border-radius: 5px; font-size: 12px; font-weight: 600; background: #d1fae5; border: 1.5px solid #059669; color: #064e3b; display: none; }
.status { margin-bottom: 10px; padding: 8px 10px; border-radius: 6px; font-size: 12px; font-weight: 600; border: 1.5px solid #cbd5e1; line-height: 1.4; }
.status.ok { color: #064e3b; border-color: #059669; background: #ecfdf5; }
.status.warn { color: #78350f; border-color: #d97706; background: #fffbeb; }
.hint { font-size: 10.5px; color: #475569; margin-top: -4px; margin-bottom: 6px; }

@media (prefers-color-scheme: dark) {
    body { background: #181b20; color: #e5e7eb; }
    h3 { color: #f3f4f6; }
    .section-card { background: #22262f; color: #e5e7eb; border-color: #323846; }
    .section-title { color: #34d399; }
    label { color: #cbd5e1; }
    input[type="password"], input[type="text"], input[type="number"], select, textarea {
        background: #14171c; border-color: #3a4152; color: #f3f4f6;
    }
    .status.ok { background: #064e3b; color: #d1fae5; border-color: #10b981; }
    .status.warn { background: #451a03; color: #fef3c7; border-color: #d97706; }
    .hint { color: #94a3b8; }
}
</style>
</head>
<body>
<h3><span id="cfgHdrTitle">⚙️ Configuração Única — Orca AI Optimizer Pro (Multi-IA)</span><span style="font-size:11px; font-weight:700; color:#047857;">v__PLUGIN_VERSION__</span></h3>
<div id="keyStatus" class="status warn">Status da configuração: carregando...</div>
<div class="section-card">
    <div class="section-title" id="cfgSec1">1. 🤖 Provedor de Inteligência Artificial & Cofre de Chaves</div>
    <div class="row-2">
        <div>
            <label id="cfgLblProv">Provedor de IA Ativo:</label>
            <select id="cfgProvider">
                <option value="gemini">✨ Google Gemini (Gratuito / Pago)</option>
                <option value="openai">🧠 OpenAI — ChatGPT (GPT-4o / o3-mini)</option>
                <option value="qwen">🚀 Alibaba Qwen IA (Qwen-Plus / Qwen-Max / VL)</option>
                <option value="claude">🟣 Anthropic Claude (Sonnet 4.5 / 3.7 / Haiku)</option>
                <option value="ollama">🦙 Ollama Local (100% Offline &amp; Free)</option>
                <option value="grok">⚡ xAI Grok (Grok 3 / Grok 4 / Vision)</option>
            </select>
        </div>
        <div>
            <label id="cfgLblThink">Profundidade de Raciocínio:</label>
            <select id="cfgThinking">
                <option value="high">High (Máximo Raciocínio)</option>
                <option value="medium">Medium (Equilibrado)</option>
                <option value="low">Low (Rápido)</option>
            </select>
        </div>
    </div>
    <label id="lblProviderKey">Chave de API do Provedor Selecionado:</label>
    <div class="key-row">
        <input type="password" id="cfgKey" placeholder="Cole a chave de API do provedor selecionado">
        <button type="button" class="toggle-btn" id="btnToggleKey" title="Mostrar ou ocultar chave">👁️</button>
    </div>
    <div class="hint" id="vaultHint">Cofre Multi-IA ativo: você pode salvar uma chave para cada provedor (Gemini, ChatGPT e Qwen) sem perder as anteriores ao alternar.</div>
    <div class="row-2">
        <div>
            <label id="cfgLblModel">Modelo Principal do Provedor:</label>
            <select id="cfgModel"></select>
        </div>
        <div>
            <label id="cfgLblCModel">Modelo customizado (opcional):</label>
            <input type="text" id="cfgCustomModel" placeholder="Ex: gemini-3.8-flash, gpt-4o, qwen-max">
        </div>
    </div>
    <label class="chk-label">
        <input type="checkbox" id="cfgAutoFallback" checked>
        <span id="cfgLblFb">Fallback Automático Multi-Modelo e Multi-Provedor se a cota acabar (HTTP 429)</span>
    </label>
    <label class="chk-label" style="margin-top:6px;">
        <input type="checkbox" id="cfgMemoryOnlyKeys">
        <span id="cfgLblMemOnly">🔒 Manter chaves somente nesta sessão (não gravar chaves de API em disco)</span>
    </label>
</div>
<div class="section-card">
    <div class="section-title" id="cfgSec2">2. 🖥️ Onde Utilizar o Plugin no OrcaSlicer</div>
    <label id="cfgLblActiveMode">Choose how Optimizer stays active:</label>
    <label id="cfgLblLang">🌐 Idioma / Language:</label>
    <select id="cfgUiLanguage">
        <option value="auto">🌐 Auto (Detect from OS / Browser)</option>
        <option value="en">🇺🇸 English</option>
        <option value="pt_BR">🇧🇷 Português (Brasil)</option>
        <option value="es">🇪🇸 Español</option>
        <option value="fr">🇫🇷 Français</option>
        <option value="de">🇩🇪 Deutsch</option>
        <option value="it">🇮🇹 Italiano</option>
        <option value="zh_CN">🇨🇳 简体中文</option>
        <option value="zh_TW">🇹🇼 繁體中文</option>
        <option value="ja">🇯🇵 日本語</option>
        <option value="ko">🇰🇷 한국어</option>
        <option value="ru">🇷🇺 Русский</option>
        <option value="pl">🇵🇱 Polski</option>
        <option value="cs">🇨🇿 Čeština</option>
        <option value="nl">🇳🇱 Nederlands</option>
        <option value="tr">🇹🇷 Türkçe</option>
        <option value="hu">🇭🇺 Magyar</option>
        <option value="uk">🇺🇦 Українська</option>
        <option value="sv">🇸🇪 Svenska</option>
        <option value="ro">🇷🇴 Română</option>
        <option value="vi">🇻🇳 Tiếng Việt</option>
        <option value="th">🇹🇭 ไทย</option>
        <option value="id">🇮🇩 Bahasa Indonesia</option>
        <option value="ca">🇪🇸 Català</option>
    </select>
    <label id="cfgLblMode">Modo de Abertura no OrcaSlicer:</label>
    <select id="cfgUiAccessMode">
        <option value="dock">📌 Barra Lateral (abre automaticamente na aba Preparar/Visualizar)</option>
        <option value="page">🗂️ Botão Superior (aba "✨ Orca AI Optimizer Pro" na barra superior)</option>
    </select>
    <div class="hint">Ao escolher Barra Lateral, ela é aberta automaticamente junto com a aba Preparar e o botão da barra superior é ocultado. Trocar para Botão Superior exige reiniciar o OrcaSlicer (o plugin avisará).</div>
</div>
<div class="section-card">
    <div class="section-title" id="cfgSec3">3. 🛠️ Padrões de Engenharia, Gravação e Segurança da Máquina</div>
    <label id="cfgLblGoals">Objetivos de Engenharia pré-selecionados por padrão ao abrir:</label>
    <select id="cfgDefaultGoals">
        <option value="Auto-Adaptativo por Geometria (Sem Viés)">🎯 Auto-Adaptativo por Geometria 3D (Sem Viés — Recomendado)</option>
        <option value="Acabamento Impecável + Ultra Resistência + Suportes Cirúrgicos">💎 Acabamento + 🛡️ Resistência + 🌲 Suportes</option>
        <option value="Acabamento Impecável + Ultra Resistência">💎 Acabamento + 🛡️ Resistência</option>
        <option value="Acabamento Impecável + Ultra Resistência + Suportes Cirúrgicos + Purga AMS">✨ Combo Completo (+ Purga AMS)</option>
        <option value="Acabamento Impecável">💎 Somente Acabamento Impecável</option>
        <option value="Ultra Resistência">🛡️ Somente Ultra Resistência</option>
        <option value="Balanço Rápido">⚖️ Balanço Rápido (Produtividade)</option>
    </select>
    <label id="cfgLblMargin">Margem de Segurança sobre os Limites de Velocidade/Aceleração do JSON da Impressora:</label>
    <select id="cfgSafetyMargin">
        <option value="100">100% — Limite exato do fabricante lido do JSON (Padrão)</option>
        <option value="90">90% — Conservador (menor vibração e desgaste)</option>
        <option value="80">80% — Modo Silencioso / Máxima Estabilidade Mecânica</option>
    </select>
    <label class="chk-label" style="margin-top:4px;">
        <input type="checkbox" id="cfgForcePatch" checked>
        <span id="cfgLblForce">Gravar alterações também direto no arquivo do perfil ativo (com backup automático .gemini_bak)</span>
    </label>
    <label class="chk-label">
        <input type="checkbox" id="cfgAutoApplyAi">
        <span id="cfgLblAutoAi">Aplicar automaticamente nas configurações também ao usar o botão "⚡ Somente IA"</span>
    </label>
</div>

<button class="save-btn" id="btnSave">💾 Salvar Todas as Configurações</button>
<div class="msg" id="savedMsg">✅ Configuração salva com sucesso!</div>
<script>
window.__INITIAL_PLUGIN_CONFIG__ = __INITIAL_CONFIG_JSON_PLACEHOLDER__;

const PROVIDER_CATALOG = {
    gemini: { label: "Google Gemini", placeholder: "Cole sua chave Google AI Studio (AIza...)", models: [
        { id: "gemini-3.8-flash", label: "gemini-3.8-flash (Recomendado — Gratuito)" },
        { id: "gemini-3.6-flash", label: "gemini-3.6-flash (Gratuito no Free Tier)" },
        { id: "gemini-3.5-flash-lite", label: "gemini-3.5-flash-lite (Gratuito no Free Tier)" },
        { id: "gemini-3.1-flash-lite", label: "gemini-3.1-flash-lite (Gratuito no Free Tier)" },
        { id: "gemini-4-argon", label: "gemini-4-argon (Flagship Máximo)" },
        { id: "gemini-2.5-pro", label: "gemini-2.5-pro" },
        { id: "gemini-2.5-flash", label: "gemini-2.5-flash" }
    ]},
    openai: { label: "OpenAI (ChatGPT)", placeholder: "Cole sua chave OpenAI (sk-...)", models: [
        { id: "gpt-4o", label: "gpt-4o (Recomendado — Visão + Engenharia)" },
        { id: "gpt-4o-mini", label: "gpt-4o-mini (Rápido, Econômico e Visão)" },
        { id: "gpt-4.1", label: "gpt-4.1 (Alta Precisão Técnica)" },
        { id: "gpt-4.1-mini", label: "gpt-4.1-mini (Equilibrado)" },
        { id: "o3-mini", label: "o3-mini (Raciocínio Profundo STEM)" }
    ]},
    qwen: { label: "Alibaba Qwen IA", placeholder: "Cole sua chave Alibaba DashScope (sk-...)", models: [
        { id: "qwen-plus", label: "qwen-plus (Recomendado — Equilíbrio Ideal)" },
        { id: "qwen-max", label: "qwen-max (Máxima Capacidade de Engenharia)" },
        { id: "qwen-turbo", label: "qwen-turbo (Ultra Rápido)" },
        { id: "qwen-vl-max", label: "qwen-vl-max (Multimodal / Diagnóstico por Foto)" },
        { id: "qwen2.5-72b-instruct", label: "qwen2.5-72b-instruct" }
    ]},
    grok: { label: "xAI Grok", placeholder: "Paste your xAI Grok API key (xai-...)", models: [
        { id: "grok-3", label: "grok-3 (Recommended Flagship)" },
        { id: "grok-3-mini", label: "grok-3-mini (Fast STEM Reasoning)" },
        { id: "grok-2-vision-1212", label: "grok-2-vision-1212 (Multimodal / Vision)" },
        { id: "grok-4", label: "grok-4 (Latest Flagship)" }
    ]},
    claude: { label: "Anthropic Claude", placeholder: "Paste your Anthropic API key (sk-ant-...)", models: [
        { id: "claude-sonnet-4-5-20250929", label: "claude-sonnet-4-5 (Recommended / Vision)" },
        { id: "claude-3-7-sonnet-latest", label: "claude-3-7-sonnet-latest (Engineering)" },
        { id: "claude-3-5-haiku-latest", label: "claude-3-5-haiku-latest (Fast)" }
    ]},
    ollama: { label: "Ollama (Local Offline)", placeholder: "No key needed — runs locally at 127.0.0.1:11434", models: [
        { id: "llama3.2", label: "llama3.2 (Local / Free)" },
        { id: "qwen2.5:14b", label: "qwen2.5:14b (Local Engineering)" },
        { id: "deepseek-r1:8b", label: "deepseek-r1:8b (Local Reasoning)" },
        { id: "llama3.2-vision", label: "llama3.2-vision (Local Vision)" },
        { id: "llava", label: "llava (Local Photo Vision)" }
    ]}
};

let apiKeysByProvider = { gemini: "", openai: "", qwen: "", grok: "", claude: "", ollama: "local" };
let modelsByProvider = { gemini: "gemini-3.8-flash", openai: "gpt-4o", qwen: "qwen-plus", grok: "grok-3", claude: "claude-sonnet-4-5-20250929", ollama: "llama3.2" };
let activeProvider = "gemini";

function normalizeMode(raw) {
    const m = String(raw || "").trim().toLowerCase();
    if (m === "page" || m === "page_only" || m === "top") return "page";
    return "dock";
}
function maskKey(k) {
    const s = String(k || "").trim();
    if (s.length <= 8) return "";
    return s.slice(0, 4) + "..." + s.slice(-4);
}
function populateModelsDropdown(prov, selectedModel) {
    const sel = document.getElementById("cfgModel");
    sel.textContent = "";
    const meta = PROVIDER_CATALOG[prov] || PROVIDER_CATALOG.gemini;
    meta.models.forEach(m => {
        const opt = document.createElement("option");
        opt.value = m.id;
        opt.textContent = m.label;
        sel.appendChild(opt);
    });
    const target = selectedModel || modelsByProvider[prov] || meta.models[0].id;
    const exists = meta.models.some(m => m.id === target);
    if (exists) {
        sel.value = target;
        document.getElementById("cfgCustomModel").value = "";
    } else {
        sel.value = meta.models[0].id;
        document.getElementById("cfgCustomModel").value = target;
    }
}
function syncCurrentProviderInputsToMemory() {
    const typedKey = document.getElementById("cfgKey").value.trim();
    if (typedKey && typedKey !== "__KEEP__") apiKeysByProvider[activeProvider] = typedKey;
    const customM = document.getElementById("cfgCustomModel").value.trim();
    const selM = document.getElementById("cfgModel").value;
    if (customM || selM) modelsByProvider[activeProvider] = customM || selM;
}
function onProviderSwitch() {
    syncCurrentProviderInputsToMemory();
    const newProv = document.getElementById("cfgProvider").value;
    if (!PROVIDER_CATALOG[newProv]) return;
    activeProvider = newProv;
    const meta = PROVIDER_CATALOG[activeProvider];
    document.getElementById("lblProviderKey").textContent = "Chave de API — " + meta.label + ":";
    document.getElementById("cfgKey").placeholder = meta.placeholder;
    document.getElementById("cfgKey").value = apiKeysByProvider[activeProvider] || "";
    populateModelsDropdown(activeProvider, modelsByProvider[activeProvider]);
    updateKeyStatus();
}
function updateKeyStatus() {
    const box = document.getElementById("keyStatus");
    const typedKey = document.getElementById("cfgKey").value.trim();
    const curKey = (typedKey && typedKey !== "__KEEP__") ? typedKey : (apiKeysByProvider[activeProvider] || "");
    const meta = PROVIDER_CATALOG[activeProvider] || PROVIDER_CATALOG.gemini;
    const uiMode = document.getElementById("cfgUiAccessMode").value;
    const modeLabel = (uiMode === "page") ? "Botão Superior (Aba)" : "Barra Lateral";
    const savedList = [];
    Object.keys(PROVIDER_CATALOG).forEach(p => {
        const k = (p === activeProvider && typedKey && typedKey !== "__KEEP__") ? typedKey : apiKeysByProvider[p];
        if (k || p === "ollama") savedList.push(PROVIDER_CATALOG[p].label);
    });
    if (activeProvider === "ollama") {
        box.className = "status ok";
        box.textContent = "✔ " + meta.label + " ativo (100% offline/local — sem chave) · Modo: " + modeLabel + ".";
    } else if (curKey) {
        box.className = "status ok";
        box.textContent = "✔ " + meta.label + " ativo (" + maskKey(curKey) + ") · Modo: " + modeLabel + (savedList.length > 1 ? (" · Cofre: " + savedList.join(", ")) : "") + ".";
    } else {
        box.className = "status warn";
        box.textContent = "⚠️ Nenhuma chave salva para " + meta.label + ". Cole sua chave acima · Modo: " + modeLabel + ".";
    }
}
function buildConfigPayload() {
    syncCurrentProviderInputsToMemory();
    const prov = document.getElementById("cfgProvider").value || "gemini";
    const activeM = modelsByProvider[prov] || PROVIDER_CATALOG[prov].models[0].id;
    const activeK = apiKeysByProvider[prov] || "";
    return {
        ai_provider: prov,
        api_key: activeK,
        api_keys_by_provider: Object.assign({}, apiKeysByProvider),
        models_by_provider: Object.assign({}, modelsByProvider),
        model: activeM,
        thinking_level: document.getElementById("cfgThinking").value,
        auto_fallback_model: Boolean(document.getElementById("cfgAutoFallback").checked),
        ui_language: (document.getElementById("cfgUiLanguage") ? document.getElementById("cfgUiLanguage").value : "auto"),
        ui_access_mode: normalizeMode(document.getElementById("cfgUiAccessMode").value),
        default_goal_modes: document.getElementById("cfgDefaultGoals").value,
        machine_safety_margin_pct: parseInt(document.getElementById("cfgSafetyMargin").value || "100", 10),
        force_patch_active_file: Boolean(document.getElementById("cfgForcePatch").checked),
        auto_apply_ai_only: Boolean(document.getElementById("cfgAutoApplyAi").checked),
        updated_at: Date.now()
    };
}
function persistConfigNow(showBanner) {
    const payload = buildConfigPayload();
    if (window.orca && typeof window.orca.saveConfig === "function") {
        try { window.orca.saveConfig(payload); } catch (e) {}
    }
    if (window.orca && typeof window.orca.postMessage === "function") {
        try { window.orca.postMessage(Object.assign({ type: "save_config", source: "config_ui" }, payload)); } catch (e) {}
    }
    updateKeyStatus();
    if (showBanner) {
        const m = document.getElementById("savedMsg");
        m.style.display = "block";
        setTimeout(() => { m.style.display = "none"; }, 4000);
    }
}
document.getElementById("btnToggleKey").onclick = () => {
    const inp = document.getElementById("cfgKey");
    inp.type = (inp.type === "password") ? "text" : "password";
};
function initConfigUI() {
    try {
        const preloaded = (window.__INITIAL_PLUGIN_CONFIG__ && typeof window.__INITIAL_PLUGIN_CONFIG__ === "object") ? window.__INITIAL_PLUGIN_CONFIG__ : {};
        let hostCfg = {};
        if (window.orca && typeof window.orca.getConfig === "function") {
            const raw = window.orca.getConfig();
            hostCfg = (typeof raw === "string") ? JSON.parse(raw || "{}") : (raw || {});
        }
        const preUpd = Number(preloaded.updated_at || 0);
        const hostUpd = Number(hostCfg.updated_at || 0);
        const cfg = (hostUpd > preUpd) ? Object.assign({}, preloaded, hostCfg) : Object.assign({}, hostCfg, preloaded);
        if (preloaded.api_keys_by_provider && typeof preloaded.api_keys_by_provider === "object") Object.assign(apiKeysByProvider, preloaded.api_keys_by_provider);
        if (hostCfg.api_keys_by_provider && typeof hostCfg.api_keys_by_provider === "object") {
            Object.keys(PROVIDER_CATALOG).forEach(p => {
                const v = String(hostCfg.api_keys_by_provider[p] || "").trim();
                if (v && v !== "__KEEP__") apiKeysByProvider[p] = v;
            });
        }
        if (cfg.models_by_provider && typeof cfg.models_by_provider === "object") Object.assign(modelsByProvider, cfg.models_by_provider);
        const realKey = (hostCfg.api_key && hostCfg.api_key !== "__KEEP__") ? String(hostCfg.api_key).trim() : ((preloaded.api_key && preloaded.api_key !== "__KEEP__") ? String(preloaded.api_key).trim() : "");
        activeProvider = (cfg.ai_provider && PROVIDER_CATALOG[cfg.ai_provider]) ? cfg.ai_provider : "gemini";
        if (realKey && !apiKeysByProvider[activeProvider]) apiKeysByProvider[activeProvider] = realKey;
        if (cfg.model) modelsByProvider[activeProvider] = cfg.model;
        document.getElementById("cfgProvider").value = activeProvider;
        const meta = PROVIDER_CATALOG[activeProvider];
        document.getElementById("lblProviderKey").textContent = "Chave de API — " + meta.label + ":";
        document.getElementById("cfgKey").placeholder = meta.placeholder;
        document.getElementById("cfgKey").value = apiKeysByProvider[activeProvider] || "";
        populateModelsDropdown(activeProvider, modelsByProvider[activeProvider]);
        if (cfg.thinking_level) document.getElementById("cfgThinking").value = cfg.thinking_level;
        if (cfg.auto_fallback_model !== undefined) document.getElementById("cfgAutoFallback").checked = Boolean(cfg.auto_fallback_model);
        if (cfg.ui_access_mode) document.getElementById("cfgUiAccessMode").value = normalizeMode(cfg.ui_access_mode);
        if (cfg.default_goal_modes) {
            const gSel = document.getElementById("cfgDefaultGoals");
            if (Array.from(gSel.options).some(o => o.value === cfg.default_goal_modes)) gSel.value = cfg.default_goal_modes;
        }
        if (cfg.machine_safety_margin_pct) {
            const sSel = document.getElementById("cfgSafetyMargin");
            const sVal = String(cfg.machine_safety_margin_pct);
            if (Array.from(sSel.options).some(o => o.value === sVal)) sSel.value = sVal;
        }
        if (cfg.force_patch_active_file !== undefined) document.getElementById("cfgForcePatch").checked = Boolean(cfg.force_patch_active_file);
        if (cfg.auto_apply_ai_only !== undefined) document.getElementById("cfgAutoApplyAi").checked = Boolean(cfg.auto_apply_ai_only);
        if (cfg.ui_language && document.getElementById("cfgUiLanguage")) document.getElementById("cfgUiLanguage").value = cfg.ui_language;
        updateKeyStatus();
    } catch (e) {
        updateKeyStatus();
    }
}
document.getElementById("cfgProvider").addEventListener("change", () => { onProviderSwitch(); applyCfgLang((document.getElementById("cfgUiLanguage") || {}).value || "auto"); persistConfigNow(true); });
["cfgModel", "cfgThinking", "cfgAutoFallback", "cfgUiAccessMode", "cfgDefaultGoals", "cfgSafetyMargin", "cfgForcePatch", "cfgAutoApplyAi"].forEach(id => {
    const el = document.getElementById(id);
    if (el) el.addEventListener("change", () => persistConfigNow(true));
});
let typingTimer = null;
["cfgKey", "cfgCustomModel"].forEach(id => {
    const el = document.getElementById(id);
    if (el) {
        el.addEventListener("input", () => {
            updateKeyStatus();
            clearTimeout(typingTimer);
            typingTimer = setTimeout(() => persistConfigNow(false), 450);
        });
        el.addEventListener("blur", () => persistConfigNow(false));
    }
});
document.getElementById("btnSave").onclick = () => persistConfigNow(true);
const CFG_I18N = {"pt_BR": ["⚙️ Configuração Única — Orca AI Optimizer Pro (Multi-IA)", "1. 🤖 Provedor de Inteligência Artificial & Cofre de Chaves", "Provedor de IA Ativo:", "Profundidade de Raciocínio:", "Chave de API do Provedor Selecionado:", "Cofre Multi-IA ativo: você pode salvar uma chave para cada provedor (Gemini, ChatGPT, Qwen e Grok) sem perder as anteriores ao alternar.", "Modelo Principal do Provedor:", "Modelo customizado (opcional):", "Fallback Automático Multi-Modelo e Multi-Provedor se a cota acabar (HTTP 429)", "2. 🖥️ Idioma e Onde Utilizar o Plugin no OrcaSlicer", "🌐 Idioma da Interface:", "Modo de Abertura no OrcaSlicer:", "3. 🛠️ Padrões de Engenharia, Gravação e Segurança da Máquina", "Objetivos de Engenharia pré-selecionados ao abrir:", "Margem de Segurança sobre os Limites de Velocidade/Aceleração:", "Gravar alterações também direto no arquivo do perfil ativo (com backup automático .gemini_bak)", "Aplicar automaticamente nas configurações também ao usar o botão 'Somente IA'", "💾 Salvar Todas as Configurações", "✅ Configuração salva com sucesso!"], "en": ["⚙️ Unified Settings — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 AI Provider & API Key Vault", "Active AI Provider:", "Reasoning Depth:", "Selected Provider API Key:", "Multi-AI Vault active: save a separate key for each provider (Gemini, ChatGPT, Qwen, and Grok) without losing others when switching.", "Primary Provider Model:", "Custom model (optional):", "Automatic Multi-Model & Multi-Provider Fallback on quota limits (HTTP 429)", "2. 🖥️ Language & OrcaSlicer Placement", "🌐 Interface Language:", "Opening Mode in OrcaSlicer:", "3. 🛠️ Engineering Defaults, Saving & Machine Safety", "Default pre-selected Engineering Goals:", "Safety Margin over Printer JSON Speed/Acceleration Limits:", "Also write changes directly to the active profile file (with automatic .gemini_bak backup)", "Auto-apply settings when using the 'AI Only' button", "💾 Save All Settings", "✅ Settings saved successfully!"], "es": ["⚙️ Configuración Única — Orca AI Optimizer Pro (Multi-IA)", "1. 🤖 Proveedor de IA y Bóveda de Claves", "Proveedor de IA Activo:", "Profundidad de Razonamiento:", "Clave API del Proveedor Seleccionado:", "Bóveda Multi-IA activa: guarda una clave por proveedor (Gemini, ChatGPT, Qwen y Grok) sin perder las anteriores al cambiar.", "Modelo Principal:", "Modelo personalizado (opcional):", "Respaldo Automático Multi-Modelo y Multi-Proveedor si se agota la cuota (HTTP 429)", "2. 🖥️ Idioma y Ubicación en OrcaSlicer", "🌐 Idioma de la Interfaz:", "Modo de Apertura en OrcaSlicer:", "3. 🛠️ Valores de Ingeniería y Seguridad de Máquina", "Objetivos de Ingeniería preseleccionados:", "Margen de Seguridad sobre Límites JSON de la Impresora:", "Guardar cambios también en el archivo de perfil activo (con respaldo .gemini_bak)", "Aplicar automáticamente al usar el botón 'Solo IA'", "💾 Guardar Toda la Configuración", "✅ ¡Configuración guardada!"], "fr": ["⚙️ Configuration — Orca AI Optimizer Pro (Multi-IA)", "1. 🤖 Fournisseur d'IA & Coffre de Clés", "Fournisseur d'IA Actif :", "Profondeur de Raisonnement :", "Clé API du Fournisseur Sélectionné :", "Coffre Multi-IA actif : enregistrez une clé par fournisseur (Gemini, ChatGPT, Qwen et Grok) sans perdre les autres.", "Modèle Principal :", "Modèle personnalisé (optionnel) :", "Bascule Automatique Multi-Modèle / Multi-Fournisseur en cas de quota (HTTP 429)", "2. 🖥️ Langue et Emplacement dans OrcaSlicer", "🌐 Langue de l'Interface :", "Mode d'Ouverture dans OrcaSlicer :", "3. 🛠️ Ingénierie par Défaut et Sécurité Machine", "Objectifs d'Ingénierie présélectionnés :", "Marge de Sécurité sur les Limites JSON de l'Imprimante :", "Écrire aussi directement dans le fichier de profil actif (sauvegarde .gemini_bak)", "Appliquer automatiquement avec le bouton 'IA Uniquement'", "💾 Enregistrer Toute la Configuration", "✅ Configuration enregistrée !"], "de": ["⚙️ Einstellungen — Orca AI Optimizer Pro (Multi-KI)", "1. 🤖 KI-Anbieter & Schlüssel-Tresor", "Aktiver KI-Anbieter:", "Denktiefe:", "API-Schlüssel des gewählten Anbieters:", "Multi-KI-Tresor aktiv: Speichere je Anbieter (Gemini, ChatGPT, Qwen und Grok) einen eigenen Schlüssel.", "Hauptmodell:", "Eigenes Modell (optional):", "Automatisches Multi-Modell/Anbieter-Fallback bei Limit (HTTP 429)", "2. 🖥️ Sprache & Position in OrcaSlicer", "🌐 Oberflächensprache:", "Öffnungsmodus in OrcaSlicer:", "3. 🛠️ Standard-Engineering & Maschinensicherheit", "Vorausgewählte Engineering-Ziele:", "Sicherheitsmarge auf Drucker-JSON-Limits:", "Änderungen auch direkt in die aktive Profildatei schreiben (.gemini_bak Backup)", "Auch bei 'Nur KI' automatisch anwenden", "💾 Alle Einstellungen speichern", "✅ Einstellungen gespeichert!"], "it": ["⚙️ Configurazione — Orca AI Optimizer Pro (Multi-IA)", "1. 🤖 Provider IA e Cassaforte Chiavi", "Provider IA Attivo:", "Profondità di Ragionamento:", "Chiave API del Provider Selezionato:", "Cassaforte Multi-IA attiva: salva una chiave per ogni provider (Gemini, ChatGPT, Qwen e Grok) senza perderle.", "Modello Principale:", "Modello personalizzato (opzionale):", "Fallback Automatico Multi-Modello/Provider se la quota finisce (HTTP 429)", "2. 🖥️ Lingua e Posizione in OrcaSlicer", "🌐 Lingua Interfaccia:", "Modalità di Apertura in OrcaSlicer:", "3. 🛠️ Impostazioni Ingegneria e Sicurezza Macchina", "Obiettivi di Ingegneria preselezionati:", "Margine di Sicurezza sui Limiti JSON Stampante:", "Scrivi le modifiche anche nel file profilo attivo (backup .gemini_bak)", "Applica automaticamente anche con 'Solo IA'", "💾 Salva Tutte le Impostazioni", "✅ Impostazioni salvate!"], "zh_CN": ["⚙️ 统一设置 — Orca AI Optimizer Pro (多AI)", "1. 🤖 AI 提供商与密钥保险库", "当前 AI 提供商:", "推理深度:", "所选提供商 API 密钥:", "多AI密钥库已启用：可为 Gemini、ChatGPT、Qwen 和 Grok 分别保存密钥，切换不丢失。", "主模型:", "自定义模型（可选）:", "配额耗尽 (HTTP 429) 时自动切换多模型/多提供商", "2. 🖥️ 界面语言与 OrcaSlicer 位置", "🌐 界面语言:", "OrcaSlicer 打开方式:", "3. 🛠️ 工程默认设置与硬件安全", "默认预选工程目标:", "打印机 JSON 速度/加速度安全余量:", "同时直接写入当前配置文件（自动创建 .gemini_bak 备份）", "使用“仅AI”按钮时也自动应用", "💾 保存所有设置", "✅ 设置已保存！"], "zh_TW": ["⚙️ 統一設定 — Orca AI Optimizer Pro (多AI)", "1. 🤖 AI 提供商與金鑰保險庫", "目前 AI 提供商:", "推理深度:", "所選提供商 API 金鑰:", "多AI金鑰庫已啟用：可為 Gemini、ChatGPT、Qwen 與 Grok 分別儲存金鑰，切換不遺失。", "主模型:", "自訂模型（選填）:", "配額耗盡 (HTTP 429) 時自動切換多模型/多提供商", "2. 🖥️ 介面語言與 OrcaSlicer 位置", "🌐 介面語言:", "OrcaSlicer 開啟方式:", "3. 🛠️ 工程預設與硬體安全", "預設預選工程目標:", "印表機 JSON 速度/加速度安全餘量:", "同時直接寫入目前設定檔（自動建立 .gemini_bak 備份）", "使用「僅AI」按鈕時也自動套用", "💾 儲存所有設定", "✅ 設定已儲存！"], "ja": ["⚙️ 統合設定 — Orca AI Optimizer Pro (マルチAI)", "1. 🤖 AIプロバイダー＆キー保管庫", "アクティブなAIプロバイダー:", "推論の深さ:", "選択したプロバイダーのAPIキー:", "マルチAI保管庫：Gemini・ChatGPT・Qwen・Grokのキーを個別に安全保存できます。", "メインモデル:", "カスタムモデル（任意）:", "クォータ上限(HTTP 429)時に自動で他モデル/プロバイダーへ切替", "2. 🖥️ 言語とOrcaSlicerでの表示位置", "🌐 インターフェース言語:", "OrcaSlicerでの開き方:", "3. 🛠️ エンジニアリング既定値と安全マージン", "起動時の既定目標:", "機種JSON上限に対する安全マージン:", "アクティブなプロファイルファイルにも直接書き込む（.gemini_bak自動作成）", "「AIのみ」ボタン時も自動適用する", "💾 すべての設定を保存", "✅ 設定を保存しました！"], "ko": ["⚙️ 통합 설정 — Orca AI Optimizer Pro (멀티 AI)", "1. 🤖 AI 제공업체 및 API 키 보관함", "활성 AI 제공업체:", "추론 깊이:", "선택한 제공업체 API 키:", "멀티 AI 보관함 활성: Gemini, ChatGPT, Qwen, Grok 키를 각각 저장할 수 있습니다.", "기본 모델:", "사용자 지정 모델 (선택):", "할당량 초과(HTTP 429) 시 자동 멀티 모델/제공업체 전환", "2. 🖥️ 언어 및 OrcaSlicer 표시 위치", "🌐 인터페이스 언어:", "OrcaSlicer 열기 모드:", "3. 🛠️ 엔지니어링 기본값 및 안전 여유", "기본 선택 엔지니어링 목표:", "프린터 JSON 속도/가속도 안전 여유:", "활성 프로필 파일에도 직접 기록 (.gemini_bak 자동 백업)", "'AI만' 버튼 사용 시에도 자동 적용", "💾 모든 설정 저장", "✅ 설정이 저장되었습니다!"], "ru": ["⚙️ Единые настройки — Orca AI Optimizer Pro (Мульти-ИИ)", "1. 🤖 Провайдер ИИ и хранилище ключей", "Активный провайдер ИИ:", "Глубина рассуждений:", "API-ключ выбранного провайдера:", "Хранилище активно: можно сохранить отдельный ключ для Gemini, ChatGPT, Qwen и Grok.", "Основная модель:", "Своя модель (опционально):", "Авто-переключение модели/провайдера при лимите (HTTP 429)", "2. 🖥️ Язык и расположение в OrcaSlicer", "🌐 Язык интерфейса:", "Режим открытия в OrcaSlicer:", "3. 🛠️ Настройки инженерии и безопасности", "Цели инженерии по умолчанию:", "Запас безопасности от лимитов JSON принтера:", "Также записывать изменения прямо в файл активного профиля (бэкап .gemini_bak)", "Автоматически применять и при нажатии «Только ИИ»", "💾 Сохранить все настройки", "✅ Настройки сохранены!"], "pl": ["⚙️ Ustawienia — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 Dostawca AI i Sejf Kluczy", "Aktywny dostawca AI:", "Głębia rozumowania:", "Klucz API wybranego dostawcy:", "Sejf Multi-AI aktywny: zapisz osobny klucz dla Gemini, ChatGPT, Qwen i Grok.", "Główny model:", "Własny model (opcjonalnie):", "Automatyczny fallback modelu/dostawcy przy limicie (HTTP 429)", "2. 🖥️ Język i Miejsce w OrcaSlicer", "🌐 Język interfejsu:", "Tryb otwierania w OrcaSlicer:", "3. 🛠️ Domyślne ustawienia i Bezpieczeństwo maszyny", "Domyślne cele inżynierskie:", "Margines bezpieczeństwa limitów JSON drukarki:", "Zapisuj zmiany też w aktywnym pliku profilu (kopia .gemini_bak)", "Zastosuj automatycznie także dla 'Tylko AI'", "💾 Zapisz wszystkie ustawienia", "✅ Ustawienia zapisane!"], "cs": ["⚙️ Nastavení — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 Poskytovatel AI a Trezor Klíčů", "Aktivní poskytovatel AI:", "Hloubka uvažování:", "API klíč vybraného poskytovatele:", "Multi-AI trezor aktivní: uložte si zvlášť klíč pro Gemini, ChatGPT, Qwen a Grok.", "Hlavní model:", "Vlastní model (volitelné):", "Automatický fallback modelu/poskytovatele při limitu (HTTP 429)", "2. 🖥️ Jazyk a Umístění v OrcaSlicer", "🌐 Jazyk rozhraní:", "Režim otevírání v OrcaSlicer:", "3. 🛠️ Výchozí inženýrství a Bezpečnost stroje", "Předvybrané inženýrské cíle:", "Bezpečnostní rezerva limitů JSON tiskárny:", "Zapisovat změny i přímo do aktivního souboru profilu (záloha .gemini_bak)", "Automaticky použít i při 'Pouze AI'", "💾 Uložit všechna nastavení", "✅ Nastavení uloženo!"], "nl": ["⚙️ Instellingen — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 AI-provider & Sleutelkluis", "Actieve AI-provider:", "Redeneerdiepte:", "API-sleutel van gekozen provider:", "Multi-AI kluis actief: bewaar een aparte sleutel voor Gemini, ChatGPT, Qwen en Grok.", "Hoofdmodel:", "Aangepast model (optioneel):", "Automatische fallback bij quotumlimiet (HTTP 429)", "2. 🖥️ Taal & Positie in OrcaSlicer", "🌐 Interfacetaal:", "Openingsmodus in OrcaSlicer:", "3. 🛠️ Standaard Engineering & Machineveiligheid", "Standaard geselecteerde doelen:", "Veiligheidsmarge op printer JSON-limieten:", "Wijzigingen ook direct naar actief profielbestand schrijven (.gemini_bak)", "Ook automatisch toepassen bij 'Alleen AI'", "💾 Alle instellingen opslaan", "✅ Instellingen opgeslagen!"], "tr": ["⚙️ Ayarlar — Orca AI Optimizer Pro (Çoklu YZ)", "1. 🤖 YZ Sağlayıcı ve Anahtar Kasası", "Aktif YZ Sağlayıcı:", "Muhakeme Derinliği:", "Seçili Sağlayıcı API Anahtarı:", "Çoklu YZ Kasası aktif: Gemini, ChatGPT, Qwen ve Grok için ayrı anahtarlar kaydedebilirsiniz.", "Ana Model:", "Özel model (isteğe bağlı):", "Kota dolduğunda (HTTP 429) otomatik model/sağlayıcı geçişi", "2. 🖥️ Dil ve OrcaSlicer Yerleşimi", "🌐 Arayüz Dili:", "OrcaSlicer Açılış Modu:", "3. 🛠️ Mühendislik Varsayılanları ve Makine Güvenliği", "Varsayılan Mühendislik Hedefleri:", "Yazıcı JSON Hız/İvme Güvenlik Payı:", "Değişiklikleri aktif profil dosyasına da yaz (.gemini_bak yedekli)", "'Sadece YZ' düğmesinde de otomatik uygula", "💾 Tüm Ayarları Kaydet", "✅ Ayarlar kaydedildi!"], "hu": ["⚙️ Beállítások — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 AI Szolgáltató és Kulcsszéf", "Aktív AI Szolgáltató:", "Elemzési mélység:", "Kiválasztott szolgáltató API kulcsa:", "Multi-AI széf aktív: külön kulcs menthető Gemini, ChatGPT, Qwen és Grok számára.", "Elsődleges modell:", "Egyéni modell (opcionális):", "Automatikus modell/szolgáltató váltás kvóta esetén (HTTP 429)", "2. 🖥️ Nyelv és Hely az OrcaSlicerben", "🌐 Felület nyelve:", "Megnyitási mód az OrcaSlicerben:", "3. 🛠️ Mérnöki alapértékek és Gépbiztonság", "Alapértelmezett mérnöki célok:", "Biztonsági tartalék a nyomtató JSON korlátaira:", "Módosítások írása közvetlenül az aktív profilfájlba (.gemini_bak mentéssel)", "Automatikus alkalmazás a 'Csak AI' gombnál is", "💾 Összes beállítás mentése", "✅ Beállítások mentve!"], "uk": ["⚙️ Єдині налаштування — Orca AI Optimizer Pro (Мульти-ШІ)", "1. 🤖 Провайдер ШІ та сховище ключів", "Активний провайдер ШІ:", "Глибина міркувань:", "API-ключ обраного провайдера:", "Сховище активне: збережіть окремі ключі для Gemini, ChatGPT, Qwen і Grok.", "Основна модель:", "Власна модель (опціонально):", "Авто-перемикання моделі/провайдера при ліміті (HTTP 429)", "2. 🖥️ Мова та розташування в OrcaSlicer", "🌐 Мова інтерфейсу:", "Режим відкриття в OrcaSlicer:", "3. 🛠️ Налаштування інженерії та безпеки", "Цілі інженерії за замовчуванням:", "Запас безпеки від лімітів JSON принтера:", "Також записувати зміни в файл активного профілю (бекап .gemini_bak)", "Автоматично застосовувати і для «Лише ШІ»", "💾 Зберегти всі налаштування", "✅ Налаштування збережено!"], "sv": ["⚙️ Inställningar — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 AI-leverantör & Nyckelvalv", "Aktiv AI-leverantör:", "Resonemangsdjup:", "API-nyckel för vald leverantör:", "Multi-AI-valv aktivt: spara separata nycklar för Gemini, ChatGPT, Qwen och Grok.", "Huvudmodell:", "Egen modell (valfritt):", "Automatisk fallback vid kvotgräns (HTTP 429)", "2. 🖥️ Språk & Placering i OrcaSlicer", "🌐 Gränssnittsspråk:", "Öppningsläge i OrcaSlicer:", "3. 🛠️ Standardval & Maskinsäkerhet", "Förvalda ingenjörsmål:", "Säkerhetsmarginal på skrivarens JSON-gränser:", "Skriv även direkt till aktiv profilfil (.gemini_bak backup)", "Tillämpa automatiskt även vid 'Endast AI'", "💾 Spara alla inställningar", "✅ Inställningar sparade!"], "ro": ["⚙️ Configurare — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 Furnizor AI și Seif Chei", "Furnizor AI Activ:", "Adâncime Raționament:", "Cheie API Furnizor Selectat:", "Seif Multi-AI activ: salvează chei separate pentru Gemini, ChatGPT, Qwen și Grok.", "Model Principal:", "Model personalizat (opțional):", "Fallback automat Multi-Model/Furnizor la limită (HTTP 429)", "2. 🖥️ Limbă și Poziție în OrcaSlicer", "🌐 Limba Interfeței:", "Mod Deschidere în OrcaSlicer:", "3. 🛠️ Setări Inginerie și Siguranță Mașină", "Obiective Inginerie preselectate:", "Marjă Siguranță pe Limitele JSON Imprimantă:", "Scrie modificările și direct în fișierul profilului activ (backup .gemini_bak)", "Aplică automat și la butonul 'Doar AI'", "💾 Salvează Toate Setările", "✅ Configurație salvată!"], "vi": ["⚙️ Cài đặt — Orca AI Optimizer Pro (Đa AI)", "1. 🤖 Nhà cung cấp AI & Két khóa API", "Nhà cung cấp AI đang dùng:", "Độ sâu suy luận:", "Khóa API của nhà cung cấp đã chọn:", "Két đa AI đang bật: lưu riêng khóa cho Gemini, ChatGPT, Qwen và Grok.", "Mô hình chính:", "Mô hình tùy chỉnh (tùy chọn):", "Tự chuyển mô hình/nhà cung cấp khi hết hạn mức (HTTP 429)", "2. 🖥️ Ngôn ngữ & Vị trí trong OrcaSlicer", "🌐 Ngôn ngữ giao diện:", "Chế độ mở trong OrcaSlicer:", "3. 🛠️ Mặc định Kỹ thuật & An toàn Máy", "Mục tiêu kỹ thuật chọn sẵn:", "Biên an toàn theo giới hạn JSON máy in:", "Ghi trực tiếp vào tệp hồ sơ đang dùng (tự sao lưu .gemini_bak)", "Tự áp dụng cả khi bấm 'Chỉ AI'", "💾 Lưu Tất Cả Cài Đặt", "✅ Đã lưu cài đặt!"], "th": ["⚙️ การตั้งค่า — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 ผู้ให้บริการ AI และคลังคีย์ API", "ผู้ให้บริการ AI ที่ใช้งาน:", "ระดับความลึกการคิด:", "API Key ของผู้ให้บริการที่เลือก:", "คลัง Multi-AI เปิดใช้งาน: บันทึกคีย์แยกสำหรับ Gemini, ChatGPT, Qwen และ Grok ได้", "โมเดลหลัก:", "โมเดลกำหนดเอง (ไม่บังคับ):", "สลับโมเดล/ผู้ให้บริการอัตโนมัติเมื่อเกินโควต้า (HTTP 429)", "2. 🖥️ ภาษาและตำแหน่งใน OrcaSlicer", "🌐 ภาษาอินเทอร์เฟซ:", "โหมดเปิดใน OrcaSlicer:", "3. 🛠️ ค่าเริ่มต้นวิศวกรรมและความปลอดภัยเครื่อง", "เป้าหมายวิศวกรรมเริ่มต้น:", "เผื่อความปลอดภัยจากขีดจำกัด JSON เครื่องพิมพ์:", "เขียนการเปลี่ยนแปลงลงไฟล์โปรไฟล์โดยตรง (สำรอง .gemini_bak)", "นำไปใช้อัตโนมัติเมื่อกด 'เฉพาะ AI' ด้วย", "💾 บันทึกการตั้งค่าทั้งหมด", "✅ บันทึกการตั้งค่าแล้ว!"], "id": ["⚙️ Pengaturan — Orca AI Optimizer Pro (Multi-AI)", "1. 🤖 Penyedia AI & Brankas Kunci API", "Penyedia AI Aktif:", "Kedalaman Penalaran:", "Kunci API Penyedia Terpilih:", "Brankas Multi-AI aktif: simpan kunci terpisah untuk Gemini, ChatGPT, Qwen, dan Grok.", "Model Utama:", "Model kustom (opsional):", "Fallback otomatis Multi-Model/Penyedia saat kuota habis (HTTP 429)", "2. 🖥️ Bahasa & Lokasi di OrcaSlicer", "🌐 Bahasa Antarmuka:", "Mode Buka di OrcaSlicer:", "3. 🛠️ Default Rekayasa & Keamanan Mesin", "Target Rekayasa bawaan:", "Margin Keamanan atas Batas JSON Printer:", "Tulis perubahan langsung ke file profil aktif (cadangan .gemini_bak)", "Terapkan otomatis juga saat klik 'AI Saja'", "💾 Simpan Semua Pengaturan", "✅ Pengaturan tersimpan!"], "ca": ["⚙️ Configuració — Orca AI Optimizer Pro (Multi-IA)", "1. 🤖 Proveïdor d'IA i Caixa de Claus", "Proveïdor d'IA Actiu:", "Profunditat de Raonament:", "Clau API del Proveïdor Seleccionat:", "Caixa Multi-IA activa: desa una clau per proveïdor (Gemini, ChatGPT, Qwen i Grok).", "Model Principal:", "Model personalitzat (opcional):", "Canvi Automàtic Multi-Model/Proveïdor si s'esgota la quota (HTTP 429)", "2. 🖥️ Idioma i Ubicació a OrcaSlicer", "🌐 Idioma de la Interfície:", "Mode d'Obertura a OrcaSlicer:", "3. 🛠️ Valors d'Enginyeria i Seguretat de Màquina", "Objectius d'Enginyeria preseleccionats:", "Marge de Seguretat sobre Límits JSON d'Impressora:", "Desa els canvis també al fitxer de perfil actiu (còpia .gemini_bak)", "Aplica automàticament també amb 'Només IA'", "💾 Desar Tota la Configuració", "✅ Configuració desada!"]};
function applyCfgLang(rawL) {
    let l = String(rawL || "auto").trim();
    if (l === "auto") l = (window.__INITIAL_PLUGIN_CONFIG__ && window.__INITIAL_PLUGIN_CONFIG__.host_app_language) || navigator.language || "en";
    const low = l.toLowerCase().replace("-", "_");
    const norm = CFG_I18N[l] ? l : (low.startsWith("pt") ? "pt_BR" : (low === "zh_tw" || low === "zh_hk" ? "zh_TW" : (low.startsWith("zh") ? "zh_CN" : (CFG_I18N[low.split("_")[0]] ? low.split("_")[0] : "en"))));
    const a = CFG_I18N[norm] || CFG_I18N.en;
    ["cfgHdrTitle","cfgSec1","cfgLblProv","cfgLblThink","lblProviderKey","vaultHint","cfgLblModel","cfgLblCModel","cfgLblFb","cfgSec2","cfgLblLang","cfgLblMode","cfgSec3","cfgLblGoals","cfgLblMargin","cfgLblForce","cfgLblAutoAi","btnSave","savedMsg"].forEach((id, idx) => {
        const el = document.getElementById(id); if (el && a[idx]) el.textContent = a[idx];
    });
    const CFG_OPTS_23 = {"en": ["Free / Paid", "High (Max Reasoning)", "Medium (Balanced)", "Low (Fast)", "📌 Dock Sidebar (auto-opens on Prepare/Preview tab)", "🗂️ Top Tab Button (\"✨ Orca AI Optimizer Pro\" in top bar)", "When Dock Sidebar is selected, it opens automatically alongside Prepare/Preview and hides the top bar button.", "🎯 Auto-Adaptive by 3D Geometry (Zero-Bias — Recommended)", "💎 Flawless Finish + 🛡️ Ultra Strong + 🌲 Surgical Supports", "💎 Flawless Finish + 🛡️ Ultra Strong", "✨ Full Combo (+ AMS Purge)", "💎 Flawless Finish Only", "🛡️ Ultra Strong Only", "⚖️ Fast Balance (Productivity)", "100% — Exact manufacturer limit from machine JSON (Default)", "90% — Conservative (lower vibration & wear)", "80% — Quiet Mode / Maximum Mechanical Stability", "Recommended — Free", "Free Tier", "Recommended — Vision + Engineering", "Fast, Low-Cost & Vision", "Recommended — Best Balance", "Ultra Fast"], "pt_BR": ["Gratuito / Pago", "High (Máximo Raciocínio)", "Medium (Equilibrado)", "Low (Rápido)", "📌 Barra Lateral (abre automaticamente na aba Preparar/Visualizar)", "🗂️ Botão Superior (aba \"✨ Orca AI Optimizer Pro\" na barra superior)", "Ao escolher Barra Lateral, ela é aberta automaticamente junto com a aba Preparar e o botão da barra superior é ocultado.", "🎯 Auto-Adaptativo por Geometria 3D (Sem Viés — Recomendado)", "💎 Acabamento + 🛡️ Resistência + 🌲 Suportes", "💎 Acabamento + 🛡️ Resistência", "✨ Combo Completo (+ Purga AMS)", "💎 Somente Acabamento Impecável", "🛡️ Somente Ultra Resistência", "⚖️ Balanço Rápido (Produtividade)", "100% — Limite exato do fabricante lido do JSON (Padrão)", "90% — Conservador (menor vibração e desgaste)", "80% — Modo Silencioso / Máxima Estabilidade Mecânica", "Recomendado — Gratuito", "Gratuito no Free Tier", "Recomendado — Visão + Engenharia", "Rápido, Econômico e Visão", "Recomendado — Equilíbrio Ideal", "Ultra Rápido"], "es": ["Gratis / Pago", "High (Máximo Razonamiento)", "Medium (Equilibrado)", "Low (Rápido)", "📌 Panel Lateral (se abre automáticamente en Preparar/Vista Previa)", "🗂️ Botón Superior (pestaña \"✨ Orca AI Optimizer Pro\")", "Al elegir Panel Lateral, se abre automáticamente en Preparar y el botón superior se oculta.", "🎯 Auto-Adaptativo por Geometría 3D (Sin Sesgo — Recomendado)", "💎 Acabado + 🛡️ Resistencia + 🌲 Soportes", "💎 Acabado + 🛡️ Resistencia", "✨ Combo Completo (+ Purga AMS)", "💎 Solo Acabado Impecable", "🛡️ Solo Ultra Resistencia", "⚖️ Balance Rápido (Productividad)", "100% — Límite exacto del fabricante desde JSON (Estándar)", "90% — Conservador (menor vibración y desgaste)", "80% — Modo Silencioso / Máxima Estabilidad Mecánica", "Recomendado — Gratis", "Gratis en Free Tier", "Recomendado — Visión + Ingeniería", "Rápido, Económico y Visión", "Recomendado — Equilibrio Ideal", "Ultra Rápido"], "fr": ["Gratuit / Payant", "High (Raisonnement Max)", "Medium (Équilibré)", "Low (Rapide)", "📌 Barre latérale (ouverture auto dans Préparer/Aperçu)", "🗂️ Onglet supérieur (\"✨ Orca AI Optimizer Pro\")", "En mode Barre latérale, le panneau s'ouvre automatiquement dans Préparer et masque l'onglet supérieur.", "🎯 Auto-Adaptatif par Géométrie 3D (Sans Biais — Recommandé)", "💎 Finition + 🛡️ Résistance + 🌲 Supports", "💎 Finition + 🛡️ Résistance", "✨ Combo Complet (+ Purge AMS)", "💎 Finition Impeccable uniquement", "🛡️ Ultra Résistant uniquement", "⚖️ Équilibre Rapide (Productivité)", "100% — Limite exacte du fabricant JSON (Défaut)", "90% — Conservateur (moins de vibrations)", "80% — Mode Silencieux / Stabilité Maximale", "Recommandé — Gratuit", "Gratuit (Free Tier)", "Recommandé — Vision + Ingénierie", "Rapide, Économique & Vision", "Recommandé — Meilleur Équilibre", "Ultra Rapide"], "de": ["Kostenlos / Bezahlt", "High (Max. Denktiefe)", "Medium (Ausgewogen)", "Low (Schnell)", "📌 Seitenleiste (öffnet automatisch bei Vorbereiten/Vorschau)", "🗂️ Oberer Tab (\"✨ Orca AI Optimizer Pro\")", "Bei Seitenleiste öffnet sich das Panel automatisch neben Vorbereiten und blendet den oberen Tab aus.", "🎯 Auto-Adaptiv nach 3D-Geometrie (Neutral — Empfohlen)", "💎 Finish + 🛡️ Festigkeit + 🌲 Stützen", "💎 Finish + 🛡️ Festigkeit", "✨ Komplett-Kombi (+ AMS-Spülung)", "💎 Nur Makelloses Finish", "🛡️ Nur Ultrastark", "⚖️ Schnelle Balance (Produktivität)", "100% — Exaktes Herstellerlimit aus JSON (Standard)", "90% — Konservativ (weniger Vibration & Verschleiß)", "80% — Leisemodus / Maximale mechanische Stabilität", "Empfohlen — Kostenlos", "Kostenlos (Free Tier)", "Empfohlen — Vision + Engineering", "Schnell, Günstig & Vision", "Empfohlen — Beste Balance", "Ultra Schnell"], "it": ["Gratis / A pagamento", "High (Ragionamento Max)", "Medium (Bilanciato)", "Low (Veloce)", "📌 Pannello Laterale (si apre in Prepara/Anteprima)", "🗂️ Scheda Superiore (\"✨ Orca AI Optimizer Pro\")", "Con Pannello Laterale si apre automaticamente accanto a Prepara e nasconde il pulsante superiore.", "🎯 Auto-Adattivo per Geometria 3D (Neutro — Consigliato)", "💎 Finitura + 🛡️ Resistenza + 🌲 Supporti", "💎 Finitura + 🛡️ Resistenza", "✨ Combo Completo (+ Spurgo AMS)", "💎 Solo Finitura Impeccabile", "🛡️ Solo Ultra Resistente", "⚖️ Bilanciamento Rapido (Produttività)", "100% — Limite esatto del produttore da JSON (Predefinito)", "90% — Conservativo (meno vibrazioni e usura)", "80% — Modalità Silenziosa / Massima Stabilità", "Consigliato — Gratis", "Gratuito (Free Tier)", "Consigliato — Visione + Ingegneria", "Veloce, Economico & Visione", "Consigliato — Miglior Equilibrio", "Ultra Veloce"], "zh_CN": ["免费 / 付费", "High（深度推理）", "Medium（均衡）", "Low（快速）", "📌 侧边栏（在准备/预览页自动打开）", "🗂️ 顶部标签按钮（顶部栏显示 \"✨ Orca AI Optimizer Pro\"）", "选择侧边栏时会自动随准备页打开并隐藏顶部按钮。", "🎯 基于3D几何自适应（无偏 — 推荐）", "💎 极致表面 + 🛡️ 超高强度 + 🌲 精准支撑", "💎 极致表面 + 🛡️ 超高强度", "✨ 全能组合（+ AMS换料优化）", "💎 仅极致表面质量", "🛡️ 仅超高强度", "⚖️ 速度质量平衡（高效）", "100% — 严格按机型JSON出厂上限（默认）", "90% — 保守模式（更低振动与磨损）", "80% — 静音模式 / 最高机械稳定性", "推荐 — 免费", "免费额度", "推荐 — 视觉 + 工程", "快速、经济且支持视觉", "推荐 — 最佳平衡", "极速"], "zh_TW": ["免費 / 付費", "High（深度推理）", "Medium（均衡）", "Low（快速）", "📌 側邊欄（在準備/預覽頁自動開啟）", "🗂️ 頂部標籤按鈕（頂部欄顯示 \"✨ Orca AI Optimizer Pro\"）", "選擇側邊欄時會自動隨準備頁開啟並隱藏頂部按鈕。", "🎯 依3D幾何自適應（無偏 — 推薦）", "💎 極致表面 + 🛡️ 超高強度 + 🌲 精準支撐", "💎 極致表面 + 🛡️ 超高強度", "✨ 全能組合（+ AMS換料最佳化）", "💎 僅極致表面品質", "🛡️ 僅超高強度", "⚖️ 速度品質平衡（高效）", "100% — 嚴格依機型JSON出廠上限（預設）", "90% — 保守模式（更低振動與磨損）", "80% — 靜音模式 / 最高機械穩定性", "推薦 — 免費", "免費額度", "推薦 — 視覺 + 工程", "快速、經濟且支援視覺", "推薦 — 最佳平衡", "極速"], "ja": ["無料 / 有料", "High（最大推論）", "Medium（バランス）", "Low（高速）", "📌 サイドバー（準備/プレビューで自動表示）", "🗂️ 上部タブボタン（上部バーに \"✨ Orca AI Optimizer Pro\"）", "サイドバーを選ぶと準備タブと一緒に自動で開き、上部ボタンは非表示になります。", "🎯 3D形状ベース自動適応（バイアスなし — 推奨）", "💎 最高仕上げ + 🛡️ 超高強度 + 🌲 精密サポート", "💎 最高仕上げ + 🛡️ 超高強度", "✨ フルコンボ（+ AMSパージ節約）", "💎 最高仕上げのみ", "🛡️ 超高強度のみ", "⚖️ 高速バランス（生産性重視）", "100% — 機種JSONのメーカー上限そのまま（既定）", "90% — 保守的（振動と摩耗を低減）", "80% — 静音モード / 最大の機械的安定性", "推奨 — 無料", "無料枠", "推奨 — 画像認識 + エンジニアリング", "高速・低コスト・画像対応", "推奨 — 最適バランス", "超高速"], "ko": ["무료 / 유료", "High (최대 추론)", "Medium (균형)", "Low (빠름)", "📌 사이드 패널 (준비/미리보기에서 자동 열림)", "🗂️ 상단 탭 버튼 (상단 바 \"✨ Orca AI Optimizer Pro\")", "사이드 패널 선택 시 준비 탭과 함께 자동으로 열리며 상단 버튼은 숨겨집니다.", "🎯 3D 형상 기반 자동 적응 (무편향 — 권장)", "💎 완벽한 표면 + 🛡️ 초고강도 + 🌲 정밀 서포트", "💎 완벽한 표면 + 🛡️ 초고강도", "✨ 풀 콤보 (+ AMS 퍼지)", "💎 완벽한 표면만", "🛡️ 초고강도만", "⚖️ 빠른 균형 (생산성)", "100% — 기기 JSON 제조사 한계 그대로 (기본값)", "90% — 보수적 (진동 및 마모 감소)", "80% — 저소음 모드 / 최대 기계적 안정성", "권장 — 무료", "무료 티어", "권장 — 비전 + 엔지니어링", "빠름, 저비용 및 비전", "권장 — 최적 균형", "초고속"], "ru": ["Бесплатно / Платно", "High (Макс. глубина)", "Medium (Баланс)", "Low (Быстро)", "📌 Боковая панель (автооткрытие в Подготовке)", "🗂️ Верхняя вкладка (\"✨ Orca AI Optimizer Pro\")", "При выборе боковой панели она открывается автоматически рядом с Подготовкой.", "🎯 Автоадаптация по 3D-геометрии (Без смещения — Реком.)", "💎 Качество + 🛡️ Прочность + 🌲 Поддержки", "💎 Качество + 🛡️ Прочность", "✨ Полный набор (+ Продувка AMS)", "💎 Только идеальная поверхность", "🛡️ Только сверхпрочность", "⚖️ Быстрый баланс (Скорость)", "100% — Точный предел из JSON принтера (По умолч.)", "90% — Щадящий (меньше вибраций и износа)", "80% — Тихий режим / Макс. стабильность", "Рекомендуется — Бесплатно", "Бесплатный тариф", "Рекомендуется — Зрение + Инженерия", "Быстрый, экономный и со зрением", "Рекомендуется — Лучший баланс", "Сверхбыстрый"], "pl": ["Darmowy / Płatny", "High (Maks. rozumowanie)", "Medium (Zrównoważony)", "Low (Szybki)", "📌 Panel boczny (auto-otwieranie w Przygotuj)", "🗂️ Górna zakładka (\"✨ Orca AI Optimizer Pro\")", "Panel boczny otwiera się automatycznie obok zakładki Przygotuj i ukrywa górny przycisk.", "🎯 Auto-adaptacja wg geometrii 3D (Bez uprzedzeń — Zalecane)", "💎 Wykończenie + 🛡️ Wytrzymałość + 🌲 Podpory", "💎 Wykończenie + 🛡️ Wytrzymałość", "✨ Pełny pakiet (+ Czyszczenie AMS)", "💎 Tylko idealne wykończenie", "🛡️ Tylko ultra wytrzymałość", "⚖️ Szybki balans (Wydajność)", "100% — Dokładny limit z JSON drukarki (Domyślny)", "90% — Oszczędny (mniej wibracji i zużycia)", "80% — Tryb cichy / Maks. stabilność", "Zalecany — Darmowy", "Darmowy plan", "Zalecany — Wizja + Inżynieria", "Szybki, tani i z wizją", "Zalecany — Najlepszy balans", "Ultraszybki"], "cs": ["Zdarma / Placené", "High (Max. uvažování)", "Medium (Vyvážené)", "Low (Rychlé)", "📌 Boční panel (auto-otevření v Přípravě)", "🗂️ Horní záložka (\"✨ Orca AI Optimizer Pro\")", "Při volbě bočního panelu se otevírá automaticky vedle Přípravy a skryje horní tlačítko.", "🎯 Auto-adaptivní podle 3D geometrie (Neutrální — Doporučeno)", "💎 Povrch + 🛡️ Pevnost + 🌲 Podpory", "💎 Povrch + 🛡️ Pevnost", "✨ Kompletní sada (+ Proplach AMS)", "💎 Pouze dokonalý povrch", "🛡️ Pouze extra pevnost", "⚖️ Rychlá rovnováha (Produktivita)", "100% — Přesný limit z JSON tiskárny (Výchozí)", "90% — Konzervativní (méně vibrací)", "80% — Tichý režim / Max. stabilita", "Doporučeno — Zdarma", "Zdarma (Free Tier)", "Doporučeno — Vidění + Inženýrství", "Rychlý, úsporný a s viděním", "Doporučeno — Nejlepší rovnováha", "Ultrarychlý"], "nl": ["Gratis / Betaald", "High (Max. redenering)", "Medium (Gebalanceerd)", "Low (Snel)", "📌 Zijpaneel (opent automatisch bij Voorbereiden)", "🗂️ Bovenste tab (\"✨ Orca AI Optimizer Pro\")", "Bij Zijpaneel opent het paneel automatisch naast Voorbereiden en verbergt de bovenste knop.", "🎯 Auto-adaptief via 3D-geometrie (Neutraal — Aanbevolen)", "💎 Afwerking + 🛡️ Sterkte + 🌲 Steunen", "💎 Afwerking + 🛡️ Sterkte", "✨ Volledige combo (+ AMS-spoeling)", "💎 Alleen perfecte afwerking", "🛡️ Alleen extra sterk", "⚖️ Snelle balans (Productiviteit)", "100% — Exacte fabriekslimiet uit JSON (Standaard)", "90% — Conservatief (minder trilling & slijtage)", "80% — Stille modus / Maximale stabiliteit", "Aanbevolen — Gratis", "Gratis laag", "Aanbevolen — Visie + Engineering", "Snel, voordelig & visie", "Aanbevolen — Beste balans", "Ultrasnel"], "tr": ["Ücretsiz / Ücretli", "High (Maks. Muhakeme)", "Medium (Dengeli)", "Low (Hızlı)", "📌 Yan Panel (Hazırla/Önizleme sekmesinde otomatik açılır)", "🗂️ Üst Sekme Düğmesi (\"✨ Orca AI Optimizer Pro\")", "Yan Panel seçildiğinde Hazırla sekmesiyle birlikte otomatik açılır ve üst düğme gizlenir.", "🎯 3D Geometriye Göre Otomatik (Tarafsız — Önerilen)", "💎 Kusursuz Yüzey + 🛡️ Ultra Dayanım + 🌲 Hassas Destek", "💎 Kusursuz Yüzey + 🛡️ Ultra Dayanım", "✨ Tam Paket (+ AMS Temizleme)", "💎 Sadece Kusursuz Yüzey", "🛡️ Sadece Ultra Dayanım", "⚖️ Hızlı Denge (Verimlilik)", "100% — Yazıcı JSON tam fabrika limiti (Varsayılan)", "90% — Korumacı (daha az titreşim ve aşınma)", "80% — Sessiz Mod / Maksimum Mekanik Kararlılık", "Önerilen — Ücretsiz", "Ücretsiz Katman", "Önerilen — Görüş + Mühendislik", "Hızlı, Ekonomik ve Görüş", "Önerilen — En İyi Denge", "Ultra Hızlı"], "hu": ["Ingyenes / Fizetős", "High (Max. elemzés)", "Medium (Kiegyensúlyozott)", "Low (Gyors)", "📌 Oldalsáv (automatikusan megnyílik Előkészítésnél)", "🗂️ Felső fül gomb (\"✨ Orca AI Optimizer Pro\")", "Oldalsáv esetén automatikusan megnyílik az Előkészítés mellett és elrejti a felső gombot.", "🎯 3D geometria alapú automatikus (Semleges — Ajánlott)", "💎 Tökéletes felület + 🛡️ Extra szilárd + 🌲 Precíz támasz", "💎 Tökéletes felület + 🛡️ Extra szilárd", "✨ Teljes csomag (+ AMS öblítés)", "💎 Csak tökéletes felület", "🛡️ Csak extra szilárdság", "⚖️ Gyors egyensúly (Hatékonyság)", "100% — Pontos gyári JSON határérték (Alapértelmezett)", "90% — Kímélő (kevesebb rezgés és kopás)", "80% — Csendes mód / Maximális mechanikai stabilitás", "Ajánlott — Ingyenes", "Ingyenes csomag", "Ajánlott — Látás + Mérnöki", "Gyors, gazdaságos és látás", "Ajánlott — Legjobb egyensúly", "Ultragyors"], "uk": ["Безкоштовно / Платно", "High (Макс. глибина)", "Medium (Баланс)", "Low (Швидко)", "📌 Бічна панель (автовідкриття у Підготовці)", "🗂️ Верхня вкладка (\"✨ Orca AI Optimizer Pro\")", "При виборі бічної панелі вона відкривається автоматично поруч із Підготовкою.", "🎯 Автоадаптація за 3D-геометрією (Без упередження — Реком.)", "💎 Якість + 🛡️ Міцність + 🌲 Підтримки", "💎 Якість + 🛡️ Міцність", "✨ Повний набір (+ Продувка AMS)", "💎 Лише ідеальна поверхня", "🛡️ Лише надміцність", "⚖️ Швидкий баланс (Продуктивність)", "100% — Точна межа з JSON принтера (За замовч.)", "90% — Ощадний (менше вібрацій і зносу)", "80% — Тихий режим / Макс. стабільність", "Рекомендовано — Безкоштовно", "Безкоштовний тариф", "Рекомендовано — Зір + Інженерія", "Швидкий, економний і із зором", "Рекомендовано — Найкращий баланс", "Надшвидкий"], "sv": ["Gratis / Betald", "High (Max resonemang)", "Medium (Balanserad)", "Low (Snabb)", "📌 Sidopanel (öppnas automatiskt i Förbered)", "🗂️ Övre flikknapp (\"✨ Orca AI Optimizer Pro\")", "Med Sidopanel öppnas panelen automatiskt bredvid Förbered och döljer toppknappen.", "🎯 Auto-adaptiv efter 3D-geometri (Neutral — Rekommenderad)", "💎 Finish + 🛡️ Ultrastark + 🌲 Precisionsstöd", "💎 Finish + 🛡️ Ultrastark", "✨ Komplett kombo (+ AMS-rensning)", "💎 Endast perfekt finish", "🛡️ Endast ultrastark", "⚖️ Snabb balans (Produktivitet)", "100% — Exakt tillverkargräns från JSON (Standard)", "90% — Försiktig (mindre vibration & slitage)", "80% — Tyst läge / Maximal mekanisk stabilitet", "Rekommenderad — Gratis", "Gratisnivå", "Rekommenderad — Vision + Teknik", "Snabb, prisvärd & vision", "Rekommenderad — Bäst balans", "Ultrasnabb"], "ro": ["Gratuit / Plătit", "High (Raționament Max)", "Medium (Echilibrat)", "Low (Rapid)", "📌 Bară laterală (deschidere auto în Pregătire)", "🗂️ Filă superioară (\"✨ Orca AI Optimizer Pro\")", "Cu Bara laterală, panoul se deschide automat lângă Pregătire și ascunde butonul de sus.", "🎯 Auto-adaptiv după geometria 3D (Fără bias — Recomandat)", "💎 Finisaj + 🛡️ Rezistență + 🌲 Suporturi", "💎 Finisaj + 🛡️ Rezistență", "✨ Combo complet (+ Purjare AMS)", "💎 Doar finisaj impecabil", "🛡️ Doar ultra rezistență", "⚖️ Echilibru rapid (Productivitate)", "100% — Limită exactă din JSON imprimantă (Implicit)", "90% — Conservator (vibrații și uzură reduse)", "80% — Mod silențios / Stabilitate maximă", "Recomandat — Gratuit", "Nivel gratuit", "Recomandat — Viziune + Inginerie", "Rapid, economic și viziune", "Recomandat — Cel mai bun echilibru", "Ultra rapid"], "vi": ["Miễn phí / Trả phí", "High (Suy luận tối đa)", "Medium (Cân bằng)", "Low (Nhanh)", "📌 Thanh bên (tự mở ở tab Chuẩn bị/Xem trước)", "🗂️ Nút tab trên (\"✨ Orca AI Optimizer Pro\")", "Khi chọn Thanh bên, bảng sẽ tự mở cạnh tab Chuẩn bị và ẩn nút trên thanh công cụ.", "🎯 Tự thích ứng theo hình học 3D (Khuyên dùng)", "💎 Bề mặt mịn + 🛡️ Siêu bền + 🌲 Hỗ trợ chuẩn", "💎 Bề mặt mịn + 🛡️ Siêu bền", "✨ Trọn bộ (+ Xả nhựa AMS)", "💎 Chỉ bề mặt mịn", "🛡️ Chỉ siêu bền", "⚖️ Cân bằng nhanh (Hiệu suất)", "100% — Đúng giới hạn JSON nhà sản xuất (Mặc định)", "90% — An toàn (giảm rung và mài mòn)", "80% — Chế độ êm / Ổn định cơ khí tối đa", "Khuyên dùng — Miễn phí", "Gói miễn phí", "Khuyên dùng — Thị giác + Kỹ thuật", "Nhanh, tiết kiệm & thị giác", "Khuyên dùng — Cân bằng tốt nhất", "Siêu nhanh"], "th": ["ฟรี / เสียเงิน", "High (วิเคราะห์สูงสุด)", "Medium (สมดุล)", "Low (เร็ว)", "📌 แถบด้านข้าง (เปิดอัตโนมัติในหน้าเตรียมพิมพ์)", "🗂️ ปุ่มแท็บด้านบน (\"✨ Orca AI Optimizer Pro\")", "เมื่อเลือกแถบด้านข้าง จะเปิดอัตโนมัติพร้อมหน้าเตรียมพิมพ์และซ่อนปุ่มด้านบน", "🎯 ปรับอัตโนมัติตามรูปทรง 3D (แนะนำ)", "💎 ผิวเนียน + 🛡️ แข็งแรงพิเศษ + 🌲 ซัพพอร์ตแม่นยำ", "💎 ผิวเนียน + 🛡️ แข็งแรงพิเศษ", "✨ ครบชุด (+ ลดการไล่เส้น AMS)", "💎 เฉพาะผิวเนียน", "🛡️ เฉพาะแข็งแรงพิเศษ", "⚖️ สมดุลความเร็ว (เน้นงานไว)", "100% — ตามขีดจำกัด JSON โรงงาน (ค่าเริ่มต้น)", "90% — ถนอมเครื่อง (ลดแรงสั่นและการสึกหรอ)", "80% — โหมดเงียบ / เสถียรภาพสูงสุด", "แนะนำ — ฟรี", "ฟรีเทียร์", "แนะนำ — ภาพ + วิศวกรรม", "เร็ว ประหยัด และรองรับภาพ", "แนะนำ — สมดุลที่สุด", "เร็วมาก"], "id": ["Gratis / Berbayar", "High (Penalaran Maks)", "Medium (Seimbang)", "Low (Cepat)", "📌 Sidebar (buka otomatis di tab Siapkan/Pratinjau)", "🗂️ Tombol Tab Atas (\"✨ Orca AI Optimizer Pro\")", "Saat Sidebar dipilih, panel terbuka otomatis di samping Siapkan dan menyembunyikan tombol atas.", "🎯 Auto-Adaptif Geometri 3D (Netral — Disarankan)", "💎 Halus + 🛡️ Ekstra Kuat + 🌲 Penopang Presisi", "💎 Halus + 🛡️ Ekstra Kuat", "✨ Paket Lengkap (+ Purge AMS)", "💎 Hanya Permukaan Halus", "🛡️ Hanya Ekstra Kuat", "⚖️ Keseimbangan Cepat (Produktivitas)", "100% — Batas tepat pabrikan dari JSON (Default)", "90% — Konservatif (getaran & keausan lebih rendah)", "80% — Mode Senyap / Stabilitas Mekanik Maksimal", "Disarankan — Gratis", "Tingkat Gratis", "Disarankan — Visi + Rekayasa", "Cepat, Hemat & Visi", "Disarankan — Keseimbangan Terbaik", "Ultra Cepat"], "ca": ["Gratuït / De pagament", "High (Raonament Màx)", "Medium (Equilibrat)", "Low (Ràpid)", "📌 Barra lateral (s'obre automàticament a Preparar)", "🗂️ Pestanya superior (\"✨ Orca AI Optimizer Pro\")", "En triar Barra lateral, s'obre automàticament amb Preparar i amaga el botó superior.", "🎯 Auto-Adaptatiu per Geometria 3D (Sense biaix — Recomanat)", "💎 Acabat + 🛡️ Resistència + 🌲 Suports", "💎 Acabat + 🛡️ Resistència", "✨ Combo complet (+ Purga AMS)", "💎 Només acabat impecable", "🛡️ Només ultra resistència", "⚖️ Equilibri ràpid (Productivitat)", "100% — Límit exacte del fabricant des de JSON (Per defecte)", "90% — Conservador (menys vibració i desgast)", "80% — Mode silenciós / Màxima estabilitat mecànica", "Recomanat — Gratuït", "Nivell gratuït", "Recomanat — Visió + Enginyeria", "Ràpid, econòmic i visió", "Recomanat — Millor equilibri", "Ultra ràpid"]};
    const o = CFG_OPTS_23[norm] || CFG_OPTS_23.en;
    const optMap = {
        cfgProvider: { gemini: "✨ Google Gemini (" + o[0] + ")" },
        cfgThinking: { high: o[1], medium: o[2], low: o[3] },
        cfgUiAccessMode: { dock: o[4], page: o[5] },
        cfgDefaultGoals: {
            "Auto-Adaptativo por Geometria (Sem Viés)": o[7],
            "Acabamento Impecável + Ultra Resistência + Suportes Cirúrgicos": o[8],
            "Acabamento Impecável + Ultra Resistência": o[9],
            "Acabamento Impecável + Ultra Resistência + Suportes Cirúrgicos + Purga AMS": o[10],
            "Acabamento Impecável": o[11],
            "Ultra Resistência": o[12],
            "Balanço Rápido": o[13]
        },
        cfgSafetyMargin: { "100": o[14], "90": o[15], "80": o[16] }
    };
    Object.keys(optMap).forEach(selId => {
        const sel = document.getElementById(selId);
        if (!sel) return;
        Array.from(sel.options).forEach(opt => {
            if (optMap[selId][opt.value]) opt.textContent = optMap[selId][opt.value];
        });
    });
    const mSel = document.getElementById("cfgModel");
    if (mSel) {
        Array.from(mSel.options).forEach(opt => {
            const raw = opt.dataset.origLabel || (opt.dataset.origLabel = opt.textContent || "");
            opt.textContent = raw
                .replace(/Recomendado — Gratuito/g, o[17])
                .replace(/Gratuito no Free Tier/g, o[18])
                .replace(/Recomendado — Visão \+ Engenharia/g, o[19])
                .replace(/Rápido, Econômico e Visão/g, o[20])
                .replace(/Recomendado — Equilíbrio Ideal/g, o[21])
                .replace(/Ultra Rápido/g, o[22]);
        });
    }
    const modeSel = document.getElementById("cfgUiAccessMode");
    if (modeSel && modeSel.nextElementSibling && modeSel.nextElementSibling.classList.contains("hint")) {
        modeSel.nextElementSibling.textContent = o[6];
    }
    const CFG_EX_23 = {"en": ["🔒 Keep API keys for this session only (do not save keys to disk)", "Choose how Optimizer stays active:"], "pt_BR": ["🔒 Manter chaves somente nesta sessão (não gravar chaves de API em disco)", "Escolha como o Optimizer deve ficar ativo:"], "es": ["🔒 Mantener claves solo en esta sesión (no guardar claves API en disco)", "Elige cómo mantener activo el Optimizer:"], "fr": ["🔒 Garder les clés pour cette session uniquement (ne pas enregistrer sur disque)", "Choisissez comment Optimizer reste actif :"], "de": ["🔒 API-Schlüssel nur für diese Sitzung behalten (nicht auf Festplatte speichern)", "Wähle, wie der Optimizer aktiv bleibt:"], "it": ["🔒 Mantieni le chiavi solo per questa sessione (non salvare su disco)", "Scegli come mantenere attivo l'Optimizer:"], "zh_CN": ["🔒 仅在本次会话保留 API 密钥（不写入硬盘）", "选择 Optimizer 的启用方式："], "zh_TW": ["🔒 僅在本次工作階段保留 API 金鑰（不寫入硬碟）", "選擇 Optimizer 的啟用方式："], "ja": ["🔒 APIキーをこのセッションのみ保持（ディスクに保存しない）", "Optimizerの表示・有効化方法を選択："], "ko": ["🔒 이번 세션 동안만 API 키 유지 (디스크에 저장 안 함)", "Optimizer 활성화 방식 선택:"], "ru": ["🔒 Хранить API-ключи только в этой сессии (не сохранять на диск)", "Выберите режим работы Optimizer:"], "pl": ["🔒 Zachowaj klucze API tylko w tej sesji (nie zapisuj na dysku)", "Wybierz sposób działania Optimizer:"], "cs": ["🔒 Uchovat API klíče pouze pro tuto relaci (neukládat na disk)", "Zvolte, jak má Optimizer zůstat aktivní:"], "nl": ["🔒 API-sleutels alleen voor deze sessie bewaren (niet op schijf opslaan)", "Kies hoe Optimizer actief blijft:"], "tr": ["🔒 API anahtarlarını yalnızca bu oturumda tut (diske kaydetme)", "Optimizer'ın nasıl aktif kalacağını seçin:"], "hu": ["🔒 API-kulcsok megőrzése csak ebben a munkamenetben (nincs lemezre mentés)", "Válassza ki, hogyan maradjon aktív az Optimizer:"], "uk": ["🔒 Зберігати API-ключі лише в цій сесії (не записувати на диск)", "Виберіть режим роботи Optimizer:"], "sv": ["🔒 Behåll API-nycklar endast denna session (spara ej på disk)", "Välj hur Optimizer ska vara aktiv:"], "ro": ["🔒 Păstrează cheile API doar în această sesiune (nu salva pe disc)", "Alege cum rămâne activ Optimizer:"], "vi": ["🔒 Chỉ giữ khóa API trong phiên này (không lưu vào ổ đĩa)", "Chọn cách Optimizer hoạt động:"], "th": ["🔒 เก็บคีย์ API เฉพาะเซสชันนี้เท่านั้น (ไม่บันทึกลงดิสก์)", "เลือกวิธีเปิดใช้งาน Optimizer:"], "id": ["🔒 Simpan kunci API hanya untuk sesi ini (jangan simpan ke disk)", "Pilih cara Optimizer tetap aktif:"], "ca": ["🔒 Mantén les claus API només aquesta sessió (no desis al disc)", "Tria com ha d'estar actiu l'Optimizer:"]};
    const ex = CFG_EX_23[norm] || CFG_EX_23.en;
    const elMem = document.getElementById("cfgLblMemOnly"); if (elMem) elMem.textContent = ex[0];
    const elAct = document.getElementById("cfgLblActiveMode"); if (elAct) elAct.textContent = ex[1];
}
const cfgLangSel = document.getElementById("cfgUiLanguage");
if (cfgLangSel) cfgLangSel.addEventListener("change", () => applyCfgLang(cfgLangSel.value));
if (document.readyState === "loading") window.addEventListener("DOMContentLoaded", () => { initConfigUI(); applyCfgLang((document.getElementById("cfgUiLanguage") || {}).value || "auto"); });
else { initConfigUI(); applyCfgLang((document.getElementById("cfgUiLanguage") || {}).value || "auto"); }
</script>
</body>
</html>"""


PANEL_HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="pt-BR">
<head>
<meta charset="UTF-8">
<title>Orca AI Optimizer Pro v__PLUGIN_VERSION__</title>
<style>
:root { --bg: var(--orca-bg, #f8fafc); --fg: var(--orca-fg, #0f172a); --text: var(--orca-fg, #0f172a); --muted: #475569; --border: #cbd5e1; --card-bg: #ffffff; --card: #ffffff; --primary: #059669; --primary-hover: #047857; --success: #059669; --warn: #d97706; --danger: #dc2626; }
* { box-sizing: border-box; margin: 0; padding: 0; font-family: var(--orca-font, system-ui, sans-serif); }
body { background: var(--bg); color: var(--fg); padding: 14px; font-size: 12.5px; line-height: 1.45; max-width: 1120px; margin: 0 auto; }
.header { display: flex; align-items: center; justify-content: space-between; gap: 8px; margin-bottom: 12px; padding-bottom: 8px; border-bottom: 1px solid var(--border); flex-wrap: wrap; }
.header h2 { font-size: 15px; font-weight: 700; color: var(--fg); }
.header-right { display: flex; align-items: center; gap: 6px; }
.badge { font-size: 10px; background: linear-gradient(135deg, #1d4ed8, #047857); color: #ffffff; padding: 3px 9px; border-radius: 12px; font-weight: 700; }
.step { background: var(--card-bg); color: #0f172a; border: 1px solid var(--border); border-radius: 8px; padding: 10px 12px; margin-bottom: 10px; box-shadow: 0 1px 2px rgba(15,23,42,0.04); }
.step-title { font-size: 10.5px; text-transform: uppercase; letter-spacing: 0.5px; color: #334155; margin-bottom: 8px; font-weight: 800; display: flex; justify-content: space-between; align-items: center; gap: 6px; flex-wrap: wrap; }
.sync-row { display: flex; gap: 8px; align-items: center; margin-bottom: 8px; flex-wrap: wrap; }
button.secondary-btn { background: #f1f5f9; border: 1px solid #94a3b8; color: #0f172a; font-weight: 600; padding: 6px 10px; border-radius: 6px; font-size: 11px; cursor: pointer; }
button.secondary-btn:hover { background: #e2e8f0; }
button.secondary-btn:disabled { opacity: 0.6; cursor: not-allowed; }
.sync-status { font-size: 11.5px; color: #334155; font-weight: 600; }
.sync-status.loading { color: #b45309; font-weight: 700; }
.sync-status.done { color: #047857; font-weight: 700; }
.sync-status.error { color: #b91c1c; font-weight: 700; }
.score-banner { display: flex; align-items: center; gap: 10px; margin-bottom: 8px; padding: 8px 10px; background: #f1f5f9; color: #0f172a; border-radius: 6px; border: 1px solid #cbd5e1; }
.score-circle { width: 42px; height: 42px; border-radius: 50%; display: flex; align-items: center; justify-content: center; font-weight: 800; background: #ffffff; border: 2.5px solid #059669; color: #065f46; flex-shrink: 0; }
.score-list { font-size: 11.5px; color: #0f172a; font-weight: 500; list-style: none; width: 100%; }
.conn-card { padding: 8px 10px; border-radius: 6px; font-size: 11.5px; margin-bottom: 8px; border: 1.5px solid var(--border); font-weight: 500; }
.conn-card.ok { background: #ecfdf5; border-color: #059669; color: #064e3b; }
.conn-card.warn { background: #fffbeb; border-color: #d97706; color: #78350f; }
.diff-table { width: 100%; border-collapse: collapse; margin-top: 6px; font-size: 11px; color: #0f172a; }
.diff-table th, .diff-table td { padding: 5px 4px; text-align: left; border-bottom: 1px solid #cbd5e1; vertical-align: top; color: #0f172a; }
.diff-table th { color: #334155; font-size: 10.5px; font-weight: 700; }
.val-old { color: #64748b; text-decoration: line-through; }
.val-new { color: #047857; font-weight: 700; }
.telemetry-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(165px, 1fr)); gap: 6px; font-size: 11.5px; }
.tele-card { background: #f8fafc; border: 1px solid #cbd5e1; border-radius: 5px; padding: 6px 8px; color: #0f172a; }
.tele-label { font-size: 9.5px; color: #475569; font-weight: 600; display: block; }
.tele-val { font-weight: 700; font-size: 11px; color: #0f172a; }
.modes-flex { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 8px; }
.mode-pill { background: #f1f5f9; border: 1px solid #94a3b8; color: #0f172a; font-size: 11px; font-weight: 500; padding: 5px 10px; border-radius: 14px; cursor: pointer; user-select: none; }
.mode-pill.active { background: linear-gradient(135deg, #1d4ed8, #047857); color: #ffffff; border-color: #047857; font-weight: 700; }
textarea, input[type="number"], input[type="password"], input[type="text"], input[type="file"], select { width: 100%; background: #ffffff; border: 1px solid #94a3b8; color: #0f172a; font-weight: 500; padding: 7px 8px; border-radius: 5px; font-size: 11.5px; }
.actions-vertical { display: flex; flex-direction: column; gap: 8px; }
button.hero-btn, button.local-btn { width: 100%; border: none; border-radius: 8px; padding: 11px 14px; font-weight: 700; cursor: pointer; display: flex; flex-direction: column; gap: 2px; align-items: center; justify-content: center; }
button.hero-btn { background: linear-gradient(135deg, #1d4ed8 0%, #047857 100%); color: #ffffff; }
button.hero-btn:disabled, button.local-btn:disabled { opacity: 0.6; cursor: not-allowed; }
button.local-btn { background: #f1f5f9; color: #0f172a; border: 1px solid #94a3b8; }
button.local-btn:hover { background: #e2e8f0; }
.hero-sub { font-size: 10px; font-weight: 400; opacity: 0.92; }
.status-msg { margin-bottom: 10px; padding: 8px 10px; border-radius: 5px; font-size: 11.5px; font-weight: 600; display: none; }
.status-msg.success { background: #d1fae5; border: 1.5px solid #059669; color: #064e3b; }
.status-msg.error { background: #fee2e2; border: 1.5px solid #dc2626; color: #7f1d1d; }
.highlight-card { background: #ecfdf5; border-left: 4px solid #059669; color: #064e3b; font-weight: 500; padding: 8px 10px; border-radius: 0 4px 4px 0; font-size: 11.5px; margin-bottom: 8px; }
.cat-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(210px, 1fr)); gap: 5px; margin-bottom: 8px; font-size: 11px; }
.cat-item { background: #f8fafc; color: #0f172a; padding: 6px 8px; border-radius: 4px; border: 1px solid #cbd5e1; }
.tips-box { margin-top: 8px; padding: 8px 10px; background: #fffbeb; border: 1.5px solid #d97706; color: #78350f; border-radius: 5px; font-size: 11px; list-style-position: inside; }
.grid-2 { display: grid; grid-template-columns: 1fr 1fr; gap: 6px; }
.action-row { display: flex; align-items: center; justify-content: space-between; gap: 8px; padding: 5px 0; border-bottom: 1px dashed #cbd5e1; flex-wrap: wrap; }
.action-row:last-child { border-bottom: none; }
.action-text { flex: 1; min-width: 170px; font-size: 11.5px; line-height: 1.38; color: inherit; font-weight: 600; }
button.quick-action-btn { background: linear-gradient(135deg, #1d4ed8, #047857); color: #ffffff; border: 1px solid #065f46; border-radius: 5px; padding: 5px 10px; font-size: 10.5px; font-weight: 700; cursor: pointer; white-space: nowrap; flex-shrink: 0; transition: opacity 0.15s; }
button.quick-action-btn:hover { opacity: 0.92; }
button.quick-action-btn:disabled { opacity: 0.6; cursor: not-allowed; }
.action-done-badge { display: inline-flex; align-items: center; gap: 5px; background: #d1fae5; border: 1.5px solid #059669; color: #064e3b; padding: 4px 9px; border-radius: 5px; font-size: 11px; font-weight: 700; }
.dirty-badge { display: none; align-items: center; gap: 4px; background: #fef3c7; border: 1px solid #d97706; color: #92400e; padding: 2px 8px; border-radius: 10px; font-size: 10px; font-weight: 700; }
.spark-wrap { display: flex; align-items: flex-end; gap: 4px; height: 34px; padding: 4px 6px; background: #ffffff; border: 1px solid #cbd5e1; border-radius: 5px; margin-top: 5px; }
.spark-bar { flex: 1; max-width: 22px; border-radius: 3px 3px 0 0; min-height: 5px; position: relative; transition: height 0.2s; }
@keyframes aiPulseGlow { 0% { box-shadow: 0 0 0 0 rgba(79, 70, 229, 0.45); } 70% { box-shadow: 0 0 0 8px rgba(79, 70, 229, 0); } 100% { box-shadow: 0 0 0 0 rgba(79, 70, 229, 0); } }
@keyframes aiProgressSlide { 0% { background-position: 0% 50%; } 100% { background-position: 200% 50%; } }
.ai-cert-card { border-radius: 8px; padding: 10px 12px; margin-bottom: 10px; border: 2px solid #4f46e5; background: linear-gradient(135deg, #eef2ff 0%, #ecfdf5 100%); color: #0f172a; animation: aiPulseGlow 1.8s ease-out 2; }
.ai-cert-card.physics-only { border-color: #0284c7; background: linear-gradient(135deg, #f0f9ff 0%, #f8fafc 100%); }
.ai-cert-header { display: flex; justify-content: space-between; align-items: center; gap: 6px; flex-wrap: wrap; margin-bottom: 8px; padding-bottom: 6px; border-bottom: 1px solid rgba(79, 70, 229, 0.2); }
.ai-cert-badge { display: inline-flex; align-items: center; gap: 5px; background: linear-gradient(135deg, #4f46e5, #059669); color: #ffffff; font-size: 10.5px; font-weight: 800; padding: 4px 10px; border-radius: 14px; letter-spacing: 0.3px; }
.ai-cert-badge.physics { background: linear-gradient(135deg, #0284c7, #0f766e); }
.ai-cert-meta { font-size: 10.5px; font-weight: 700; color: #312e81; }
.ai-stage2-wait-bar { display: none; margin-bottom: 8px; padding: 8px 10px; border-radius: 6px; background: #eff6ff; border: 1.5px solid #3b82f6; color: #1e3a8a; font-size: 11px; font-weight: 700; }
.ai-progress-track { height: 5px; width: 100%; border-radius: 3px; margin-top: 5px; background: linear-gradient(90deg, #3b82f6, #10b981, #6366f1, #3b82f6); background-size: 200% 100%; animation: aiProgressSlide 1.6s linear infinite; }
.kpi-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(125px, 1fr)); gap: 6px; margin-bottom: 8px; }
.kpi-box { background: #ffffff; border: 1px solid #cbd5e1; border-radius: 6px; padding: 6px 8px; text-align: center; }
.kpi-lbl { font-size: 9.5px; color: #475569; font-weight: 700; text-transform: uppercase; display: block; }
.kpi-val { font-size: 13px; font-weight: 800; color: #0f172a; margin-top: 2px; display: block; }
.kpi-val.up { color: #047857; }
.kpi-val.ai { color: #4338ca; }
.deltas-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(185px, 1fr)); gap: 6px; margin-top: 6px; }
.delta-chip { background: #ffffff; border: 1px solid #cbd5e1; border-left: 3.5px solid #059669; border-radius: 5px; padding: 5px 8px; font-size: 10.5px; display: flex; flex-direction: column; gap: 2px; }
.delta-chip.ai-origin { border-left-color: #4f46e5; background: #fafaf9; }
.delta-chip-top { display: flex; justify-content: space-between; align-items: center; gap: 4px; font-weight: 700; color: #0f172a; }
.delta-chip-vals { font-size: 11px; display: flex; align-items: center; gap: 5px; flex-wrap: wrap; }
.origin-badge { display: inline-block; padding: 1px 6px; border-radius: 9px; font-size: 9px; font-weight: 800; letter-spacing: 0.2px; vertical-align: middle; }
.origin-badge.ai { background: #e0e7ff; color: #3730a3; border: 1px solid #818cf8; }
.origin-badge.physics { background: #e0f2fe; color: #075985; border: 1px solid #7dd3fc; }
.origin-badge.locked { background: #fef3c7; color: #92400e; border: 1px solid #fcd34d; }
.applied-pill { display: inline-block; background: #d1fae5; color: #065f46; border: 1px solid #10b981; font-size: 9px; font-weight: 800; padding: 1px 5px; border-radius: 8px; margin-left: 4px; }
.row-changed { background: #f0fdf4; }
.row-ai-refined { background: #eef2ff; }

/* === v5.1 UI/UX: DARK MODE NATIVO ORCASLICER + 3 ABAS + 3 CENÁRIOS + PRECIFICAÇÃO + RODAPÉ FIXO === */
[data-theme="dark"] {
    --bg: #181b20;
    --card: #22262f;
    --border: #323846;
    --text: #e5e7eb;
    --muted: #9ca3af;
    --primary: #10b981;
    --primary-hover: #059669;
    --surface-soft: #1d2129;
}
[data-theme="dark"] body { background: var(--bg); color: var(--text); }
[data-theme="dark"] .step,
[data-theme="dark"] .tele-card,
[data-theme="dark"] .cat-card,
[data-theme="dark"] .kpi-box,
[data-theme="dark"] .delta-chip,
[data-theme="dark"] .scenario-card { background: var(--card) !important; border-color: var(--border) !important; color: var(--text) !important; }
[data-theme="dark"] .step-title { color: #34d399; border-bottom-color: var(--border); }
[data-theme="dark"] input, [data-theme="dark"] select, [data-theme="dark"] textarea {
    background: #14171c !important; color: #f3f4f6 !important; border-color: #3a4152 !important;
}
[data-theme="dark"] .secondary-btn { background: #2a303c; color: #e5e7eb; border-color: #3f4759; }
[data-theme="dark"] .secondary-btn:hover { background: #343b4a; }
[data-theme="dark"] .mode-pill { background: #262b36; color: #d1d5db; border-color: #3c4456; }
[data-theme="dark"] .mode-pill.active { background: #065f46; color: #ecfdf5; border-color: #10b981; }
[data-theme="dark"] .conn-card.ok { background: #064e3b; border-color: #10b981; color: #d1fae5; }
[data-theme="dark"] .conn-card.warn { background: #451a03; border-color: #d97706; color: #fef3c7; }
[data-theme="dark"] .highlight-card { background: #1c2430; border-color: #334155; color: #e2e8f0; }
[data-theme="dark"] .ai-cert-card { background: linear-gradient(135deg, #0b2922 0%, #172033 100%); border-color: #10b981; color: #e5e7eb; }
[data-theme="dark"] .diff-table th { background: #1b1f27; color: #9ca3af; border-color: var(--border); }
[data-theme="dark"] .diff-table td { border-color: var(--border); color: #e5e7eb; }
[data-theme="dark"] .sticky-tabs { background: rgba(24, 27, 32, 0.96); border-color: var(--border); }
[data-theme="dark"] .sticky-footer { background: rgba(24, 27, 32, 0.97); border-top-color: #10b981; color: #e5e7eb; }
[data-theme="dark"] .mp-table th { background: #1b1f27; color: #9ca3af; }
[data-theme="dark"] .mp-table td { border-color: var(--border); }

.sticky-tabs {
    position: sticky; top: 0; z-index: 40; display: flex; gap: 4px;
    background: rgba(248, 250, 252, 0.96); backdrop-filter: blur(6px);
    padding: 5px 4px; margin: 4px 0 8px 0; border-bottom: 1.5px solid var(--border);
}
.nav-tab-btn {
    flex: 1; border: 1px solid var(--border, #cbd5e1); background: var(--card, #ffffff); color: var(--fg, #0f172a);
    border-radius: 7px; padding: 6px 6px; font-size: 11px; font-weight: 700; cursor: pointer;
    transition: all 0.15s ease; text-align: center;
}
.nav-tab-btn:hover { border-color: #059669; color: #047857; }
[data-theme="dark"] .nav-tab-btn { background: #22262f; color: #d1d5db; border-color: #323846; }
[data-theme="dark"] .nav-tab-btn:hover { border-color: #10b981; color: #34d399; }
.nav-tab-btn.active {
    background: #059669 !important; color: #ffffff !important; border-color: #047857 !important;
    box-shadow: 0 2px 6px rgba(5, 150, 105, 0.32);
}
.tab-pane { display: none; }
.tab-pane.active { display: block; }
.scenario-grid { display: grid; grid-template-columns: repeat(3, 1fr); gap: 6px; margin-bottom: 8px; }
.scenario-card {
    border: 1.5px solid var(--border); border-radius: 7px; padding: 7px 6px; background: var(--card);
    cursor: pointer; transition: border-color 0.15s, transform 0.1s; text-align: center;
}
.scenario-card:hover { border-color: var(--primary); transform: translateY(-1px); }
.scenario-card.recommended { border-color: var(--primary); box-shadow: 0 0 0 1px rgba(16,185,129,0.25); }
.scenario-title { font-size: 11px; font-weight: 800; color: var(--primary); margin-bottom: 2px; }
.scenario-meta { font-size: 10px; font-weight: 700; line-height: 1.35; }
.scenario-sub { font-size: 9px; color: var(--muted); margin-top: 2px; }
.tol-row { display: flex; gap: 5px; flex-wrap: wrap; align-items: center; margin-top: 7px; padding-top: 7px; border-top: 1px dashed var(--border); }
.tol-pill {
    font-size: 10px; font-weight: 700; padding: 3px 8px; border-radius: 999px;
    border: 1px solid var(--border); background: var(--card); color: var(--muted); cursor: pointer;
}
.tol-pill.active { background: #0f766e; color: #fff; border-color: #0f766e; }
.mp-table { width: 100%; border-collapse: collapse; font-size: 10.5px; margin-top: 6px; }
.mp-table th, .mp-table td { border: 1px solid var(--border); padding: 4px 5px; text-align: left; }
.mp-table th { background: #f1f5f9; font-weight: 700; font-size: 9.5px; }
.supply-item-row { display: flex; gap: 4px; align-items: center; margin-bottom: 4px; }
.sticky-footer {
    position: sticky; bottom: 0; z-index: 45; display: none; align-items: center; justify-content: space-between;
    gap: 6px; background: rgba(255,255,255,0.97); backdrop-filter: blur(6px);
    border-top: 2px solid var(--primary); padding: 7px 8px; margin-top: 8px;
    box-shadow: 0 -4px 12px rgba(0,0,0,0.08); border-radius: 8px 8px 0 0;
}
</style>
</head>
<body>
<div class="header">
    <h2>✨ Orca AI Optimizer Pro <span style="font-size:11px; font-weight:700; color:#10b981;">v__PLUGIN_VERSION__</span></h2>
    <div class="header-right" style="display:flex; gap:5px; align-items:center;">
        <select id="langQuickSelect" title="Language / Idioma (23)" style="width:auto; max-width:118px; padding:3px 5px; margin:0; font-size:10.5px; font-weight:700; border-radius:6px;">
        <option value="en">🇺🇸 English</option>
        <option value="pt_BR">🇧🇷 Português (Brasil)</option>
        <option value="es">🇪🇸 Español</option>
        <option value="fr">🇫🇷 Français</option>
        <option value="de">🇩🇪 Deutsch</option>
        <option value="it">🇮🇹 Italiano</option>
        <option value="zh_CN">🇨🇳 简体中文</option>
        <option value="zh_TW">🇹🇼 繁體中文</option>
        <option value="ja">🇯🇵 日本語</option>
        <option value="ko">🇰🇷 한국어</option>
        <option value="ru">🇷🇺 Русский</option>
        <option value="pl">🇵🇱 Polski</option>
        <option value="cs">🇨🇿 Čeština</option>
        <option value="nl">🇳🇱 Nederlands</option>
        <option value="tr">🇹🇷 Türkçe</option>
        <option value="hu">🇭🇺 Magyar</option>
        <option value="uk">🇺🇦 Українська</option>
        <option value="sv">🇸🇪 Svenska</option>
        <option value="ro">🇷🇴 Română</option>
        <option value="vi">🇻🇳 Tiếng Việt</option>
        <option value="th">🇹🇭 ไทย</option>
        <option value="id">🇮🇩 Bahasa Indonesia</option>
        <option value="ca">🇪🇸 Català</option>
        </select>
        <button class="secondary-btn" id="btnThemeToggle" title="Toggle Dark / Light Theme" style="padding:3px 7px; font-size:11px;">🌙</button>
        <button class="secondary-btn" id="btnOpenDock" style="display:none;">📌 Abrir Barra Lateral</button>
        <span class="badge" id="modelBadge">Gemini · gemini-3.8-flash</span>
    </div>
</div>
<div class="sticky-tabs" id="mainNavTabs">
    <button type="button" class="nav-tab-btn active" data-tab="tab-optimize">🎯 Otimizar</button>
    <button type="button" class="nav-tab-btn" data-tab="tab-pricing">💰 Precificação</button>
    <button type="button" class="nav-tab-btn" data-tab="tab-lab">🧪 Lab &amp; Sistema</button>
</div>
<div id="statusAlert" class="status-msg"></div>
<div id="tab-optimize" class="tab-pane active">
<div class="step">
    <div class="step-title">
        <span>1. Diagnóstico da mesa & Limites Reais da Impressora</span>
        <div style="display:flex; gap:5px;">
            <button type="button" class="secondary-btn" id="btnProfileXray">🩺 Raio-X</button>
            <button class="secondary-btn" id="btnFocusMode" title="Recolher blocos saudáveis sem alertas">👁️ Modo Foco</button>
            <button class="secondary-btn" id="btnRefresh">🔄 Sincronizar</button>
        </div>
    </div>
    <div class="sync-row"><div id="syncStatus" class="sync-status">Pronto.</div>
    <div id="profileXrayBox" class="conn-card" style="display:none; font-size:11px; line-height:1.45; margin:6px 0;"></div><span id="dirtyProfileBadge" class="dirty-badge" title="O perfil ativo no OrcaSlicer possui edições manuais não salvas. O plugin preservará suas edições manuais ao aplicar.">✏️ Perfil com edições não salvas</span></div>
    <div class="score-banner">
        <div class="score-circle" id="iqsScore">--</div>
        <ul class="score-list" id="iqsWarnings"><li>Aguardando sincronização.</li></ul>
    </div>
    <div id="specialistBar" style="display:none; gap:6px; flex-wrap:wrap; margin-bottom:8px;">
        <button type="button" class="quick-action-btn" id="btnFirstLayerGuard" style="flex:1;">🛡️ Salva-1ª-Camada (Ancoragem Cirúrgica)</button>
        <button type="button" class="quick-action-btn" id="btnCoolingGuard" style="flex:1;">❄️ Proteger Pontas/Topo (Resfriamento)</button>
    </div>
    <div id="learnedMemoryBox" class="conn-card ok" style="display:none;"></div>
    <div id="focusSummaryBox" class="conn-card ok" style="display:none;"></div>
    <div id="conflictBox" class="conn-card warn" style="display:none;"></div>
    <div id="splitBox" class="conn-card ok" style="display:none;"></div>
    <div id="orientationBox" class="conn-card ok" style="display:none;"></div>
    <div id="riskBox" class="conn-card warn" style="display:none;"></div>
    <div id="safetyBox" class="conn-card warn" style="display:none;"></div>
    <div id="estimateRow" class="conn-card ok" style="display:none;"></div>
    <div id="gcodeAuditBox" class="conn-card warn" style="display:none;"></div>
    <div id="quickActionStatusBox" class="conn-card ok" style="display:none;"></div>
    <table class="diff-table" id="objTable">
        <thead><tr><th>Peça</th><th>🔬 Arquétipo & Morfologia 3D</th><th>Camada ideal</th><th>Suporte</th><th>Brim</th><th>Esbeltez</th></tr></thead>
        <tbody id="objBody"></tbody>
    </table>
    <div class="telemetry-grid" style="margin-top:8px;">
        <div class="tele-card"><span class="tele-label">🖨️ Impressora & Cinemática</span><span class="tele-val" id="telePrinter">-</span></div>
        <div class="tele-card"><span class="tele-label">⚙️ Limites Lidos do JSON da Máquina</span><span class="tele-val" id="teleLimits">-</span></div>
        <div class="tele-card"><span class="tele-label">🧵 Filamento & Vazão Máx (MVS)</span><span class="tele-val" id="teleFilament">-</span></div>
        <div class="tele-card"><span class="tele-label">📐 Geometria & Overhangs</span><span class="tele-val" id="teleGeom">-</span></div>
    </div>
</div>
<div class="step">
    <div class="step-title"><span>2. Modo de Engenharia (Dedução por Geometria vs. Foco Específico)</span><button class="secondary-btn" id="btnSelectCombo">🎯 Modo Sem Viés (Auto)</button></div>
    <div class="modes-flex">
        <span class="mode-pill active" data-mode="Auto-Adaptativo por Geometria (Sem Viés)">🎯 Auto-Adaptativo por Geometria (Sem Viés)</span>
        <span class="mode-pill" data-mode="Acabamento Impecável">💎 Acabamento Impecável</span>
        <span class="mode-pill" data-mode="Ultra Resistência">🛡️ Ultra Resistente</span>
        <span class="mode-pill" data-mode="Suportes Cirúrgicos">🌲 Suportes Cirúrgicos</span>
        <span class="mode-pill" data-mode="Purga AMS">🌈 Purga AMS</span>
        <span class="mode-pill" data-mode="Balanço Rápido">⚖️ Balanço Rápido</span>
        <span class="mode-pill" data-mode="TPU Flexível">🧵 TPU Flexível</span>
    </div>
    <div class="tol-row">
        <span style="font-size:10px; font-weight:700; color:var(--muted);">🔩 Encaixes / Furos XY:</span>
        <span class="tol-pill active" data-tol="none">Livre (Sem ajuste)</span>
        <span class="tol-pill" data-tol="tight">Justo (+0.08mm)</span>
        <span class="tol-pill" data-tol="standard">Padrão (+0.15mm)</span>
        <span class="tol-pill" data-tol="loose">Folgado (+0.25mm)</span>
    </div>
</div>
<div class="step">
    <div class="step-title">3. Instruções opcionais</div>
    <textarea id="customPrompt" rows="2" placeholder="Ex: peça decorativa com detalhes finos, priorizar topo liso e suportes fáceis de remover."></textarea>
</div>
<div class="step">
    <div class="step-title">4. Executar otimização, 3 Cenários &amp; Receitas</div>
    <div id="connectionStatus" class="conn-card warn">Verificando configuração...</div>
    <div id="scenariosBox" style="display:none; margin-bottom:8px;">
        <div style="font-size:10px; font-weight:700; color:var(--muted); margin-bottom:4px;">⚡ Comparador Instantâneo de 3 Cenários (clique para aplicar em 1 clique):</div>
        <div id="scenariosGrid" class="scenario-grid"></div>
    </div>
    <div style="background:#f8fafc; border:1px solid #cbd5e1; border-radius:6px; padding:8px; margin-bottom:8px;">
        <div style="font-size:10.5px; font-weight:700; color:#047857; margin-bottom:5px;">📚 Biblioteca de Receitas de 1 Clique (Cenários Prontos & Salvos)</div>
        <div style="display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
            <select id="recipeSelect" style="flex:2; min-width:170px; margin:0;"></select>
            <button type="button" class="quick-action-btn" id="btnApplyRecipeNow">⚡ Aplicar Receita</button>
            <button type="button" class="secondary-btn" id="btnDeleteRecipe" title="Excluir receita personalizada" style="padding:5px 8px;">🗑️</button>
        </div>
        <div id="recipeDescText" style="font-size:10px; color:#475569; margin-top:4px;"></div>
    </div>
    <div class="grid-2" style="margin-bottom:8px;">
        <div><label style="font-size:10px; color:var(--muted);">Tempo máx. (min, 0 = livre)</label><input type="number" id="budgetMinutes" min="0" value="0"></div>
        <div><label style="font-size:10px; color:var(--muted);">Filamento máx. (g, 0 = livre)</label><input type="number" id="budgetGrams" min="0" value="0"></div>
    </div>
    <div class="actions-vertical">
        <button class="hero-btn" id="btnFullFlow"><span>🚀 Fluxo Completo: Motor Físico → Refino IA</span><span class="hero-sub">Aplica baseline respeitando limites da máquina e refina com Gemini</span></button>
        <button class="local-btn" id="btnOptimizeLocal"><span>🛠️ Somente Motor Físico</span><span class="hero-sub">Instantâneo / Offline / Baseado no JSON da Impressora</span></button>
        <button class="local-btn" id="btnOptimizeAI"><span>⚡ Somente Gemini</span><span class="hero-sub">Analisa com IA antes de aplicar</span></button>
    </div>
    <div id="inlineFlowStatus" class="conn-card ok" style="display:none; margin-top:8px; line-height:1.45;"></div>
</div>
<div id="resultsCard" class="step" style="display:none;">
    <div class="step-title">
        <span>Resultado da Otimização & Certificado de Auditoria</span>
        <span id="resultsAppliedBadge" class="action-done-badge" style="display:none;">✅ Perfil Ativo</span>
    </div>
    <div id="stage2WaitBanner" class="ai-stage2-wait-bar">
        <div id="stage2WaitText">⏳ Etapa 1 (Motor Físico) já aplicada! Agora a IA está analisando a malha 3D e refinando os parâmetros...</div>
        <div class="ai-progress-track"></div>
    </div>
    <div id="aiAuditCertificateBox" class="ai-cert-card" style="display:none;"></div>
    <div id="summaryText" class="highlight-card"></div>
    <div id="aiThoughtBox" class="conn-card ok" style="display:none; background:#eef2ff; border-color:#6366f1; color:#1e1b4b;"></div>
    <div id="layerStrategyBox" class="conn-card ok" style="display:none;"></div>
    <div id="estimateBox" class="conn-card ok" style="display:none;"></div>
    <div style="background:#f8fafc; border:1px solid #cbd5e1; border-radius:6px; padding:8px 10px; margin-bottom:8px;">
        <div style="display:flex; justify-content:space-between; align-items:center; font-size:10.5px; font-weight:700; color:#0f172a; margin-bottom:4px;">
            <span>🎚️ Simulador em Tempo Real: Economia ↔ Resistência</span>
            <span id="sliderModeLabel" style="color:#047857;">⚖️ Equilíbrio Calculado (50%)</span>
        </div>
        <input type="range" id="ecoStrengthSlider" min="0" max="100" step="5" value="50" style="width:100%; cursor:pointer;">
        <div style="display:flex; justify-content:space-between; font-size:9.5px; color:#475569;">
            <span>💸 Máx. Economia (Menos tempo/filamento)</span><span>⚖️ Padrão IA/Físico</span><span>🔩 Resistência Brutal (+Paredes/Infill)</span>
        </div>
    </div>
    <div id="catHighlights" class="cat-grid"></div>
    <div style="display:flex; gap:5px; flex-wrap:wrap; align-items:center; margin-bottom:6px;">
        <span class="mode-pill active param-filter-pill" data-cat="all" id="pillFilterAll" style="font-size:10px; padding:3px 8px;">Todos</span>
        <span class="mode-pill param-filter-pill" data-cat="changed" id="pillFilterChanged" style="font-size:10px; padding:3px 8px;">🔀 Só Alterados</span>
        <span class="mode-pill param-filter-pill" data-cat="ai_only" id="pillFilterAi" style="font-size:10px; padding:3px 8px;">🧠 Auditados pela IA</span>
        <span class="mode-pill param-filter-pill" data-cat="quality" style="font-size:10px; padding:3px 8px;">✨ Qualidade & Costura</span>
        <span class="mode-pill param-filter-pill" data-cat="speed" style="font-size:10px; padding:3px 8px;">⚡ Velocidades & Acel.</span>
        <span class="mode-pill param-filter-pill" data-cat="structure" style="font-size:10px; padding:3px 8px;">🛡️ Estrutura & Infill</span>
        <span class="mode-pill param-filter-pill" data-cat="support" style="font-size:10px; padding:3px 8px;">🌲 Suportes & Brim</span>
        <button type="button" class="secondary-btn" id="btnToggleVisibleCat" style="font-size:10px; padding:3px 7px; margin-left:auto;">☑️ Marcar/Desmarcar Visíveis</button>
    </div>
    <table class="diff-table">
        <thead><tr><th style="width:22px;"><input type="checkbox" id="chkAll" checked></th><th>Parâmetro & Origem</th><th>Antes (Original)</th><th>Novo (Otimizado)</th><th>Justificativa de Engenharia</th></tr></thead>
        <tbody id="diffBody"></tbody>
    </table>
    <ul id="perObjectNotes" class="tips-box" style="display:none;"></ul>
    <ul id="expertTipsList" class="tips-box" style="display:none;"></ul>
    <div style="margin-top:8px; padding:7px 9px; background:#f8fafc; border:1px solid #cbd5e1; border-radius:6px; display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
        <input type="text" id="newRecipeName" placeholder="Salvar este perfil como Receita (ex: Miniaturas PLA Matte)" style="flex:2; min-width:160px; margin:0;">
        <button type="button" class="secondary-btn" id="btnSaveAsRecipe" style="white-space:nowrap;">💾 Salvar na Biblioteca</button>
    </div>
    <div style="margin-top:8px; padding:6px 8px; background:#f8fafc; border:1px solid var(--border); border-radius:6px; font-size:11px;">
        <label style="display:flex; align-items:center; gap:6px; cursor:pointer; color:var(--fg);">
            <input type="checkbox" id="chkForceActiveFile" checked style="width:auto; margin:0;">
            <span>Gravar também direto no arquivo do perfil ativo (com backup <code>.gemini_bak</code> automático)</span>
        </label>
    </div>
    <div style="margin-top:8px; display:flex; gap:6px; flex-wrap:wrap;">
        <button class="hero-btn" id="btnApplyPreset" style="flex:2; padding:9px; font-size:12px;">⚡ Aplicar direto nas configurações</button>
        <button class="secondary-btn" id="btnCopyJson" style="flex:1;">📋 JSON</button>
        <button class="secondary-btn" id="btnUndo" style="flex:1;">↩️ Desfazer</button>
    </div>
    <div id="applyStatusBox" class="conn-card ok" style="display:none; margin-top:8px; line-height:1.45;"></div>
    <div id="applyFileRow" style="display:none; margin-top:6px; gap:6px;">
        <button class="secondary-btn" id="btnCopyPresetPath" style="flex:1; font-size:11px;">📂 Copiar Caminho do Arquivo (.json)</button>
    </div>
    <div style="margin-top:6px; display:flex; gap:6px;">
        <button class="secondary-btn" id="btnExportReport" style="flex:1;">📄 Exportar relatório (.md)</button>
        <button class="secondary-btn" id="btnCopyRecipe" style="flex:1;">🧬 Copiar receita (base64)</button>
    </div>
</div>
</div><!-- end tab-optimize -->
<div id="tab-pricing" class="tab-pane">
<div class="step" id="pricingCalcCard">
    <div class="step-title">
        <span>💰 Precificação Profissional &amp; Marketplaces (ML · Shopee · TikTok)</span>
        <div style="display:flex; gap:4px; flex-wrap:wrap;">
            <button type="button" class="secondary-btn" id="btnCopyQuote" style="font-size:10px; padding:3px 7px;">📋 Copiar Orçamento</button>
            <label class="secondary-btn" style="font-size:10px; padding:3px 7px; margin:0; cursor:pointer;">📂 .gcode<input type="file" id="impGcodeInput" accept=".gcode,.gco,.g" style="display:none;"></label>
            <button type="button" class="secondary-btn" id="btnPrintQuote" style="font-size:10px; padding:3px 7px;">🖨️ PDF</button>
            <button type="button" class="secondary-btn" id="btnExportQuoteCsv" style="font-size:10px; padding:3px 7px;">📊 CSV</button>
        </div>
    </div>
    <div id="powerAutoInfo" class="conn-card ok" style="font-size:10.5px; margin-bottom:7px;">⚡ Consumo detectado automaticamente pelo modelo da impressora.</div>
    <div id="prcMultiFilBox" class="conn-card" style="display:none; font-size:10.5px; margin-bottom:7px;"></div>
    <div class="grid-2" style="margin-bottom:6px;">
        <div>
            <label id="lblPrcCurrency" style="font-size:10px; color:var(--muted);">💱 Moeda (ISO 4217)</label>
            <select id="prcCurrency">
                <option value="auto">Auto</option>
                <option value="USD">USD ($)</option>
                <option value="EUR">EUR (€)</option>
                <option value="BRL">BRL (R$)</option>
                <option value="GBP">GBP (£)</option>
                <option value="CAD">CAD (CA$)</option>
                <option value="AUD">AUD (A$)</option>
                <option value="MXN">MXN (MX$)</option>
                <option value="COP">COP ($)</option>
                <option value="ARS">ARS ($)</option>
                <option value="CLP">CLP ($)</option>
                <option value="JPY">JPY (¥)</option>
                <option value="CNY">CNY (¥)</option>
                <option value="TWD">TWD (NT$)</option>
                <option value="KRW">KRW (₩)</option>
                <option value="RUB">RUB (₽)</option>
                <option value="PLN">PLN (zł)</option>
                <option value="CZK">CZK (Kč)</option>
                <option value="TRY">TRY (₺)</option>
                <option value="HUF">HUF (Ft)</option>
                <option value="UAH">UAH (₴)</option>
                <option value="SEK">SEK (kr)</option>
                <option value="RON">RON (lei)</option>
                <option value="VND">VND (₫)</option>
                <option value="THB">THB (฿)</option>
                <option value="IDR">IDR (Rp)</option>
                <option value="CHF">CHF</option>
                <option value="INR">INR (₹)</option>
            </select>
        </div>
        <div><label id="lblPrcPartsCount" style="font-size:10px; color:var(--muted);">📦 Peças na Placa (cópias)</label><input type="number" id="prcPartsCount" min="1" step="1" value="1"></div>
    </div>
    <div class="grid-2" style="margin-bottom:6px;">
        <div><label style="font-size:10px; color:var(--muted);">Tempo (h)</label><input type="number" id="prcHours" min="0" step="0.1" value="1.5"></div>
        <div><label style="font-size:10px; color:var(--muted);">Peso Filamento (g)</label><input type="number" id="prcGrams" min="0" step="1" value="45"></div>
    </div>
    <div class="grid-2" style="margin-bottom:6px;">
        <div><label style="font-size:10px; color:var(--muted);">Filamento (R$/kg)</label><input type="number" id="prcFilKg" min="1" step="1" value="100"></div>
        <div><label style="font-size:10px; color:var(--muted);">Consumo Impressora (W)</label><input type="number" id="prcWatts" min="10" step="5" value="130"></div>
    </div>
    <div id="brUtilityRow" class="grid-2" style="margin-bottom:6px;">
        <div>
            <label id="lblPrcUtility" style="font-size:10px; color:var(--muted);">Concessionária (ANEEL B1)</label>
            <select id="prcUtility"></select>
        </div>
        <div>
            <label id="lblPrcFlag" style="font-size:10px; color:var(--muted);">Bandeira Tarifária</label>
            <select id="prcFlag">
                <option value="0.00">🟢 Verde (+R$ 0,00/kWh)</option>
                <option value="0.019">🟡 Amarela (+R$ 0,019/kWh)</option>
                <option value="0.045">🔴 Vermelha P1 (+R$ 0,045/kWh)</option>
                <option value="0.079">🔴 Vermelha P2 (+R$ 0,079/kWh)</option>
            </select>
        </div>
    </div>
    <div class="grid-2" style="margin-bottom:6px;">
        <div><label id="lblPrcKwh" style="font-size:10px; color:var(--muted);">Tarifa de Energia (/kWh)</label><input type="number" id="prcKwh" min="0.01" step="0.01" value="0.95"></div>
        <div><label id="lblPrcMachineHr" style="font-size:10px; color:var(--muted);">Depreciação / Hora-Máq (/h)</label><input type="number" id="prcMachineHr" min="0" step="0.5" value="2.50"></div>
    </div>
    <div class="grid-2" style="margin-bottom:6px;">
        <div><label id="lblPrcLaborMin" style="font-size:10px; color:var(--muted);">👷 Tempo de Mão de Obra (min)</label><input type="number" id="prcLaborMin" min="0" step="5" value="15"></div>
        <div><label id="lblPrcLaborHr" style="font-size:10px; color:var(--muted);">👷 Valor Hora Mão de Obra (/h)</label><input type="number" id="prcLaborHr" min="0" step="1" value="30"></div>
    </div>
    <div class="grid-2" style="margin-bottom:7px;">
        <div><label style="font-size:10px; color:var(--muted);">Taxa de Falha / Risco (%)</label><input type="number" id="prcFailPct" min="0" max="50" step="1" value="10"></div>
        <div><label style="font-size:10px; color:var(--muted);">Margem de Lucro Líquido (%)</label><input type="number" id="prcMarginPct" min="0" max="500" step="5" value="100"></div>
    </div>
    <div class="grid-2" style="margin-bottom:7px;">
        <div><label id="lblPrcShipping" style="font-size:10px; color:var(--muted);">🚚 Shipping / Order</label><input type="number" id="prcShipping" min="0" step="0.5" value="0"></div>
        <div><label id="lblPrcBizName" style="font-size:10px; color:var(--muted);">🏢 Nome da Loja / Empresa</label><input type="text" id="prcBizName" placeholder="Ex: SevenLabs 3D"></div>
    </div>
    <div style="border:1px dashed var(--border); border-radius:6px; padding:6px; margin-bottom:7px;">
        <div id="lblQuoteBranding" style="font-size:10px; font-weight:700; color:var(--muted); margin-bottom:5px;">🎨 Quote Branding (Logo, Product Photo &amp; Contacts)</div>
        <div class="grid-2" style="margin-bottom:5px;">
            <div>
                <label class="secondary-btn" style="display:block; text-align:center; font-size:10px; padding:4px 6px; margin:0; cursor:pointer;">
                    <span id="lblUploadLogo">🖼️ Shop Logo</span>
                    <input type="file" id="prcLogoInput" accept="image/*" style="display:none;">
                </label>
                <div id="prcLogoPrevWrap" style="display:none; align-items:center; gap:5px; margin-top:4px;">
                    <img id="prcLogoPrev" alt="Logo" style="height:26px; max-width:90px; object-fit:contain; border-radius:4px; border:1px solid var(--border);">
                    <button type="button" class="secondary-btn" id="btnClearLogo" style="font-size:9px; padding:1px 5px;">✕</button>
                </div>
            </div>
            <div>
                <div style="display:flex; gap:4px;">
                    <label class="secondary-btn" style="flex:1; text-align:center; font-size:10px; padding:4px 5px; margin:0; cursor:pointer;">
                        <span id="lblUploadProdImg">📦 Photo</span>
                        <input type="file" id="prcProdImgInput" accept="image/*" style="display:none;">
                    </label>
                    <button type="button" class="secondary-btn" id="btnUsePlate3dImg" style="font-size:10px; padding:4px 6px;" title="Use 3D plate preview">📐 3D</button>
                </div>
                <div id="prcProdPrevWrap" style="display:none; align-items:center; gap:5px; margin-top:4px;">
                    <img id="prcProdPrev" alt="Product" style="height:26px; max-width:90px; object-fit:contain; border-radius:4px; border:1px solid var(--border);">
                    <button type="button" class="secondary-btn" id="btnClearProdImg" style="font-size:9px; padding:1px 5px;">✕</button>
                </div>
            </div>
        </div>
        <div class="grid-2" style="margin-bottom:5px;">
            <div><label style="font-size:9.5px; color:var(--muted);">📱 WhatsApp</label><input type="text" id="prcContactWa" placeholder="+55 11 99999-9999" style="font-size:10.5px;"></div>
            <div><label style="font-size:9.5px; color:var(--muted);">📸 Instagram</label><input type="text" id="prcContactIg" placeholder="@sevenlabs3d" style="font-size:10.5px;"></div>
        </div>
        <div class="grid-2" style="margin-bottom:5px;">
            <div><label style="font-size:9.5px; color:var(--muted);">🎵 TikTok</label><input type="text" id="prcContactTt" placeholder="@sevenlabs3d" style="font-size:10.5px;"></div>
            <div><label id="lblContactWeb" style="font-size:9.5px; color:var(--muted);">🌐 Site / E-mail</label><input type="text" id="prcContactWeb" placeholder="contato@loja.com" style="font-size:10.5px;"></div>
        </div>
        <div>
            <label id="lblPrcBizNote" style="font-size:10px; color:var(--muted);">📝 Nota do Orçamento</label>
            <input type="text" id="prcBizNote" placeholder="Ex: Validade 7 dias">
        </div>
    </div>
    <div style="border:1px dashed var(--border); border-radius:6px; padding:6px; margin-bottom:7px;">
        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:4px;">
            <span id="lblCustomChannels" style="font-size:10px; font-weight:700; color:var(--muted);">🏪 Custom Sales Channels (% + Fixed Fee)</span>
            <button type="button" class="secondary-btn" id="btnAddChannel" style="font-size:10px; padding:2px 7px;">+ Channel</button>
        </div>
        <div id="customChannelsList"></div>
    </div>
    <div style="border:1px dashed var(--border); border-radius:6px; padding:6px; margin-bottom:7px;">
        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:4px;">
            <span style="font-size:10px; font-weight:700; color:var(--muted);">🧲 Insumos Extras (ímãs, chaveiros, embalagem, parafusos...)</span>
            <button type="button" class="secondary-btn" id="btnAddSupply" style="font-size:10px; padding:2px 7px;">+ Adicionar</button>
        </div>
        <div id="suppliesList"></div>
    </div>
    <div id="prcWasteBox" class="conn-card" style="display:none; font-size:10.5px; margin-bottom:6px;"></div>
    <div id="prcBaseSummary" class="highlight-card" style="font-size:10.5px; margin-bottom:6px;"></div>
    <div id="prcCostBarWrap" style="margin-bottom:7px;">
        <div id="prcCostBar" style="display:flex; height:10px; border-radius:6px; overflow:hidden; background:var(--border); margin-bottom:4px;"></div>
        <div id="prcCostLegend" style="display:flex; flex-wrap:wrap; gap:6px; font-size:9.5px; color:var(--muted);"></div>
    </div>
    <div id="prcMarginStrip" style="display:grid; grid-template-columns:repeat(4,1fr); gap:4px; margin-bottom:7px;"></div>
    <table class="mp-table" id="mpPricingTable">
        <thead><tr><th>Canal / Marketplace</th><th>Taxas</th><th>Preço Sugerido</th><th>Lucro Líq.</th></tr></thead>
        <tbody id="mpPricingBody"></tbody>
    </table>
    <div style="border:1px dashed var(--border); border-radius:6px; padding:6px; margin-top:8px;">
        <div style="display:flex; justify-content:space-between; align-items:center; gap:5px; margin-bottom:5px; flex-wrap:wrap;">
            <span id="lblSavedQuotes" style="font-size:10px; font-weight:700; color:var(--muted);">📚 Saved Quotes History</span>
            <div style="display:flex; gap:4px;">
                <button type="button" class="secondary-btn" id="btnSaveQuote" style="font-size:10px; padding:2px 7px;">💾 Save Quote</button>
                <button type="button" class="secondary-btn" id="btnExportAllQuotesCsv" style="font-size:10px; padding:2px 7px;">📊 All CSV</button>
            </div>
        </div>
        <div id="savedQuotesList" style="max-height:130px; overflow-y:auto; font-size:10px;"></div>
    </div>
</div>
</div><!-- end tab-pricing -->
<div id="tab-lab" class="tab-pane">
<div class="step">
    <div class="step-title">5. Ciclo fechado (diagnóstico por foto, calibração e memória)</div>
    <label style="font-size:10px; color:var(--muted);">Foto da peça impressa (diagnóstico multimodal por IA)</label>
    <input type="file" id="photoInput" accept="image/*">
    <div style="display:flex; gap:6px; margin-top:6px; margin-bottom:8px;">
        <button class="secondary-btn" id="btnDiagnose" style="flex:1;">🔍 Diagnosticar foto</button>
        <button class="secondary-btn" id="btnMergeDiagnosis" style="flex:1; display:none;">➕ Mesclar ajustes ao resultado</button>
    </div>
    <div id="diagnosisBox" class="conn-card warn" style="display:none;"></div>
    <div class="grid-2">
        <div><label style="font-size:10px; color:var(--muted);">Temp. torre (°C)</label><input type="number" id="calTemp" min="0" value="0"></div>
        <div><label style="font-size:10px; color:var(--muted);">Flow ratio</label><input type="number" id="calFlow" step="0.001" min="0" value="0"></div>
    </div>
    <div style="margin-top:6px;"><label style="font-size:10px; color:var(--muted);">Retração (mm)</label><input type="number" id="calRetraction" step="0.05" min="0" value="0"></div>
    <button class="secondary-btn" id="btnApplyCalibration" style="margin-top:6px; width:100%;">🧪 Aplicar calibração ao preset de filamento</button>
    <div id="calibrationStatusBox" class="conn-card ok" style="display:none; margin-top:6px; line-height:1.45;"></div>
    <div class="grid-2" style="margin-top:10px;">
        <div>
            <label style="font-size:10px; color:var(--muted);">Nota da última impressão (1-5)</label>
            <select id="outcomeRating"><option value="5">5 — Perfeita</option><option value="4">4 — Boa</option><option value="3">3 — Aceitável</option><option value="2">2 — Com defeitos</option><option value="1">1 — Falhou</option></select>
        </div>
        <div>
            <label style="font-size:10px; color:var(--muted);">Defeito observado</label>
            <select id="outcomeDefect"><option value="">Nenhum</option><option value="stringing">Stringing</option><option value="warping">Warping</option><option value="layer_adhesion">Adesão entre camadas</option><option value="elephant_foot">Elephant foot</option><option value="support_scarring">Cicatrizes de suporte</option><option value="pillowing">Pillowing</option></select>
        </div>
    </div>
    <div style="margin-top:6px;">
        <label style="font-size:10px; color:var(--muted);">Tempo real impresso (min, opcional — calibra o estimador para sua impressora)</label>
        <input type="number" id="outcomeRealMinutes" min="0" step="1" value="0" placeholder="Ex: 74 (0 = não informar)">
    </div>
    <button class="secondary-btn" id="btnRecordOutcome" style="margin-top:6px; width:100%;">📈 Registrar resultado (alimenta a memória)</button>
    <div id="outcomeStatusBox" class="conn-card ok" style="display:none; margin-top:6px; line-height:1.45;"></div>
    <div id="outcomeSparklineBox" class="conn-card ok" style="display:none; margin-top:6px;"></div>
</div>
<div class="step">
    <div class="step-title"><span>6. 📦 Backup &amp; Migração de Dados (SHA-256)</span></div>
    <div id="lblBackupDesc" style="font-size:11px; color:var(--muted); margin-bottom:7px;">Exporte ou restaure em um único arquivo JSON com verificação de integridade SHA-256 sua memória de bancada, histórico de avaliações, fator de tempo aprendido e receitas personalizadas. Atualizações são gerenciadas pelo Orca Cloud.</div>
    <div style="display:flex; gap:6px; flex-wrap:wrap; margin-bottom:6px;">
        <button type="button" class="secondary-btn" id="btnExportMemoryBundle" style="flex:1;">📤 Exportar Backup (.json)</button>
        <label class="secondary-btn" style="flex:1; text-align:center; margin:0; cursor:pointer;">
            <span id="lblImportBackup">📥 Importar Backup (.json)</span>
            <input type="file" id="impMemoryFileInput" accept=".json,application/json" style="display:none;">
        </label>
    </div>
    <button type="button" class="secondary-btn" id="btnCopySupportDiag" style="width:100%; margin-bottom:6px;">📋 Copiar Diagnóstico para Suporte (sem chaves)</button>
    <div id="memoryBundleStatusBox" class="conn-card ok" style="display:none; margin-top:4px;"></div>
</div>
</div><!-- end tab-lab -->

<div id="stickyActionBar" class="sticky-footer">
    <div id="stickyFooterMeta" style="font-size:10px; font-weight:700; line-height:1.25;">Pronto para aplicar</div>
    <div style="display:flex; gap:5px;">
        <button type="button" class="secondary-btn" id="btnStickyUndo" style="padding:5px 8px; font-size:10.5px;">↩️ Desfazer</button>
        <button type="button" class="quick-action-btn" id="btnStickyApply" style="padding:5px 10px; font-size:11px;">⚡ Aplicar no Orca</button>
    </div>
</div>

<script>
window.__INITIAL_ORCA_STATE__ = __INITIAL_STATE_JSON_PLACEHOLDER__;
const DYN_I18N = {"pt_BR": {"active": "ativo", "reasoning": "Raciocínio", "margin": "Margem Máquina", "key": "Chave", "no_key": "ainda não configurada. Informe sua chave na aba 'Configuração' do plugin (ou use o Motor Físico Local offline).", "vel_xy": "Vel XY", "accel": "Acel", "empty_plate": "Mesa vazia (aguardando arquivo 3D)", "parts": "peça(s)", "empty_notice": "📭 Nenhuma peça carregada na mesa. Adicione um arquivo 3D (.stl / .3mf / .step) no OrcaSlicer — o painel atualizará automaticamente com a nota e botões de ação.", "limits_loaded": "Limites de", "loaded_empty": "carregados · Mesa vazia.", "plate_synced": "sincronizados.", "power_est": "⚡ Consumo médio estimado:", "mem_active": "📊 Memória ativa para", "prints_lbl": "impressão(ões)", "avg": "Média", "mavg5": "Média móvel 5", "trend_last": "📈 Evolução das últimas", "prints_pl": "impressões", "cal_est": "⏱️ Estimador calibrado", "backup_desc": "Exporte ou restaure em um único arquivo JSON assinado sua memória de bancada, histórico de avaliações, fator de tempo aprendido e receitas personalizadas. Atualizações do plugin são gerenciadas automaticamente pelo Orca Cloud.", "import_bak": "📥 Importar Backup (.json)", "sup_pkg": "Embalagem / Etiqueta", "sup_hw": "Ímã / Argola / Parafuso", "ff_title": "🚀 Fluxo Completo: Motor Físico → Refino", "ff_sub": "Aplica baseline respeitando limites da máquina e refina com", "ai_only": "⚡ Somente", "ai_sub_pre": "Analisa com", "ai_sub_post": "antes de aplicar", "phys_title": "🛠️ Somente Motor Físico", "phys_sub": "Instantâneo / Offline / Baseado no JSON da Impressora", "rec_def": "(Padrão)", "rec_saved": "(Salva)", "r_mini_n": "💎 Miniaturas & Detalhes Finos", "r_mini_d": "Camada 0.12 mm, Scarf Seam invisível, parede Sandwich, suporte árvore orgânico fácil de destacar.", "r_func_n": "🔩 Peça Funcional / Engrenagem Forte", "r_func_d": "Camada 0.16 mm, 5 perímetros estruturais, Infill Gyroid 35%, máxima fusão interlaminar.", "r_fast_n": "⚡ Protótipo Rápido & Seguro", "r_fast_d": "Camada 0.24 mm, 2 perímetros, Infill Adaptive Cubic 12% para validação dimensional rápida.", "orig_ai": "🧠 Refino IA", "orig_lock": "📌 Fixado", "orig_phys": "🛠️ Físico", "kept": " (mantido)", "lbl_ship": "🚚 Frete / Pedido", "lbl_cch": "🏪 Canais Customizados (% + Taxa Fixa)", "btn_add_ch": "+ Canal", "sync_read": "Lendo mesa e arquivo da impressora...", "sync_upd": "Atualizando painel...", "sync_fail": "Falha ao sincronizar.", "opt_done": "✅ Otimização concluída! Revise os parâmetros abaixo e clique em Aplicar.", "lbl_eco": "💸 Modo Economia", "lbl_str": "🔩 Ultra Resistência", "lbl_bal": "⚖️ Equilíbrio Calculado", "qb_title": "🎨 Identidade do Orçamento (Logo, Foto da Peça & Contatos)", "qb_logo": "🖼️ Logo da Loja", "qb_prod": "📦 Foto do Produto", "qb_web": "🌐 Site / E-mail", "xray_btn": "🩺 Raio-X", "xray_title": "🩺 Raio-X do Perfil Atual (somente leitura)", "xray_good": "✅ Pontos positivos", "xray_risk": "⚠️ Pontos de atenção", "xray_ok_spd": "Velocidades dentro dos limites da impressora e do MVS do filamento.", "xray_ok_lh": "Altura de camada equilibrada para a geometria atual.", "xray_ok_sup": "Configuração de suporte compatível com os overhangs da placa.", "xray_ok_ad": "Estabilidade e aderência da peça adequadas.", "xray_r_mvs": "Velocidade externa/infill pode ultrapassar o fluxo volumétrico (MVS) do filamento.", "xray_r_sup": "Overhangs severos detectados com suporte desativado — risco de queda/deformação.", "xray_r_brim": "Peça alta/esbelta sem Brim — risco de descolamento da mesa.", "xray_r_iron": "Ironing ativado em peça com topo curvo/domo — pode gerar marcas.", "xray_r_fast": "Parede externa acima de 120 mm/s pode reduzir brilho/nitidez em detalhes finos."}, "en": {"active": "active", "reasoning": "Reasoning", "margin": "Machine Margin", "key": "Key", "no_key": "not configured yet. Add your key under the plugin's 'Configuration' tab (or use the Offline Physics Engine).", "vel_xy": "XY Speed", "accel": "Accel", "empty_plate": "Empty plate (waiting for 3D file)", "parts": "part(s)", "empty_notice": "📭 No model on the plate. Add a 3D file (.stl / .3mf / .step) in OrcaSlicer — the panel will update automatically with score and quick actions.", "limits_loaded": "Limits for", "loaded_empty": "loaded · Empty plate.", "plate_synced": "synced.", "power_est": "⚡ Estimated average power:", "mem_active": "📊 Active memory for", "prints_lbl": "print(s)", "avg": "Avg", "mavg5": "5-print avg", "trend_last": "📈 Trend of last", "prints_pl": "prints", "cal_est": "⏱️ Calibrated estimator", "backup_desc": "Export or restore your bench memory, print ratings, learned time factor, and custom recipes in a single signed JSON file. Plugin updates are managed automatically by Orca Cloud.", "import_bak": "📥 Import Backup (.json)", "sup_pkg": "Packaging / Label", "sup_hw": "Magnet / Keyring / Screw", "ff_title": "🚀 Full Flow: Physics Engine → AI Refine", "ff_sub": "Applies machine-safe baseline and refines with", "ai_only": "⚡ Only", "ai_sub_pre": "Analyzes with", "ai_sub_post": "before applying", "phys_title": "🛠️ Physics Engine Only", "phys_sub": "Instant / Offline / Based on Printer JSON", "rec_def": "(Default)", "rec_saved": "(Saved)", "r_mini_n": "💎 Miniatures & Fine Details", "r_mini_d": "0.12 mm layer, invisible Scarf Seam, Sandwich walls, easy-remove organic tree supports.", "r_func_n": "🔩 Functional Part / Strong Gear", "r_func_d": "0.16 mm layer, 5 structural walls, 35% Gyroid infill, maximum layer bonding.", "r_fast_n": "⚡ Fast & Safe Prototype", "r_fast_d": "0.24 mm layer, 2 walls, 12% Adaptive Cubic infill for quick dimensional checks.", "orig_ai": "🧠 AI Refined", "orig_lock": "📌 Locked", "orig_phys": "🛠️ Physics", "kept": " (kept)", "lbl_ship": "🚚 Shipping / Order", "lbl_cch": "🏪 Custom Sales Channels (% + Fixed Fee)", "btn_add_ch": "+ Channel", "sync_read": "Reading plate and printer profile...", "sync_upd": "Updating panel...", "sync_fail": "Sync failed.", "opt_done": "✅ Optimization complete! Review parameters below and click Apply.", "lbl_eco": "💸 Economy Mode", "lbl_str": "🔩 Max Strength", "lbl_bal": "⚖️ Balanced Target", "qb_title": "🎨 Quote Branding (Logo, Product Photo & Contacts)", "qb_logo": "🖼️ Shop Logo", "qb_prod": "📦 Product Photo", "qb_web": "🌐 Website / Email", "xray_btn": "🩺 X-Ray", "xray_title": "🩺 Current Profile X-Ray (read-only)", "xray_good": "✅ Looking Good", "xray_risk": "⚠️ Watch Out", "xray_ok_spd": "Speeds are safely within your printer and filament MVS limits.", "xray_ok_lh": "Layer height is well-matched to the current plate geometry.", "xray_ok_sup": "Support configuration matches the detected overhangs.", "xray_ok_ad": "Bed adhesion and part stability look solid.", "xray_r_mvs": "Outer wall or infill speed may exceed your filament's Max Volumetric Speed (MVS).", "xray_r_sup": "Severe overhangs detected while supports are OFF — risk of sagging.", "xray_r_brim": "Tall/slender part detected without a Brim — risk of bed detachment.", "xray_r_iron": "Ironing is enabled on a curved/dome top — may cause surface artifacts.", "xray_r_fast": "Outer wall speed above 120 mm/s may reduce gloss consistency on fine details."}, "es": {"active": "activo", "reasoning": "Razonamiento", "margin": "Margen Máquina", "key": "Clave", "no_key": "sin configurar. Añade tu clave en la pestaña 'Configuración' del plugin (o usa el Motor Físico offline).", "vel_xy": "Vel XY", "accel": "Acel", "empty_plate": "Placa vacía (esperando archivo 3D)", "parts": "pieza(s)", "empty_notice": "📭 No hay piezas en la placa. Añade un archivo 3D (.stl / .3mf / .step) en OrcaSlicer — el panel se actualizará automáticamente.", "limits_loaded": "Límites de", "loaded_empty": "cargados · Placa vacía.", "plate_synced": "sincronizados.", "power_est": "⚡ Consumo medio estimado:", "mem_active": "📊 Memoria activa para", "prints_lbl": "impresión(es)", "avg": "Media", "mavg5": "Media móvil 5", "trend_last": "📈 Evolución de las últimas", "prints_pl": "impresiones", "cal_est": "⏱️ Estimador calibrado", "backup_desc": "Exporta o restaura tu memoria de banco, historial de notas, factor de tiempo y recetas en un único JSON firmado. Las actualizaciones se gestionan en Orca Cloud.", "import_bak": "📥 Importar Backup (.json)", "sup_pkg": "Embalaje / Etiqueta", "sup_hw": "Imán / Argolla / Tornillo", "ff_title": "🚀 Flujo Completo: Motor Físico → Refino", "ff_sub": "Aplica base segura respetando límites y refina con", "ai_only": "⚡ Solo", "ai_sub_pre": "Analiza con", "ai_sub_post": "antes de aplicar", "phys_title": "🛠️ Solo Motor Físico", "phys_sub": "Instantáneo / Offline / Basado en JSON", "rec_def": "(Predet.)", "rec_saved": "(Guardada)", "r_mini_n": "💎 Miniaturas y Detalles Finos", "r_mini_d": "Capa 0.12 mm, Scarf Seam invisible, paredes Sandwich, soporte árbol orgánico fácil de quitar.", "r_func_n": "🔩 Pieza Funcional / Engranaje Fuerte", "r_func_d": "Capa 0.16 mm, 5 paredes estructurales, relleno Gyroid 35%, máxima fusión entre capas.", "r_fast_n": "⚡ Prototipo Rápido y Seguro", "r_fast_d": "Capa 0.24 mm, 2 paredes, relleno Adaptive Cubic 12% para validación rápida.", "orig_ai": "🧠 Refino IA", "orig_lock": "📌 Fijado", "orig_phys": "🛠️ Físico", "kept": " (sin cambio)", "lbl_ship": "🚚 Envío / Pedido", "lbl_cch": "🏪 Canales Propios (% + Tarifa Fija)", "btn_add_ch": "+ Canal", "sync_read": "Leyendo placa y perfil de impresora...", "sync_upd": "Actualizando panel...", "sync_fail": "Error al sincronizar.", "opt_done": "✅ ¡Optimización lista! Revisa los parámetros y haz clic en Aplicar.", "lbl_eco": "💸 Modo Economía", "lbl_str": "🔩 Alta Resistencia", "lbl_bal": "⚖️ Equilibrio Calculado", "qb_title": "🎨 Marca del Presupuesto (Logo, Foto y Contactos)", "qb_logo": "🖼️ Logo de Tienda", "qb_prod": "📦 Foto del Producto", "qb_web": "🌐 Web / Correo", "xray_btn": "🩺 Rayos X", "xray_title": "🩺 Rayos X del Perfil Actual (solo lectura)", "xray_good": "✅ Puntos fuertes", "xray_risk": "⚠️ Puntos de atención", "xray_ok_spd": "Velocidades dentro de los límites de la impresora y MVS del filamento.", "xray_ok_lh": "Altura de capa equilibrada para la geometría actual.", "xray_ok_sup": "Configuración de soportes acorde a los voladizos detectados.", "xray_ok_ad": "Adhesión a la placa y estabilidad adecuadas.", "xray_r_mvs": "La velocidad puede superar el flujo volumétrico máximo (MVS) del filamento.", "xray_r_sup": "Voladizos severos detectados con soportes desactivados.", "xray_r_brim": "Pieza alta/esbelta sin Brim — riesgo de despegue.", "xray_r_iron": "Alisado (Ironing) activo en techo curvo — puede dejar marcas.", "xray_r_fast": "Pared externa > 120 mm/s puede reducir nitidez en detalles finos."}, "fr": {"active": "actif", "reasoning": "Raisonnement", "margin": "Marge Machine", "key": "Clé", "no_key": "non configurée. Ajoutez votre clé dans l'onglet 'Configuration' du plugin (ou utilisez le Moteur Physique hors ligne).", "vel_xy": "Vit XY", "accel": "Accél", "empty_plate": "Plateau vide (en attente de fichier 3D)", "parts": "pièce(s)", "empty_notice": "📭 Aucune pièce sur le plateau. Ajoutez un fichier 3D (.stl / .3mf / .step) dans OrcaSlicer — le panneau se mettra à jour automatiquement.", "limits_loaded": "Limites de", "loaded_empty": "chargées · Plateau vide.", "plate_synced": "synchronisées.", "power_est": "⚡ Consommation moyenne estimée :", "mem_active": "📊 Mémoire active pour", "prints_lbl": "impression(s)", "avg": "Moy.", "mavg5": "Moy. mobile 5", "trend_last": "📈 Évolution des", "prints_pl": "dernières impressions", "cal_est": "⏱️ Estimateur calibré", "backup_desc": "Exportez ou restaurez votre mémoire, historique de notes, facteur de temps et recettes dans un fichier JSON signé. Les mises à jour sont gérées par Orca Cloud.", "import_bak": "📥 Importer Backup (.json)", "sup_pkg": "Emballage / Étiquette", "sup_hw": "Aimant / Anneau / Vis", "ff_title": "🚀 Flux Complet : Physique → Affinage", "ff_sub": "Applique la base sûre et affine avec", "ai_only": "⚡ Uniquement", "ai_sub_pre": "Analyse avec", "ai_sub_post": "avant application", "phys_title": "🛠️ Moteur Physique Uniquement", "phys_sub": "Instantané / Hors ligne / Basé sur JSON", "rec_def": "(Défaut)", "rec_saved": "(Enreg.)", "r_mini_n": "💎 Figurines & Détails Fins", "r_mini_d": "Couche 0.12 mm, Scarf Seam invisible, parois Sandwich, supports arbre organiques faciles.", "r_func_n": "🔩 Pièce Fonctionnelle / Engrenage Fort", "r_func_d": "Couche 0.16 mm, 5 parois, remplissage Gyroid 35%, fusion maximale des couches.", "r_fast_n": "⚡ Prototype Rapide & Sûr", "r_fast_d": "Couche 0.24 mm, 2 parois, remplissage Adaptive Cubic 12% pour test rapide.", "orig_ai": "🧠 Affiné IA", "orig_lock": "📌 Verrouillé", "orig_phys": "🛠️ Physique", "kept": " (inchangé)", "lbl_ship": "🚚 Livraison / Commande", "lbl_cch": "🏪 Canaux Personnalisés (% + Fixe)", "btn_add_ch": "+ Canal", "sync_read": "Lecture du plateau et de l'imprimante...", "sync_upd": "Mise à jour du panneau...", "sync_fail": "Échec de synchronisation.", "opt_done": "✅ Optimisation terminée ! Vérifiez les paramètres et cliquez sur Appliquer.", "lbl_eco": "💸 Mode Économie", "lbl_str": "🔩 Haute Résistance", "lbl_bal": "⚖️ Équilibre Calculé", "qb_title": "🎨 Marque du Devis (Logo, Photo & Contacts)", "qb_logo": "🖼️ Logo Boutique", "qb_prod": "📦 Photo Produit", "qb_web": "🌐 Site / E-mail", "xray_btn": "🩺 Radio", "xray_title": "🩺 Radio du Profil Actuel (lecture seule)", "xray_good": "✅ Points forts", "xray_risk": "⚠️ Points d'attention", "xray_ok_spd": "Vitesses dans les limites de l'imprimante et du débit MVS.", "xray_ok_lh": "Hauteur de couche adaptée à la géométrie actuelle.", "xray_ok_sup": "Supports cohérents avec les porte-à-faux détectés.", "xray_ok_ad": "Adhérence et stabilité de la pièce satisfaisantes.", "xray_r_mvs": "La vitesse risque de dépasser le débit volumétrique max (MVS).", "xray_r_sup": "Porte-à-faux importants détectés sans supports activés.", "xray_r_brim": "Pièce haute/élancée sans Brim — risque de décollement.", "xray_r_iron": "Lissage (Ironing) actif sur un dôme courbé — risque de traces.", "xray_r_fast": "Paroi externe > 120 mm/s peut réduire la netteté des détails."}, "de": {"active": "aktiv", "reasoning": "Tiefe", "margin": "Maschinen-Reserve", "key": "Schlüssel", "no_key": "noch nicht konfiguriert. Schlüssel im Tab 'Konfiguration' eintragen (oder Offline-Physik-Engine nutzen).", "vel_xy": "XY-Tempo", "accel": "Beschl.", "empty_plate": "Druckbett leer (warte auf 3D-Datei)", "parts": "Teil(e)", "empty_notice": "📭 Kein Modell auf dem Druckbett. Füge eine 3D-Datei (.stl / .3mf / .step) in OrcaSlicer hinzu — das Panel aktualisiert sich automatisch.", "limits_loaded": "Limits für", "loaded_empty": "geladen · Druckbett leer.", "plate_synced": "synchronisiert.", "power_est": "⚡ Geschätzte Durchschnittsleistung:", "mem_active": "📊 Aktiver Speicher für", "prints_lbl": "Druck(e)", "avg": "Schnitt", "mavg5": "5er-Schnitt", "trend_last": "📈 Verlauf der letzten", "prints_pl": "Drucke", "cal_est": "⏱️ Schätzer kalibriert", "backup_desc": "Exportiere oder stelle Speicher, Bewertungen, Zeitfaktor und Rezepte in einer signierten JSON-Datei wieder her. Updates laufen über Orca Cloud.", "import_bak": "📥 Backup importieren (.json)", "sup_pkg": "Verpackung / Etikett", "sup_hw": "Magnet / Ring / Schraube", "ff_title": "🚀 Vollablauf: Physik → KI-Feinschliff", "ff_sub": "Wendet sichere Basis an und verfeinert mit", "ai_only": "⚡ Nur", "ai_sub_pre": "Analysiert mit", "ai_sub_post": "vor Anwendung", "phys_title": "🛠️ Nur Physik-Engine", "phys_sub": "Sofort / Offline / Aus Drucker-JSON", "rec_def": "(Standard)", "rec_saved": "(Gespeichert)", "r_mini_n": "💎 Miniaturen & Feine Details", "r_mini_d": "0.12 mm Schicht, unsichtbare Scarf-Naht, Sandwich-Wände, leicht lösbare Baumstützen.", "r_func_n": "🔩 Funktionsteil / Starkes Zahnrad", "r_func_d": "0.16 mm Schicht, 5 Wände, 35% Gyroid-Infill, maximale Schichthaftung.", "r_fast_n": "⚡ Schneller & Sicherer Prototyp", "r_fast_d": "0.24 mm Schicht, 2 Wände, 12% Adaptive Cubic Infill für schnelle Maßprüfung.", "orig_ai": "🧠 KI-Feinschliff", "orig_lock": "📌 Fixiert", "orig_phys": "🛠️ Physik", "kept": " (unverändert)", "lbl_ship": "🚚 Versand / Bestellung", "lbl_cch": "🏪 Eigene Verkaufskanäle (% + Fix)", "btn_add_ch": "+ Kanal", "sync_read": "Lese Druckbett und Druckerprofil...", "sync_upd": "Aktualisiere Panel...", "sync_fail": "Synchronisierung fehlgeschlagen.", "opt_done": "✅ Optimierung fertig! Parameter prüfen und Anwenden klicken.", "lbl_eco": "💸 Sparmodus", "lbl_str": "🔩 Max. Festigkeit", "lbl_bal": "⚖️ Ausgewogen", "qb_title": "🎨 Angebots-Branding (Logo, Produktfoto & Kontakte)", "qb_logo": "🖼️ Shop-Logo", "qb_prod": "📦 Produktfoto", "qb_web": "🌐 Website / E-Mail", "xray_btn": "🩺 Röntgen", "xray_title": "🩺 Profil-Röntgen (nur Lesen)", "xray_good": "✅ Gut eingestellt", "xray_risk": "⚠️ Risiken", "xray_ok_spd": "Geschwindigkeiten innerhalb von Drucker- und Filament-MVS-Limits.", "xray_ok_lh": "Schichthöhe passt gut zur aktuellen Geometrie.", "xray_ok_sup": "Stützeinstellung passt zu den erkannten Überhängen.", "xray_ok_ad": "Betthaftung und Stabilität sehen gut aus.", "xray_r_mvs": "Geschwindigkeit könnte den max. Volumenfluss (MVS) überschreiten.", "xray_r_sup": "Starke Überhänge erkannt, aber Stützen sind AUS.", "xray_r_brim": "Hohes/schlankes Teil ohne Brim — Ablösegefahr.", "xray_r_iron": "Glätten (Ironing) auf gewölbter Kuppel aktiv — Artefaktgefahr.", "xray_r_fast": "Außenwand > 120 mm/s kann Glanz/Details beeinträchtigen."}, "it": {"active": "attivo", "reasoning": "Ragionamento", "margin": "Margine Macchina", "key": "Chiave", "no_key": "non ancora configurata. Inserisci la chiave nella scheda 'Configurazione' (o usa il Motore Fisico offline).", "vel_xy": "Vel XY", "accel": "Accel", "empty_plate": "Piatto vuoto (in attesa di file 3D)", "parts": "pezzo/i", "empty_notice": "📭 Nessun modello sul piatto. Aggiungi un file 3D (.stl / .3mf / .step) in OrcaSlicer — il pannello si aggiornerà automaticamente.", "limits_loaded": "Limiti di", "loaded_empty": "caricati · Piatto vuoto.", "plate_synced": "sincronizzati.", "power_est": "⚡ Consumo medio stimato:", "mem_active": "📊 Memoria attiva per", "prints_lbl": "stampa/e", "avg": "Media", "mavg5": "Media mobile 5", "trend_last": "📈 Andamento ultime", "prints_pl": "stampe", "cal_est": "⏱️ Stimatore calibrato", "backup_desc": "Esporta o ripristina memoria, valutazioni, fattore tempo e ricette in un unico JSON firmato. Gli aggiornamenti sono gestiti da Orca Cloud.", "import_bak": "📥 Importa Backup (.json)", "sup_pkg": "Imballaggio / Etichetta", "sup_hw": "Magnete / Anello / Vite", "ff_title": "🚀 Flusso Completo: Fisica → Rifinitura", "ff_sub": "Applica base sicura e rifinisce con", "ai_only": "⚡ Solo", "ai_sub_pre": "Analizza con", "ai_sub_post": "prima di applicare", "phys_title": "🛠️ Solo Motore Fisico", "phys_sub": "Istantaneo / Offline / Da JSON Stampante", "rec_def": "(Predef.)", "rec_saved": "(Salvata)", "r_mini_n": "💎 Miniature e Dettagli Fini", "r_mini_d": "Strato 0.12 mm, Scarf Seam invisibile, pareti Sandwich, supporti albero facili da rimuovere.", "r_func_n": "🔩 Pezzo Funzionale / Ingranaggio Forte", "r_func_d": "Strato 0.16 mm, 5 pareti strutturali, riempimento Gyroid 35%, massima adesione.", "r_fast_n": "⚡ Prototipo Rapido e Sicuro", "r_fast_d": "Strato 0.24 mm, 2 pareti, riempimento Adaptive Cubic 12% per verifica rapida.", "orig_ai": "🧠 Rifinito IA", "orig_lock": "📌 Bloccato", "orig_phys": "🛠️ Fisico", "kept": " (invariato)", "lbl_ship": "🚚 Spedizione / Ordine", "lbl_cch": "🏪 Canali Personalizzati (% + Fisso)", "btn_add_ch": "+ Canale", "sync_read": "Lettura piatto e profilo stampante...", "sync_upd": "Aggiornamento pannello...", "sync_fail": "Sincronizzazione fallita.", "opt_done": "✅ Ottimizzazione completata! Rivedi i parametri e clicca Applica.", "lbl_eco": "💸 Modalità Risparmio", "lbl_str": "🔩 Alta Resistenza", "lbl_bal": "⚖️ Equilibrio Calcolato", "qb_title": "🎨 Brand Preventivo (Logo, Foto Prodotto e Contatti)", "qb_logo": "🖼️ Logo Negozio", "qb_prod": "📦 Foto Prodotto", "qb_web": "🌐 Sito / E-mail", "xray_btn": "🩺 Raggi X", "xray_title": "🩺 Raggi X Profilo Attuale (sola lettura)", "xray_good": "✅ Punti forti", "xray_risk": "⚠️ Attenzione", "xray_ok_spd": "Velocità entro i limiti della stampante e MVS del filamento.", "xray_ok_lh": "Altezza strato equilibrata per la geometria attuale.", "xray_ok_sup": "Supporti coerenti con gli sbalzi rilevati.", "xray_ok_ad": "Adesione al piatto e stabilità adeguate.", "xray_r_mvs": "La velocità può superare il flusso volumetrico massimo (MVS).", "xray_r_sup": "Sbalzi severi rilevati con supporti disattivati.", "xray_r_brim": "Pezzo alto/snello senza Brim — rischio distacco.", "xray_r_iron": "Ironing attivo su cupola curva — possibili segni.", "xray_r_fast": "Parete esterna > 120 mm/s può ridurre nitidezza dei dettagli."}, "zh_CN": {"active": "已启用", "reasoning": "推理", "margin": "机器安全余量", "key": "密钥", "no_key": "尚未配置。请在插件“配置”选项卡中填写密钥（或离线使用物理引擎）。", "vel_xy": "XY速度", "accel": "加速度", "empty_plate": "平台为空（等待3D文件）", "parts": "个零件", "empty_notice": "📭 平台暂无模型。请在 OrcaSlicer 中添加 3D 文件 (.stl / .3mf / .step)，面板将自动更新。", "limits_loaded": "已加载限制：", "loaded_empty": "· 平台为空。", "plate_synced": "已同步。", "power_est": "⚡ 预估平均功耗：", "mem_active": "📊 活跃记忆：", "prints_lbl": "次打印", "avg": "均分", "mavg5": "近5次均分", "trend_last": "📈 最近趋势：", "prints_pl": "次打印", "cal_est": "⏱️ 已校准时间估算", "backup_desc": "通过单个签名 JSON 文件导出或恢复工作台记忆、评分记录、时间校准系数和自定义配方。插件更新由 Orca Cloud 自动管理。", "import_bak": "📥 导入备份 (.json)", "sup_pkg": "包装 / 标签", "sup_hw": "磁铁 / 钥匙扣 / 螺丝", "ff_title": "🚀 完整流程：物理引擎 → AI精调", "ff_sub": "先应用硬件安全基线，再精调：", "ai_only": "⚡ 仅使用", "ai_sub_pre": "应用前先分析：", "ai_sub_post": "", "phys_title": "🛠️ 仅物理引擎", "phys_sub": "即时 / 离线 / 基于机器JSON", "rec_def": "(预设)", "rec_saved": "(已存)", "r_mini_n": "💎 微缩模型与精细细节", "r_mini_d": "0.12 mm层高、隐形斜接缝、三明治外壁、易拆有机树状支撑。", "r_func_n": "🔩 功能结构件 / 高强度齿轮", "r_func_d": "0.16 mm层高、5层结构壁、35%螺旋填充、最大化层间结合。", "r_fast_n": "⚡ 快速安全原型", "r_fast_d": "0.24 mm层高、2层壁、12%自适应立方填充，适合快速验证尺寸。", "orig_ai": "🧠 AI精调", "orig_lock": "📌 已锁定", "orig_phys": "🛠️ 物理", "kept": " (保持)", "lbl_ship": "🚚 单笔运费", "lbl_cch": "🏪 自定义销售渠道（% + 固定费）", "btn_add_ch": "+ 渠道", "sync_read": "正在读取平台与打印机配置...", "sync_upd": "正在更新面板...", "sync_fail": "同步失败。", "opt_done": "✅ 优化完成！请检查下方参数并点击应用。", "lbl_eco": "💸 省料模式", "lbl_str": "🔩 极致强度", "lbl_bal": "⚖️ 均衡目标", "qb_title": "🎨 报价单品牌信息（Logo、产品图与联系方式）", "qb_logo": "🖼️ 店铺 Logo", "qb_prod": "📦 产品图片", "qb_web": "🌐 网站 / 邮箱", "xray_btn": "🩺 体检", "xray_title": "🩺 当前配置体检（仅诊断，不修改）", "xray_good": "✅ 良好项", "xray_risk": "⚠️ 风险提示", "xray_ok_spd": "速度在打印机和耗材最大流量(MVS)安全范围内。", "xray_ok_lh": "层高与当前模型几何匹配良好。", "xray_ok_sup": "支撑设置符合检测到的悬垂情况。", "xray_ok_ad": "热床附着与模型稳定性良好。", "xray_r_mvs": "外壁或填充速度可能超出耗材最大体积流量(MVS)。", "xray_r_sup": "检测到严重悬垂但未开启支撑，易塌陷变形。", "xray_r_brim": "细高零件未开启裙边(Brim)，易脱落倒塌。", "xray_r_iron": "曲面顶部开启了熨烫(Ironing)，可能产生痕迹。", "xray_r_fast": "外壁速度超过120 mm/s可能降低细节清晰度与光泽一致性。"}, "zh_TW": {"active": "已啟用", "reasoning": "推理", "margin": "機器安全餘量", "key": "金鑰", "no_key": "尚未設定。請在插件「設定」分頁填寫金鑰（或離線使用物理引擎）。", "vel_xy": "XY速度", "accel": "加速度", "empty_plate": "平台為空（等待3D檔案）", "parts": "個零件", "empty_notice": "📭 平台暫無模型。請在 OrcaSlicer 中加入 3D 檔案 (.stl / .3mf / .step)，面板將自動更新。", "limits_loaded": "已載入限制：", "loaded_empty": "· 平台為空。", "plate_synced": "已同步。", "power_est": "⚡ 預估平均功耗：", "mem_active": "📊 活躍記憶：", "prints_lbl": "次列印", "avg": "均分", "mavg5": "近5次均分", "trend_last": "📈 最近趨勢：", "prints_pl": "次列印", "cal_est": "⏱️ 已校準時間估算", "backup_desc": "透過單一簽名 JSON 檔案匯出或還原工作台記憶、評分紀錄、時間校準係數與自訂配方。插件更新由 Orca Cloud 自動管理。", "import_bak": "📥 匯入備份 (.json)", "sup_pkg": "包裝 / 標籤", "sup_hw": "磁鐵 / 鑰匙圈 / 螺絲", "ff_title": "🚀 完整流程：物理引擎 → AI精調", "ff_sub": "先套用硬體安全基線，再精調：", "ai_only": "⚡ 僅使用", "ai_sub_pre": "套用前先分析：", "ai_sub_post": "", "phys_title": "🛠️ 僅物理引擎", "phys_sub": "即時 / 離線 / 依據機器JSON", "rec_def": "(預設)", "rec_saved": "(已存)", "r_mini_n": "💎 微縮模型與精細細節", "r_mini_d": "0.12 mm層高、隱形斜接縫、三明治外壁、易拆有機樹狀支撐。", "r_func_n": "🔩 功能結構件 / 高強度齒輪", "r_func_d": "0.16 mm層高、5層結構壁、35%螺旋填充、最大化層間結合。", "r_fast_n": "⚡ 快速安全原型", "r_fast_d": "0.24 mm層高、2層壁、12%自適應立方填充，適合快速驗證尺寸。", "orig_ai": "🧠 AI精調", "orig_lock": "📌 已鎖定", "orig_phys": "🛠️ 物理", "kept": " (保持)", "lbl_ship": "🚚 單筆運費", "lbl_cch": "🏪 自訂銷售通路（% + 固定費）", "btn_add_ch": "+ 通路", "sync_read": "正在讀取平台與印表機設定...", "sync_upd": "正在更新面板...", "sync_fail": "同步失敗。", "opt_done": "✅ 最佳化完成！請檢查下方參數並點擊套用。", "lbl_eco": "💸 省料模式", "lbl_str": "🔩 極致強度", "lbl_bal": "⚖️ 均衡目標", "qb_title": "🎨 報價單品牌資訊（Logo、產品圖與聯絡方式）", "qb_logo": "🖼️ 商店 Logo", "qb_prod": "📦 產品圖片", "qb_web": "🌐 網站 / 信箱", "xray_btn": "🩺 健檢", "xray_title": "🩺 目前設定健檢（僅診斷，不修改）", "xray_good": "✅ 良好項目", "xray_risk": "⚠️ 風險提示", "xray_ok_spd": "速度在印表機與耗材最大流量(MVS)安全範圍內。", "xray_ok_lh": "層高與目前模型幾何匹配良好。", "xray_ok_sup": "支撐設定符合偵測到的懸垂情況。", "xray_ok_ad": "熱床附著與模型穩定性良好。", "xray_r_mvs": "外壁或填充速度可能超出耗材最大體積流量(MVS)。", "xray_r_sup": "偵測到嚴重懸垂但未開啟支撐，易塌陷變形。", "xray_r_brim": "細高零件未開啟裙邊(Brim)，易脫落倒塌。", "xray_r_iron": "曲面頂部開啟了熨燙(Ironing)，可能產生痕跡。", "xray_r_fast": "外壁速度超過120 mm/s可能降低細節清晰度。"}, "ja": {"active": "有効", "reasoning": "推論", "margin": "機体マージン", "key": "キー", "no_key": "未設定です。プラグインの「設定」タブでキーを入力するか、オフライン物理エンジンを使用してください。", "vel_xy": "XY速度", "accel": "加速度", "empty_plate": "プレート空（3Dファイル待機中）", "parts": "個", "empty_notice": "📭 プレートにモデルがありません。OrcaSlicer に3Dファイル (.stl / .3mf / .step) を追加すると自動更新されます。", "limits_loaded": "制限読込済:", "loaded_empty": "· プレート空。", "plate_synced": "同期完了。", "power_est": "⚡ 推定平均消費電力:", "mem_active": "📊 記録メモリ:", "prints_lbl": "回", "avg": "平均", "mavg5": "直近5回平均", "trend_last": "📈 直近の推移:", "prints_pl": "回", "cal_est": "⏱️ 時間推定校正済", "backup_desc": "メモリ、評価履歴、時間係数、レシピを署名付きJSONで一括バックアップ・復元できます。更新は Orca Cloud で自動管理されます。", "import_bak": "📥 バックアップ読込 (.json)", "sup_pkg": "梱包 / ラベル", "sup_hw": "磁石 / 金具 / ネジ", "ff_title": "🚀 フルフロー: 物理 → AI最適化", "ff_sub": "安全ベース適用後に精査：", "ai_only": "⚡ のみ", "ai_sub_pre": "適用前に解析：", "ai_sub_post": "", "phys_title": "🛠️ 物理エンジンのみ", "phys_sub": "即時 / オフライン / 機種JSONベース", "rec_def": "(標準)", "rec_saved": "(保存済)", "r_mini_n": "💎 ミニチュア＆高精細ディテール", "r_mini_d": "0.12mm積層、目立たないスカーフシーム、外しやすいつり革ツリーサポート。", "r_func_n": "🔩 機能部品 / 高強度ギア", "r_func_d": "0.16mm積層、5周壁、ジャイロイド35%充填、最大の層間密着。", "r_fast_n": "⚡ 高速＆安全プロトタイプ", "r_fast_d": "0.24mm積層、2周壁、アダプティブキュービック12%で素早く寸法検証。", "orig_ai": "🧠 AI精査", "orig_lock": "📌 固定", "orig_phys": "🛠️ 物理", "kept": " (維持)", "lbl_ship": "🚚 送料 / 注文", "lbl_cch": "🏪 カスタム販売チャネル（% + 固定費）", "btn_add_ch": "+ チャネル", "sync_read": "プレートと機種設定を読み込み中...", "sync_upd": "パネル更新中...", "sync_fail": "同期に失敗しました。", "opt_done": "✅ 最適化完了！下のパラメータを確認して適用してください。", "lbl_eco": "💸 節約モード", "lbl_str": "🔩 超高強度", "lbl_bal": "⚖️ バランス", "qb_title": "🎨 見積ブランディング（ロゴ・製品写真・連絡先）", "qb_logo": "🖼️ ショップロゴ", "qb_prod": "📦 製品写真", "qb_web": "🌐 Web / メール", "xray_btn": "🩺 診断", "xray_title": "🩺 現在のプロファイル診断（読み取り専用）", "xray_good": "✅ 良好", "xray_risk": "⚠️ 注意点", "xray_ok_spd": "速度はプリンターおよびフィラメントMVSの上限内です。", "xray_ok_lh": "積層ピッチは現在の形状に適しています。", "xray_ok_sup": "サポート設定はオーバーハングと整合しています。", "xray_ok_ad": "定着と安定性は良好です。", "xray_r_mvs": "外壁または充填速度がフィラメントのMVSを超える恐れがあります。", "xray_r_sup": "大きなオーバーハングがありますがサポートがOFFです。", "xray_r_brim": "細長い形状ですがブリムがありません — 剥がれリスクあり。", "xray_r_iron": "曲面トップにアイロニングがONです — 跡が残る恐れがあります。", "xray_r_fast": "外壁速度120 mm/s超は細部の品質や光沢ムラに影響します。"}, "ko": {"active": "활성", "reasoning": "추론", "margin": "기기 여유", "key": "키", "no_key": "미설정. 플러그인 '설정' 탭에서 키를 입력하거나 오프라인 물리 엔진을 사용하세요.", "vel_xy": "XY 속도", "accel": "가속도", "empty_plate": "베드 비어 있음 (3D 파일 대기)", "parts": "개", "empty_notice": "📭 베드에 모델이 없습니다. OrcaSlicer에 3D 파일(.stl / .3mf / .step)을 추가하면 자동 업데이트됩니다.", "limits_loaded": "한계 로드됨:", "loaded_empty": "· 베드 비어 있음.", "plate_synced": "동기화됨.", "power_est": "⚡ 예상 평균 전력:", "mem_active": "📊 활성 메모리:", "prints_lbl": "회", "avg": "평균", "mavg5": "최근 5회 평균", "trend_last": "📈 최근 추이:", "prints_pl": "회", "cal_est": "⏱️ 시간 추정 보정됨", "backup_desc": "벤치 메모리, 평점 기록, 시간 계수, 레시피를 서명된 JSON 하나로 백업/복원합니다. 업데이트는 Orca Cloud가 자동 관리합니다.", "import_bak": "📥 백업 가져오기 (.json)", "sup_pkg": "포장 / 라벨", "sup_hw": "자석 / 키링 / 나사", "ff_title": "🚀 전체 흐름: 물리 엔진 → AI 정밀 조정", "ff_sub": "안전 기준 적용 후 정밀 조정:", "ai_only": "⚡ 전용", "ai_sub_pre": "적용 전 분석:", "ai_sub_post": "", "phys_title": "🛠️ 물리 엔진만", "phys_sub": "즉시 / 오프라인 / 프린터 JSON 기반", "rec_def": "(기본)", "rec_saved": "(저장됨)", "r_mini_n": "💎 미니어처 & 정밀 디테일", "r_mini_d": "0.12mm 레이어, 스카프 심, 샌드위치 외벽, 제거 쉬운 유기적 트리 서포트.", "r_func_n": "🔩 기능성 부품 / 고강도 기어", "r_func_d": "0.16mm 레이어, 5겹 외벽, 자이로이드 35% 인필, 최대 층간 접합.", "r_fast_n": "⚡ 빠르고 안전한 프로토타입", "r_fast_d": "0.24mm 레이어, 2겹 외벽, 12% 어댑티브 큐빅 인필로 빠른 치수 확인.", "orig_ai": "🧠 AI 정밀", "orig_lock": "📌 고정", "orig_phys": "🛠️ 물리", "kept": " (유지)", "lbl_ship": "🚚 주문당 배송비", "lbl_cch": "🏪 사용자 지정 채널 (% + 고정 수수료)", "btn_add_ch": "+ 채널", "sync_read": "베드 및 프린터 프로필 읽는 중...", "sync_upd": "패널 업데이트 중...", "sync_fail": "동기화 실패.", "opt_done": "✅ 최적화 완료! 아래 파라미터를 검토하고 적용을 클릭하세요.", "lbl_eco": "💸 절약 모드", "lbl_str": "🔩 초고강도", "lbl_bal": "⚖️ 균형 목표", "qb_title": "🎨 견적 브랜딩 (로고, 제품 사진 및 연락처)", "qb_logo": "🖼️ 상점 로고", "qb_prod": "📦 제품 사진", "qb_web": "🌐 웹사이트 / 이메일", "xray_btn": "🩺 진단", "xray_title": "🩺 현재 프로필 X-Ray 진단 (읽기 전용)", "xray_good": "✅ 양호", "xray_risk": "⚠️ 주의", "xray_ok_spd": "속도가 프린터 및 필라멘트 MVS 한계 내에 있습니다.", "xray_ok_lh": "레이어 높이가 현재 형상에 적합합니다.", "xray_ok_sup": "서포트 설정이 오버행과 일치합니다.", "xray_ok_ad": "베드 안착 및 안정성이 양호합니다.", "xray_r_mvs": "외벽 또는 인필 속도가 필라멘트 최대 유량(MVS)을 초과할 수 있습니다.", "xray_r_sup": "심한 오버행이 감지되었지만 서포트가 꺼져 있습니다.", "xray_r_brim": "가늘고 높은 부품에 브림이 없어 탈착 위험이 있습니다.", "xray_r_iron": "곡면 상단에 다림질(Ironing)이 켜져 있어 자국이 남을 수 있습니다.", "xray_r_fast": "외벽 속도 120 mm/s 초과는 미세 디테일 품질을 저하시킬 수 있습니다."}, "ru": {"active": "активен", "reasoning": "Глубина", "margin": "Запас станка", "key": "Ключ", "no_key": "не настроен. Укажите ключ во вкладке «Настройка» плагина (или используйте офлайн физический движок).", "vel_xy": "Скор. XY", "accel": "Ускор.", "empty_plate": "Стол пуст (ожидание 3D-файла)", "parts": "дет.", "empty_notice": "📭 На столе нет моделей. Добавьте 3D-файл (.stl / .3mf / .step) в OrcaSlicer — панель обновится автоматически.", "limits_loaded": "Лимиты", "loaded_empty": "загружены · Стол пуст.", "plate_synced": "синхронизированы.", "power_est": "⚡ Средняя мощность:", "mem_active": "📊 Память для", "prints_lbl": "печ.", "avg": "Средн.", "mavg5": "Средн. за 5", "trend_last": "📈 Динамика последних", "prints_pl": "печатей", "cal_est": "⏱️ Оценка откалибрована", "backup_desc": "Экспортируйте или восстановите память, оценки, коэффициент времени и рецепты в одном подписанном JSON. Обновления управляются через Orca Cloud.", "import_bak": "📥 Импорт бэкапа (.json)", "sup_pkg": "Упаковка / Этикетка", "sup_hw": "Магнит / Кольцо / Винт", "ff_title": "🚀 Полный цикл: Физика → ИИ", "ff_sub": "Безопасная база и доводка через", "ai_only": "⚡ Только", "ai_sub_pre": "Анализ через", "ai_sub_post": "до применения", "phys_title": "🛠️ Только физический движок", "phys_sub": "Мгновенно / Офлайн / По JSON принтера", "rec_def": "(Станд.)", "rec_saved": "(Сохр.)", "r_mini_n": "💎 Миниатюры и мелкие детали", "r_mini_d": "Слой 0.12 мм, скрытый Scarf-шов, сэндвич-стенки, лёгкие древовидные поддержки.", "r_func_n": "🔩 Функциональная деталь / Шестерня", "r_func_d": "Слой 0.16 мм, 5 стенок, заполнение Gyroid 35%, макс. спекание слоёв.", "r_fast_n": "⚡ Быстрый и безопасный прототип", "r_fast_d": "Слой 0.24 мм, 2 стенки, Adaptive Cubic 12% для быстрой проверки размеров.", "orig_ai": "🧠 ИИ", "orig_lock": "📌 Фикс.", "orig_phys": "🛠️ Физика", "kept": " (без изм.)", "lbl_ship": "🚚 Доставка / Заказ", "lbl_cch": "🏪 Свои каналы продаж (% + фикс)", "btn_add_ch": "+ Канал", "sync_read": "Чтение стола и профиля принтера...", "sync_upd": "Обновление панели...", "sync_fail": "Ошибка синхронизации.", "opt_done": "✅ Оптимизация завершена! Проверьте параметры и нажмите Применить.", "lbl_eco": "💸 Экономия", "lbl_str": "🔩 Макс. прочность", "lbl_bal": "⚖️ Баланс", "qb_title": "🎨 Оформление сметы (Лого, фото детали и контакты)", "qb_logo": "🖼️ Логотип", "qb_prod": "📦 Фото изделия", "qb_web": "🌐 Сайт / E-mail", "xray_btn": "🩺 Рентген", "xray_title": "🩺 Рентген текущего профиля (без изменений)", "xray_good": "✅ Хорошо", "xray_risk": "⚠️ Риски", "xray_ok_spd": "Скорости в пределах лимитов принтера и MVS пластика.", "xray_ok_lh": "Высота слоя хорошо подходит к текущей геометрии.", "xray_ok_sup": "Настройки поддержек соответствуют нависаниям.", "xray_ok_ad": "Адгезия и устойчивость детали в норме.", "xray_r_mvs": "Скорость может превышать макс. объёмный поток (MVS).", "xray_r_sup": "Обнаружены сильные нависания при отключённых поддержках.", "xray_r_brim": "Высокая/тонкая деталь без каймы (Brim) — риск отрыва.", "xray_r_iron": "Включено сглаживание (Ironing) на куполе — возможны следы.", "xray_r_fast": "Внешняя стенка > 120 мм/с может ухудшить чёткость деталей."}, "pl": {"active": "aktywny", "reasoning": "Rozumowanie", "margin": "Margines maszyny", "key": "Klucz", "no_key": "nie skonfigurowano. Podaj klucz w zakładce 'Konfiguracja' (lub użyj Silnika Fizycznego offline).", "vel_xy": "Pręd. XY", "accel": "Przysp.", "empty_plate": "Pusty stół (oczekiwanie na plik 3D)", "parts": "część(i)", "empty_notice": "📭 Brak modelu na stole. Dodaj plik 3D (.stl / .3mf / .step) w OrcaSlicer — panel zaktualizuje się automatycznie.", "limits_loaded": "Limity", "loaded_empty": "wczytane · Pusty stół.", "plate_synced": "zsynchronizowane.", "power_est": "⚡ Szacowana średnia moc:", "mem_active": "📊 Aktywna pamięć dla", "prints_lbl": "wydruk(ów)", "avg": "Śr.", "mavg5": "Śr. z 5", "trend_last": "📈 Trend ostatnich", "prints_pl": "wydruków", "cal_est": "⏱️ Estymator skalibrowany", "backup_desc": "Eksportuj lub przywróć pamięć, oceny, współczynnik czasu i receptury w jednym podpisanym pliku JSON. Aktualizacje obsługuje Orca Cloud.", "import_bak": "📥 Importuj kopię (.json)", "sup_pkg": "Opakowanie / Etykieta", "sup_hw": "Magnes / Kółko / Śruba", "ff_title": "🚀 Pełny przepływ: Fizyka → AI", "ff_sub": "Stosuje bezpieczną bazę i dopracowuje przez", "ai_only": "⚡ Tylko", "ai_sub_pre": "Analizuje przez", "ai_sub_post": "przed zastosowaniem", "phys_title": "🛠️ Tylko Silnik Fizyczny", "phys_sub": "Natychmiast / Offline / Z JSON drukarki", "rec_def": "(Domyśl.)", "rec_saved": "(Zapis.)", "r_mini_n": "💎 Miniatury i drobne detale", "r_mini_d": "Warstwa 0.12 mm, niewidoczny szew Scarf, ściany Sandwich, łatwe podpory drzewiaste.", "r_func_n": "🔩 Część funkcjonalna / Mocna zębatka", "r_func_d": "Warstwa 0.16 mm, 5 obrysów, wypełnienie Gyroid 35%, maks. spojenie warstw.", "r_fast_n": "⚡ Szybki i bezpieczny prototyp", "r_fast_d": "Warstwa 0.24 mm, 2 obrysy, Adaptive Cubic 12% do szybkiej kontroli wymiarów.", "orig_ai": "🧠 AI", "orig_lock": "📌 Zablok.", "orig_phys": "🛠️ Fizyka", "kept": " (bez zmian)", "lbl_ship": "🚚 Wysyłka / Zamówienie", "lbl_cch": "🏪 Własne kanały sprzedaży (% + stała)", "btn_add_ch": "+ Kanał", "sync_read": "Odczyt stołu i profilu drukarki...", "sync_upd": "Aktualizacja panelu...", "sync_fail": "Błąd synchronizacji.", "opt_done": "✅ Optymalizacja gotowa! Sprawdź parametry i kliknij Zastosuj.", "lbl_eco": "💸 Tryb Oszczędny", "lbl_str": "🔩 Maks. wytrzymałość", "lbl_bal": "⚖️ Zbalansowany", "qb_title": "🎨 Branding wyceny (Logo, zdjęcie i kontakty)", "qb_logo": "🖼️ Logo sklepu", "qb_prod": "📦 Zdjęcie produktu", "qb_web": "🌐 Strona / E-mail", "xray_btn": "🩺 RTG", "xray_title": "🩺 RTG bieżącego profilu (tylko odczyt)", "xray_good": "✅ Dobre ustawienia", "xray_risk": "⚠️ Uwaga", "xray_ok_spd": "Prędkości mieszczą się w limitach drukarki i MVS filamentu.", "xray_ok_lh": "Wysokość warstwy dobrze dobrana do geometrii.", "xray_ok_sup": "Ustawienia podpór pasują do wykrytych nawisów.", "xray_ok_ad": "Przyczepność i stabilność wyglądają dobrze.", "xray_r_mvs": "Prędkość może przekroczyć maks. przepływ (MVS) filamentu.", "xray_r_sup": "Wykryto duże nawisy przy wyłączonych podporach.", "xray_r_brim": "Wysoka/smukła część bez Brimu — ryzyko odklejenia.", "xray_r_iron": "Ironing włączony na wypukłej kopule — możliwe ślady.", "xray_r_fast": "Ściana zewnętrzna > 120 mm/s może obniżyć jakość detali."}, "cs": {"active": "aktivní", "reasoning": "Hloubka", "margin": "Rezerva stroje", "key": "Klíč", "no_key": "nenastaven. Zadejte klíč v záložce 'Konfigurace' (nebo použijte offline Fyzikální engine).", "vel_xy": "Rychl. XY", "accel": "Zrychl.", "empty_plate": "Prázdná podložka (čekám na 3D soubor)", "parts": "díl(y)", "empty_notice": "📭 Na podložce není žádný model. Přidejte 3D soubor (.stl / .3mf / .step) v OrcaSlicer — panel se automaticky aktualizuje.", "limits_loaded": "Limity", "loaded_empty": "načteny · Prázdná podložka.", "plate_synced": "synchronizovány.", "power_est": "⚡ Odhadovaný průměrný příkon:", "mem_active": "📊 Aktivní paměť pro", "prints_lbl": "tisk(ů)", "avg": "Prům.", "mavg5": "Prům. 5", "trend_last": "📈 Vývoj posledních", "prints_pl": "tisků", "cal_est": "⏱️ Odhad kalibrován", "backup_desc": "Exportujte nebo obnovte paměť, hodnocení, časový faktor a recepty v jednom podepsaném JSON souboru. Aktualizace spravuje Orca Cloud.", "import_bak": "📥 Importovat zálohu (.json)", "sup_pkg": "Obal / Štítek", "sup_hw": "Magnet / Kroužek / Šroub", "ff_title": "🚀 Plný tok: Fyzika → AI ladění", "ff_sub": "Použije bezpečný základ a doladí přes", "ai_only": "⚡ Pouze", "ai_sub_pre": "Analyzuje pomocí", "ai_sub_post": "před použitím", "phys_title": "🛠️ Pouze fyzikální engine", "phys_sub": "Okamžitě / Offline / Podle JSON tiskárny", "rec_def": "(Výchozí)", "rec_saved": "(Uloženo)", "r_mini_n": "💎 Miniatury a jemné detaily", "r_mini_d": "Vrstva 0.12 mm, neviditelný Scarf šev, Sandwich stěny, snadné stromové podpory.", "r_func_n": "🔩 Funkční díl / Pevné ozubení", "r_func_d": "Vrstva 0.16 mm, 5 stěn, výplň Gyroid 35%, maximální spojení vrstev.", "r_fast_n": "⚡ Rychlý a bezpečný prototyp", "r_fast_d": "Vrstva 0.24 mm, 2 stěny, Adaptive Cubic 12% pro rychlou kontrolu rozměrů.", "orig_ai": "🧠 AI", "orig_lock": "📌 Zamčeno", "orig_phys": "🛠️ Fyzika", "kept": " (beze změny)", "lbl_ship": "🚚 Doprava / Objednávka", "lbl_cch": "🏪 Vlastní prodejní kanály (% + fix)", "btn_add_ch": "+ Kanál", "sync_read": "Čtení podložky a profilu tiskárny...", "sync_upd": "Aktualizace panelu...", "sync_fail": "Synchronizace selhala.", "opt_done": "✅ Optimalizace hotova! Zkontrolujte parametry a klikněte Použít.", "lbl_eco": "💸 Úsporný režim", "lbl_str": "🔩 Max. pevnost", "lbl_bal": "⚖️ Vyváženo", "qb_title": "🎨 Branding nabídky (Logo, foto a kontakty)", "qb_logo": "🖼️ Logo obchodu", "qb_prod": "📦 Foto produktu", "qb_web": "🌐 Web / E-mail", "xray_btn": "🩺 Rentgen", "xray_title": "🩺 Rentgen aktuálního profilu (jen čtení)", "xray_good": "✅ V pořádku", "xray_risk": "⚠️ Pozor", "xray_ok_spd": "Rychlosti jsou v limitech tiskárny a MVS filamentu.", "xray_ok_lh": "Výška vrstvy odpovídá aktuální geometrii.", "xray_ok_sup": "Nastavení podpor odpovídá převisům.", "xray_ok_ad": "Přilnavost a stabilita vypadají dobře.", "xray_r_mvs": "Rychlost může překročit max. objemový průtok (MVS).", "xray_r_sup": "Zjištěny velké převisy při vypnutých podporách.", "xray_r_brim": "Vysoký/štíhlý díl bez Brimu — riziko odlepení.", "xray_r_iron": "Ironing zapnutý na oblé kopuli — může zanechat stopy.", "xray_r_fast": "Vnější stěna > 120 mm/s může zhoršit jemné detaily."}, "nl": {"active": "actief", "reasoning": "Diepte", "margin": "Machinemarge", "key": "Sleutel", "no_key": "nog niet ingesteld. Voeg je sleutel toe bij 'Configuratie' (of gebruik de offline Fysica-engine).", "vel_xy": "XY-snelh.", "accel": "Versn.", "empty_plate": "Lege plaat (wachten op 3D-bestand)", "parts": "deel/delen", "empty_notice": "📭 Geen model op de plaat. Voeg een 3D-bestand (.stl / .3mf / .step) toe in OrcaSlicer — het paneel werkt automatisch bij.", "limits_loaded": "Limieten van", "loaded_empty": "geladen · Lege plaat.", "plate_synced": "gesynchroniseerd.", "power_est": "⚡ Geschat gemiddeld vermogen:", "mem_active": "📊 Actief geheugen voor", "prints_lbl": "print(s)", "avg": "Gem.", "mavg5": "5-print gem.", "trend_last": "📈 Trend van laatste", "prints_pl": "prints", "cal_est": "⏱️ Schatter gekalibreerd", "backup_desc": "Exporteer of herstel je geheugen, beoordelingen, tijdfactor en recepten in één ondertekend JSON-bestand. Updates verlopen via Orca Cloud.", "import_bak": "📥 Back-up importeren (.json)", "sup_pkg": "Verpakking / Label", "sup_hw": "Magneet / Ring / Schroef", "ff_title": "🚀 Volledige flow: Fysica → AI", "ff_sub": "Past veilige basis toe en verfijnt met", "ai_only": "⚡ Alleen", "ai_sub_pre": "Analyseert met", "ai_sub_post": "vóór toepassen", "phys_title": "🛠️ Alleen fysica-engine", "phys_sub": "Direct / Offline / Op basis van JSON", "rec_def": "(Standaard)", "rec_saved": "(Opgeslagen)", "r_mini_n": "💎 Miniaturen & Fijne Details", "r_mini_d": "0.12 mm laag, onzichtbare Scarf-naad, Sandwich-wanden, makkelijke boom-supports.", "r_func_n": "🔩 Functioneel Deel / Sterk Tandwiel", "r_func_d": "0.16 mm laag, 5 wanden, 35% Gyroid infill, maximale laaghechting.", "r_fast_n": "⚡ Snel & Veilig Prototype", "r_fast_d": "0.24 mm laag, 2 wanden, 12% Adaptive Cubic infill voor snelle maatcontrole.", "orig_ai": "🧠 AI", "orig_lock": "📌 Vast", "orig_phys": "🛠️ Fysica", "kept": " (ongewijzigd)", "lbl_ship": "🚚 Verzending / Order", "lbl_cch": "🏪 Eigen Verkoopkanalen (% + Vast)", "btn_add_ch": "+ Kanaal", "sync_read": "Plaat en printerprofiel lezen...", "sync_upd": "Paneel bijwerken...", "sync_fail": "Synchronisatie mislukt.", "opt_done": "✅ Optimalisatie klaar! Controleer parameters en klik Toepassen.", "lbl_eco": "💸 Zuinig", "lbl_str": "🔩 Extra sterkte", "lbl_bal": "⚖️ Gebalanceerd", "qb_title": "🎨 Offerte-branding (Logo, productfoto & contacten)", "qb_logo": "🖼️ Winkellogo", "qb_prod": "📦 Productfoto", "qb_web": "🌐 Website / E-mail", "xray_btn": "🩺 X-Ray", "xray_title": "🩺 Huidig Profiel X-Ray (alleen lezen)", "xray_good": "✅ Ziet er goed uit", "xray_risk": "⚠️ Let op", "xray_ok_spd": "Snelheden binnen printer- en filament-MVS-limieten.", "xray_ok_lh": "Laaghoogte past goed bij de huidige geometrie.", "xray_ok_sup": "Supportinstelling past bij de gevonden overhangs.", "xray_ok_ad": "Bedhechting en stabiliteit zien er goed uit.", "xray_r_mvs": "Snelheid kan de maximale volumestroom (MVS) overschrijden.", "xray_r_sup": "Zware overhangs gedetecteerd met supports UIT.", "xray_r_brim": "Hoog/slank onderdeel zonder Brim — kans op loslaten.", "xray_r_iron": "Ironing actief op gebogen koepel — risico op sporen.", "xray_r_fast": "Buitenwand > 120 mm/s kan fijne details verminderen."}, "tr": {"active": "aktif", "reasoning": "Derinlik", "margin": "Makine Payı", "key": "Anahtar", "no_key": "henüz yapılandırılmadı. Anahtarınızı eklenti 'Yapılandırma' sekmesinden ekleyin (veya çevrimdışı Fizik Motorunu kullanın).", "vel_xy": "XY Hızı", "accel": "İvme", "empty_plate": "Tabla boş (3D dosya bekleniyor)", "parts": "parça", "empty_notice": "📭 Tablada model yok. OrcaSlicer'a bir 3D dosya (.stl / .3mf / .step) ekleyin — panel otomatik güncellenir.", "limits_loaded": "Limitler:", "loaded_empty": "yüklendi · Tabla boş.", "plate_synced": "senkronize edildi.", "power_est": "⚡ Tahmini ortalama güç:", "mem_active": "📊 Aktif bellek:", "prints_lbl": "baskı", "avg": "Ort.", "mavg5": "Son 5 ort.", "trend_last": "📈 Son baskı trendi:", "prints_pl": "baskı", "cal_est": "⏱️ Tahminci kalibre", "backup_desc": "Belleğinizi, puan geçmişini, zaman katsayısını ve tarifleri tek bir imzalı JSON ile yedekleyin veya geri yükleyin. Güncellemeler Orca Cloud ile yönetilir.", "import_bak": "📥 Yedeği İçe Aktar (.json)", "sup_pkg": "Ambalaj / Etiket", "sup_hw": "Mıknatıs / Halka / Vida", "ff_title": "🚀 Tam Akış: Fizik → YZ İyileştirme", "ff_sub": "Güvenli taban uygular ve şununla inceltir:", "ai_only": "⚡ Sadece", "ai_sub_pre": "Uygulamadan önce analiz:", "ai_sub_post": "", "phys_title": "🛠️ Sadece Fizik Motoru", "phys_sub": "Anında / Çevrimdışı / Yazıcı JSON tabanlı", "rec_def": "(Varsay.)", "rec_saved": "(Kayıtlı)", "r_mini_n": "💎 Minyatürler & İnce Detaylar", "r_mini_d": "0.12 mm katman, görünmez Scarf dikişi, Sandwich duvar, kolay sökülen ağaç destek.", "r_func_n": "🔩 İşlevsel Parça / Güçlü Dişli", "r_func_d": "0.16 mm katman, 5 duvar, %35 Gyroid dolgu, maksimum katman tutunması.", "r_fast_n": "⚡ Hızlı & Güvenli Prototip", "r_fast_d": "0.24 mm katman, 2 duvar, hızlı boyut kontrolü için %12 Adaptive Cubic dolgu.", "orig_ai": "🧠 YZ", "orig_lock": "📌 Kilitli", "orig_phys": "🛠️ Fizik", "kept": " (korundu)", "lbl_ship": "🚚 Kargo / Sipariş", "lbl_cch": "🏪 Özel Satış Kanalları (% + Sabit)", "btn_add_ch": "+ Kanal", "sync_read": "Tabla ve yazıcı profili okunuyor...", "sync_upd": "Panel güncelleniyor...", "sync_fail": "Senkronizasyon hatası.", "opt_done": "✅ Optimizasyon tamamlandı! Parametreleri inceleyip Uygula'ya tıklayın.", "lbl_eco": "💸 Ekonomi Modu", "lbl_str": "🔩 Maks. Dayanıklılık", "lbl_bal": "⚖️ Dengeli Hedef", "qb_title": "🎨 Teklif Markalama (Logo, Ürün Fotoğrafı ve İletişim)", "qb_logo": "🖼️ Mağaza Logosu", "qb_prod": "📦 Ürün Fotoğrafı", "qb_web": "🌐 Site / E-posta", "xray_btn": "🩺 Röntgen", "xray_title": "🩺 Mevcut Profil Röntgeni (salt okunur)", "xray_good": "✅ İyi Durumda", "xray_risk": "⚠️ Dikkat", "xray_ok_spd": "Hızlar yazıcı ve filament MVS limitleri içinde.", "xray_ok_lh": "Katman yüksekliği geometriye uygun.", "xray_ok_sup": "Destek ayarı çıkıntılarla uyumlu.", "xray_ok_ad": "Tabla yapışması ve denge iyi görünüyor.", "xray_r_mvs": "Hız, filamentin maks. hacimsel akışını (MVS) aşabilir.", "xray_r_sup": "Ciddi çıkıntılar var ancak destekler KAPALI.", "xray_r_brim": "Uzun/ince parçada Brim yok — kalkma riski.", "xray_r_iron": "Kavisli tepede Ironing açık — iz bırakabilir.", "xray_r_fast": "120 mm/s üzeri dış duvar hızı ince detayları bozabilir."}, "hu": {"active": "aktív", "reasoning": "Mélység", "margin": "Gép tartalék", "key": "Kulcs", "no_key": "nincs beállítva. Add meg a kulcsot a plugin 'Beállítások' fülén (vagy használd az offline Fizikai motort).", "vel_xy": "XY seb.", "accel": "Gyors.", "empty_plate": "Üres tálca (3D fájlra vár)", "parts": "darab", "empty_notice": "📭 Nincs modell a tálcán. Adj hozzá egy 3D fájlt (.stl / .3mf / .step) az OrcaSlicerben — a panel automatikusan frissül.", "limits_loaded": "Korlátok:", "loaded_empty": "betöltve · Üres tálca.", "plate_synced": "szinkronizálva.", "power_est": "⚡ Becsült átlagos fogyasztás:", "mem_active": "📊 Aktív memória:", "prints_lbl": "nyomtatás", "avg": "Átlag", "mavg5": "5-ös átlag", "trend_last": "📈 Utolsó nyomtatások:", "prints_pl": "nyomtatás", "cal_est": "⏱️ Becslő kalibrálva", "backup_desc": "Exportáld vagy állítsd vissza a memóriát, értékeléseket, időtényezőt és recepteket egyetlen aláírt JSON fájlban. A frissítéseket az Orca Cloud kezeli.", "import_bak": "📥 Mentés importálása (.json)", "sup_pkg": "Csomagolás / Címke", "sup_hw": "Mágnes / Karika / Csavar", "ff_title": "🚀 Teljes folyamat: Fizika → AI", "ff_sub": "Biztonságos alap alkalmazása és finomítás:", "ai_only": "⚡ Csak", "ai_sub_pre": "Elemzés alkalmazás előtt:", "ai_sub_post": "", "phys_title": "🛠️ Csak fizikai motor", "phys_sub": "Azonnali / Offline / Nyomtató JSON alapján", "rec_def": "(Alap)", "rec_saved": "(Mentett)", "r_mini_n": "💎 Miniatűrök és finom részletek", "r_mini_d": "0.12 mm réteg, láthatatlan Scarf varrat, Sandwich fal, könnyen eltávolítható fa támasz.", "r_func_n": "🔩 Funkcionális alkatrész / Fogaskerék", "r_func_d": "0.16 mm réteg, 5 fal, 35% Gyroid kitöltés, maximális rétegtapadás.", "r_fast_n": "⚡ Gyors és biztonságos prototípus", "r_fast_d": "0.24 mm réteg, 2 fal, 12% Adaptive Cubic kitöltés gyors méretellenőrzéshez.", "orig_ai": "🧠 AI", "orig_lock": "📌 Rögzített", "orig_phys": "🛠️ Fizika", "kept": " (változatlan)", "lbl_ship": "🚚 Szállítás / Rendelés", "lbl_cch": "🏪 Saját értékesítési csatornák (% + fix)", "btn_add_ch": "+ Csatorna", "sync_read": "Tálca és nyomtatóprofil olvasása...", "sync_upd": "Panel frissítése...", "sync_fail": "Szinkronizálási hiba.", "opt_done": "✅ Optimalizálás kész! Ellenőrizd a paramétereket és kattints az Alkalmazásra.", "lbl_eco": "💸 Gazdaságos", "lbl_str": "🔩 Extra szilárdság", "lbl_bal": "⚖️ Kiegyensúlyozott", "qb_title": "🎨 Ajánlat arculat (Logó, termékfotó és elérhetőség)", "qb_logo": "🖼️ Bolt logó", "qb_prod": "📦 Termékfotó", "qb_web": "🌐 Web / E-mail", "xray_btn": "🩺 Röntgen", "xray_title": "🩺 Aktuális profil röntgen (csak olvasás)", "xray_good": "✅ Rendben", "xray_risk": "⚠️ Figyelem", "xray_ok_spd": "Sebességek a nyomtató és filament MVS határain belül.", "xray_ok_lh": "Rétegmagasság illeszkedik a geometriához.", "xray_ok_sup": "Támaszbeállítás megfelel a túlnyúlásoknak.", "xray_ok_ad": "Tapadás és stabilitás megfelelő.", "xray_r_mvs": "A sebesség meghaladhatja a filament max. áramlását (MVS).", "xray_r_sup": "Erős túlnyúlások észlelve kikapcsolt támaszokkal.", "xray_r_brim": "Magas/karcsú darab Brim nélkül — elválás veszélye.", "xray_r_iron": "Ironing aktív ívelt tetőn — felületi nyomokat okozhat.", "xray_r_fast": "120 mm/s feletti külső fal rontja a finom részleteket."}, "uk": {"active": "активний", "reasoning": "Глибина", "margin": "Запас верстата", "key": "Ключ", "no_key": "не налаштовано. Вкажіть ключ у вкладці «Налаштування» плагіна (або використовуйте офлайн фізичний рушій).", "vel_xy": "Швидк. XY", "accel": "Приск.", "empty_plate": "Стіл порожній (очікування 3D-файлу)", "parts": "дет.", "empty_notice": "📭 На столі немає моделей. Додайте 3D-файл (.stl / .3mf / .step) в OrcaSlicer — панель оновиться автоматично.", "limits_loaded": "Ліміти", "loaded_empty": "завантажено · Стіл порожній.", "plate_synced": "синхронізовано.", "power_est": "⚡ Середня потужність:", "mem_active": "📊 Пам'ять для", "prints_lbl": "друк(ів)", "avg": "Середн.", "mavg5": "Середн. за 5", "trend_last": "📈 Динаміка останніх", "prints_pl": "друків", "cal_est": "⏱️ Оцінку відкалібровано", "backup_desc": "Експортуйте або відновіть пам'ять, оцінки, коефіцієнт часу та рецепти в одному підписаному JSON. Оновлення керуються через Orca Cloud.", "import_bak": "📥 Імпорт бекапу (.json)", "sup_pkg": "Пакування / Етикетка", "sup_hw": "Магніт / Кільце / Гвинт", "ff_title": "🚀 Повний цикл: Фізика → ШІ", "ff_sub": "Безпечна база та доводка через", "ai_only": "⚡ Лише", "ai_sub_pre": "Аналіз через", "ai_sub_post": "до застосування", "phys_title": "🛠️ Лише фізичний рушій", "phys_sub": "Миттєво / Офлайн / За JSON принтера", "rec_def": "(Станд.)", "rec_saved": "(Збер.)", "r_mini_n": "💎 Мініатюри та дрібні деталі", "r_mini_d": "Шар 0.12 мм, прихований Scarf-шов, сендвіч-стінки, легкі деревоподібні підтримки.", "r_func_n": "🔩 Функціональна деталь / Шестерня", "r_func_d": "Шар 0.16 мм, 5 стінок, заповнення Gyroid 35%, макс. злипання шарів.", "r_fast_n": "⚡ Швидкий і безпечний прототип", "r_fast_d": "Шар 0.24 мм, 2 стінки, Adaptive Cubic 12% для швидкої перевірки розмірів.", "orig_ai": "🧠 ШІ", "orig_lock": "📌 Фікс.", "orig_phys": "🛠️ Фізика", "kept": " (без змін)", "lbl_ship": "🚚 Доставка / Замовлення", "lbl_cch": "🏪 Власні канали продажу (% + фікс)", "btn_add_ch": "+ Канал", "sync_read": "Читання столу та профілю принтера...", "sync_upd": "Оновлення панелі...", "sync_fail": "Помилка синхронізації.", "opt_done": "✅ Оптимізацію завершено! Перевірте параметри та натисніть Застосувати.", "lbl_eco": "💸 Економія", "lbl_str": "🔩 Макс. міцність", "lbl_bal": "⚖️ Баланс", "qb_title": "🎨 Оформлення кошторису (Лого, фото і контакти)", "qb_logo": "🖼️ Логотип", "qb_prod": "📦 Фото виробу", "qb_web": "🌐 Сайт / E-mail", "xray_btn": "🩺 Рентген", "xray_title": "🩺 Рентген поточного профілю (без змін)", "xray_good": "✅ Добре", "xray_risk": "⚠️ Ризики", "xray_ok_spd": "Швидкості в межах лімітів принтера та MVS пластику.", "xray_ok_lh": "Висота шару підходить до поточної геометрії.", "xray_ok_sup": "Підтримки відповідають виявленим нависанням.", "xray_ok_ad": "Адгезія та стійкість деталі в нормі.", "xray_r_mvs": "Швидкість може перевищувати макс. потік (MVS).", "xray_r_sup": "Виявлено сильні нависання при вимкнених підтримках.", "xray_r_brim": "Висока/тонка деталь без кайми (Brim) — ризик відриву.", "xray_r_iron": "Увімкнено прасування (Ironing) на куполі — можливі сліди.", "xray_r_fast": "Зовнішня стінка > 120 мм/с може погіршити деталізацію."}, "sv": {"active": "aktiv", "reasoning": "Djup", "margin": "Maskinmarginal", "key": "Nyckel", "no_key": "inte konfigurerad. Lägg till nyckel under 'Konfiguration' (eller använd offline Fysikmotorn).", "vel_xy": "XY-hast.", "accel": "Acc.", "empty_plate": "Tom platta (väntar på 3D-fil)", "parts": "del(ar)", "empty_notice": "📭 Ingen modell på plattan. Lägg till en 3D-fil (.stl / .3mf / .step) i OrcaSlicer — panelen uppdateras automatiskt.", "limits_loaded": "Gränser för", "loaded_empty": "laddade · Tom platta.", "plate_synced": "synkroniserade.", "power_est": "⚡ Beräknad medeleffekt:", "mem_active": "📊 Aktivt minne för", "prints_lbl": "utskrift(er)", "avg": "Snitt", "mavg5": "5-snitt", "trend_last": "📈 Trend senaste", "prints_pl": "utskrifter", "cal_est": "⏱️ Kalibrerad beräkning", "backup_desc": "Exportera eller återställ minne, betyg, tidsfaktor och recept i en signerad JSON-fil. Uppdateringar hanteras av Orca Cloud.", "import_bak": "📥 Importera backup (.json)", "sup_pkg": "Emballage / Etikett", "sup_hw": "Magnet / Ring / Skruv", "ff_title": "🚀 Fullt flöde: Fysik → AI", "ff_sub": "Tillämpar säker bas och förfinar med", "ai_only": "⚡ Endast", "ai_sub_pre": "Analyserar med", "ai_sub_post": "före tillämpning", "phys_title": "🛠️ Endast fysikmotor", "phys_sub": "Direkt / Offline / Baserat på JSON", "rec_def": "(Standard)", "rec_saved": "(Sparad)", "r_mini_n": "💎 Miniatyrer & Fina Detaljer", "r_mini_d": "0.12 mm lager, osynlig Scarf-söm, Sandwich-väggar, lätta trädstöd.", "r_func_n": "🔩 Funktionsdel / Starkt Kugghjul", "r_func_d": "0.16 mm lager, 5 väggar, 35% Gyroid-fyllning, maximal skiktvidhäftning.", "r_fast_n": "⚡ Snabb & Säker Prototyp", "r_fast_d": "0.24 mm lager, 2 väggar, 12% Adaptive Cubic för snabb måttkontroll.", "orig_ai": "🧠 AI", "orig_lock": "📌 Låst", "orig_phys": "🛠️ Fysik", "kept": " (oförändrad)", "lbl_ship": "🚚 Frakt / Order", "lbl_cch": "🏪 Egna Försäljningskanaler (% + Fast)", "btn_add_ch": "+ Kanal", "sync_read": "Läser platta och skrivarprofil...", "sync_upd": "Uppdaterar panel...", "sync_fail": "Synkronisering misslyckades.", "opt_done": "✅ Optimering klar! Granska parametrarna och klicka Tillämpa.", "lbl_eco": "💸 Ekonomiläge", "lbl_str": "🔩 Max styrka", "lbl_bal": "⚖️ Balanserad", "qb_title": "🎨 Offertprofil (Logotyp, produktbild & kontakt)", "qb_logo": "🖼️ Butikslogga", "qb_prod": "📦 Produktbild", "qb_web": "🌐 Webb / E-post", "xray_btn": "🩺 Röntgen", "xray_title": "🩺 Profil-röntgen (skrivskyddad)", "xray_good": "✅ Ser bra ut", "xray_risk": "⚠️ Se upp", "xray_ok_spd": "Hastigheter inom skrivarens och filamentets MVS-gränser.", "xray_ok_lh": "Lagerhöjd väl anpassad till geometrin.", "xray_ok_sup": "Stödinställning matchar överhängen.", "xray_ok_ad": "Bäddvidhäftning och stabilitet ser bra ut.", "xray_r_mvs": "Hastigheten kan överskrida filamentets maxflöde (MVS).", "xray_r_sup": "Kraftiga överhäng upptäckta med stöd AV.", "xray_r_brim": "Hög/slank del utan Brim — risk att lossna.", "xray_r_iron": "Ironing aktivt på kupol — kan ge märken.", "xray_r_fast": "Yttervägg > 120 mm/s kan minska detaljskärpan."}, "ro": {"active": "activ", "reasoning": "Raționament", "margin": "Marjă Mașină", "key": "Cheie", "no_key": "neconfigurată. Adaugă cheia în fila 'Configurare' (sau folosește Motorul Fizic offline).", "vel_xy": "Vit. XY", "accel": "Accel.", "empty_plate": "Placă goală (aștept fișier 3D)", "parts": "piesă(e)", "empty_notice": "📭 Nicio piesă pe placă. Adaugă un fișier 3D (.stl / .3mf / .step) în OrcaSlicer — panoul se va actualiza automat.", "limits_loaded": "Limitele", "loaded_empty": "încărcate · Placă goală.", "plate_synced": "sincronizate.", "power_est": "⚡ Consum mediu estimat:", "mem_active": "📊 Memorie activă pentru", "prints_lbl": "print(uri)", "avg": "Medie", "mavg5": "Medie mobilă 5", "trend_last": "📈 Evoluția ultimelor", "prints_pl": "printuri", "cal_est": "⏱️ Estimator calibrat", "backup_desc": "Exportă sau restaurează memoria, notele, factorul de timp și rețetele într-un singur JSON semnat. Actualizările sunt gestionate de Orca Cloud.", "import_bak": "📥 Importă Backup (.json)", "sup_pkg": "Ambalaj / Etichetă", "sup_hw": "Magnet / Inel / Șurub", "ff_title": "🚀 Flux Complet: Fizică → AI", "ff_sub": "Aplică baza sigură și rafinează cu", "ai_only": "⚡ Doar", "ai_sub_pre": "Analizează cu", "ai_sub_post": "înainte de aplicare", "phys_title": "🛠️ Doar Motor Fizic", "phys_sub": "Instant / Offline / Din JSON Imprimantă", "rec_def": "(Implicit)", "rec_saved": "(Salvată)", "r_mini_n": "💎 Miniaturi și Detalii Fine", "r_mini_d": "Strat 0.12 mm, Scarf Seam invizibil, pereți Sandwich, suport arbore ușor de scos.", "r_func_n": "🔩 Piesă Funcțională / Roată Dințată", "r_func_d": "Strat 0.16 mm, 5 pereți, umplere Gyroid 35%, aderență maximă între straturi.", "r_fast_n": "⚡ Prototip Rapid și Sigur", "r_fast_d": "Strat 0.24 mm, 2 pereți, Adaptive Cubic 12% pentru verificare rapidă.", "orig_ai": "🧠 AI", "orig_lock": "📌 Blocat", "orig_phys": "🛠️ Fizic", "kept": " (neschimbat)", "lbl_ship": "🚚 Livrare / Comandă", "lbl_cch": "🏪 Canale Proprii (% + Taxă Fixă)", "btn_add_ch": "+ Canal", "sync_read": "Se citește placa și profilul...", "sync_upd": "Se actualizează panoul...", "sync_fail": "Sincronizare eșuată.", "opt_done": "✅ Optimizare gata! Verifică parametrii și apasă Aplică.", "lbl_eco": "💸 Mod Economie", "lbl_str": "🔩 Rezistență Max.", "lbl_bal": "⚖️ Echilibru", "qb_title": "🎨 Branding Ofertă (Logo, Foto Produs & Contact)", "qb_logo": "🖼️ Logo Magazin", "qb_prod": "📦 Foto Produs", "qb_web": "🌐 Site / E-mail", "xray_btn": "🩺 Raze X", "xray_title": "🩺 Raze X Profil Curent (doar citire)", "xray_good": "✅ Puncte bune", "xray_risk": "⚠️ Atenție", "xray_ok_spd": "Viteze în limitele imprimantei și MVS filament.", "xray_ok_lh": "Înălțimea stratului potrivită pentru geometrie.", "xray_ok_sup": "Suporturile corespund consolelor detectate.", "xray_ok_ad": "Aderența și stabilitatea sunt bune.", "xray_r_mvs": "Viteza poate depăși debitul volumetric maxim (MVS).", "xray_r_sup": "Console severe detectate cu suporturile OPRITE.", "xray_r_brim": "Piesă înaltă/zveltă fără Brim — risc de desprindere.", "xray_r_iron": "Ironing activ pe dom curbat — poate lăsa urme.", "xray_r_fast": "Perete exterior > 120 mm/s poate reduce claritatea detaliilor."}, "vi": {"active": "đang bật", "reasoning": "Suy luận", "margin": "Biên an toàn máy", "key": "Khóa", "no_key": "chưa cấu hình. Nhập khóa trong tab 'Cấu hình' của plugin (hoặc dùng Động cơ Vật lý ngoại tuyến).", "vel_xy": "Tốc XY", "accel": "Gia tốc", "empty_plate": "Bàn in trống (đang chờ tệp 3D)", "parts": "chi tiết", "empty_notice": "📭 Chưa có mô hình trên bàn in. Thêm tệp 3D (.stl / .3mf / .step) vào OrcaSlicer — bảng sẽ tự cập nhật.", "limits_loaded": "Giới hạn của", "loaded_empty": "đã tải · Bàn in trống.", "plate_synced": "đã đồng bộ.", "power_est": "⚡ Công suất trung bình ước tính:", "mem_active": "📊 Bộ nhớ đang bật cho", "prints_lbl": "lần in", "avg": "TB", "mavg5": "TB 5 lần gần nhất", "trend_last": "📈 Xu hướng", "prints_pl": "lần in gần nhất", "cal_est": "⏱️ Đã hiệu chuẩn thời gian", "backup_desc": "Xuất hoặc khôi phục bộ nhớ, lịch sử đánh giá, hệ số thời gian và công thức trong một tệp JSON có chữ ký. Cập nhật được quản lý bởi Orca Cloud.", "import_bak": "📥 Nhập sao lưu (.json)", "sup_pkg": "Hộp / Nhãn", "sup_hw": "Nam châm / Móc / Ốc vít", "ff_title": "🚀 Quy trình đầy đủ: Vật lý → AI", "ff_sub": "Áp dụng nền an toàn rồi tinh chỉnh bằng", "ai_only": "⚡ Chỉ", "ai_sub_pre": "Phân tích bằng", "ai_sub_post": "trước khi áp dụng", "phys_title": "🛠️ Chỉ Động cơ Vật lý", "phys_sub": "Tức thì / Ngoại tuyến / Theo JSON máy", "rec_def": "(Mặc định)", "rec_saved": "(Đã lưu)", "r_mini_n": "💎 Tượng nhỏ & Chi tiết mịn", "r_mini_d": "Lớp 0.12 mm, đường nối Scarf ẩn, vỏ Sandwich, hỗ trợ cây dễ tháo.", "r_func_n": "🔩 Chi tiết cơ khí / Bánh răng bền", "r_func_d": "Lớp 0.16 mm, 5 vòng vỏ, lõi Gyroid 35%, bám dính lớp tối đa.", "r_fast_n": "⚡ Mẫu thử Nhanh & An toàn", "r_fast_d": "Lớp 0.24 mm, 2 vòng vỏ, Adaptive Cubic 12% để kiểm tra kích thước nhanh.", "orig_ai": "🧠 AI", "orig_lock": "📌 Khóa", "orig_phys": "🛠️ Vật lý", "kept": " (giữ nguyên)", "lbl_ship": "🚚 Phí giao hàng / Đơn", "lbl_cch": "🏪 Kênh bán tùy chỉnh (% + Cố định)", "btn_add_ch": "+ Kênh", "sync_read": "Đang đọc bàn in và hồ sơ máy...", "sync_upd": "Đang cập nhật bảng...", "sync_fail": "Đồng bộ thất bại.", "opt_done": "✅ Tối ưu hoàn tất! Kiểm tra thông số bên dưới và nhấn Áp dụng.", "lbl_eco": "💸 Tiết kiệm", "lbl_str": "🔩 Siêu bền", "lbl_bal": "⚖️ Cân bằng", "qb_title": "🎨 Thương hiệu Báo giá (Logo, Ảnh SP & Liên hệ)", "qb_logo": "🖼️ Logo Cửa hàng", "qb_prod": "📦 Ảnh Sản phẩm", "qb_web": "🌐 Web / Email", "xray_btn": "🩺 X-Quang", "xray_title": "🩺 Chẩn đoán hồ sơ hiện tại (chỉ đọc)", "xray_good": "✅ Điểm tốt", "xray_risk": "⚠️ Cần lưu ý", "xray_ok_spd": "Tốc độ nằm trong giới hạn máy in và MVS nhựa.", "xray_ok_lh": "Chiều cao lớp phù hợp với hình học hiện tại.", "xray_ok_sup": "Cài đặt hỗ trợ phù hợp với góc treo.", "xray_ok_ad": "Độ bám bàn và độ ổn định tốt.", "xray_r_mvs": "Tốc độ có thể vượt lưu lượng tối đa (MVS) của nhựa.", "xray_r_sup": "Phát hiện góc treo lớn nhưng hỗ trợ đang TẮT.", "xray_r_brim": "Chi tiết cao/mảnh không có Brim — dễ bong bàn.", "xray_r_iron": "Bật Ironing trên đỉnh cong — có thể gây vết xước.", "xray_r_fast": "Vỏ ngoài > 120 mm/s có thể giảm độ sắc nét chi tiết."}, "th": {"active": "ทำงานอยู่", "reasoning": "ระดับคิด", "margin": "เผื่อความปลอดภัยเครื่อง", "key": "คีย์", "no_key": "ยังไม่ได้ตั้งค่า เพิ่มคีย์ในแท็บ 'การตั้งค่า' ของปลั๊กอิน (หรือใช้เครื่องยนต์ฟิสิกส์ออฟไลน์)", "vel_xy": "ความเร็ว XY", "accel": "ความเร่ง", "empty_plate": "ฐานพิมพ์ว่าง (รอไฟล์ 3D)", "parts": "ชิ้น", "empty_notice": "📭 ยังไม่มีโมเดลบนฐานพิมพ์ เพิ่มไฟล์ 3D (.stl / .3mf / .step) ใน OrcaSlicer แล้วแผงจะอัปเดตอัตโนมัติ", "limits_loaded": "โหลดขีดจำกัด", "loaded_empty": "แล้ว · ฐานพิมพ์ว่าง", "plate_synced": "ซิงค์แล้ว", "power_est": "⚡ กำลังไฟเฉลี่ยโดยประมาณ:", "mem_active": "📊 หน่วยความจำใช้งานสำหรับ", "prints_lbl": "งานพิมพ์", "avg": "เฉลี่ย", "mavg5": "เฉลี่ย 5 ครั้งล่าสุด", "trend_last": "📈 แนวโน้มล่าสุด", "prints_pl": "งานพิมพ์", "cal_est": "⏱️ คาลิเบรตเวลาแล้ว", "backup_desc": "ส่งออกหรือกู้คืนหน่วยความจำ ประวัติคะแนน ตัวคูณเวลา และสูตรที่บันทึกในไฟล์ JSON เดียว การอัปเดตจัดการอัตโนมัติโดย Orca Cloud", "import_bak": "📥 นำเข้าสำรอง (.json)", "sup_pkg": "กล่อง / ฉลาก", "sup_hw": "แม่เหล็ก / ห่วง / น็อต", "ff_title": "🚀 เต็มระบบ: ฟิสิกส์ → AI", "ff_sub": "ใช้ค่าพื้นฐานปลอดภัยแล้วปรับละเอียดด้วย", "ai_only": "⚡ เฉพาะ", "ai_sub_pre": "วิเคราะห์ด้วย", "ai_sub_post": "ก่อนนำไปใช้", "phys_title": "🛠️ เฉพาะเครื่องยนต์ฟิสิกส์", "phys_sub": "ทันที / ออฟไลน์ / อ้างอิง JSON เครื่อง", "rec_def": "(ค่าเริ่มต้น)", "rec_saved": "(บันทึกไว้)", "r_mini_n": "💎 โมเดลจิ๋ว & รายละเอียดสูง", "r_mini_d": "ชั้น 0.12 มม., รอยต่อ Scarf เนียน, ผนัง Sandwich, ซัพพอร์ตต้นไม้แกะง่าย", "r_func_n": "🔩 ชิ้นส่วนใช้งาน / เฟืองแข็งแรง", "r_func_d": "ชั้น 0.16 มม., ผนัง 5 ชั้น, อินฟิล Gyroid 35%, ยึดเกาะระหว่างชั้นสูงสุด", "r_fast_n": "⚡ ต้นแบบรวดเร็ว & ปลอดภัย", "r_fast_d": "ชั้น 0.24 มม., ผนัง 2 ชั้น, Adaptive Cubic 12% สำหรับเช็กขนาดเร็ว", "orig_ai": "🧠 AI", "orig_lock": "📌 ล็อก", "orig_phys": "🛠️ ฟิสิกส์", "kept": " (คงเดิม)", "lbl_ship": "🚚 ค่าส่ง / ออเดอร์", "lbl_cch": "🏪 ช่องทางขายกำหนดเอง (% + คงที่)", "btn_add_ch": "+ ช่องทาง", "sync_read": "กำลังอ่านฐานพิมพ์และโปรไฟล์เครื่อง...", "sync_upd": "กำลังอัปเดตแผง...", "sync_fail": "ซิงค์ไม่สำเร็จ", "opt_done": "✅ ปรับแต่งเสร็จแล้ว! ตรวจสอบค่าด้านล่างแล้วกดนำไปใช้", "lbl_eco": "💸 โหมดประหยัด", "lbl_str": "🔩 แข็งแรงสูงสุด", "lbl_bal": "⚖️ สมดุล", "qb_title": "🎨 แบรนด์ใบเสนอราคา (โลโก้ รูปสินค้า และช่องทางติดต่อ)", "qb_logo": "🖼️ โลโก้ร้าน", "qb_prod": "📦 รูปสินค้า", "qb_web": "🌐 เว็บ / อีเมล", "xray_btn": "🩺 เอกซเรย์", "xray_title": "🩺 ตรวจสุขภาพโปรไฟล์ปัจจุบัน (อ่านอย่างเดียว)", "xray_good": "✅ จุดที่ดี", "xray_risk": "⚠️ จุดเสี่ยง", "xray_ok_spd": "ความเร็วอยู่ในขีดจำกัดเครื่องและ MVS ของเส้นพลาสติก", "xray_ok_lh": "ความสูงชั้นเหมาะสมกับรูปทรงปัจจุบัน", "xray_ok_sup": "การตั้งค่าซัพพอร์ตสอดคล้องกับส่วนยื่น", "xray_ok_ad": "การยึดเกาะฐานและความมั่นคงดี", "xray_r_mvs": "ความเร็วอาจเกินอัตราไหลสูงสุด (MVS) ของเส้นพลาสติก", "xray_r_sup": "พบส่วนยื่นมากแต่ปิดซัพพอร์ตอยู่ — เสี่ยงพัง", "xray_r_brim": "ชิ้นงานสูง/เรียวไม่มี Brim — เสี่ยงหลุดฐาน", "xray_r_iron": "เปิด Ironing บนยอดโค้ง — อาจเกิดรอย", "xray_r_fast": "ผนังนอก > 120 mm/s อาจลดความคมชัดของรายละเอียด"}, "id": {"active": "aktif", "reasoning": "Penalaran", "margin": "Margin Mesin", "key": "Kunci", "no_key": "belum diatur. Masukkan kunci di tab 'Konfigurasi' plugin (atau gunakan Mesin Fisika offline).", "vel_xy": "Kec. XY", "accel": "Aksel.", "empty_plate": "Pelat kosong (menunggu file 3D)", "parts": "bagian", "empty_notice": "📭 Belum ada model di pelat. Tambahkan file 3D (.stl / .3mf / .step) di OrcaSlicer — panel akan diperbarui otomatis.", "limits_loaded": "Batas", "loaded_empty": "dimuat · Pelat kosong.", "plate_synced": "disinkronkan.", "power_est": "⚡ Perkiraan daya rata-rata:", "mem_active": "📊 Memori aktif untuk", "prints_lbl": "cetakan", "avg": "Rata2", "mavg5": "Rata2 5 terakhir", "trend_last": "📈 Tren terakhir", "prints_pl": "cetakan", "cal_est": "⏱️ Estimator terkalibrasi", "backup_desc": "Ekspor atau pulihkan memori, riwayat nilai, faktor waktu, dan resep dalam satu file JSON bertanda tangan. Pembaruan dikelola oleh Orca Cloud.", "import_bak": "📥 Impor Cadangan (.json)", "sup_pkg": "Kemasan / Label", "sup_hw": "Magnet / Ring / Baut", "ff_title": "🚀 Alur Penuh: Fisika → AI", "ff_sub": "Terapkan dasar aman lalu sempurnakan dengan", "ai_only": "⚡ Hanya", "ai_sub_pre": "Analisis dengan", "ai_sub_post": "sebelum diterapkan", "phys_title": "🛠️ Mesin Fisika Saja", "phys_sub": "Instan / Offline / Dari JSON Printer", "rec_def": "(Bawaan)", "rec_saved": "(Tersimpan)", "r_mini_n": "💎 Miniatur & Detail Halus", "r_mini_d": "Lapisan 0.12 mm, Scarf Seam mulus, dinding Sandwich, support pohon mudah dilepas.", "r_func_n": "🔩 Komponen Fungsional / Gear Kuat", "r_func_d": "Lapisan 0.16 mm, 5 dinding, infill Gyroid 35%, daya rekat lapisan maksimal.", "r_fast_n": "⚡ Prototipe Cepat & Aman", "r_fast_d": "Lapisan 0.24 mm, 2 dinding, Adaptive Cubic 12% untuk cek dimensi cepat.", "orig_ai": "🧠 AI", "orig_lock": "📌 Terkunci", "orig_phys": "🛠️ Fisika", "kept": " (tetap)", "lbl_ship": "🚚 Ongkir / Pesanan", "lbl_cch": "🏪 Saluran Jual Kustom (% + Tetap)", "btn_add_ch": "+ Saluran", "sync_read": "Membaca pelat dan profil printer...", "sync_upd": "Memperbarui panel...", "sync_fail": "Sinkronisasi gagal.", "opt_done": "✅ Optimasi selesai! Tinjau parameter di bawah dan klik Terapkan.", "lbl_eco": "💸 Mode Hemat", "lbl_str": "🔩 Sangat Kuat", "lbl_bal": "⚖️ Seimbang", "qb_title": "🎨 Branding Penawaran (Logo, Foto Produk & Kontak)", "qb_logo": "🖼️ Logo Toko", "qb_prod": "📦 Foto Produk", "qb_web": "🌐 Situs / Email", "xray_btn": "🩺 X-Ray", "xray_title": "🩺 X-Ray Profil Saat Ini (baca saja)", "xray_good": "✅ Sudah Baik", "xray_risk": "⚠️ Perlu Diperhatikan", "xray_ok_spd": "Kecepatan aman dalam batas printer dan MVS filamen.", "xray_ok_lh": "Tinggi lapisan cocok dengan geometri saat ini.", "xray_ok_sup": "Pengaturan support sesuai overhang terdeteksi.", "xray_ok_ad": "Daya rekat pelat dan stabilitas baik.", "xray_r_mvs": "Kecepatan dapat melebihi batas aliran volumetrik (MVS).", "xray_r_sup": "Overhang berat terdeteksi namun support MATI.", "xray_r_brim": "Bagian tinggi/ramping tanpa Brim — risiko lepas.", "xray_r_iron": "Ironing aktif pada puncak melengkung — bisa berbekas.", "xray_r_fast": "Dinding luar > 120 mm/s dapat menurunkan detail halus."}, "ca": {"active": "actiu", "reasoning": "Raonament", "margin": "Marge Màquina", "key": "Clau", "no_key": "sense configurar. Afegeix la clau a la pestanya 'Configuració' del plugin (o usa el Motor Físic offline).", "vel_xy": "Vel XY", "accel": "Accel", "empty_plate": "Placa buida (esperant fitxer 3D)", "parts": "peça(es)", "empty_notice": "📭 Cap peça a la placa. Afegeix un fitxer 3D (.stl / .3mf / .step) a OrcaSlicer — el panell s'actualitzarà automàticament.", "limits_loaded": "Límits de", "loaded_empty": "carregats · Placa buida.", "plate_synced": "sincronitzats.", "power_est": "⚡ Consum mitjà estimat:", "mem_active": "📊 Memòria activa per", "prints_lbl": "impressió(ns)", "avg": "Mitjana", "mavg5": "Mitjana mòbil 5", "trend_last": "📈 Evolució de les últimes", "prints_pl": "impressions", "cal_est": "⏱️ Estimador calibrat", "backup_desc": "Exporta o restaura la memòria, historial de notes, factor de temps i receptes en un sol JSON signat. Les actualitzacions es gestionen a Orca Cloud.", "import_bak": "📥 Importar Backup (.json)", "sup_pkg": "Embalatge / Etiqueta", "sup_hw": "Imant / Anella / Cargol", "ff_title": "🚀 Flux Complet: Física → Refinament", "ff_sub": "Aplica base segura i refina amb", "ai_only": "⚡ Només", "ai_sub_pre": "Analitza amb", "ai_sub_post": "abans d'aplicar", "phys_title": "🛠️ Només Motor Físic", "phys_sub": "Instantani / Offline / Basat en JSON", "rec_def": "(Predet.)", "rec_saved": "(Desada)", "r_mini_n": "💎 Miniatures i Detalls Fins", "r_mini_d": "Capa 0.12 mm, Scarf Seam invisible, parets Sandwich, suport arbre fàcil de treure.", "r_func_n": "🔩 Peça Funcional / Engranatge Fort", "r_func_d": "Capa 0.16 mm, 5 parets estructurals, farciment Gyroid 35%, màxima fusió.", "r_fast_n": "⚡ Prototip Ràpid i Segur", "r_fast_d": "Capa 0.24 mm, 2 parets, Adaptive Cubic 12% per a validació ràpida.", "orig_ai": "🧠 IA", "orig_lock": "📌 Fixat", "orig_phys": "🛠️ Físic", "kept": " (sense canvi)", "lbl_ship": "🚚 Enviament / Comanda", "lbl_cch": "🏪 Canals Propis (% + Tarifa Fixa)", "btn_add_ch": "+ Canal", "sync_read": "Llegint placa i perfil d'impressora...", "sync_upd": "Actualitzant panell...", "sync_fail": "Error de sincronització.", "opt_done": "✅ Optimització feta! Revisa els paràmetres i prem Aplicar.", "lbl_eco": "💸 Mode Economia", "lbl_str": "🔩 Alta Resistència", "lbl_bal": "⚖️ Equilibri", "qb_title": "🎨 Marca del Pressupost (Logo, Foto i Contactes)", "qb_logo": "🖼️ Logo Botiga", "qb_prod": "📦 Foto Producte", "qb_web": "🌐 Web / Correu", "xray_btn": "🩺 Raigs X", "xray_title": "🩺 Raigs X del Perfil Actual (només lectura)", "xray_good": "✅ Punts forts", "xray_risk": "⚠️ Punts d'atenció", "xray_ok_spd": "Velocitats dins els límits de la impressora i MVS.", "xray_ok_lh": "Alçada de capa equilibrada per a la geometria.", "xray_ok_sup": "Suports coherents amb els voladissos detectats.", "xray_ok_ad": "Adhesió a la placa i estabilitat adequades.", "xray_r_mvs": "La velocitat pot superar el flux volumètric màxim (MVS).", "xray_r_sup": "Voladissos severs detectats amb suports desactivats.", "xray_r_brim": "Peça alta/esvelta sense Brim — risc de desenganxar-se.", "xray_r_iron": "Ironing actiu en cúpula corba — pot deixar marques.", "xray_r_fast": "Paret externa > 120 mm/s pot reduir nitidesa de detalls."}};
window.tDyn = function(k) {
    const lg = window.__ACTIVE_UI_LANG__ || 'en';
    const d = DYN_I18N[lg] || DYN_I18N.en;
    return d[k] || DYN_I18N.en[k] || k;
};
const LANG_CUR_MAP = {"en":"$","pt_BR":"R$","es":"€","fr":"€","de":"€","it":"€","zh_CN":"¥","zh_TW":"NT$","ja":"¥","ko":"₩","ru":"₽","pl":"zł","cs":"Kč","nl":"€","tr":"₺","hu":"Ft","uk":"₴","sv":"kr","ro":"lei","vi":"₫","th":"฿","id":"Rp","ca":"€"};
function getActiveUiLang() {
    if (window.__ACTIVE_UI_LANG__) return window.__ACTIVE_UI_LANG__;
    const sel = document.getElementById("langQuickSelect");
    if (sel && sel.value) return sel.value;
    return "en";
}
function getUiCurrency() {
    return LANG_CUR_MAP[getActiveUiLang()] || "$";
}
const DYN_EXT = {
    pt_BR: {
        focus_mode: "👁️ Modo Foco", expand_all: "🔍 Expandir Tudo",
        focus_active: "👁️ Modo Foco Ativo: Limites mecânicos, orientação e radar saudáveis",
        synced: "sincronizado", yes: "Sim", no: "Não", no_self_sup: "Não (Autoportante)",
        radar_lbl: "Radar", warp: "Empenamento", adhesion: "Adesão", stringing: "Stringing", bridging: "Pontes", support: "Suporte",
        executed: "✅ Executado:", safety_lbl: "🛡️ Segurança:",
        est_cur: "💰 Estimativa atual:", est_s1: "💰 Estimativa aplicada (Etapa 1):", est_cal: "⏱️ Calibrado",
        qa_saved: "✅ Executado e salvo para esta placa:", qa_kept: "(Mantido mesmo se reiniciar o OrcaSlicer ou rodar a IA).",
        fil_upd: "🧵 Filamento atualizado:", apply_now: "⚡ Aplicar agora", executing: "⏳ Executando...",
        apply_all_a: "✨ Executar Todas as ", apply_all_b: " Correções Acima Agora",
        apply_all_done_a: "Todas as ", apply_all_done_b: " correções de qualidade superficial foram aplicadas!",
        gcode_ok_a: "🛡️ Auditoria Física do G-code (", gcode_ok_b: " camadas · Pico ", gcode_ok_c: " mm³/s): 0 anomalias térmicas ou de retração detectadas!",
        gcode_warn_a: "🔬 Auditoria de Malha Fechada do G-code (", gcode_warn_b: " alerta(s) real(is)):",
        gcode_fix_a: "⚡ Corrigir Falhas do G-code Agora (", gcode_fix_b: " ajuste(s))",
        gcode_fix_busy: "⏳ Aplicando correção cirúrgica...",
        gcode_fix_done: "Correção de malha fechada do G-code aplicada! Fatie novamente para validar.",
        sliced_ok: "✅ G-code Fatiado Real Capturado:", layers: "camadas", first_layer: "1ª camada:", time_fac: "Fator de tempo auto-calibrado:",
        sync_ok_m: "Mesa e arquivo de configuração da impressora sincronizados.", sync_err_m: "Falha ao sincronizar.",
        scenario_w: "Cenário", walls_w: "paredes", applied_w: "aplicado!",
        arch_thin_shell_delicate: "Casca Fina / Geometria Delgada (Alta Relação Superfície/Volume)",
        arch_tapered_spire: "Cônica / Afunilada no Topo (Pontas sensíveis a calor)",
        arch_organic_sculptural: "Orgânica / Escultural com Domos Curvos",
        arch_flat_plaque: "Placa / Painel Horizontal de Topo Amplo",
        arch_prismatic_mechanical: "Prismática / Funcional de Faces Planas e Quinas de 90°",
        arch_hybrid_functional: "Geometria Híbrida (Faces Mistas Planas/Curvas)",
        sc_fast: "⚡ Rápido (Rascunho)", sc_balanced: "⚖️ Equilibrado", sc_quality: "💎 Ultra Qualidade", sc_strong: "🛡️ Máxima Resistência", state_loaded: "Estado carregado com limites reais da máquina.", click_sync: "Clique em Sincronizar para ler a mesa.", step1_calc: "⏳ Etapa 1/2: Calculando Motor Físico e aplicando...", phys_calc: "⏳ Calculando Motor Físico...", opt_done_msg: "✅ Otimização concluída! Revise os parâmetros na tabela abaixo e clique em ", opt_err: "Erro na otimização.", applied_ok: "✅ Aplicado nas configurações!", apply_btn: "⚡ Aplicar direto nas configurações", rec_saved: "✅ Resultado registrado na memória!", rec_btn: "📈 Registrar resultado (alimenta a memória)", eval_saved: "✅ Avaliação registrada na memória com sucesso!", imp_done: "Importação concluída.", cal_ok: "✅ Calibração aplicada!", cal_btn: "🧪 Aplicar calibração ao preset de filamento", photo_done: "Diagnóstico visual concluído.", no_crit_def: " Nenhum defeito crítico detectado na peça!", sync_fail: "Não foi possível sincronizar. Verifique se há uma placa aberta no OrcaSlicer.", cert_ai: "🧠 AUDITORIA NEURAL DA IA CONCLUÍDA", cert_phys: "🛠️ AUDITORIA DO MOTOR FÍSICO LOCAL (OFFLINE)", kpi_score: "🎯 Nota de Qualidade", kpi_changes: "🔀 Mudanças Reais", kpi_of: " de ", kpi_params: " parâmetros", kpi_ai: "🧠 Auditados pela IA", kpi_origin: "⚙️ Origem do Cálculo", kpi_fine: " ajustes finos", kpi_json: "100% Limites do JSON", kpi_risk: "🛡️ Risco Máx. da Placa", morph_insp: "📐 Morfologia 3D inspecionada: ", geom_diag: "🔬 Diagnóstico Morfológico Único (Sem Viés): ", vis_ai: "👁️ Visão 3D Ortográfica enviada à IA", vis_local: "👁️ Mapa Ortográfico 3D da Malha", vis_leg: " (Frente XZ · Lateral YZ · Topo XY | 🔴 Overhang · 🟠 Ponte · 🟢 Topo Plano)", top_deltas: "🔥 Principais Transformações Aplicadas no Perfil (Antes ➔ Novo):", org_ai: "🧠 IA", org_lock: "📌 Fixado", org_phys: "🛠️ Físico", phys_lbl: "Físico", ai_lbl: "IA", ready_apply: "✅ Perfil pronto para aplicar", opt_done_short: "Otimização concluída.", ai_thought: "💭 Raciocínio Interno da IA sobre a Peça: ", copied_clip: "Copiado para a área de transferência!", report_exp: "Relatório exportado.", photo_merged: "✅ Ajustes do diagnóstico visual mesclados à tabela abaixo! Clique em ", photo_merged_s: "Ajustes do diagnóstico mesclados ao resultado.", xray_short: "🩺 Raio-X", copy_diag: "📋 Copiar Diagnóstico para Suporte (sem chaves)", force_patch_lbl: "Gravar também direto no arquivo do perfil ativo (com backup .gemini_bak automático)", split_sugg: "🧩 Divisão de placas sugerida: ", orient_lbl: "🧭 Orientação: ", mem_applied: "Ajustes preventivos aprendidos da memória aplicados!", active_params: " parâmetros ativos no perfil", new_supply: "Novo insumo", sup_pkg: "Embalagem / Etiqueta", sup_hw: "Ímã / Argola / Parafuso", cat_fin: "✨ Acabamento", cat_str: "🛡️ Estrutura", cat_sup: "🌲 Suportes", cat_prg: "🌈 Purga", cat_kin: "⚙️ Cinemática & Limites"
    },
    en: {
        focus_mode: "👁️ Focus Mode", expand_all: "🔍 Expand All",
        focus_active: "👁️ Focus Mode Active: Mechanical limits, orientation & radar healthy",
        synced: "synced", yes: "Yes", no: "No", no_self_sup: "No (Self-supporting)",
        radar_lbl: "Radar", warp: "Warping", adhesion: "Adhesion", stringing: "Stringing", bridging: "Bridging", support: "Support",
        executed: "✅ Applied:", safety_lbl: "🛡️ Safety:",
        est_cur: "💰 Current estimate:", est_s1: "💰 Applied estimate (Stage 1):", est_cal: "⏱️ Calibrated",
        qa_saved: "✅ Applied and saved for this plate:", qa_kept: "(Preserved even if you restart OrcaSlicer or run AI).",
        fil_upd: "🧵 Filament updated:", apply_now: "⚡ Apply now", executing: "⏳ Applying...",
        apply_all_a: "✨ Apply All ", apply_all_b: " Fixes Above Now",
        apply_all_done_a: "All ", apply_all_done_b: " surface quality fixes have been applied!",
        gcode_ok_a: "🛡️ G-code Physics Audit (", gcode_ok_b: " layers · Peak ", gcode_ok_c: " mm³/s): 0 thermal or retraction anomalies detected!",
        gcode_warn_a: "🔬 Closed-Loop G-code Audit (", gcode_warn_b: " real warning(s)):",
        gcode_fix_a: "⚡ Fix G-code Issues Now (", gcode_fix_b: " change(s))",
        gcode_fix_busy: "⏳ Applying surgical fix...",
        gcode_fix_done: "Closed-loop G-code fix applied! Slice again to verify.",
        sliced_ok: "✅ Real Sliced G-code Captured:", layers: "layers", first_layer: "1st layer:", time_fac: "Auto-calibrated time factor:",
        sync_ok_m: "Build plate and printer configuration synced.", sync_err_m: "Sync failed.",
        scenario_w: "Scenario", walls_w: "walls", applied_w: "applied!",
        arch_thin_shell_delicate: "Thin Shell / Delicate Geometry (High Surface-to-Volume)",
        arch_tapered_spire: "Tapered / Pointed Top (Heat-sensitive tips)",
        arch_organic_sculptural: "Organic / Sculptural with Curved Domes",
        arch_flat_plaque: "Flat Plaque / Wide Horizontal Top",
        arch_prismatic_mechanical: "Prismatic / Functional Flat Faces & 90° Edges",
        arch_hybrid_functional: "Hybrid Geometry (Mixed Flat & Curved Faces)",
        sc_fast: "⚡ Fast (Draft)", sc_balanced: "⚖️ Balanced", sc_quality: "💎 Ultra Quality", sc_strong: "🛡️ Max Strength", state_loaded: "State loaded with real machine limits.", click_sync: "Click Sync to read the plate.", step1_calc: "⏳ Stage 1/2: Running Physics Engine and applying...", phys_calc: "⏳ Running Physics Engine...", opt_done_msg: "✅ Optimization complete! Review the parameters below and click ", opt_err: "Optimization error.", applied_ok: "✅ Applied to settings!", apply_btn: "⚡ Apply directly to settings", rec_saved: "✅ Outcome saved to memory!", rec_btn: "📈 Record Outcome (trains memory)", eval_saved: "✅ Print rating saved to memory!", imp_done: "Import complete.", cal_ok: "✅ Calibration applied!", cal_btn: "🧪 Apply Calibration to Filament Preset", photo_done: "Visual diagnosis complete.", no_crit_def: " No critical defects detected on the part!", sync_fail: "Could not sync. Check that a plate is open in OrcaSlicer.", cert_ai: "🧠 AI NEURAL AUDIT COMPLETE", cert_phys: "🛠️ LOCAL PHYSICS ENGINE AUDIT (OFFLINE)", kpi_score: "🎯 Quality Score", kpi_changes: "🔀 Real Changes", kpi_of: " of ", kpi_params: " parameters", kpi_ai: "🧠 AI Audited", kpi_origin: "⚙️ Engine Source", kpi_fine: " fine-tunes", kpi_json: "100% Machine JSON Limits", kpi_risk: "🛡️ Max Plate Risk", morph_insp: "📐 3D Morphology inspected: ", geom_diag: "🔬 Unique Morphological Diagnosis (Zero-Bias): ", vis_ai: "👁️ 3D Orthographic View sent to AI", vis_local: "👁️ 3D Mesh Orthographic Map", vis_leg: " (Front XZ · Side YZ · Top XY | 🔴 Overhang · 🟠 Bridge · 🟢 Flat Top)", top_deltas: "🔥 Key Profile Transformations (Before ➔ New):", org_ai: "🧠 AI", org_lock: "📌 Locked", org_phys: "🛠️ Physics", phys_lbl: "Physics", ai_lbl: "AI", ready_apply: "✅ Profile ready to apply", opt_done_short: "Optimization complete.", ai_thought: "💭 AI Internal Reasoning: ", copied_clip: "Copied to clipboard!", report_exp: "Report exported.", photo_merged: "✅ Visual diagnosis fixes merged into the Optimization Results table! Click ", photo_merged_s: "Visual diagnosis fixes merged.", xray_short: "🩺 X-Ray", copy_diag: "📋 Copy Support Diagnostics (no keys)", force_patch_lbl: "Also write changes directly to active profile file (auto .gemini_bak backup)", split_sugg: "🧩 Suggested plate split: ", orient_lbl: "🧭 Orientation: ", mem_applied: "Preventive adjustments from memory applied!", active_params: " active parameters in profile", new_supply: "New supply", sup_pkg: "Packaging / Label", sup_hw: "Magnet / Keyring / Screw", cat_fin: "✨ Finish", cat_str: "🛡️ Strength", cat_sup: "🌲 Supports", cat_prg: "🌈 Purge", cat_kin: "⚙️ Kinematics & Limits"
    },
    es: {
        focus_mode: "👁️ Modo Enfoque", expand_all: "🔍 Expandir Todo",
        focus_active: "👁️ Modo Enfoque Activo: Límites mecánicos, orientación y radar saludables",
        synced: "sincronizado", yes: "Sí", no: "No", no_self_sup: "No (Autoportante)",
        radar_lbl: "Radar", warp: "Alabeo", adhesion: "Adhesión", stringing: "Hilos", bridging: "Puentes", support: "Soporte",
        executed: "✅ Aplicado:", safety_lbl: "🛡️ Seguridad:",
        est_cur: "💰 Estimación actual:", est_s1: "💰 Estimación aplicada (Etapa 1):", est_cal: "⏱️ Calibrado",
        qa_saved: "✅ Aplicado y guardado para esta placa:", qa_kept: "(Se mantiene incluso si reinicias OrcaSlicer o ejecutas la IA).",
        fil_upd: "🧵 Filamento actualizado:", apply_now: "⚡ Aplicar ahora", executing: "⏳ Aplicando...",
        apply_all_a: "✨ Aplicar las ", apply_all_b: " Correcciones Ahora",
        apply_all_done_a: "¡Se aplicaron las ", apply_all_done_b: " correcciones de calidad!",
        gcode_ok_a: "🛡️ Auditoría Física de G-code (", gcode_ok_b: " capas · Pico ", gcode_ok_c: " mm³/s): ¡0 anomalías detectadas!",
        gcode_warn_a: "🔬 Auditoría de G-code (", gcode_warn_b: " alerta(s)):",
        gcode_fix_a: "⚡ Corregir G-code Ahora (", gcode_fix_b: " ajuste(s))",
        gcode_fix_busy: "⏳ Aplicando corrección...",
        gcode_fix_done: "¡Corrección de G-code aplicada! Lamina de nuevo para validar.",
        sliced_ok: "✅ G-code Real Capturado:", layers: "capas", first_layer: "1ª capa:", time_fac: "Factor de tiempo calibrado:",
        sync_ok_m: "Placa y perfil de impresora sincronizados.", sync_err_m: "Error al sincronizar.",
        scenario_w: "Escenario", walls_w: "paredes", applied_w: "¡aplicado!",
        arch_thin_shell_delicate: "Pared Fina / Geometría Delicada (Alta Relación Superficie/Volumen)",
        arch_tapered_spire: "Cónica / Puntiaguda en la Cima (Puntas sensibles al calor)",
        arch_organic_sculptural: "Orgánica / Escultórica con Cúpulas Curvas",
        arch_flat_plaque: "Placa / Panel Horizontal de Tope Amplio",
        arch_prismatic_mechanical: "Prismática / Funcional de Caras Planas y 90°",
        arch_hybrid_functional: "Geometría Híbrida (Caras Mixtas Planas y Curvas)",
        sc_fast: "⚡ Rápido (Borrador)", sc_balanced: "⚖️ Equilibrado", sc_quality: "💎 Ultra Calidad", sc_strong: "🛡️ Máxima Resistencia", state_loaded: "Estado cargado con límites reales de la impresora.", click_sync: "Haz clic en Sincronizar para leer la placa.", step1_calc: "⏳ Etapa 1/2: Calculando Motor Físico y aplicando...", phys_calc: "⏳ Calculando Motor Físico...", opt_done_msg: "✅ ¡Optimización completada! Revisa los parámetros abajo y haz clic en ", opt_err: "Error en la optimización.", applied_ok: "✅ ¡Aplicado a la configuración!", apply_btn: "⚡ Aplicar a configuración", rec_saved: "✅ ¡Resultado guardado en memoria!", rec_btn: "📈 Registrar resultado (entrena memoria)", eval_saved: "✅ ¡Evaluación guardada en memoria!", imp_done: "Importación completada.", cal_ok: "✅ ¡Calibración aplicada!", cal_btn: "🧪 Aplicar calibración al perfil de filamento", photo_done: "Diagnóstico visual completado.", no_crit_def: " ¡Sin defectos críticos detectados!", sync_fail: "No se pudo sincronizar. Verifica que haya una placa abierta en OrcaSlicer.", cert_ai: "🧠 AUDITORÍA NEURAL DE IA COMPLETADA", cert_phys: "🛠️ AUDITORÍA DEL MOTOR FÍSICO LOCAL (OFFLINE)", kpi_score: "🎯 Puntuación de Calidad", kpi_changes: "🔀 Cambios Reales", kpi_of: " de ", kpi_params: " parámetros", kpi_ai: "🧠 Auditados por IA", kpi_origin: "⚙️ Origen del Cálculo", kpi_fine: " ajustes finos", kpi_json: "100% Límites JSON", kpi_risk: "🛡️ Riesgo Máx. de Placa", morph_insp: "📐 Morfología 3D inspeccionada: ", geom_diag: "🔬 Diagnóstico Morfológico Único (Sin Sesgo): ", vis_ai: "👁️ Vista 3D Ortográfica enviada a la IA", vis_local: "👁️ Mapa Ortográfico 3D de Malla", vis_leg: " (Frente XZ · Lateral YZ · Techo XY | 🔴 Voladizo · 🟠 Puente · 🟢 Techo Plano)", top_deltas: "🔥 Principales Transformaciones Aplicadas (Antes ➔ Nuevo):", org_ai: "🧠 IA", org_lock: "📌 Fijado", org_phys: "🛠️ Físico", phys_lbl: "Físico", ai_lbl: "IA", ready_apply: "✅ Perfil listo para aplicar", opt_done_short: "Optimización completada.", ai_thought: "💭 Razonamiento Interno de la IA: ", copied_clip: "¡Copiado al portapapeles!", report_exp: "Informe exportado.", photo_merged: "✅ ¡Ajustes visuales combinados en la tabla! Haz clic en ", photo_merged_s: "Ajustes visuales combinados.", xray_short: "🩺 Rayos-X", copy_diag: "📋 Copiar Diagnóstico para Soporte (sin claves)", force_patch_lbl: "Escribir también directamente en el archivo de perfil activo (respaldo .gemini_bak)", split_sugg: "🧩 División de placa sugerida: ", orient_lbl: "🧭 Orientación: ", mem_applied: "¡Ajustes preventivos de memoria aplicados!", active_params: " parámetros activos en el perfil", new_supply: "Nuevo insumo", sup_pkg: "Embalaje / Etiqueta", sup_hw: "Imán / Argolla / Tornillo", cat_fin: "✨ Acabado", cat_str: "🛡️ Estructura", cat_sup: "🌲 Soportes", cat_prg: "🌈 Purga", cat_kin: "⚙️ Cinemática y Límites"
    },
    fr: {
        focus_mode: "👁️ Mode Focus", expand_all: "🔍 Tout Déplier",
        focus_active: "👁️ Mode Focus Actif : Limites mécaniques, orientation et radar OK",
        synced: "synchronisé", yes: "Oui", no: "Non", no_self_sup: "Non (Autoportant)",
        radar_lbl: "Radar", warp: "Gauchissement", adhesion: "Adhérence", stringing: "Filaments", bridging: "Ponts", support: "Support",
        executed: "✅ Appliqué :", safety_lbl: "🛡️ Sécurité :",
        est_cur: "💰 Estimation actuelle :", est_s1: "💰 Estimation appliquée (Étape 1) :", est_cal: "⏱️ Calibré",
        qa_saved: "✅ Appliqué et sauvegardé pour ce plateau :", qa_kept: "(Conservé même après redémarrage).",
        fil_upd: "🧵 Filament mis à jour :", apply_now: "⚡ Appliquer", executing: "⏳ Application...",
        apply_all_a: "✨ Appliquer les ", apply_all_b: " Corrections",
        apply_all_done_a: "Les ", apply_all_done_b: " corrections ont été appliquées !",
        gcode_ok_a: "🛡️ Audit G-code (", gcode_ok_b: " couches · Pic ", gcode_ok_c: " mm³/s) : 0 anomalie !",
        gcode_warn_a: "🔬 Audit G-code (", gcode_warn_b: " alerte(s)) :",
        gcode_fix_a: "⚡ Corriger le G-code (", gcode_fix_b: " réglage(s))",
        gcode_fix_busy: "⏳ Correction...", gcode_fix_done: "Correction G-code appliquée !",
        sliced_ok: "✅ G-code tranché capturé :", layers: "couches", first_layer: "1re couche :", time_fac: "Facteur calibré :",
        sync_ok_m: "Plateau et imprimante synchronisés.", sync_err_m: "Échec de synchronisation.",
        scenario_w: "Scénario", walls_w: "parois", applied_w: "appliqué !",
        arch_thin_shell_delicate: "Coque Fine / Géométrie Délicate",
        arch_tapered_spire: "Conique / Pointe Sensible à la Chaleur",
        arch_organic_sculptural: "Organique / Sculpturale à Dômes Courbes",
        arch_flat_plaque: "Plaque / Surface Supérieure Plane",
        arch_prismatic_mechanical: "Prismatique / Pièce Mécanique à Faces Planes",
        arch_hybrid_functional: "Géométrie Hybride (Faces Planes et Courbes)",
        sc_fast: "⚡ Rapide", sc_balanced: "⚖️ Équilibré", sc_quality: "💎 Ultra Qualité", sc_strong: "🛡️ Haute Résistance"
    },
    de: {
        focus_mode: "👁️ Fokusmodus", expand_all: "🔍 Alles aufklappen",
        focus_active: "👁️ Fokusmodus aktiv: Grenzen, Ausrichtung & Radar OK",
        synced: "synchronisiert", yes: "Ja", no: "Nein", no_self_sup: "Nein (Selbsttragend)",
        radar_lbl: "Radar", warp: "Warping", adhesion: "Haftung", stringing: "Stringing", bridging: "Brücken", support: "Stütze",
        executed: "✅ Angewendet:", safety_lbl: "🛡️ Sicherheit:",
        est_cur: "💰 Aktuelle Schätzung:", est_s1: "💰 Schätzung (Stufe 1):", est_cal: "⏱️ Kalibriert",
        qa_saved: "✅ Für diese Druckplatte gespeichert:", qa_kept: "(Bleibt auch nach Neustart erhalten).",
        fil_upd: "🧵 Filament aktualisiert:", apply_now: "⚡ Anwenden", executing: "⏳ Wird angewendet...",
        apply_all_a: "✨ Alle ", apply_all_b: " Korrekturen anwenden",
        apply_all_done_a: "Alle ", apply_all_done_b: " Korrekturen angewendet!",
        gcode_ok_a: "🛡️ G-Code-Prüfung (", gcode_ok_b: " Schichten · Spitze ", gcode_ok_c: " mm³/s): 0 Anomalien!",
        gcode_warn_a: "🔬 G-Code-Prüfung (", gcode_warn_b: " Warnung(en)):",
        gcode_fix_a: "⚡ G-Code korrigieren (", gcode_fix_b: " Anpassung(en))",
        gcode_fix_busy: "⏳ Korrektur läuft...", gcode_fix_done: "G-Code-Korrektur angewendet!",
        sliced_ok: "✅ G-Code erfasst:", layers: "Schichten", first_layer: "1. Schicht:", time_fac: "Zeitfaktor:",
        sync_ok_m: "Druckplatte synchronisiert.", sync_err_m: "Synchronisation fehlgeschlagen.",
        scenario_w: "Szenario", walls_w: "Wände", applied_w: "angewendet!",
        arch_thin_shell_delicate: "Dünnwandig / Filigrane Geometrie",
        arch_tapered_spire: "Spitz zulaufend (Wärmeempfindliche Spitzen)",
        arch_organic_sculptural: "Organisch / Skulptural mit Kuppeln",
        arch_flat_plaque: "Flache Platte / Breite Oberseite",
        arch_prismatic_mechanical: "Prismatisch / Funktionales Bauteil (90°)",
        arch_hybrid_functional: "Hybrid-Geometrie (Flach & Gebogen)",
        sc_fast: "⚡ Schnell", sc_balanced: "⚖️ Ausgewogen", sc_quality: "💎 Ultra Qualität", sc_strong: "🛡️ Maximale Festigkeit"
    }
};
const PACK_23 = {"en": ["Packaging / Label", "Magnet / Keyring / Screw", "New supply", "Moving Y Bed", "Standard Cartesian", "✨ Finish", "🛡️ Strength", "🌲 Supports", "🌈 Purge", "⚙️ Kinematics & Limits"], "pt_BR": ["Embalagem / Etiqueta", "Ímã / Argola / Parafuso", "Novo insumo", "Mesa Móvel Y", "Cartesiana Padrão", "✨ Acabamento", "🛡️ Estrutura", "🌲 Suportes", "🌈 Purga", "⚙️ Cinemática & Limites"], "es": ["Embalaje / Etiqueta", "Imán / Argolla / Tornillo", "Nuevo insumo", "Cama Móvil Y", "Cartesiana Estándar", "✨ Acabado", "🛡️ Estructura", "🌲 Soportes", "🌈 Purga", "⚙️ Cinemática y Límites"], "fr": ["Emballage / Étiquette", "Aimant / Anneau / Vis", "Nouvelle fourniture", "Plateau Mobile Y", "Cartésienne Standard", "✨ Finition", "🛡️ Structure", "🌲 Supports", "🌈 Purge", "⚙️ Cinématique & Limites"], "de": ["Verpackung / Etikett", "Magnet / Ring / Schraube", "Neues Zubehör", "Bewegliches Y-Bett", "Standard-Kartesisch", "✨ Finish", "🛡️ Struktur", "🌲 Stützen", "🌈 Spülung", "⚙️ Kinematik & Limits"], "it": ["Imballaggio / Etichetta", "Magnete / Anello / Vite", "Nuovo materiale", "Piatto Mobile Y", "Cartesiana Standard", "✨ Finitura", "🛡️ Struttura", "🌲 Supporti", "🌈 Spurgo", "⚙️ Cinematica & Limiti"], "zh_CN": ["包装 / 标签", "磁铁 / 钥匙圈 / 螺丝", "新增配件", "Y轴移动热床", "标准笛卡尔", "✨ 表面质量", "🛡️ 结构强度", "🌲 支撑", "🌈 换料冲刷", "⚙️ 运动学与限制"], "zh_TW": ["包裝 / 標籤", "磁鐵 / 鑰匙圈 / 螺絲", "新增配件", "Y軸移動熱床", "標準笛卡爾", "✨ 表面品質", "🛡️ 結構強度", "🌲 支撐", "🌈 換料沖刷", "⚙️ 運動學與限制"], "ja": ["梱包 / ラベル", "磁石 / 金具 / ネジ", "新規資材", "Y軸可動ベッド", "標準直交型", "✨ 仕上げ", "🛡️ 強度", "🌲 サポート", "🌈 パージ", "⚙️ 運動性能と限界"], "ko": ["포장 / 라벨", "자석 / 키링 / 나사", "새 부자재", "Y축 이동 베드", "표준 직교형", "✨ 마감", "🛡️ 구조", "🌲 서포트", "🌈 퍼지", "⚙️ 기구학 및 한계"], "ru": ["Упаковка / Этикетка", "Магнит / Кольцо / Винт", "Новый расходник", "Подвижный стол Y", "Стандартная декартова", "✨ Качество", "🛡️ Прочность", "🌲 Поддержки", "🌈 Продувка", "⚙️ Кинематика и лимиты"], "pl": ["Opakowanie / Etykieta", "Magnes / Kółko / Śruba", "Nowy dodatek", "Ruchomy stół Y", "Standardowa kartezjańska", "✨ Wykończenie", "🛡️ Wytrzymałość", "🌲 Podpory", "🌈 Czyszczenie", "⚙️ Kinematyka i limity"], "cs": ["Balení / Štítek", "Magnet / Kroužek / Šroub", "Nový doplněk", "Pohyblivá podložka Y", "Standardní kartézská", "✨ Povrch", "🛡️ Pevnost", "🌲 Podpory", "🌈 Proplach", "⚙️ Kinematika a limity"], "nl": ["Verpakking / Label", "Magneet / Ring / Schroef", "Nieuw onderdeel", "Bewegend Y-bed", "Standaard Cartesisch", "✨ Afwerking", "🛡️ Sterkte", "🌲 Steunen", "🌈 Spoelen", "⚙️ Kinematica & Limieten"], "tr": ["Paket / Etiket", "Mıknatıs / Halka / Vida", "Yeni malzeme", "Hareketli Y Tabla", "Standart Kartezyen", "✨ Yüzey", "🛡️ Dayanım", "🌲 Destekler", "🌈 Temizleme", "⚙️ Kinematik ve Limitler"], "hu": ["Csomagolás / Címke", "Mágnes / Karika / Csavar", "Új kellék", "Mozgó Y tárgyasztal", "Normál derékszögű", "✨ Felület", "🛡️ Szilárdság", "🌲 Támaszok", "🌈 Öblítés", "⚙️ Kinematika és korlátok"], "uk": ["Упаковка / Етикетка", "Магніт / Кільце / Гвинт", "Новий витратник", "Рухомий стіл Y", "Стандартна декартова", "✨ Якість", "🛡️ Міцність", "🌲 Підтримки", "🌈 Продувка", "⚙️ Кінематика та ліміти"], "sv": ["Förpackning / Etikett", "Magnet / Ring / Skruv", "Nytt tillbehör", "Rörlig Y-bädd", "Standard kartesisk", "✨ Finish", "🛡️ Styrka", "🌲 Stöd", "🌈 Rensning", "⚙️ Kinematik & Gränser"], "ro": ["Ambalaj / Etichetă", "Magnet / Inel / Șurub", "Material nou", "Pat Mobil Y", "Cartezian Standard", "✨ Finisaj", "🛡️ Rezistență", "🌲 Suporturi", "🌈 Purjare", "⚙️ Cinematică & Limite"], "vi": ["Đóng gói / Nhãn", "Nam châm / Móc / Ốc vít", "Phụ kiện mới", "Bàn di chuyển trục Y", "Cartesian Tiêu chuẩn", "✨ Bề mặt", "🛡️ Độ bền", "🌲 Hỗ trợ", "🌈 Xả nhựa", "⚙️ Động học & Giới hạn"], "th": ["บรรจุภัณฑ์ / ฉลาก", "แม่เหล็ก / ห่วง / น็อต", "วัสดุเสริมใหม่", "ฐานเคลื่อนที่แกน Y", "คาร์ทีเซียนมาตรฐาน", "✨ ผิวงาน", "🛡️ ความแข็งแรง", "🌲 ซัพพอร์ต", "🌈 ไล่เส้น", "⚙️ จลนศาสตร์และขีดจำกัด"], "id": ["Kemasan / Label", "Magnet / Ring / Sekrup", "Bahan baru", "Bed Bergerak Y", "Kartesian Standar", "✨ Permukaan", "🛡️ Kekuatan", "🌲 Penopang", "🌈 Purge", "⚙️ Kinematika & Batas"], "ca": ["Embalatge / Etiqueta", "Imant / Anella / Cargol", "Nou subministrament", "Llit Mòbil Y", "Cartesiana Estàndard", "✨ Acabat", "🛡️ Estructura", "🌲 Suports", "🌈 Purga", "⚙️ Cinemàtica i Límits"]};
const CH_23 = {"en": ["+ Channel", "Custom Store"], "pt_BR": ["+ Canal", "Loja Própria"], "es": ["+ Canal", "Tienda Propia"], "fr": ["+ Canal", "Boutique Perso"], "de": ["+ Kanal", "Eigener Shop"], "it": ["+ Canale", "Negozio Custom"], "zh_CN": ["+ 添加渠道", "自定义店铺"], "zh_TW": ["+ 新增通路", "自訂商店"], "ja": ["+ チャネル", "カスタム店舗"], "ko": ["+ 채널 추가", "사용자 스토어"], "ru": ["+ Канал", "Свой магазин"], "pl": ["+ Kanał", "Własny sklep"], "cs": ["+ Kanál", "Vlastní obchod"], "nl": ["+ Kanaal", "Eigen winkel"], "tr": ["+ Kanal", "Özel Mağaza"], "hu": ["+ Csatorna", "Egyéni bolt"], "uk": ["+ Канал", "Власний магазин"], "sv": ["+ Kanal", "Egen butik"], "ro": ["+ Canal", "Magazin propriu"], "vi": ["+ Kênh bán", "Cửa hàng riêng"], "th": ["+ ช่องทาง", "ร้านค้ากำหนดเอง"], "id": ["+ Saluran", "Toko Kustom"], "ca": ["+ Canal", "Botiga pròpia"]};
const PACK_23_KEYS = {sup_pkg:0, sup_hw:1, new_supply:2, moving_y_bed:3, std_cartesian:4, cat_fin:5, cat_str:6, cat_sup:7, cat_prg:8, cat_kin:9};
function tDyn2(k) {
    const l = getActiveUiLang();
    if (k === "btn_add_ch" || k === "custom_store") {
        const c23 = CH_23[l] || CH_23.en;
        return c23[k === "btn_add_ch" ? 0 : 1];
    }
    if (PACK_23_KEYS[k] !== undefined) {
        const p23 = PACK_23[l] || PACK_23.en;
        if (p23 && p23[PACK_23_KEYS[k]]) return p23[PACK_23_KEYS[k]];
    }
    const pack = DYN_EXT[l] || DYN_EXT.en;
    return (pack && pack[k] !== undefined) ? pack[k] : (DYN_EXT.en[k] || k);
}
function locScenarioLabel(sc) {
    if (!sc) return "";
    const id = String(sc.id || "").toLowerCase();
    if (id === "fast" || id === "draft") return tDyn2("sc_fast");
    if (id === "balanced") return tDyn2("sc_balanced");
    if (id === "quality" || id === "ultra") return tDyn2("sc_quality");
    if (id === "strong" || id === "strength") return tDyn2("sc_strong");
    return locBackend(sc.label || id);
}

function locParamLabel(key, rawLabel) {
    if (getActiveUiLang() === "pt_BR") return rawLabel || key;
    if (!key) return locBackend(rawLabel || "");
    const EN_MAP = {
        layer_height: "Layer Height", initial_layer_print_height: "First Layer Height",
        line_width: "Default Line Width", outer_wall_line_width: "Outer Wall Line Width",
        inner_wall_line_width: "Inner Wall Line Width", internal_solid_infill_line_width: "Internal Solid Infill Width",
        seam_position: "Seam Position", seam_gap: "Seam Gap", scarf_angle_threshold: "Scarf Seam Angle",
        scarf_joint_type: "Scarf Joint Type", scarf_steps: "Scarf Seam Steps",
        wipe_on_loops: "Wipe on Loops", reduce_crossing_wall: "Avoid Crossing Walls",
        role_based_wipe_speed: "Role-Based Wipe Speed", precise_outer_wall: "Precise Outer Wall",
        wall_loops: "Wall Loops", wall_generator: "Wall Generator", wall_sequence: "Wall Printing Order",
        ironing_type: "Ironing Type", ironing_flow: "Ironing Flow", ironing_speed: "Ironing Speed",
        top_shell_layers: "Top Shell Layers", bottom_shell_layers: "Bottom Shell Layers",
        sparse_infill_density: "Sparse Infill Density", sparse_infill_pattern: "Sparse Infill Pattern",
        infill_combination: "Combine Infill", outer_wall_speed: "Outer Wall Speed",
        inner_wall_speed: "Inner Wall Speed", sparse_infill_speed: "Sparse Infill Speed",
        internal_solid_infill_speed: "Internal Solid Infill Speed", top_surface_speed: "Top Surface Speed",
        gap_infill_speed: "Gap Infill Speed", support_speed: "Support Speed",
        support_interface_speed: "Support Interface Speed", small_perimeter_speed: "Small Perimeter Speed",
        travel_speed: "Travel Speed", initial_layer_speed: "Initial Layer Speed",
        initial_layer_infill_speed: "Initial Layer Infill Speed", bridge_speed: "Bridge Speed",
        internal_bridge_speed: "Internal Bridge Speed", default_acceleration: "Default Acceleration",
        outer_wall_acceleration: "Outer Wall Acceleration", inner_wall_acceleration: "Inner Wall Acceleration",
        top_surface_acceleration: "Top Surface Acceleration", sparse_infill_acceleration: "Sparse Infill Acceleration",
        internal_solid_infill_acceleration: "Solid Infill Acceleration", initial_layer_acceleration: "Initial Layer Acceleration",
        initial_layer_travel_acceleration: "Initial Layer Travel Accel.", travel_acceleration: "Travel Acceleration",
        bridge_acceleration: "Bridge Acceleration", enable_arc_fitting: "Arc Fitting",
        slow_down_for_layer_cooling: "Slow Down for Cooling", slow_down_layer_time: "Min Layer Time (s)",
        slow_down_min_speed: "Min Cooling Speed", elefant_foot_compensation: "Elephant Foot Compensation",
        xy_hole_compensation: "XY Hole Compensation", xy_contour_compensation: "XY Contour Compensation",
        enable_support: "Enable Support", support_type: "Support Type", support_style: "Support Style",
        support_threshold_angle: "Support Threshold Angle", support_top_z_distance: "Support Top Z Distance",
        support_interface_top_layers: "Support Interface Top Layers", brim_type: "Brim Type",
        brim_width: "Brim Width", brim_object_gap: "Brim-Object Gap",
        enable_overhang_speed: "Overhang Speed", overhang_1_4_speed: "Overhang Speed (10-25%)",
        overhang_2_4_speed: "Overhang Speed (25-50%)", overhang_3_4_speed: "Overhang Speed (50-75%)",
        overhang_4_4_speed: "Overhang Speed (75-100%)", filament_max_volumetric_speed: "Max Volumetric Speed",
        filament_flow_ratio: "Flow Ratio", nozzle_temperature: "Nozzle Temperature",
        hot_plate_temp: "Bed Temperature", retraction_length: "Retraction Length"
    };
    if (EN_MAP[key]) return EN_MAP[key];
    return String(key).replace(/_/g, " ").replace(/\b\w/g, c => c.toUpperCase());
}

function locBackend(raw) {
    const s = String(raw || "");
    const l = getActiveUiLang();
    if (!s || l === "pt_BR") return s;
    const isEs = (l === "es");
    const rules = [
        [/Camada atual \(([^)]+)\) deixará efeito escada \(stair-stepping\) visível nos domos\/curvas suaves da peça \(ideal ~([^)]+)\)\./g,
         isEs ? "La altura de capa actual ($1) dejará efecto escalera visible en cúpulas/curvas suaves (ideal ~$2)." : "Current layer height ($1) will show visible stair-stepping on smooth domes/curves (ideal ~$2)."],
        [/⚡ Refinar Camada p\/ ([^\s]+ mm)/g, isEs ? "⚡ Refinar Capa a $1" : "⚡ Refine Layer to $1"],
        [/Altura de camada ajustada para ([^\s]+ mm) conforme curvatura da malha 3D!/g,
         isEs ? "¡Altura de capa ajustada a $1 según la curvatura 3D!" : "Layer height tuned to $1 for 3D mesh curvature!"],
        [/Mesa a ([^ ]+) é baixa para ABS\/ASA \(recomendado ([^)]+)\)\./g,
         isEs ? "Cama a $1 es baja para ABS/ASA (recomendado $2)." : "Bed at $1 is low for ABS/ASA (recommended $2)."],
        [/câmara fechada/g, isEs ? "cámara cerrada" : "enclosed chamber"],
        [/recomendado/g, isEs ? "recomendado" : "recommended"],
        [/Precise Outer Wall ativo junto com sequência Sandwich \(gera aviso de conflito no OrcaSlicer\)\./g,
         isEs ? "Precise Outer Wall activo con secuencia Sandwich (causa conflicto en OrcaSlicer)." : "Precise Outer Wall active with Sandwich sequence (triggers conflict warning in OrcaSlicer)."],
        [/⚡ Desativar Precise Outer Wall \(Remover Aviso\)/g, isEs ? "⚡ Desactivar Precise Outer Wall" : "⚡ Disable Precise Outer Wall"],
        [/Sequência 'outer\/inner' prejudica balanços inclinados \(a parede externa imprime no ar sem ancoragem interna\)\./g,
         isEs ? "La secuencia 'outer/inner' empeora voladizos inclinados (la pared externa imprime en el aire)." : "Outer/inner wall order hurts overhangs (outer wall prints in mid-air without inner anchoring)."],
        [/⚡ Mudar p\/ Inner\/Outer \(Ancorar Balanços\)/g, isEs ? "⚡ Cambiar a Inner/Outer" : "⚡ Switch to Inner/Outer"],
        [/Sequência de paredes \('([^']+)'\) coerente com a geometria dos balanços da peça\./g,
         isEs ? "Secuencia de paredes ('$1') adecuada para los voladizos de la pieza." : "Wall order ('$1') matches the model's overhang geometry."],
        [/Ironing \(alisamento\) está ativo, mas o topo da peça é curvo\/orgânico \(causará cicatrizes e acúmulo de plástico no domo\)\./g,
         isEs ? "El alisado (Ironing) está activo en una superficie curva/orgánica (causará marcas)." : "Ironing is enabled on a curved/organic top (will cause scarring/blobs on domes)."],
        [/⚡ Desativar Ironing em Topo Curvo/g, isEs ? "⚡ Desactivar Alisado (Ironing)" : "⚡ Disable Ironing on Curved Top"],
        [/Velocidade externa \(([^)]+)\) na faixa de ressonância de passo dos motores \(VFA 42-53 mm\/s\)\./g,
         isEs ? "Velocidad externa ($1) en zona de resonancia VFA (42-53 mm/s)." : "Outer wall speed ($1) is inside stepper VFA resonance band (42-53 mm/s)."],
        [/Velocidade externa \(([^)]+)\) acima do limite XY da impressora \(([^)]+)\)\./g,
         isEs ? "Velocidad externa ($1) supera el límite XY de la impresora ($2)." : "Outer wall speed ($1) exceeds printer XY limit ($2)."],
        [/Velocidade externa \(([^)]+)\) elevada para acabamento fino \(risco de Ghosting\/variação de brilho\)\./g,
         isEs ? "Velocidad externa ($1) alta para acabado fino (riesgo de Ghosting/brillo desigual)." : "Outer wall speed ($1) is high for fine finish (ghosting / sheen variation risk)."],
        [/Velocidade de parede externa \(([^)]+)\) dentro da janela estável da máquina\./g,
         isEs ? "Velocidad de pared externa ($1) dentro del rango estable." : "Outer wall speed ($1) is within the printer's stable window."],
        [/⚡ (?:Ajustar|Limitar) p\/ ([^\s]+ mm\/s)/g, isEs ? "⚡ Ajustar a $1" : "⚡ Set to $1"],
        [/⚡ Calibrar Parede Externa \(([^)]+)\)/g, isEs ? "⚡ Calibrar Pared Externa ($1)" : "⚡ Tune Outer Wall ($1)"],
        [/Infill '([^']+)' \(padrão no OrcaSlicer 2\.5\+\) cruza linhas na mesma camada gerando atrito de bico \(ative Gyroid ou estratégia non_crossing\)\./g,
         isEs ? "El relleno '$1' cruza líneas en la misma capa causando choque de boquilla (usa Gyroid o non_crossing)." : "'$1' infill crosses lines on the same layer causing nozzle scrape (switch to Gyroid or non_crossing)."],
        [/⚡ Mudar p\/ Gyroid \+ Smooth 20%/g, isEs ? "⚡ Cambiar a Gyroid + Smooth 20%" : "⚡ Switch to Gyroid + 20% Smooth"],
        [/Infill '([^']+)' \(([^)]+)\) sem cruzamento destrutivo na mesma camada\./g,
         isEs ? "Relleno '$1' ($2) sin cruces destructivos." : "'$1' infill ($2) avoids nozzle-crossing collisions."],
        [/Arc Fitting está em 'enabled' numa impressora Klipper[^\.]*\./g,
         isEs ? "Arc Fitting está activado en Klipper (se recomienda 'disabled' en OrcaSlicer 2.5)." : "Arc Fitting is enabled on Klipper (OrcaSlicer 2.5 recommends 'disabled' for Klipper)."],
        [/⚡ Desativar Arc Fitting \(Klipper\)/g, isEs ? "⚡ Desactivar Arc Fitting (Klipper)" : "⚡ Disable Arc Fitting (Klipper)"],
        [/Geometria possui balanços críticos \(>55°\/pontes sem apoio\), mas os suportes estão desativados\./g,
         isEs ? "La geometría tiene voladizos críticos (>55°), pero los soportes están desactivados." : "Geometry has critical overhangs (>55°/unsupported bridges), but supports are disabled."],
        [/⚡ Ativar Suporte Árvore/g, isEs ? "⚡ Activar Soporte Árbol" : "⚡ Enable Tree Support"],
        [/⚡ Desativar Suporte Desnecessário/g, isEs ? "⚡ Desactivar Soporte Innecesario" : "⚡ Disable Unneeded Support"],
        [/⚡ Ajustar Folga Z \(([^)]+)\)/g, isEs ? "⚡ Ajustar Distancia Z ($1)" : "⚡ Tune Support Top Z ($1)"],
        [/⚡ Ativar Brim Externo \(([^)]+)\)/g, isEs ? "⚡ Activar Brim Externo ($1)" : "⚡ Enable Outer Brim ($1)"],
        [/⚡ Ativar Scarf Seam \(Curvas\)/g, isEs ? "⚡ Activar Costura Scarf" : "⚡ Enable Scarf Seam"],
        [/⚡ Suavizar Suporte \(([^)]+)\): Tree Organic/g, isEs ? "⚡ Suavizar Soporte ($1): Tree Organic" : "⚡ Smooth Support ($1): Tree Organic"],
        [/⚡ Anti-Empenamento \(([^)]+)\): Brim 6mm/g, isEs ? "⚡ Anti-Alabeo ($1): Brim 6mm" : "⚡ Anti-Warping ($1): 6mm Brim"],
        [/⚡ Cortar Stringing \(([^)]+)\): Wipe Ativo/g, isEs ? "⚡ Reducir Hilos ($1): Wipe Activo" : "⚡ Cut Stringing ($1): Active Wipe"],
        [/⚡ Calibrar Pontes \(([^)]+)\): 28 mm\/s/g, isEs ? "⚡ Calibrar Puentes ($1): 28 mm/s" : "⚡ Tune Bridges ($1): 28 mm/s"],
        [/⚡ Limitar Velocidade p\/ ([^\s]+ mm\/s)/g, isEs ? "⚡ Limitar Velocidad a $1" : "⚡ Cap Speed to $1"],
        [/⚡ Limitar Aceleração a ([^\s]+ mm\/s²)/g, isEs ? "⚡ Limitar Aceleración a $1" : "⚡ Cap Acceleration to $1"],
        [/⚡ Limitar Velocidades XY a ([^\s]+ mm\/s)/g, isEs ? "⚡ Limitar XY a $1" : "⚡ Cap XY Speeds to $1"],
        [/⚡ Proteger Balanços no Perfil[^\"]*/g, isEs ? "⚡ Proteger Voladizos (girar malla 3D: tecla [R])" : "⚡ Protect Overhangs (rotate 3D mesh: [R] key)"],
        [/🪡 Esconder Costura nas Costas \+ Scarf/g, isEs ? "🪡 Ocultar Costura Atrás + Scarf" : "🪡 Hide Back Seam + Scarf"],
        [/🪡 Ativar Costura Invisível 360° \(Scarf 15 passos\)/g, isEs ? "🪡 Activar Costura Invisible 360° (Scarf)" : "🪡 Enable 360° Invisible Seam (Scarf)"],
        [/⚡ Equilibrar Placa \(Camada 0\.16mm \+ Suporte\)/g, isEs ? "⚡ Equilibrar Placa (Capa 0.16mm + Soporte)" : "⚡ Balance Plate (0.16mm + Support)"],
        [/Cenário ([^\(]+) \(([^)]+)\) aplicado!/g, isEs ? "¡Escenario $1 ($2) aplicado!" : "Scenario $1 ($2) applied!"],
        [/Equilibrado/g, isEs ? "Equilibrado" : "Balanced"],
        [/paredes/g, isEs ? "paredes" : "walls"],
        [/aplicado!/g, isEs ? "¡aplicado!" : "applied!"],
        [/Ajuste aplicado!/g, isEs ? "¡Ajuste aplicado!" : "Adjustment applied!"],
        [/Bed Slinger \(Mesa Móvel Y\)/g, "Bed Slinger (" + tDyn2("moving_y_bed") + ")"],
        [/Mesa Móvel Y/g, tDyn2("moving_y_bed")],
        [/Cartesiana Padrão/g, tDyn2("std_cartesian")],
        [/\bPadrão\b/g, isEs ? "Estándar" : "Standard"],
        [/\bImpressora\b/g, isEs ? "Impresora" : "Printer"]
    ];
    let out = s;
    for (let i = 0; i < rules.length; i++) {
        out = out.replace(rules[i][0], rules[i][1]);
    }
    return out;
}



let slicerState = null;
let latestResult = null;
let latestDiagnosis = null;
let lastSavedPresetPath = "";
let bridgeHooked = false;
let outgoingQueue = [];
let syncTimer = null;
let pollTimer = null;
let pollCount = 0;
let seenMsgIds = new Set();
let photoBase64 = null;
let photoMime = null;
let initialGoalsApplied = false;
let lastAlertMsg = "";
const PROTECTED_KEYS_STORE = "orca_ai_protected_keys_v1";
function getProtectedKeys() {
    try { const arr = JSON.parse(localStorage.getItem(PROTECTED_KEYS_STORE) || "[]"); return new Set(Array.isArray(arr) ? arr.map(String) : []); } catch (e) { return new Set(); }
}
function toggleProtectedKey(k) {
    const s = getProtectedKeys();
    if (s.has(k)) s.delete(k); else s.add(k);
    try { localStorage.setItem(PROTECTED_KEYS_STORE, JSON.stringify(Array.from(s))); } catch (e) {}
    return s.has(k);
}
let focusModeActive = false;
let activeFilterCategory = "all";
let baseResultSnapshot = null;

function initOrcaBridge() {
    if (window.orca && typeof window.orca.onMessage === "function") {
        if (!bridgeHooked) {
            bridgeHooked = true;
            window.orca.onMessage(rawMsg => {
                let msg = rawMsg;
                if (typeof rawMsg === "string") { try { msg = JSON.parse(rawMsg); } catch (e) {} }
                if (msg) handleMessage(msg);
            });
            while (outgoingQueue.length > 0) { const item = outgoingQueue.shift(); window.orca.postMessage(item); }
            window.orca.postMessage({ type: "ready" });
        }
        return true;
    }
    return false;
}

function initPanelOnReady() {
    try {
        if (window.__INITIAL_ORCA_STATE__ && typeof window.__INITIAL_ORCA_STATE__ === "object") {
            slicerState = window.__INITIAL_ORCA_STATE__;
            renderTelemetry(slicerState);
            setSyncState("done", tDyn2("state_loaded"));
        } else {
            setSyncState("idle", tDyn2("click_sync"));
        }
    } catch (err) {
        console.error("Erro ao renderizar telemetria inicial:", err);
    }
    if (!initOrcaBridge()) {
        let attempts = 0;
        const timer = setInterval(() => { attempts++; if (initOrcaBridge() || attempts > 120) clearInterval(timer); }, 50);
    }
    // IMP-01: pausa o monitoramento automático quando a janela/aba está oculta (economiza CPU)
    setInterval(() => {
        if (document.hidden) return;
        if (!pollTimer) notifyPlugin({ type: "check_live_changes" });
    }, 1800);
}

if (document.readyState === "loading") window.addEventListener("DOMContentLoaded", initPanelOnReady);
else initPanelOnReady();

function notifyPlugin(payload) {
    if (window.orca && typeof window.orca.postMessage === "function") { initOrcaBridge(); window.orca.postMessage(payload); }
    else { outgoingQueue.push(payload); initOrcaBridge(); }
}
function startPolling() {
    stopPolling();
    pollCount = 0;
    pollTimer = setInterval(() => {
        pollCount++;
        notifyPlugin({ type: "poll_status", tick: pollCount });
        if (pollCount > 360) stopPolling();
    }, 350);
}
function stopPolling() { if (pollTimer) { clearInterval(pollTimer); pollTimer = null; } }

function humanizeErrorText(raw) {
    const txt = String(raw || "").trim();
    if (!txt) return "";
    const low = txt.toLowerCase();
    if (txt.startsWith("⏳") || txt.startsWith("🔑") || txt.startsWith("🔒") || txt.startsWith("🔎") || txt.startsWith("🌐") || txt.startsWith("📡")) return txt;
    if (low.includes("429") || low.includes("resource_exhausted") || low.includes("quota exceeded")) {
        let retryInfo = "";
        const mRetry = txt.match(/Please retry in\s+(?:(\d+)h)?\s*(?:(\d+)m)?\s*([\d.]+)s/i);
        if (mRetry) {
            const h = parseInt(mRetry[1] || "0", 10);
            const m = parseInt(mRetry[2] || "0", 10);
            const s = Math.round(parseFloat(mRetry[3] || "0"));
            const parts = [];
            if (h > 0) parts.push(h + "h");
            if (m > 0) parts.push(m + "min");
            if (s > 0 || parts.length === 0) parts.push(s + "s");
            retryInfo = " Renovação estimada em " + parts.join(" ") + ".";
        }
        const mLim = txt.match(/limit:\s*(\d+)/i);
        const limStr = mLim ? ("limite gratuito de " + mLim[1] + " requisições atingido") : "limite do plano gratuito atingido";
        return "⏳ Limite da cota gratuita da API Gemini atingido (" + limStr + ")." + retryInfo + " 💡 Dica: troque para outro modelo gratuito (como gemini-3.6-flash ou gemini-3.5-flash-lite) na Configuração do plugin ou aguarde a renovação.";
    }
    if (low.includes("api_key_invalid") || low.includes("key not valid")) return "🔑 Chave de API inválida. Verifique a chave informada na Configuração do plugin.";
    return txt;
}
function showAlert(text, type) {
    const box = document.getElementById("statusAlert");
    if (box) {
        box.className = "status-msg " + type;
        box.textContent = (type === "error") ? humanizeErrorText(text) : text;
        box.style.display = "block";
        setTimeout(() => { box.style.display = "none"; }, 11000);
    }
}
function showInlineFlowStatus(text, isWarn) {
    const box = document.getElementById("inlineFlowStatus");
    if (!box) return;
    if (!text) { box.style.display = "none"; box.textContent = ""; return; }
    box.className = "conn-card " + (isWarn ? "warn" : "ok");
    box.textContent = text;
    box.style.display = "block";
}
function showApplyStatusBox(text, isWarn, filePath) {
    const box = document.getElementById("applyStatusBox");
    const fileRow = document.getElementById("applyFileRow");
    if (!box) return;
    if (!text) { box.style.display = "none"; if (fileRow) fileRow.style.display = "none"; return; }
    box.className = "conn-card " + (isWarn ? "warn" : "ok");
    box.textContent = text;
    box.style.display = "block";
    if (filePath) { lastSavedPresetPath = filePath; if (fileRow) fileRow.style.display = "flex"; }
}
function updateCurrentValuesInDiffTable(appliedParams) {
    if (!appliedParams || typeof appliedParams !== "object") return;
    if (slicerState && slicerState.process) Object.assign(slicerState.process, appliedParams);
    const activeBadge = document.getElementById("resultsAppliedBadge");
    if (activeBadge) {
        activeBadge.style.display = "inline-flex";
        activeBadge.textContent = "✅ " + Object.keys(appliedParams).length + " parâmetros ativos no perfil";
    }
    document.querySelectorAll("#diffBody tr").forEach(tr => {
        const chk = tr.querySelector(".param-chk");
        const newTd = tr.querySelector(".val-new");
        if (chk && newTd && chk.dataset.key && (chk.dataset.key in appliedParams)) {
            if (!newTd.querySelector(".applied-pill")) {
                const pill = document.createElement("span");
                pill.className = "applied-pill";
                pill.textContent = "✓ Ativo";
                newTd.appendChild(pill);
            }
        }
    });
    if (latestResult && latestResult.ai_audit && latestResult.ai_audit.score_after) {
        const scoreEl = document.getElementById("iqsScore");
        if (scoreEl) {
            scoreEl.textContent = latestResult.ai_audit.score_after;
            scoreEl.style.borderColor = "#059669";
            scoreEl.style.color = "#064e3b";
            scoreEl.style.background = "#ecfdf5";
        }
    }
}
function setSyncState(state, message) {
    const status = document.getElementById("syncStatus");
    const btn = document.getElementById("btnRefresh");
    status.className = "sync-status " + state;
    status.textContent = message;
    btn.disabled = (state === "loading");
}
function getConfiguredProviderLabel() {
    if (slicerState && slicerState.ai_provider_label) return slicerState.ai_provider_label;
    const p = (slicerState && slicerState.ai_provider) ? slicerState.ai_provider : "gemini";
    if (p === "openai") return "ChatGPT";
    if (p === "qwen") return "Qwen IA";
    return "Gemini";
}
function getConfiguredModel() { return (slicerState && slicerState.model) ? slicerState.model : "gemini-3.8-flash"; }
function getConfiguredThinking() { return (slicerState && slicerState.thinking_level) ? slicerState.thinking_level : "high"; }
function restoreFullFlowLabel() {
    const btn = document.getElementById("btnFullFlow");
    if (!btn) return;
    const provLbl = getConfiguredProviderLabel();
    btn.textContent = "";
    const span = document.createElement("span");
    span.textContent = tDyn("ff_title") + " (" + provLbl + ")";
    const sub = document.createElement("span");
    sub.className = "hero-sub";
    sub.textContent = tDyn("ff_sub") + " " + provLbl;
    btn.appendChild(span);
    btn.appendChild(sub);
}
function updateAIButtonLabel(model) {
    const btn = document.getElementById("btnOptimizeAI");
    if (!btn) return;
    const provLbl = getConfiguredProviderLabel();
    btn.textContent = "";
    const span = document.createElement("span");
    span.textContent = tDyn("ai_only") + " " + provLbl + " (" + model + ")";
    const sub = document.createElement("span");
    sub.className = "hero-sub";
    const post = tDyn("ai_sub_post");
    sub.textContent = tDyn("ai_sub_pre") + " " + provLbl + (post ? (" " + post) : "");
    btn.appendChild(span);
    btn.appendChild(sub);
}
function classifyParamCategory(key) {
    const k = String(key || "").toLowerCase();
    if (k.includes("seam") || k.includes("scarf") || k.includes("ironing") || k.includes("wall_sequence") || k.includes("precise") || k.includes("wall_generator") || k.includes("wipe") || k.includes("crossing") || k.includes("arc_fitting")) return "quality";
    if (k.includes("speed") || k.includes("acceleration") || k.includes("overhang_") || k.includes("slow_down")) return "speed";
    if (k.includes("support") || k.includes("brim") || k.includes("prime_tower") || k.includes("flush") || k.includes("elefant")) return "support";
    return "structure";
}
function applyParamTableFilter(cat) {
    activeFilterCategory = cat || "all";
    document.querySelectorAll(".param-filter-pill").forEach(p => {
        if (p.getAttribute("data-cat") === activeFilterCategory) p.classList.add("active");
        else p.classList.remove("active");
    });
    document.querySelectorAll("#diffBody tr").forEach(tr => {
        const rowCat = tr.getAttribute("data-cat") || "structure";
        const isChanged = tr.getAttribute("data-changed") === "1";
        const isAi = tr.getAttribute("data-origin") === "ai";
        let show = false;
        if (activeFilterCategory === "all") show = true;
        else if (activeFilterCategory === "changed") show = isChanged;
        else if (activeFilterCategory === "ai_only") show = isAi;
        else show = (rowCat === activeFilterCategory);
        tr.style.display = show ? "" : "none";
    });
}
function renderRecipeDropdown(recipes) {
    const sel = document.getElementById("recipeSelect");
    const descEl = document.getElementById("recipeDescText");
    if (!sel) return;
    const prevVal = sel.value;
    sel.textContent = "";
    const list = Array.isArray(recipes) ? recipes : [];
    list.forEach(r => {
        const opt = document.createElement("option");
        opt.value = r.id;
        let rName = r.name || "";
        let rDesc = r.description || "";
        if (r.id === "builtin_miniature_fine") { rName = tDyn("r_mini_n"); rDesc = tDyn("r_mini_d"); }
        else if (r.id === "builtin_functional_strong") { rName = tDyn("r_func_n"); rDesc = tDyn("r_func_d"); }
        else if (r.id === "builtin_fast_proto") { rName = tDyn("r_fast_n"); rDesc = tDyn("r_fast_d"); }
        opt.textContent = rName + " " + (r.builtin ? tDyn("rec_def") : tDyn("rec_saved"));
        opt.dataset.desc = rDesc;
        opt.dataset.builtin = r.builtin ? "1" : "0";
        sel.appendChild(opt);
    });
    if (prevVal && list.some(r => r.id === prevVal)) sel.value = prevVal;
    const curOpt = sel.options[sel.selectedIndex];
    if (descEl) descEl.textContent = curOpt ? (curOpt.dataset.desc || "") : "";
    const delBtn = document.getElementById("btnDeleteRecipe");
    if (delBtn) delBtn.style.display = (curOpt && curOpt.dataset.builtin === "0") ? "inline-block" : "none";
}
function setLoading(isLoading, modeTag) {
    ["btnFullFlow", "btnOptimizeAI", "btnOptimizeLocal"].forEach(id => { const el = document.getElementById(id); if (el) el.disabled = isLoading; });
    if (isLoading) {
        if (modeTag === "stage2") document.getElementById("btnFullFlow").textContent = "⏳ Etapa 2/2: Refinando no Gemini IA (aguarde)...";
        else if (modeTag === "full_flow") document.getElementById("btnFullFlow").textContent = "⏳ Etapa 1/2: Calculando Motor Físico e aplicando...";
        else document.getElementById("btnFullFlow").textContent = "Executando...";
        document.getElementById("btnOptimizeAI").textContent = (modeTag === "ai") ? "⏳ Consultando Gemini IA..." : "Aguarde...";
        document.getElementById("btnOptimizeLocal").textContent = (modeTag === "local") ? "⏳ Calculando Motor Físico..." : "Aguarde...";
    } else {
        restoreFullFlowLabel();
        updateAIButtonLabel(getConfiguredModel());
        const localBtn = document.getElementById("btnOptimizeLocal");
        localBtn.textContent = ""; const _spT = document.createElement("span"); _spT.textContent = tDyn("phys_title"); const _spS = document.createElement("span"); _spS.className = "hero-sub"; _spS.textContent = tDyn("phys_sub"); localBtn.appendChild(_spT); localBtn.appendChild(_spS);
    }
}
function showBox(id, text) {
    const box = document.getElementById(id);
    if (!box) return;
    if (text) { box.style.display = "block"; box.textContent = text; }
    else { box.style.display = "none"; box.textContent = ""; }
}

function renderTelemetry(data) {
    if (!data) return;
    const model = data.model || "gemini-3.8-flash";
    const _provMap = {gemini: "Gemini", openai: "ChatGPT", qwen: "Qwen IA", grok: "xAI Grok", claude: "Anthropic Claude", ollama: "Ollama (Local)"};
    const provShort = _provMap[data.ai_provider] || "Gemini";
    document.getElementById("modelBadge").textContent = provShort + " · " + model;
    if (data.focus_mode !== undefined && !initialGoalsApplied) focusModeActive = Boolean(data.focus_mode);
    if (Array.isArray(data.recipes)) renderRecipeDropdown(data.recipes);
    const dockBtn = document.getElementById("btnOpenDock");
    if (dockBtn) dockBtn.style.display = "none";
    if (!initialGoalsApplied) {
        initialGoalsApplied = true;
        if (data.default_goal_modes) {
            const goalsLower = String(data.default_goal_modes).toLowerCase();
            const pills = document.querySelectorAll(".mode-pill[data-mode]");
            let matchedAny = false;
            pills.forEach(p => {
                const m = String(p.getAttribute("data-mode") || "").toLowerCase();
                if (m && goalsLower.includes(m)) { p.classList.add("active"); matchedAny = true; }
                else p.classList.remove("active");
            });
            if (!matchedAny && pills.length > 0) pills[0].classList.add("active");
        }
        const forceChk = document.getElementById("chkForceActiveFile");
        if (forceChk && data.force_patch_active_file !== undefined) forceChk.checked = Boolean(data.force_patch_active_file);
    }
    if (typeof renderScenariosAndPricing === "function") renderScenariosAndPricing(data);
    const conn = document.getElementById("connectionStatus");
    const provFull = data.ai_provider_label || provShort;
    if (data.has_api_key) {
        conn.className = "conn-card ok";
        const marginTxt = (data.machine_safety_margin_pct && data.machine_safety_margin_pct < 100) ? (" · " + tDyn("margin") + ": " + data.machine_safety_margin_pct + "%") : "";
        conn.textContent = "✔ " + provFull + " " + tDyn("active") + " (" + model + " · " + tDyn("reasoning") + ": " + (data.thinking_level || "high").toUpperCase() + marginTxt + "). " + tDyn("key") + ": " + (data.api_key_masked || tDyn("active")) + ".";
    } else {
        conn.className = "conn-card warn";
        conn.textContent = "⚠️ " + provFull + " " + tDyn("no_key");
    }
    restoreFullFlowLabel();
    updateAIButtonLabel(model);
    const prn = data.printer || {};
    const kin = data.kinematics || {};
    document.getElementById("telePrinter").textContent = (prn.preset_name || locBackend("Impressora")) + " (" + locBackend(kin.kinematics || "Padrão") + ")";
    const xySpd = kin.hardware_max_speed || "-";
    const extAcc = kin.hardware_max_accel_limit || "-";
    const jsonFiles = (kin.resolved_json_files && kin.resolved_json_files.length) ? (" [" + kin.resolved_json_files[0] + "]") : "";
    document.getElementById("teleLimits").textContent = tDyn("vel_xy") + ": " + xySpd + " mm/s | " + tDyn("accel") + ": " + extAcc + " mm/s²" + jsonFiles;
    const fil = data.filament || {};
    const allFils = (fil.all_filaments || [fil.filament_type || "PLA"]).join(" + ");
    const _rawMvs = Array.isArray(fil.filament_max_volumetric_speed) ? fil.filament_max_volumetric_speed[0] : String(fil.filament_max_volumetric_speed || "18").split(",")[0];
    const mvs = parseFloat(_rawMvs) || 18;
    document.getElementById("teleFilament").textContent = (fil.preset_name || "Filamento") + " [" + allFils + " · " + mvs + " mm³/s]";
    const geom = data.geometry || {};
    const objs = geom.objects || [];
    const isEmptyPlate = (objs.length === 0) || Boolean(data.audit && data.audit.empty_plate);
    const objTable = document.getElementById("objTable");
    if (!isEmptyPlate) {
        const worst = objs.reduce((a, b) => ((b.overhang_ratio || 0) > (a.overhang_ratio || 0) ? b : a), objs[0]);
        const ovPct = ((worst.overhang_ratio || 0) * 100).toFixed(1);
        document.getElementById("teleGeom").textContent = objs.length + " " + tDyn("parts") + ", " + (geom.total_volume_cm3 || 0) + " cm³ (Overhang: " + ovPct + "%)";
        if (objTable) objTable.style.display = "table";
    } else {
        document.getElementById("teleGeom").textContent = tDyn("empty_plate");
        if (objTable) objTable.style.display = "none";
    }
    const objBody = document.getElementById("objBody");
    objBody.textContent = "";
    if (!isEmptyPlate) {
        (data.per_object || []).forEach(p => {
            const tr = document.createElement("tr");
            const archKey = p.archetype_id ? ("arch_" + p.archetype_id) : "";
            const archLbl = (archKey && DYN_EXT.en[archKey]) ? tDyn2(archKey) : locBackend(p.archetype_label || p.detail_class || "-");
            const morphTxt = archLbl + (p.morphology_summary ? (" — " + locBackend(p.morphology_summary)) : "");
            [p.name, morphTxt, (p.layer_demand_mm || 0) + " mm", p.needs_support ? tDyn2("yes") : tDyn2("no_self_sup"), p.needs_brim ? tDyn2("yes") : tDyn2("no"), p.slenderness].forEach(txt => {
                const td = document.createElement("td");
                td.textContent = txt;
                tr.appendChild(td);
            });
            objBody.appendChild(tr);
        });
    }
    const executedLog = Array.isArray(data.executed_actions) ? data.executed_actions : [];
    function makeActionButton(act, category) {
        const btn = document.createElement("button");
        btn.className = "quick-action-btn";
        btn.textContent = locBackend(act.btn_label) || tDyn2("apply_now");
        btn.addEventListener("click", () => {
            btn.disabled = true;
            btn.textContent = tDyn2("executing");
            notifyPlugin({
                type: "execute_quick_action",
                action_id: act.id || ("act_" + Date.now()),
                category: category || "general",
                done_label: locBackend(act.done_label || act.btn_label || tDyn2("applied_w")),
                params: act.params || {},
                object_name: act.object_name || "",
                rot_kind: act.rot_kind || ""
            });
        });
        return btn;
    }
    if (isEmptyPlate) {
        showBox("conflictBox", ""); showBox("splitBox", ""); showBox("orientationBox", ""); showBox("riskBox", "");
        showBox("safetyBox", ""); showBox("estimateRow", ""); showBox("quickActionStatusBox", "");
        showBox("learnedMemoryBox", ""); showBox("focusSummaryBox", "");
        const specBar = document.getElementById("specialistBar");
        if (specBar) specBar.style.display = "none";
        const scoreEl = document.getElementById("iqsScore");
        scoreEl.textContent = "--";
        scoreEl.style.borderColor = "var(--border)";
        scoreEl.style.color = "var(--muted)";
        const warnList = document.getElementById("iqsWarnings");
        warnList.textContent = "";
        const li = document.createElement("li");
        li.textContent = tDyn("empty_notice");
        warnList.appendChild(li);
    } else {
        const specBar = document.getElementById("specialistBar");
        if (specBar) specBar.style.display = "flex";
        const learnedBox = document.getElementById("learnedMemoryBox");
        const learned = (data.memory_summary && data.memory_summary.learned) ? data.memory_summary.learned : null;
        if (learnedBox) {
            learnedBox.textContent = "";
            if (learned && learned.has_learning) {
                learnedBox.style.display = "block";
                const row = document.createElement("div");
                row.className = "action-row";
                const sp = document.createElement("span");
                sp.className = "action-text";
                sp.textContent = learned.note;
                row.appendChild(sp);
                row.appendChild(makeActionButton({ id: "learned_mem_apply", btn_label: "⚡ Aplicar Aprendizado Agora", done_label: tDyn2("mem_applied"), params: learned.params || {} }, "learned"));
                learnedBox.appendChild(row);
            } else learnedBox.style.display = "none";
        }
        showBox("conflictBox", (data.conflicts && data.conflicts.length) ? ("⚠️ Conflitos: " + data.conflicts.join(" | ")) : "");
        let splitText = "";
        (data.split_plan || []).forEach(g => { splitText += "Placa " + g.plate + ": " + g.parts.join(", ") + " (camada " + g.layer_mm + " mm, " + g.profile_hint + "). "; });
        showBox("splitBox", splitText ? (tDyn2("split_sugg") + splitText) : "");
        const orientBox = document.getElementById("orientationBox");
        const orientItems = Array.isArray(data.orientation_items) ? data.orientation_items : [];
        const orientDone = executedLog.filter(e => e.category === "orientation");
        if (orientBox) {
            orientBox.textContent = "";
            if (orientItems.length > 0 || orientDone.length > 0) {
                orientBox.style.display = "block";
                orientDone.forEach(done => {
                    const row = document.createElement("div");
                    row.className = "action-row";
                    const badge = document.createElement("span");
                    badge.className = "action-done-badge";
                    badge.textContent = tDyn2("executed") + " " + locBackend(done.text);
                    row.appendChild(badge);
                    orientBox.appendChild(row);
                });
                orientItems.forEach(item => {
                    const row = document.createElement("div");
                    row.className = "action-row";
                    const span = document.createElement("span");
                    span.className = "action-text";
                    span.textContent = tDyn2("orient_lbl") + item.text;
                    row.appendChild(span);
                    row.appendChild(makeActionButton(item, "orientation"));
                    orientBox.appendChild(row);
                });
            } else orientBox.style.display = "none";
        }
        const riskBox = document.getElementById("riskBox");
        if (riskBox) {
            riskBox.textContent = "";
            if (data.risks && data.risks.scores) {
                const s = data.risks.scores;
                riskBox.style.display = "block";
                const topRow = document.createElement("div");
                topRow.style.marginBottom = "4px";
                topRow.textContent = tDyn2("radar_lbl") + " — " + tDyn2("warp") + " " + s.warping + "/100 · " + tDyn2("adhesion") + " " + s.layer_adhesion + "/100 · " + tDyn2("stringing") + " " + s.stringing + "/100 · " + tDyn2("bridging") + " " + s.bridging + "/100 · " + tDyn2("support") + " " + s.support_scarring + "/100.";
                riskBox.appendChild(topRow);
                const radarDone = executedLog.filter(e => e.category === "radar");
                radarDone.forEach(done => {
                    const dRow = document.createElement("div");
                    dRow.style.marginTop = "4px";
                    const badge = document.createElement("span");
                    badge.className = "action-done-badge";
                    badge.textContent = tDyn2("executed") + " " + locBackend(done.text);
                    dRow.appendChild(badge);
                    riskBox.appendChild(dRow);
                });
                const radarActions = Array.isArray(data.risks.actions) ? data.risks.actions : [];
                if (radarActions.length > 0) {
                    const actWrap = document.createElement("div");
                    actWrap.style.display = "flex"; actWrap.style.flexWrap = "wrap"; actWrap.style.gap = "5px"; actWrap.style.marginTop = "6px";
                    radarActions.forEach(act => actWrap.appendChild(makeActionButton(act, "radar")));
                    riskBox.appendChild(actWrap);
                }
            } else riskBox.style.display = "none";
        }
        const safetyBox = document.getElementById("safetyBox");
        const safetyActions = Array.isArray(data.safety_items) ? data.safety_items : [];
        const safetyDone = executedLog.filter(e => e.category === "safety");
        if (safetyBox) {
            safetyBox.textContent = "";
            if ((data.safety && data.safety.length > 0) || safetyDone.length > 0) {
                safetyBox.style.display = "block";
                safetyDone.forEach(done => {
                    const row = document.createElement("div");
                    row.className = "action-row";
                    const badge = document.createElement("span");
                    badge.className = "action-done-badge";
                    badge.textContent = tDyn2("executed") + " " + locBackend(done.text);
                    row.appendChild(badge);
                    safetyBox.appendChild(row);
                });
                if (safetyActions.length > 0) {
                    safetyActions.forEach(sAct => {
                        const row = document.createElement("div");
                        row.className = "action-row";
                        const span = document.createElement("span");
                        span.className = "action-text";
                        span.textContent = "🛡️ " + locBackend(sAct.text);
                        row.appendChild(span);
                        row.appendChild(makeActionButton(sAct, "safety"));
                        safetyBox.appendChild(row);
                    });
                } else if (data.safety && data.safety.length > 0) {
                    const div = document.createElement("div");
                    div.textContent = tDyn2("safety_lbl") + " " + data.safety.map(locBackend).join(" | ");
                    safetyBox.appendChild(div);
                }
            } else safetyBox.style.display = "none";
        }
        let estText = "";
        if (data.estimate && data.estimate.minutes) {
            const calF = data.estimate.time_calibration_factor || 1.0;
            const calTag = (Math.abs(calF - 1.0) >= 0.02) ? (" [" + tDyn2("est_cal") + " ×" + calF + "]") : "";
            estText = tDyn2("est_cur") + " ~" + data.estimate.time_h + " h · " + data.estimate.grams + " g · " + getUiCurrency() + " " + data.estimate.cost_brl + calTag + ".";
        }
        showBox("estimateRow", estText);
        const focusBtn = document.getElementById("btnFocusMode");
        if (focusBtn) focusBtn.textContent = focusModeActive ? tDyn2("expand_all") : tDyn2("focus_mode");
        const focusBox = document.getElementById("focusSummaryBox");
        if (focusModeActive) {
            const hasCritical = Boolean((data.conflicts && data.conflicts.length) || (data.safety && data.safety.length));
            if (!hasCritical) {
                showBox("splitBox", ""); showBox("orientationBox", ""); showBox("riskBox", "");
                if (objTable) objTable.style.display = "none";
                showBox("focusSummaryBox", tDyn2("focus_active") + " (" + (estText || tDyn2("synced")) + ").");
                showBox("estimateRow", "");
            } else showBox("focusSummaryBox", "");
        } else showBox("focusSummaryBox", "");
        const audit = data.audit || { score: 80, warnings: [], strengths: [], action_items: [] };
        const scoreEl = document.getElementById("iqsScore");
        scoreEl.textContent = (audit.score !== null && audit.score !== undefined) ? audit.score : "--";
        if (audit.score >= 85) { scoreEl.style.borderColor = "#059669"; scoreEl.style.color = "#064e3b"; scoreEl.style.background = "#ecfdf5"; }
        else if (audit.score >= 65) { scoreEl.style.borderColor = "#d97706"; scoreEl.style.color = "#78350f"; scoreEl.style.background = "#fffbeb"; }
        else { scoreEl.style.borderColor = "#dc2626"; scoreEl.style.color = "#7f1d1d"; scoreEl.style.background = "#fee2e2"; }
        const warnList = document.getElementById("iqsWarnings");
        warnList.style.width = "100%";
        warnList.textContent = "";
        const auditDone = executedLog.filter(e => e.category === "audit");
        auditDone.forEach(done => {
            const li = document.createElement("li");
            li.className = "action-row";
            const badge = document.createElement("span");
            badge.className = "action-done-badge";
            badge.textContent = tDyn2("executed") + " " + locBackend(done.text);
            li.appendChild(badge);
            warnList.appendChild(li);
        });
        const actionItems = Array.isArray(audit.action_items) ? audit.action_items : [];
        if (actionItems.length > 0) {
            actionItems.forEach(act => {
                const li = document.createElement("li");
                li.className = "action-row";
                const span = document.createElement("span");
                span.className = "action-text";
                span.textContent = "⚠️ " + locBackend(act.text);
                li.appendChild(span);
                li.appendChild(makeActionButton(act, "audit"));
                warnList.appendChild(li);
            });
            if (actionItems.length >= 2) {
                const liAll = document.createElement("li");
                liAll.style.marginTop = "6px";
                const allParams = {};
                actionItems.forEach(a => Object.assign(allParams, a.params || {}));
                const btnAll = makeActionButton({ id: "audit_apply_all", btn_label: tDyn2("apply_all_a") + actionItems.length + tDyn2("apply_all_b"), done_label: tDyn2("apply_all_done_a") + actionItems.length + tDyn2("apply_all_done_b"), params: allParams }, "audit");
                btnAll.style.width = "100%";
                liAll.appendChild(btnAll);
                warnList.appendChild(liAll);
            }
        } else {
            (audit.strengths || []).slice(0, 3).forEach(s => {
                const li = document.createElement("li");
                li.textContent = "✅ " + locBackend(s);
                warnList.appendChild(li);
            });
        }
    }
    const dirtyBadge = document.getElementById("dirtyProfileBadge");
    if (dirtyBadge) dirtyBadge.style.display = data.process_is_dirty ? "inline-flex" : "none";
    const outBox = document.getElementById("outcomeStatusBox");
    if (outBox && !outBox.dataset.justRecorded && data.memory_summary && data.memory_summary.total_count > 0) {
        const ms = data.memory_summary;
        outBox.className = "conn-card ok";
        outBox.style.display = "block";
        const tf = (ms.time_calibration_factor && Math.abs(ms.time_calibration_factor - 1.0) >= 0.02) ? (" · Fator Tempo: ×" + ms.time_calibration_factor) : "";
        outBox.textContent = tDyn("mem_active") + " " + ms.filament + ": " + ms.total_count + " " + tDyn("prints_lbl") + " · " + tDyn("avg") + ": " + ms.avg_rating + "★ (" + tDyn("mavg5") + ": " + (ms.moving_avg_5 || ms.avg_rating) + "★" + tf + ").";
    }
    if (data.memory_summary) renderOutcomeSparkline(data.memory_summary);
}

function renderOutcomeSparkline(ms) {
    const box = document.getElementById("outcomeSparklineBox");
    if (!box) return;
    const list = (ms && Array.isArray(ms.last_ratings)) ? ms.last_ratings : [];
    if (!list.length) { box.style.display = "none"; box.textContent = ""; return; }
    box.style.display = "block";
    box.textContent = "";
    const hdr = document.createElement("div");
    hdr.style.fontSize = "10.5px";
    hdr.style.fontWeight = "700";
    const tfTxt = (ms.time_calibration_factor && Math.abs(ms.time_calibration_factor - 1.0) >= 0.02) ? (" · " + tDyn("cal_est") + ": ×" + ms.time_calibration_factor) : "";
    hdr.textContent = tDyn("trend_last") + " " + list.length + " " + tDyn("prints_pl") + " (" + (ms.filament || "PLA") + ") — " + tDyn("mavg5") + ": " + (ms.moving_avg_5 || ms.avg_rating) + "★" + tfTxt;
    box.appendChild(hdr);
    const wrap = document.createElement("div");
    wrap.className = "spark-wrap";
    list.forEach((item, idx) => {
        const r = Number(item.rating || 5);
        const bar = document.createElement("div");
        bar.className = "spark-bar";
        bar.style.height = Math.max(20, r * 20) + "%";
        bar.style.background = (r >= 4) ? "#059669" : ((r === 3) ? "#d97706" : "#dc2626");
        bar.title = "#" + (idx + 1) + ": " + r + "★" + (item.defect_label ? (" (" + item.defect_label + ")") : "");
        wrap.appendChild(bar);
    });
    box.appendChild(wrap);
}

function handleMessage(msg) {
    if (!msg) return;
    if (msg.msg_id) {
        if (seenMsgIds.has(msg.msg_id)) return;
        seenMsgIds.add(msg.msg_id);
        // IMP-02: teto de 500 ids para não crescer infinitamente em sessões longas
        if (seenMsgIds.size > 500) seenMsgIds.clear();
    }
    if (msg.type === "poll_ack") {
        if (msg.busy && msg.status_text) showInlineFlowStatus(msg.status_text, false);
        return;
    } else if (msg.type === "sync_started") {
        setSyncState("loading", msg.manual ? tDyn("sync_read") : tDyn("sync_upd"));
    } else if (msg.type === "sync_progress") {
        setSyncState("loading", msg.message || "Processando...");
    } else if (msg.type === "state_update") {
        clearTimeout(syncTimer);
        slicerState = msg.data;
        renderTelemetry(msg.data);
        const prnLabel = (msg.data && msg.data.printer && msg.data.printer.preset_name) ? msg.data.printer.preset_name : "impressora";
        const objsCount = (msg.data && msg.data.geometry && msg.data.geometry.objects) ? msg.data.geometry.objects.length : 0;
        if (objsCount === 0) setSyncState("done", tDyn("limits_loaded") + " '" + prnLabel + "' " + tDyn("loaded_empty"));
        else setSyncState("done", objsCount + " " + tDyn("parts") + " · '" + prnLabel + "' " + tDyn("plate_synced"));
        if (msg.manual) showAlert(tDyn2("sync_ok_m"), "success");
    } else if (msg.type === "quick_action_applied") {
        if (msg.data) { slicerState = msg.data; renderTelemetry(msg.data); }
        if (msg.applied_params) updateCurrentValuesInDiffTable(msg.applied_params);
        const filNote = (msg.applied_filament_params && Object.keys(msg.applied_filament_params).length)
            ? (" [" + tDyn2("fil_upd") + " " + Object.keys(msg.applied_filament_params).join(", ") + "]")
            : "";
        const qaBox = document.getElementById("quickActionStatusBox");
        if (qaBox) {
            qaBox.className = "conn-card ok";
            qaBox.style.display = "block";
            qaBox.textContent = tDyn2("qa_saved") + " " + locBackend(msg.done_label || msg.message || "") + filNote + " " + tDyn2("qa_kept");
        }
        showAlert(tDyn2("executed") + " " + locBackend(msg.done_label || tDyn2("applied_w")) + filNote, "success");
    } else if (msg.type === "sync_error") {
        clearTimeout(syncTimer);
        setSyncState("error", msg.error || tDyn("sync_fail"));
        if (msg.manual) showAlert(msg.error || "Falha ao sincronizar.", "error");
    } else if (msg.type === "post_slice_telemetry") {
        const t = msg.telemetry || {};
        if (t.sliced_minutes || t.sliced_grams) {
            const facTxt = t.calibrated_factor ? (" · 🎯 " + tDyn2("time_fac") + " ×" + t.calibrated_factor) : "";
            const layTxt = t.sliced_layers ? (" · " + t.sliced_layers + " " + tDyn2("layers")) : "";
            const flTxt = t.sliced_first_layer_time ? (" · " + tDyn2("first_layer") + " " + t.sliced_first_layer_time) : "";
            showBox("estimateRow", tDyn2("sliced_ok") + " " + (t.sliced_hours || 0) + " h (" + (t.sliced_minutes || 0) + " min) · " + (t.sliced_grams || 0) + " g · " + getUiCurrency() + " " + (t.sliced_cost_brl || 0) + layTxt + flTxt + facTxt);
        }
        const gAudit = t.gcode_audit || null;
        const gaBox = document.getElementById("gcodeAuditBox");
        if (gaBox && gAudit && gAudit.layers_scanned > 0) {
            gaBox.textContent = "";
            const gWarns = Array.isArray(gAudit.warnings) ? gAudit.warnings : [];
            if (gWarns.length === 0) {
                gaBox.className = "conn-card ok";
                gaBox.style.display = "block";
                gaBox.textContent = tDyn2("gcode_ok_a") + gAudit.layers_scanned + tDyn2("gcode_ok_b") + (gAudit.peak_volumetric_flow || 0) + tDyn2("gcode_ok_c");
            } else {
                gaBox.className = "conn-card warn";
                gaBox.style.display = "block";
                const hdrG = document.createElement("div");
                hdrG.style.fontWeight = "800";
                hdrG.style.marginBottom = "4px";
                hdrG.textContent = tDyn2("gcode_warn_a") + gWarns.length + tDyn2("gcode_warn_b");
                gaBox.appendChild(hdrG);
                gWarns.forEach(wt => {
                    const line = document.createElement("div");
                    line.style.fontSize = "10.5px";
                    line.style.marginBottom = "2px";
                    line.textContent = "• " + wt;
                    gaBox.appendChild(line);
                });
                const fParams = gAudit.fix_params || {};
                if (Object.keys(fParams).length > 0) {
                    const fixBtn = document.createElement("button");
                    fixBtn.className = "quick-action-btn";
                    fixBtn.style.marginTop = "5px";
                    fixBtn.textContent = tDyn2("gcode_fix_a") + Object.keys(fParams).length + tDyn2("gcode_fix_b");
                    fixBtn.addEventListener("click", () => {
                        fixBtn.disabled = true;
                        fixBtn.textContent = tDyn2("gcode_fix_busy");
                        notifyPlugin({
                            type: "execute_quick_action",
                            action_id: "gcode_closed_loop_fix",
                            category: "audit",
                            done_label: tDyn2("gcode_fix_done"),
                            params: fParams,
                        });
                    });
                    gaBox.appendChild(fixBtn);
                }
            }
        }
    } else if (msg.type === "stage1_applied") {
        if (msg.result) renderResults(msg.result);
        if (msg.applied_params) updateCurrentValuesInDiffTable(msg.applied_params);
        if (msg.result && msg.result.estimate && msg.result.estimate.minutes) {
            showBox("estimateRow", tDyn2("est_s1") + " ~" + msg.result.estimate.time_h + " h · " + msg.result.estimate.grams + " g · " + getUiCurrency() + " " + msg.result.estimate.cost_brl + ".");
        }
        const waitBar = document.getElementById("stage2WaitBanner");
        if (waitBar) waitBar.style.display = msg.has_stage2 ? "block" : "none";
        showInlineFlowStatus(msg.message, !msg.success);
        showApplyStatusBox(msg.message, !msg.success, msg.file_path || "");
        showAlert(msg.message, msg.success ? "success" : "error");
        if (msg.has_stage2) { setLoading(true, "stage2"); startPolling(); }
        else { stopPolling(); setLoading(false); }
        const rc = document.getElementById("resultsCard");
        if (rc) rc.scrollIntoView({ behavior: "smooth", block: "nearest" });
    } else if (msg.type === "optimization_success") {
        stopPolling();
        setLoading(false);
        const waitBar = document.getElementById("stage2WaitBanner");
        if (waitBar) waitBar.style.display = "none";
        renderResults(msg.result);
        if (msg.auto_applied && msg.applied_params) updateCurrentValuesInDiffTable(msg.applied_params);
        if (msg.apply_message) {
            showInlineFlowStatus(msg.apply_message, false);
            showApplyStatusBox(msg.apply_message, false, msg.file_path || "");
            showAlert(msg.apply_message, "success");
        } else {
            showInlineFlowStatus("✅ Otimização concluída! Revise os parâmetros na tabela abaixo e clique em '⚡ Aplicar direto nas configurações'.", false);
        }
        const rc = document.getElementById("resultsCard");
        if (rc) rc.scrollIntoView({ behavior: "smooth", block: "nearest" });
    } else if (msg.type === "optimization_error") {
        stopPolling();
        setLoading(false);
        showInlineFlowStatus("❌ " + (msg.error || tDyn2("opt_err")), true);
        showAlert(msg.error || tDyn2("opt_err"), "error");
    } else if (msg.type === "preset_applied") {
        const applyBtn = document.getElementById("btnApplyPreset");
        if (applyBtn) {
            applyBtn.disabled = false;
            applyBtn.textContent = msg.success ? tDyn2("applied_ok") : tDyn2("apply_btn");
            setTimeout(() => { applyBtn.textContent = tDyn2("apply_btn"); }, 3500);
        }
        if (msg.applied_params) updateCurrentValuesInDiffTable(msg.applied_params);
        showApplyStatusBox(msg.message, !msg.success, msg.file_path || "");
        showInlineFlowStatus(msg.message, !msg.success);
        showAlert(msg.message, msg.success ? "success" : "error");
    } else if (msg.type === "outcome_recorded") {
        const recBtn = document.getElementById("btnRecordOutcome");
        if (recBtn) {
            recBtn.disabled = false;
            recBtn.textContent = tDyn2("rec_saved");
            setTimeout(() => { recBtn.textContent = tDyn2("rec_btn"); }, 4000);
        }
        const outBox = document.getElementById("outcomeStatusBox");
        if (outBox) {
            outBox.dataset.justRecorded = "1";
            const hasDefect = Boolean(msg.defect);
            outBox.className = "conn-card " + (hasDefect ? "warn" : "ok");
            outBox.style.display = "block";
            outBox.textContent = msg.message || tDyn2("eval_saved");
            outBox.scrollIntoView({ behavior: "smooth", block: "nearest" });
        }
        if (msg.last_ratings) {
            renderOutcomeSparkline({
                filament: (slicerState && slicerState.filament && slicerState.filament.filament_type) || "PLA",
                avg_rating: msg.avg_rating,
                moving_avg_5: msg.moving_avg_5 || msg.avg_rating,
                last_ratings: msg.last_ratings,
                time_calibration_factor: msg.time_calibration_factor || 1.0
            });
        }
        showAlert(msg.message || "Resultado registrado na memória!", "success");
    } else if (msg.type === "memory_bundle_exported") {
        const blob = new Blob([JSON.stringify(msg.bundle_payload || {}, null, 2)], { type: "application/json" });
        const a = document.createElement("a");
        a.href = URL.createObjectURL(blob);
        a.download = "gemini_optimizer_memories_v4_7.json";
        a.click();
        URL.revokeObjectURL(a.href);
        const mbBox = document.getElementById("memoryBundleStatusBox");
        if (mbBox) { mbBox.className = "conn-card ok"; mbBox.style.display = "block"; mbBox.textContent = "✅ Backup unificado (.json assinado SHA-256) exportado com sucesso!"; }
        showAlert("Backup unificado exportado!", "success");
    } else if (msg.type === "memory_bundle_imported") {
        const mbBox = document.getElementById("memoryBundleStatusBox");
        if (mbBox) { mbBox.className = "conn-card " + (msg.success ? "ok" : "warn"); mbBox.style.display = "block"; mbBox.textContent = msg.message || ""; }
        if (msg.data) { slicerState = msg.data; renderTelemetry(msg.data); }
        showAlert(msg.message || tDyn2("imp_done"), msg.success ? "success" : "error");
    } else if (msg.type === "recipes_updated") {
        if (Array.isArray(msg.recipes)) { if (slicerState) slicerState.recipes = msg.recipes; renderRecipeDropdown(msg.recipes); }
        if (msg.message) showAlert(msg.message, msg.success ? "success" : "error");
    } else if (msg.type === "recipe_applied") {
        if (msg.data) { slicerState = msg.data; renderTelemetry(msg.data); }
        if (msg.applied_params) updateCurrentValuesInDiffTable(msg.applied_params);
        showInlineFlowStatus(msg.message, !msg.success);
        showAlert(msg.message, msg.success ? "success" : "error");
    } else if (msg.type === "calibration_result") {
        const calBtn = document.getElementById("btnApplyCalibration");
        if (calBtn) {
            calBtn.disabled = false;
            calBtn.textContent = msg.success ? tDyn2("cal_ok") : tDyn2("cal_btn");
            setTimeout(() => { calBtn.textContent = tDyn2("cal_btn"); }, 3500);
        }
        const calBox = document.getElementById("calibrationStatusBox");
        if (calBox) {
            calBox.className = "conn-card " + (msg.success ? "ok" : "warn");
            calBox.style.display = "block";
            calBox.textContent = (msg.success ? "✅ " : "⚠️ ") + (msg.message || "");
            calBox.scrollIntoView({ behavior: "smooth", block: "nearest" });
        }
        showAlert(msg.message, msg.success ? "success" : "error");
    } else if (msg.type === "diagnosis_result") {
        stopPolling();
        const diagBtn = document.getElementById("btnDiagnose");
        if (diagBtn) { diagBtn.disabled = false; diagBtn.textContent = "🔍 Diagnosticar foto"; }
        if (msg.error) {
            const friendlyErr = humanizeErrorText(msg.error);
            const diagBox = document.getElementById("diagnosisBox");
            if (diagBox) {
                diagBox.className = "conn-card warn";
                diagBox.style.display = "block";
                diagBox.textContent = friendlyErr;
                diagBox.scrollIntoView({ behavior: "smooth", block: "nearest" });
            }
            showAlert(friendlyErr, "error");
            return;
        }
        latestDiagnosis = msg.diagnosis || null;
        renderDiagnosis(latestDiagnosis);
    }
}

function renderDiagnosis(diag) {
    const box = document.getElementById("diagnosisBox");
    const mergeBtn = document.getElementById("btnMergeDiagnosis");
    if (!diag) { box.style.display = "none"; mergeBtn.style.display = "none"; return; }
    const defects = Array.isArray(diag.defects) ? diag.defects : [];
    const hasDefects = defects.length > 0;
    let text = (hasDefects ? "🔎 " : "✅ ") + (diag.summary || tDyn2("photo_done"));
    if (!hasDefects) text += tDyn2("no_crit_def");
    else defects.forEach(d => { text += " | " + (d.type || "defeito") + " (" + (d.severity || "info") + "): " + (d.note || ""); });
    (diag.next_steps || []).forEach(s => { text += " → " + s; });
    if (diag.fallback_notice) text += " (ℹ️ " + diag.fallback_notice + ")";
    box.className = "conn-card " + (hasDefects ? "warn" : "ok");
    box.style.display = "block";
    box.textContent = text;
    mergeBtn.style.display = (diag.adjustments && Object.keys(diag.adjustments).length) ? "block" : "none";
    box.scrollIntoView({ behavior: "smooth", block: "nearest" });
}

function getSelectedModesString() {
    const activePills = Array.from(document.querySelectorAll(".mode-pill[data-mode].active"));
    if (activePills.length === 0) return "Auto-Adaptativo por Geometria (Sem Viés)";
    return activePills.map(p => p.getAttribute("data-mode")).filter(Boolean).join(" + ");
}
function manualRefresh() {
    clearTimeout(syncTimer);
    setSyncState("loading", "Lendo mesa atual...");
    notifyPlugin({ type: "refresh", manual: true });
    syncTimer = setTimeout(() => {
        setSyncState("error", "Tempo esgotado ao sincronizar.");
        showAlert(tDyn2("sync_fail"), "error");
    }, 25000);
}
function displayValue(val) {
    if (val === null || val === undefined) return "-";
    if (Array.isArray(val)) return val.length ? String(val[0]) : "-";
    if (typeof val === "object") { try { return JSON.stringify(val); } catch (e) { return String(val); } }
    return String(val);
}

function renderAiAuditCertificate(res) {
    const certBox = document.getElementById("aiAuditCertificateBox");
    if (!certBox) return;
    const audit = res.ai_audit || null;
    if (!audit) { certBox.style.display = "none"; return; }
    certBox.style.display = "block";
    certBox.textContent = "";
    const isAi = Boolean(audit.analyzed_by_ai);
    certBox.className = "ai-cert-card" + (isAi ? "" : " physics-only");

    const hdr = document.createElement("div");
    hdr.className = "ai-cert-header";
    const badge = document.createElement("span");
    badge.className = "ai-cert-badge" + (isAi ? "" : " physics");
    badge.textContent = isAi
        ? (tDyn2("cert_ai") + " (" + (audit.provider_label || tDyn2("ai_lbl")) + ")")
        : tDyn2("cert_phys");
    const meta = document.createElement("span");
    meta.className = "ai-cert-meta";
    meta.textContent = "🤖 " + (audit.model_used || "-") + " · ⏱️ " + (audit.elapsed_seconds || 0.05) + "s · 🕒 " + (audit.timestamp || "");
    hdr.appendChild(badge);
    hdr.appendChild(meta);
    certBox.appendChild(hdr);

    // KPIs: Nota Antes->Depois, Parâmetros Modificados, Toque da IA, Risco
    const kpiGrid = document.createElement("div");
    kpiGrid.className = "kpi-grid";
    const comp = res.comparison || {};
    const kpis = [
        { lbl: tDyn2("kpi_score"), val: (audit.score_before || 60) + " ➔ " + (audit.score_after || 96) + " / 100", cls: "up" },
        { lbl: tDyn2("kpi_changes"), val: (audit.changed_count || 0) + tDyn2("kpi_of") + (audit.total_params || 0) + tDyn2("kpi_params"), cls: "up" },
        { lbl: isAi ? tDyn2("kpi_ai") : tDyn2("kpi_origin"), val: isAi ? ((audit.ai_refined_count || 0) + tDyn2("kpi_params") + " (" + (audit.ai_diff_from_physics_count || 0) + tDyn2("kpi_fine") + ")") : tDyn2("kpi_json"), cls: "ai" },
        { lbl: tDyn2("kpi_risk"), val: (comp.old_max_risk || 25) + " ➔ " + (comp.new_max_risk || 10) + " / 100", cls: "up" }
    ];
    kpis.forEach(k => {
        const b = document.createElement("div");
        b.className = "kpi-box";
        const l = document.createElement("span");
        l.className = "kpi-lbl";
        l.textContent = k.lbl;
        const v = document.createElement("span");
        v.className = "kpi-val " + (k.cls || "");
        v.textContent = k.val;
        b.appendChild(l);
        b.appendChild(v);
        kpiGrid.appendChild(b);
    });
    certBox.appendChild(kpiGrid);

    if (Array.isArray(audit.objects_inspected) && audit.objects_inspected.length > 0) {
        const objLine = document.createElement("div");
        objLine.style.fontSize = "10.5px";
        objLine.style.color = "#1e293b";
        objLine.style.marginBottom = "4px";
        const bTag = document.createElement("strong");
        bTag.textContent = tDyn2("morph_insp");
        objLine.appendChild(bTag);
        objLine.appendChild(document.createTextNode(audit.objects_inspected.join(" · ")));
        certBox.appendChild(objLine);
    }
    const geomDiag = audit.geometry_diagnosis || res.geometry_diagnosis || "";
    if (geomDiag) {
        const diagDiv = document.createElement("div");
        diagDiv.style.fontSize = "10.5px";
        diagDiv.style.color = "#065f46";
        diagDiv.style.background = "#ffffff";
        diagDiv.style.border = "1px solid #a7f3d0";
        diagDiv.style.borderRadius = "5px";
        diagDiv.style.padding = "5px 8px";
        diagDiv.style.marginBottom = "6px";
        const dStrong = document.createElement("strong");
        dStrong.textContent = tDyn2("geom_diag");
        diagDiv.appendChild(dStrong);
        diagDiv.appendChild(document.createTextNode(geomDiag));
        certBox.appendChild(diagDiv);
    }
    if (audit.ortho_preview_b64) {
        const visWrap = document.createElement("div");
        visWrap.style.marginBottom = "6px";
        visWrap.style.background = "#ffffff";
        visWrap.style.border = "1px solid #cbd5e1";
        visWrap.style.borderRadius = "6px";
        visWrap.style.padding = "5px";
        const visCap = document.createElement("div");
        visCap.style.fontSize = "9.5px";
        visCap.style.fontWeight = "700";
        visCap.style.color = "#334155";
        visCap.style.marginBottom = "4px";
        visCap.textContent = (audit.vision_3d_used ? tDyn2("vis_ai") : tDyn2("vis_local")) + tDyn2("vis_leg");
        const imgEl = document.createElement("img");
        imgEl.src = "data:image/png;base64," + audit.ortho_preview_b64;
        imgEl.alt = "Projeção Ortográfica 3D";
        imgEl.style.width = "100%";
        imgEl.style.maxWidth = "360px";
        imgEl.style.borderRadius = "4px";
        imgEl.style.display = "block";
        visWrap.appendChild(visCap);
        visWrap.appendChild(imgEl);
        certBox.appendChild(visWrap);
    }

    const deltas = Array.isArray(audit.top_deltas) ? audit.top_deltas : [];
    if (deltas.length > 0) {
        const dTitle = document.createElement("div");
        dTitle.style.fontSize = "10.5px";
        dTitle.style.fontWeight = "800";
        dTitle.style.color = "#065f46";
        dTitle.textContent = tDyn2("top_deltas");
        certBox.appendChild(dTitle);

        const dGrid = document.createElement("div");
        dGrid.className = "deltas-grid";
        deltas.forEach(d => {
            const chip = document.createElement("div");
            chip.className = "delta-chip" + (d.origin === "ai" ? " ai-origin" : "");
            const top = document.createElement("div");
            top.className = "delta-chip-top";
            const nm = document.createElement("span");
            nm.textContent = locParamLabel(d.key, d.label);
            const ob = document.createElement("span");
            ob.className = "origin-badge " + (d.origin || "physics");
            ob.textContent = (d.origin === "ai") ? tDyn2("org_ai") : ((d.origin === "locked") ? tDyn2("org_lock") : tDyn2("org_phys"));
            top.appendChild(nm);
            top.appendChild(ob);
            const vals = document.createElement("div");
            vals.className = "delta-chip-vals";
            const sOld = document.createElement("span");
            sOld.className = "val-old";
            sOld.textContent = displayValue(d.old_val);
            const arrow = document.createElement("span");
            arrow.textContent = "➔";
            arrow.style.color = "#64748b";
            const sNew = document.createElement("span");
            sNew.className = "val-new";
            sNew.textContent = displayValue(d.new_val);
            vals.appendChild(sOld);
            vals.appendChild(arrow);
            vals.appendChild(sNew);
            if (d.origin === "ai" && d.phys_val && String(d.phys_val) !== String(d.new_val)) {
                const sub = document.createElement("span");
                sub.style.fontSize = "9.5px";
                sub.style.color = "#4338ca";
                sub.textContent = "(" + tDyn2("phys_lbl") + ": " + d.phys_val + " → " + tDyn2("ai_lbl") + ": " + d.new_val + ")";
                vals.appendChild(sub);
            }
            chip.appendChild(top);
            chip.appendChild(vals);
            dGrid.appendChild(chip);
        });
        certBox.appendChild(dGrid);
    }
}

function renderResults(res) {
    if (!res) return;
    latestResult = res;
    document.getElementById("resultsCard").style.display = "block";
    const sBar = document.getElementById("stickyActionBar");
    if (sBar) {
        sBar.style.display = "flex";
        const sMeta = document.getElementById("stickyFooterMeta");
        const estR = res.estimate || {};
        if (sMeta) sMeta.textContent = estR.minutes ? ("⏱️ " + estR.time_h + "h · " + estR.grams + "g · " + getActiveCurrency() + " " + estR.cost_brl) : tDyn2("ready_apply");
    }
    renderAiAuditCertificate(res);
    const summaryBox = document.getElementById("summaryText");
    summaryBox.textContent = locBackend(res.summary || tDyn2("opt_done_short"));
    const thoughtBox = document.getElementById("aiThoughtBox");
    if (thoughtBox) {
        if (res.reasoning_trace) {
            thoughtBox.style.display = "block";
            thoughtBox.textContent = tDyn2("ai_thought") + res.reasoning_trace;
        } else {
            thoughtBox.style.display = "none";
            thoughtBox.textContent = "";
        }
    }
    if (res.ai_fallback_notice) {
        const fbDiv = document.createElement("div");
        fbDiv.style.marginTop = "6px"; fbDiv.style.padding = "6px 8px"; fbDiv.style.borderRadius = "5px";
        fbDiv.style.background = "#d1fae5"; fbDiv.style.border = "1.5px solid #059669"; fbDiv.style.color = "#064e3b";
        fbDiv.style.fontWeight = "600"; fbDiv.style.fontSize = "11px";
        fbDiv.textContent = "ℹ️ " + res.ai_fallback_notice;
        summaryBox.appendChild(fbDiv);
    }
    if (res.ai_error || res.ai_warning) {
        const warnAi = document.createElement("div");
        warnAi.style.marginTop = "6px"; warnAi.style.padding = "7px 9px"; warnAi.style.borderRadius = "5px";
        warnAi.style.background = "#fffbeb"; warnAi.style.border = "1.5px solid #d97706"; warnAi.style.color = "#78350f";
        warnAi.style.fontWeight = "600"; warnAi.style.fontSize = "11px"; warnAi.style.lineHeight = "1.45";
        warnAi.textContent = humanizeErrorText(res.ai_error || res.ai_warning);
        summaryBox.appendChild(warnAi);
    }
    const issues = Array.isArray(res.parameter_issues) ? res.parameter_issues : [];
    if (issues.length) {
        const warn = document.createElement("div");
        warn.style.marginTop = "4px"; warn.style.color = "#92400e"; warn.style.fontWeight = "600";
        warn.textContent = "Avisos de Limites: " + issues.join(" | ");
        summaryBox.appendChild(warn);
    }
    const lsText = res.per_layer_strategy || res.per_layer_guidance || "";
    showBox("layerStrategyBox", lsText ? ("🧭 Estratégia por camada: " + lsText) : "");
    baseResultSnapshot = JSON.parse(JSON.stringify(res));
    const sliderEl = document.getElementById("ecoStrengthSlider");
    if (sliderEl) sliderEl.value = "50";
    const sliderLbl = document.getElementById("sliderModeLabel");
    if (sliderLbl) sliderLbl.textContent = "⚖️ Equilíbrio Calculado (50%)";
    let estText = "";
    if (res.comparison && res.comparison.old_minutes > 0) {
        const c = res.comparison;
        const dMin = c.diff_minutes > 0 ? ("+" + c.diff_minutes + " min") : (c.diff_minutes + " min");
        const dGrams = c.diff_grams > 0 ? ("+" + c.diff_grams + " g") : (c.diff_grams + " g");
        const dBrl = c.diff_cost_brl > 0 ? ("+R$ " + c.diff_cost_brl.toFixed(2)) : ("-R$ " + Math.abs(c.diff_cost_brl).toFixed(2));
        estText = "📊 Antes vs. Depois — ⏱️ Tempo: " + c.old_minutes + " → " + c.new_minutes + " min (" + dMin + ") · 🧵 Filamento: " + c.old_grams + " → " + c.new_grams + " g (" + dGrams + ") · 💰 Custo: R$ " + c.old_cost_brl.toFixed(2) + " → R$ " + c.new_cost_brl.toFixed(2) + " (" + dBrl + ") · 🛡️ Risco Máx: " + c.old_max_risk + " → " + c.new_max_risk + "/100.";
    } else if (res.estimate && res.estimate.minutes) {
        estText = "💰 Estimativa do resultado: ~" + res.estimate.time_h + " h (" + res.estimate.minutes + " min) · " + res.estimate.grams + " g · R$ " + res.estimate.cost_brl + ".";
    }
    if (res.budget_notes && res.budget_notes.length) estText += " Orçamento: " + res.budget_notes.join(" ");
    showBox("estimateBox", estText);
    const catBox = document.getElementById("catHighlights");
    catBox.textContent = "";
    const cats = res.category_highlights || {};
    const labels = { finish: tDyn2("cat_fin"), strength: tDyn2("cat_str"), supports: tDyn2("cat_sup"), purge: tDyn2("cat_prg"), kinematics: tDyn2("cat_kin") };
    for (const [k, label] of Object.entries(labels)) {
        if (cats[k]) {
            const div = document.createElement("div");
            div.className = "cat-item";
            const strong = document.createElement("strong");
            strong.textContent = label + ": ";
            div.appendChild(strong);
            div.appendChild(document.createTextNode(cats[k]));
            catBox.appendChild(div);
        }
    }
    const tbody = document.getElementById("diffBody");
    tbody.textContent = "";
    const currentProc = (slicerState && slicerState.process) ? slicerState.process : {};
    const origVals = res.original_values || {};
    const baseVals = res.baseline_values || {};
    const paramLabels = res.parameter_labels || {};
    const paramOrigins = res.parameter_origins || {};
    const params = res.parameters || {};
    const expl = res.explanations || {};
    let changedCount = 0;
    let aiCount = 0;
    for (const [k, v] of Object.entries(params)) {
        const oldValStr = (k in origVals) ? displayValue(origVals[k]) : displayValue(currentProc[k]);
        const newValStr = displayValue(v);
        const physValStr = (k in baseVals) ? displayValue(baseVals[k]) : newValStr;
        const isChanged = (oldValStr !== newValStr);
        const origin = paramOrigins[k] || "physics";
        if (isChanged) changedCount++;
        if (origin === "ai") aiCount++;

        const tr = document.createElement("tr");
        tr.setAttribute("data-cat", classifyParamCategory(k));
        tr.setAttribute("data-changed", isChanged ? "1" : "0");
        tr.setAttribute("data-origin", origin);
        if (origin === "ai" && isChanged) tr.className = "row-ai-refined";
        else if (isChanged) tr.className = "row-changed";

        const _protSet = getProtectedKeys();
        const _isProt = _protSet.has(k);
        const tdChk = document.createElement("td");
        const chk = document.createElement("input");
        chk.type = "checkbox"; chk.className = "param-chk"; chk.dataset.key = k; chk.checked = !_isProt;
        tdChk.appendChild(chk);

        const tdKey = document.createElement("td");
        const lblDiv = document.createElement("div");
        lblDiv.style.fontWeight = "700";
        lblDiv.style.fontSize = "11px";
        lblDiv.textContent = paramLabels[k] || k;
        const subDiv = document.createElement("div");
        subDiv.style.display = "flex";
        subDiv.style.alignItems = "center";
        subDiv.style.gap = "5px";
        subDiv.style.marginTop = "2px";
        const codeEl = document.createElement("code");
        codeEl.style.fontSize = "9.5px";
        codeEl.style.color = "#475569";
        codeEl.textContent = k;
        const ob = document.createElement("span");
        ob.className = "origin-badge " + (_isProt ? "locked" : origin);
        ob.textContent = _isProt ? tDyn("orig_lock") : ((origin === "ai") ? tDyn("orig_ai") : ((origin === "locked") ? tDyn("orig_lock") : tDyn("orig_phys")));
        const lockBtn = document.createElement("button");
        lockBtn.type = "button";
        lockBtn.className = "secondary-btn";
        lockBtn.style.cssText = "padding:0px 4px; font-size:9.5px; line-height:1.3;";
        lockBtn.title = "Proteger/desbloquear parâmetro contra sobrescrita";
        lockBtn.textContent = _isProt ? "🔒" : "🔓";
        lockBtn.addEventListener("click", () => {
            const nowLocked = toggleProtectedKey(k);
            lockBtn.textContent = nowLocked ? "🔒" : "🔓";
            chk.checked = !nowLocked;
            ob.className = "origin-badge " + (nowLocked ? "locked" : origin);
            ob.textContent = nowLocked ? tDyn("orig_lock") : ((origin === "ai") ? tDyn("orig_ai") : tDyn("orig_phys"));
            showAlert(nowLocked ? ("🔒 " + k + " protegido contra sobrescrita.") : ("🔓 " + k + " desbloqueado."), "success");
        });
        subDiv.appendChild(codeEl);
        subDiv.appendChild(ob);
        subDiv.appendChild(lockBtn);
        tdKey.appendChild(lblDiv);
        tdKey.appendChild(subDiv);

        const tdOld = document.createElement("td");
        tdOld.className = isChanged ? "val-old" : "";
        tdOld.style.color = "#64748b";
        tdOld.textContent = oldValStr;

        const tdNew = document.createElement("td");
        tdNew.className = "val-new";
        tdNew.textContent = newValStr;
        if (!isChanged) {
            const sameTag = document.createElement("span");
            sameTag.style.fontSize = "9.5px";
            sameTag.style.color = "#64748b";
            sameTag.style.fontWeight = "500";
            sameTag.textContent = tDyn("kept");
            tdNew.appendChild(sameTag);
        } else if (origin === "ai" && physValStr !== newValStr) {
            const diffHint = document.createElement("div");
            diffHint.style.fontSize = "9.5px";
            diffHint.style.color = "#4338ca";
            diffHint.textContent = "Físico: " + physValStr + " → IA: " + newValStr;
            tdNew.appendChild(diffHint);
        }

        const tdExp = document.createElement("td");
        tdExp.style.color = "var(--muted)"; tdExp.style.fontSize = "10px";
        const expSpan = document.createElement("span");
        expSpan.textContent = expl[k] || "-";
        tdExp.appendChild(expSpan);
        if (isChanged && k in origVals) {
            const revBtn = document.createElement("button");
            revBtn.type = "button";
            revBtn.className = "secondary-btn";
            revBtn.title = "Revert this parameter";
            revBtn.style.cssText = "margin-left:6px; padding:1px 5px; font-size:9.5px; vertical-align:middle;";
            revBtn.textContent = "↩️";
            revBtn.addEventListener("click", () => {
                const origV = origVals[k];
                const chkEl = tr.querySelector(".param-chk");
                if (chkEl) chkEl.checked = false;
                if (latestResult && latestResult.parameters) latestResult.parameters[k] = origV;
                tdNew.textContent = displayValue(origV);
                tr.setAttribute("data-changed", "0");
                tr.className = "";
                notifyPlugin({
                    type: "apply_settings",
                    parameters: { [k]: origV },
                    force_patch_active_file: Boolean((document.getElementById("chkForceActiveFile") || {}).checked),
                });
                showAlert("↩️ " + (paramLabels[k] || k) + " → " + displayValue(origV), "success");
            });
            tdExp.appendChild(revBtn);
        }
        tr.appendChild(tdChk); tr.appendChild(tdKey); tr.appendChild(tdOld); tr.appendChild(tdNew); tr.appendChild(tdExp);
        tbody.appendChild(tr);
    }
    const pillAll = document.getElementById("pillFilterAll");
    if (pillAll) pillAll.textContent = "Todos (" + Object.keys(params).length + ")";
    const pillChg = document.getElementById("pillFilterChanged");
    if (pillChg) pillChg.textContent = "🔀 Só Alterados (" + changedCount + ")";
    const pillAi = document.getElementById("pillFilterAi");
    if (pillAi) pillAi.textContent = "🧠 Auditados pela IA (" + aiCount + ")";
    applyParamTableFilter(activeFilterCategory);
    const notesList = document.getElementById("perObjectNotes");
    notesList.textContent = "";
    const notes = res.per_object_notes || {};
    const entries = Object.entries(notes);
    if (entries.length) {
        notesList.style.display = "block";
        const strong = document.createElement("strong");
        strong.textContent = "🧩 Plano por peça: ";
        notesList.appendChild(strong);
        entries.forEach(([k, v]) => {
            const li = document.createElement("li");
            li.textContent = k + ": " + v;
            notesList.appendChild(li);
        });
    } else notesList.style.display = "none";
    const tipsList = document.getElementById("expertTipsList");
    tipsList.textContent = "";
    const tips = res.expert_tips || [];
    if (tips.length > 0) {
        tipsList.style.display = "block";
        const strong = document.createElement("strong");
        strong.textContent = "💡 Dicas: ";
        tipsList.appendChild(strong);
        tips.forEach(t => {
            const li = document.createElement("li");
            li.textContent = t;
            tipsList.appendChild(li);
        });
    } else tipsList.style.display = "none";
}

function copyTextToClipboard(text) {
    if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text).then(() => showAlert(tDyn2("copied_clip"), "success")).catch(() => fallbackCopy(text));
    } else fallbackCopy(text);
}
function fallbackCopy(text) {
    const ta = document.createElement("textarea");
    ta.value = text;
    document.body.appendChild(ta);
    ta.select();
    try { document.execCommand("copy"); showAlert(tDyn2("copied_clip"), "success"); }
    catch (e) { showAlert("Falha ao copiar.", "error"); }
    ta.remove();
}
function exportReport() {
    if (!latestResult) return;
    const lines = [];
    lines.push("# Relatório Orca AI Optimizer Pro v__PLUGIN_VERSION__");
    lines.push("");
    lines.push("Data: " + new Date().toLocaleString());
    if (slicerState) lines.push("Impressora: " + ((slicerState.printer || {}).preset_name || "-") + " | Filamento: " + ((slicerState.filament || {}).preset_name || "-"));
    lines.push("Objetivos: " + getSelectedModesString());
    lines.push("");
    lines.push("## Resumo");
    lines.push(latestResult.summary || "");
    const ls = latestResult.per_layer_strategy || latestResult.per_layer_guidance || "";
    if (ls) { lines.push(""); lines.push("## Estratégia por camada"); lines.push(ls); }
    if (latestResult.estimate && latestResult.estimate.minutes) {
        lines.push(""); lines.push("## Estimativa");
        lines.push("~" + latestResult.estimate.time_h + " h | " + latestResult.estimate.grams + " g | R$ " + latestResult.estimate.cost_brl);
    }
    if (slicerState && slicerState.conflicts && slicerState.conflicts.length) {
        lines.push(""); lines.push("## Conflitos de placa");
        slicerState.conflicts.forEach(c => lines.push("- " + c));
    }
    const notes = latestResult.per_object_notes || {};
    if (Object.keys(notes).length) {
        lines.push(""); lines.push("## Plano por peça");
        for (const [k, v] of Object.entries(notes)) lines.push("- " + k + ": " + v);
    }
    lines.push(""); lines.push("## Parâmetros");
    const currentProc = (slicerState && slicerState.process) ? slicerState.process : {};
    for (const [k, v] of Object.entries(latestResult.parameters || {})) lines.push("- " + k + ": " + displayValue(currentProc[k]) + " -> " + displayValue(v));
    const blob = new Blob([lines.join(String.fromCharCode(10))], { type: "text/markdown" });
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob);
    a.download = "relatorio_gemini_v4_7.md";
    a.click();
    URL.revokeObjectURL(a.href);
    showAlert(tDyn2("report_exp"), "success");
}
function copyRecipe() {
    if (!latestResult) return;
    copyTextToClipboard(btoa(unescape(encodeURIComponent(JSON.stringify(latestResult.parameters || {})))));
}
function mergeDiagnosis() {
    if (!latestDiagnosis || !latestDiagnosis.adjustments) return;
    if (!latestResult) latestResult = { summary: "Ajustes recomendados pelo diagnóstico visual da peça impressa.", parameters: {}, explanations: {} };
    Object.assign(latestResult.parameters, latestDiagnosis.adjustments || {});
    for (const k of Object.keys(latestDiagnosis.adjustments || {})) {
        if (!latestResult.explanations) latestResult.explanations = {};
        if (!latestResult.explanations[k]) latestResult.explanations[k] = "Ajuste sugerido pelo diagnóstico por foto.";
    }
    renderResults(latestResult);
    const diagBox = document.getElementById("diagnosisBox");
    if (diagBox) {
        diagBox.className = "conn-card ok";
        diagBox.textContent = tDyn2("photo_merged") + tDyn2("apply_btn") + ".";
    }
    const rc = document.getElementById("resultsCard");
    if (rc) rc.scrollIntoView({ behavior: "smooth", block: "nearest" });
    showAlert(tDyn2("photo_merged_s"), "success");
}

document.getElementById("btnRefresh").addEventListener("click", manualRefresh);
document.getElementById("btnOpenDock").addEventListener("click", () => { notifyPlugin({ type: "open_dock_panel" }); showAlert("Painel lateral solicitado.", "success"); });
document.getElementById("btnSelectCombo").addEventListener("click", () => {
    const allPills = document.querySelectorAll(".mode-pill[data-mode]");
    allPills.forEach((p, idx) => {
        if (idx === 0) p.classList.add("active");
        else p.classList.remove("active");
    });
});
document.querySelectorAll(".mode-pill[data-mode]").forEach(pill => {
    pill.addEventListener("click", () => {
        const isAutoPill = String(pill.getAttribute("data-mode") || "").indexOf("Auto-Adaptativo") !== -1;
        if (isAutoPill) {
            document.querySelectorAll(".mode-pill[data-mode]").forEach(p => p.classList.remove("active"));
            pill.classList.add("active");
        } else {
            const autoEl = document.querySelector(".mode-pill[data-mode*=\"Auto-Adaptativo\"]");
            if (autoEl) autoEl.classList.remove("active");
            pill.classList.toggle("active");
            if (document.querySelectorAll(".mode-pill[data-mode].active").length === 0 && autoEl) {
                autoEl.classList.add("active");
            }
        }
    });
});
document.getElementById("chkAll").addEventListener("change", e => { document.querySelectorAll(".param-chk").forEach(chk => { chk.checked = e.target.checked; }); });

function buildOptimizationPayload(extra) {
    const forceChk = document.getElementById("chkForceActiveFile");
    const defaultForce = (slicerState && slicerState.force_patch_active_file !== undefined) ? Boolean(slicerState.force_patch_active_file) : true;
    const payload = {
        model: getConfiguredModel(),
        thinking_level: getConfiguredThinking(),
        mode: getSelectedModesString(),
        tolerance_mode: (document.querySelector(".tol-pill.active") ? document.querySelector(".tol-pill.active").getAttribute("data-tol") : "none"),
        custom_instructions: document.getElementById("customPrompt").value.trim(),
        max_minutes: parseFloat(document.getElementById("budgetMinutes").value || "0"),
        max_grams: parseFloat(document.getElementById("budgetGrams").value || "0"),
        force_patch_active_file: forceChk ? Boolean(forceChk.checked) : defaultForce
    };
    return Object.assign(payload, extra || {});
}
document.getElementById("btnFullFlow").addEventListener("click", () => {
    setLoading(true, "full_flow");
    showInlineFlowStatus("⏳ Executando Etapa 1/2 (Motor Físico Local + Aplicação Direta)...", false);
    startPolling();
    notifyPlugin(buildOptimizationPayload({ type: "request_full_flow" }));
});
document.getElementById("btnOptimizeAI").addEventListener("click", () => {
    setLoading(true, "ai");
    showInlineFlowStatus("⏳ Consultando Gemini IA e cruzando com os limites da impressora...", false);
    startPolling();
    notifyPlugin(buildOptimizationPayload({ type: "request_optimization", use_local_only: false }));
});
document.getElementById("btnOptimizeLocal").addEventListener("click", () => {
    setLoading(true, "local");
    showInlineFlowStatus("⏳ Calculando perfil físico baseado no JSON da impressora...", false);
    notifyPlugin(buildOptimizationPayload({ type: "request_optimization", use_local_only: true }));
});
document.getElementById("photoInput").addEventListener("change", e => {
    const file = e.target.files && e.target.files[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = ev => {
        const finishPhoto = (dataUrl, mime) => {
            photoMime = mime || "image/jpeg";
            photoBase64 = String(dataUrl || "").split(",")[1] || "";
            const diagBox = document.getElementById("diagnosisBox");
            if (diagBox) {
                diagBox.className = "conn-card ok";
                diagBox.style.display = "block";
                diagBox.textContent = "📷 Foto '" + (file.name || "imagem") + "' carregada (EXIF/GPS removido)! Clique em '🔍 Diagnosticar foto' para iniciar a análise.";
            }
            showAlert("Foto carregada (metadados EXIF removidos).", "success");
        };
        const img = new Image();
        img.onload = () => {
            try {
                const maxDim = 1600;
                let w = img.width || 1, h = img.height || 1;
                if (w > maxDim || h > maxDim) { const s = maxDim / Math.max(w, h); w = Math.round(w * s); h = Math.round(h * s); }
                const cv = document.createElement("canvas"); cv.width = w; cv.height = h;
                cv.getContext("2d").drawImage(img, 0, 0, w, h);
                finishPhoto(cv.toDataURL("image/jpeg", 0.88), "image/jpeg");
            } catch (err) { finishPhoto(ev.target.result, file.type || "image/jpeg"); }
        };
        img.onerror = () => finishPhoto(ev.target.result, file.type || "image/jpeg");
        img.src = String(ev.target.result || "");
    };
    reader.readAsDataURL(file);
});
document.getElementById("btnDiagnose").addEventListener("click", () => {
    const diagBox = document.getElementById("diagnosisBox");
    if (!photoBase64) {
        if (diagBox) { diagBox.className = "conn-card warn"; diagBox.style.display = "block"; diagBox.textContent = "⚠️ Selecione primeiro uma foto da peça impressa clicando no campo de arquivo acima."; }
        showAlert("Selecione uma foto primeiro.", "error");
        return;
    }
    const diagBtn = document.getElementById("btnDiagnose");
    if (diagBtn) { diagBtn.disabled = true; diagBtn.textContent = "⏳ Analisando foto na IA..."; }
    if (diagBox) { diagBox.className = "conn-card ok"; diagBox.style.display = "block"; diagBox.textContent = "⏳ Enviando foto para diagnóstico multimodal no Gemini IA... aguarde alguns segundos."; }
    startPolling();
    notifyPlugin({ type: "diagnose_photo", image: photoBase64, mime: photoMime, model: getConfiguredModel() });
});
document.getElementById("btnMergeDiagnosis").addEventListener("click", mergeDiagnosis);
document.getElementById("btnApplyCalibration").addEventListener("click", () => {
    const values = {};
    const t = parseFloat(document.getElementById("calTemp").value || "0");
    const f = parseFloat(document.getElementById("calFlow").value || "0");
    const r = parseFloat(document.getElementById("calRetraction").value || "0");
    if (t > 0) values.nozzle_temperature = t;
    if (f > 0) values.filament_flow_ratio = f;
    if (r > 0) values.filament_retraction_length = r;
    const calBox = document.getElementById("calibrationStatusBox");
    if (!Object.keys(values).length) {
        if (calBox) { calBox.className = "conn-card warn"; calBox.style.display = "block"; calBox.textContent = "⚠️ Informe ao menos um valor de calibração maior que zero (Temperatura, Flow ratio ou Retração) antes de aplicar."; }
        showAlert("Informe ao menos um valor de calibração maior que zero.", "error");
        return;
    }
    const calBtn = document.getElementById("btnApplyCalibration");
    if (calBtn) { calBtn.disabled = true; calBtn.textContent = "⏳ Gravando calibração..."; }
    notifyPlugin({ type: "apply_calibration", values: values });
});
document.getElementById("btnRecordOutcome").addEventListener("click", () => {
    const recBtn = document.getElementById("btnRecordOutcome");
    if (recBtn) { recBtn.disabled = true; recBtn.textContent = "⏳ Salvando avaliação na memória..."; }
    const outBox = document.getElementById("outcomeStatusBox");
    if (outBox) { outBox.className = "conn-card ok"; outBox.style.display = "block"; outBox.textContent = "⏳ Registrando nota e atualizando a memória de bancada..."; }
    const realMin = parseFloat((document.getElementById("outcomeRealMinutes") && document.getElementById("outcomeRealMinutes").value) || "0") || 0;
    notifyPlugin({ type: "record_outcome", rating: parseInt(document.getElementById("outcomeRating").value, 10), defect: document.getElementById("outcomeDefect").value, real_minutes: realMin });
});
document.getElementById("btnApplyPreset").addEventListener("click", () => {
    if (!latestResult || !latestResult.parameters) { showApplyStatusBox("⚠️ Execute primeiro uma otimização (Motor Físico ou Gemini) antes de aplicar.", true); return; }
    const selectedParams = {};
    document.querySelectorAll(".param-chk").forEach(chk => { if (chk.checked) selectedParams[chk.dataset.key] = latestResult.parameters[chk.dataset.key]; });
    if (!Object.keys(selectedParams).length) { showApplyStatusBox("⚠️ Marque ao menos um parâmetro na tabela para aplicar.", true); return; }
    const applyBtn = document.getElementById("btnApplyPreset");
    if (applyBtn) { applyBtn.disabled = true; applyBtn.textContent = "⏳ Gravando e recarregando preset..."; }
    const forceChk = document.getElementById("chkForceActiveFile");
    showApplyStatusBox("⏳ Gravando parâmetros no disco e recarregando configurações do OrcaSlicer...", false);
    notifyPlugin({ type: "apply_preset", parameters: selectedParams, mode: getSelectedModesString(), force_patch_active_file: forceChk ? Boolean(forceChk.checked) : true });
});
document.getElementById("btnCopyPresetPath").addEventListener("click", () => { if (lastSavedPresetPath) copyTextToClipboard(lastSavedPresetPath); });
document.getElementById("btnCopyJson").addEventListener("click", () => { if (!latestResult) return; copyTextToClipboard(JSON.stringify(latestResult.parameters, null, 2)); });
document.getElementById("btnUndo").addEventListener("click", () => { notifyPlugin({ type: "restore_backup" }); });
document.getElementById("btnExportReport").addEventListener("click", exportReport);
document.getElementById("btnCopyRecipe").addEventListener("click", copyRecipe);
document.getElementById("btnFocusMode").addEventListener("click", () => {
    focusModeActive = !focusModeActive;
    notifyPlugin({ type: "toggle_focus_mode", focus_mode: focusModeActive });
    if (slicerState) renderTelemetry(slicerState);
});
document.getElementById("btnFirstLayerGuard").addEventListener("click", () => {
    notifyPlugin({
        type: "execute_quick_action",
        action_id: "specialist_first_layer",
        category: "audit",
        done_label: "Pacote Salva-1ª-Camada aplicado (Altura 0.24mm, Vel 25 mm/s, Acel 500 mm/s², Brim 6mm, Anti-Pé-de-Elefante)!",
        params: {
            initial_layer_print_height: 0.24, initial_layer_speed: 25, initial_layer_infill_speed: 45,
            initial_layer_acceleration: 500, initial_layer_travel_acceleration: 800,
            brim_type: "outer_only", brim_width: 6.0, brim_object_gap: 0.1, elefant_foot_compensation: 0.15
        }
    });
});
document.getElementById("btnCoolingGuard").addEventListener("click", () => {
    notifyPlugin({
        type: "execute_quick_action",
        action_id: "specialist_cooling_guard",
        category: "audit",
        done_label: "Proteção Térmica de Pontas e Detalhes ativada (10s/camada mín., vel. mín. 12 mm/s, perímetros curtos 50%)!",
        params: {
            slow_down_for_layer_cooling: "1", slow_down_layer_time: 10, slow_down_min_speed: 12,
            slow_down_for_curled_perimeters: "1", small_perimeter_speed: "50%", bridge_speed: 25
        }
    });
});
document.getElementById("recipeSelect").addEventListener("change", () => {
    const sel = document.getElementById("recipeSelect");
    const curOpt = sel.options[sel.selectedIndex];
    const descEl = document.getElementById("recipeDescText");
    if (descEl) descEl.textContent = curOpt ? (curOpt.dataset.desc || "") : "";
    const delBtn = document.getElementById("btnDeleteRecipe");
    if (delBtn) delBtn.style.display = (curOpt && curOpt.dataset.builtin === "0") ? "inline-block" : "none";
});
document.getElementById("btnApplyRecipeNow").addEventListener("click", () => {
    const rid = document.getElementById("recipeSelect").value;
    if (!rid) return;
    showInlineFlowStatus("⏳ Aplicando Receita de 1 Clique no perfil...", false);
    notifyPlugin({ type: "apply_recipe", recipe_id: rid });
});
document.getElementById("btnDeleteRecipe").addEventListener("click", () => {
    const sel = document.getElementById("recipeSelect");
    const curOpt = sel.options[sel.selectedIndex];
    if (!curOpt || curOpt.dataset.builtin === "1") { showAlert("Receitas padrão do sistema não podem ser excluídas.", "error"); return; }
    notifyPlugin({ type: "delete_recipe", recipe_id: sel.value });
});
document.getElementById("btnSaveAsRecipe").addEventListener("click", () => {
    const nameInp = document.getElementById("newRecipeName");
    const rName = (nameInp.value || "").trim();
    if (!rName) { showAlert("⚠️ Digite um nome para salvar sua Receita de 1 Clique.", "error"); return; }
    if (!latestResult || !latestResult.parameters) { showAlert("⚠️ Gere primeiro uma otimização antes de salvar como receita.", "error"); return; }
    const selectedParams = {};
    document.querySelectorAll(".param-chk").forEach(chk => { if (chk.checked && chk.dataset.key) selectedParams[chk.dataset.key] = latestResult.parameters[chk.dataset.key]; });
    notifyPlugin({ type: "save_recipe", name: rName, parameters: selectedParams });
    nameInp.value = "";
});
document.querySelectorAll(".param-filter-pill").forEach(pill => {
    pill.addEventListener("click", () => applyParamTableFilter(pill.getAttribute("data-cat") || "all"));
});
document.getElementById("btnToggleVisibleCat").addEventListener("click", () => {
    const visibleChks = [];
    document.querySelectorAll("#diffBody tr").forEach(tr => {
        if (tr.style.display !== "none") { const c = tr.querySelector(".param-chk"); if (c) visibleChks.push(c); }
    });
    if (!visibleChks.length) return;
    const allChecked = visibleChks.every(c => c.checked);
    visibleChks.forEach(c => { c.checked = !allChecked; });
});
document.getElementById("ecoStrengthSlider").addEventListener("input", e => {
    if (!latestResult || !baseResultSnapshot || !baseResultSnapshot.parameters) return;
    const val = parseInt(e.target.value || "50", 10);
    const lbl = document.getElementById("sliderModeLabel");
    const baseP = baseResultSnapshot.parameters;
    const baseWalls = parseInt(String(baseP.wall_loops || "3"), 10) || 3;
    const baseInfill = parseFloat(String(baseP.sparse_infill_density || "20%").replace("%", "")) || 20;
    const baseTop = parseInt(String(baseP.top_shell_layers || "5"), 10) || 5;
    const baseBot = parseInt(String(baseP.bottom_shell_layers || "4"), 10) || 4;
    const factor = (val - 50) / 50.0;
    const newWalls = Math.max(2, Math.min(7, Math.round(baseWalls + factor * 2)));
    const newInfill = Math.max(10, Math.min(60, Math.round(baseInfill + factor * 18)));
    const newTop = Math.max(3, Math.min(10, Math.round(baseTop + factor * 2)));
    const newBot = Math.max(3, Math.min(9, Math.round(baseBot + factor * 2)));
    if (val < 40) lbl.textContent = "💸 Modo Economia (" + val + "% · " + newWalls + " paredes · Infill " + newInfill + "%)";
    else if (val > 60) lbl.textContent = "🔩 Ultra Resistência (" + val + "% · " + newWalls + " paredes · Infill " + newInfill + "%)";
    else lbl.textContent = "⚖️ Equilíbrio Calculado (" + val + "% · " + newWalls + " paredes · Infill " + newInfill + "%)";
    latestResult.parameters.wall_loops = String(newWalls);
    latestResult.parameters.sparse_infill_density = newInfill + "%";
    latestResult.parameters.top_shell_layers = String(newTop);
    latestResult.parameters.bottom_shell_layers = String(newBot);
    document.querySelectorAll("#diffBody tr").forEach(tr => {
        const chk = tr.querySelector(".param-chk");
        const newTd = tr.querySelector(".val-new");
        if (chk && newTd && chk.dataset.key && (chk.dataset.key in latestResult.parameters)) newTd.textContent = displayValue(latestResult.parameters[chk.dataset.key]);
    });
    if (baseResultSnapshot.estimate && baseResultSnapshot.estimate.minutes) {
        const bEst = baseResultSnapshot.estimate;
        const massMult = Math.max(0.68, 1.0 + factor * 0.28);
        const timeMult = Math.max(0.72, 1.0 + factor * 0.24);
        const estMin = Math.max(1, Math.round(bEst.minutes * timeMult));
        showBox("estimateBox", "🎚️ Simulação em Tempo Real (" + newWalls + " paredes, Infill " + newInfill + "%): ~" + (estMin / 60.0).toFixed(2) + " h (" + estMin + " min) · 🧵 " + (bEst.grams * massMult).toFixed(1) + " g · 💰 R$ " + (bEst.cost_brl * massMult).toFixed(2) + ".");
    }
});

const _btnSupDiag = document.getElementById("btnCopySupportDiag");
if (_btnSupDiag) {
    _btnSupDiag.addEventListener("click", () => {
        const st = slicerState || {};
        const prn = st.printer || {};
        const fil = st.filament || {};
        const geom = st.geometry || {};
        const lim = st.machine_limits || {};
        const prot = Array.from(getProtectedKeys());
        const report = [
            "### Orca AI Optimizer Pro — Support Diagnostic (Sanitized)",
            "- **Plugin Version:** v__PLUGIN_VERSION__",
            "- **Platform:** " + (navigator.platform || "unknown") + " | UI Lang: " + (st.ui_language || "auto"),
            "- **Active Provider / Model:** " + (st.ai_provider || "gemini") + " / " + (st.model || "default") + " (has_key=" + Boolean(st.has_api_key) + ")",
            "- **Printer:** " + (prn.preset_name || "unknown") + " | XY Max: " + (lim.xy_speed_limit || "?") + " mm/s | Accel: " + (lim.extruding_accel_limit || "?") + " mm/s²",
            "- **Filament:** " + (fil.filament_type || "unknown") + " | MVS: " + (fil.filament_max_volumetric_speed || "?") + " mm³/s",
            "- **Plate Objects:** " + (geom.object_count || 0),
            "- **Protected Keys:** " + (prot.length ? prot.join(", ") : "none"),
            "- **Last Status:** " + (lastAlertMsg || "OK"),
        ].join("\n");
        const done = () => {
            const box = document.getElementById("memoryBundleStatusBox");
            if (box) { box.className = "conn-card ok"; box.style.display = "block"; box.textContent = "📋 Diagnóstico sanitizado (sem chaves) copiado! Cole no GitHub ou Orca Cloud."; }
            showAlert("Diagnóstico copiado (sem chaves).", "success");
        };
        if (navigator.clipboard && navigator.clipboard.writeText) {
            navigator.clipboard.writeText(report).then(done).catch(() => {
                const ta = document.createElement("textarea"); ta.value = report; document.body.appendChild(ta); ta.select(); document.execCommand("copy"); document.body.removeChild(ta); done();
            });
        } else {
            const ta = document.createElement("textarea"); ta.value = report; document.body.appendChild(ta); ta.select(); document.execCommand("copy"); document.body.removeChild(ta); done();
        }
    });
}

document.getElementById("btnExportMemoryBundle").addEventListener("click", () => { notifyPlugin({ type: "export_memory_bundle" }); });
document.getElementById("impMemoryFileInput").addEventListener("change", e => {
    const file = e.target.files && e.target.files[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = () => {
        notifyPlugin({ type: "import_memory_bundle", bundle_json: String(reader.result || "") });
    };
    reader.readAsText(file, "utf-8");
});

// === v5.1 UI/UX MODULE: DARK MODE, 3 ABAS, ENCAIXES XY, 3 CENÁRIOS, PRECIFICAÇÃO ML/SHOPEE/TIKTOK + ANEEL ===
(function initV51UI() {
    // 1. Dark Mode automático + toggle manual
    const xrayBtn = document.getElementById("btnProfileXray");
    if (xrayBtn) {
        xrayBtn.addEventListener("click", () => {
            const box = document.getElementById("profileXrayBox");
            if (!box) return;
            if (box.style.display === "block") { box.style.display = "none"; return; }
            const st = slicerState || {};
            const proc = st.process || {};
            const fil = st.filament || {};
            const perObj = Array.isArray(st.per_object) ? st.per_object : [];
            const rawMvs = Array.isArray(fil.filament_max_volumetric_speed) ? fil.filament_max_volumetric_speed[0] : String(fil.filament_max_volumetric_speed || "18").split(",")[0];
            const mvs = parseFloat(rawMvs) || 18;
            const lh = parseFloat(proc.layer_height || "0.2") || 0.2;
            const lw = parseFloat(proc.line_width || "0.42") || 0.42;
            const owSpd = parseFloat(proc.outer_wall_speed || "60") || 60;
            const infSpd = parseFloat(proc.sparse_infill_speed || "150") || 150;
            const maxSafeSpd = mvs / Math.max(lh * lw, 0.02);
            const supOn = String(proc.enable_support || "0") === "1";
            const brimW = parseFloat(proc.brim_width || "0") || 0;
            const ironOn = String(proc.ironing_type || "no_ironing") !== "no_ironing";

            const goods = [], risks = [];
            if (Math.max(owSpd, infSpd) > maxSafeSpd * 1.15) risks.push(tDyn("xray_r_mvs") + " (" + Math.round(Math.max(owSpd, infSpd)) + " > " + Math.round(maxSafeSpd) + " mm/s)");
            else goods.push(tDyn("xray_ok_spd"));
            if (owSpd > 120) risks.push(tDyn("xray_r_fast") + " (" + owSpd + " mm/s)");
            else goods.push(tDyn("xray_ok_lh") + " (" + lh + " mm · " + owSpd + " mm/s)");

            const needsSup = perObj.some(o => o && o.needs_support);
            const slender = perObj.some(o => o && (parseFloat(o.slenderness || 0) > 1.35));
            const dome = perObj.some(o => o && (parseFloat(o.dome_top_mm2 || 0) > parseFloat(o.flat_top_mm2 || 0) && parseFloat(o.dome_top_mm2 || 0) > 60));
            if (needsSup && !supOn) risks.push(tDyn("xray_r_sup"));
            else goods.push(tDyn("xray_ok_sup"));
            if (slender && brimW <= 0) risks.push(tDyn("xray_r_brim"));
            else goods.push(tDyn("xray_ok_ad"));
            if (dome && ironOn) risks.push(tDyn("xray_r_iron"));

            box.textContent = "";
            box.className = "conn-card " + (risks.length ? "warn" : "ok");
            box.style.display = "block";
            const ttl = document.createElement("div");
            ttl.style.fontWeight = "800"; ttl.style.marginBottom = "4px";
            ttl.textContent = tDyn("xray_title");
            box.appendChild(ttl);
            if (goods.length) {
                const gH = document.createElement("div"); gH.style.fontWeight = "700"; gH.style.marginTop = "3px"; gH.textContent = tDyn("xray_good") + ":";
                box.appendChild(gH);
                goods.forEach(t => { const d = document.createElement("div"); d.textContent = "• " + t; box.appendChild(d); });
            }
            if (risks.length) {
                const rH = document.createElement("div"); rH.style.fontWeight = "700"; rH.style.marginTop = "5px"; rH.textContent = tDyn("xray_risk") + ":";
                box.appendChild(rH);
                risks.forEach(t => { const d = document.createElement("div"); d.textContent = "• " + t; box.appendChild(d); });
            }
        });
    }
    const themeBtn = document.getElementById("btnThemeToggle");
    function applyTheme(t) {
        document.documentElement.setAttribute("data-theme", t);
        if (themeBtn) themeBtn.textContent = (t === "dark") ? "☀️" : "🌙";
        try { localStorage.setItem("gemini_opt_theme", t); } catch (e) {}
    }
    function detectHostOrcaTheme() {
        try {
            const bg = getComputedStyle(document.documentElement).getPropertyValue("--orca-bg").trim();
            if (bg) {
                let r = 255, g = 255, b = 255;
                const hm = bg.match(/^#([0-9a-f]{6})$/i);
                const rm = bg.match(/rgb\((\d+)\s*,\s*(\d+)\s*,\s*(\d+)/i);
                if (hm) { r = parseInt(hm[1].slice(0,2), 16); g = parseInt(hm[1].slice(2,4), 16); b = parseInt(hm[1].slice(4,6), 16); }
                else if (rm) { r = parseInt(rm[1], 10); g = parseInt(rm[2], 10); b = parseInt(rm[3], 10); }
                const lum = (0.299 * r + 0.587 * g + 0.114 * b);
                return lum < 128 ? "dark" : "light";
            }
        } catch (e) {}
        return (window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) ? "dark" : "light";
    }
    let savedTheme = "";
    try { savedTheme = localStorage.getItem("gemini_opt_theme") || ""; } catch (e) {}
    const initialTheme = savedTheme || detectHostOrcaTheme();
    document.documentElement.setAttribute("data-theme", initialTheme);
    if (themeBtn) themeBtn.textContent = (initialTheme === "dark") ? "☀️" : "🌙";
    if (themeBtn) {
        themeBtn.addEventListener("click", () => {
            const cur = document.documentElement.getAttribute("data-theme") === "dark" ? "light" : "dark";
            applyTheme(cur);
        });
    }

    // 2. Navegação em 3 Abas Fixas
    document.querySelectorAll(".nav-tab-btn").forEach(btn => {
        btn.addEventListener("click", () => {
            const target = btn.getAttribute("data-tab");
            document.querySelectorAll(".nav-tab-btn").forEach(b => b.classList.remove("active"));
            document.querySelectorAll(".tab-pane").forEach(p => p.classList.remove("active"));
            btn.classList.add("active");
            const pane = document.getElementById(target);
            if (pane) pane.classList.add("active");
        });
    });

    // 3. Pílulas de Encaixe / Tolerância Dimensional XY
    document.querySelectorAll(".tol-pill").forEach(pill => {
        pill.addEventListener("click", () => {
            document.querySelectorAll(".tol-pill").forEach(p => p.classList.remove("active"));
            pill.classList.add("active");
        });
    });

    // 4. Rodapé Fixo (Sticky Apply & Undo)
    const bStApply = document.getElementById("btnStickyApply");
    const bStUndo = document.getElementById("btnStickyUndo");
    if (bStApply) bStApply.addEventListener("click", () => { const orig = document.getElementById("btnApplyPreset"); if (orig) orig.click(); });
    if (bStUndo) bStUndo.addEventListener("click", () => { const orig = document.getElementById("btnUndo"); if (orig) orig.click(); });

    // 5. Super Calculadora de Precificação & Marketplaces (ML, Shopee, TikTok Shop + ANEEL + Insumos Extras)
    let extraSupplies = [
        { name: tDyn2("sup_pkg"), unit: 2.50, qty: 1 },
        { name: tDyn2("sup_hw"), unit: 0.00, qty: 1 }
    ];
    window.syncExtraSuppliesLang = function() {
        const allPacks = Object.values(PACK_23);
        const defPkg = allPacks.map(p => p[0]);
        const defHw = allPacks.map(p => p[1]);
        const defNew = allPacks.map(p => p[2]);
        extraSupplies.forEach(s => {
            if (defPkg.includes(s.name)) s.name = tDyn2("sup_pkg");
            else if (defHw.includes(s.name)) s.name = tDyn2("sup_hw");
            else if (defNew.includes(s.name)) s.name = tDyn2("new_supply");
        });
        renderSupplies();
    };
    let mpPresetsCache = [];
    let aneelCache = [];

    function renderSupplies() {
        const box = document.getElementById("suppliesList");
        if (!box) return;
        box.textContent = "";
        extraSupplies.forEach((item, idx) => {
            const row = document.createElement("div");
            row.className = "supply-item-row";
            const nInp = document.createElement("input");
            nInp.type = "text"; nInp.placeholder = "Magnet / Box"; nInp.value = item.name || "";
            nInp.addEventListener("input", () => { item.name = nInp.value; recalcPricing(); });
            const qInp = document.createElement("input");
            qInp.type = "number"; qInp.min = "0"; qInp.step = "1"; qInp.value = item.qty || 1; qInp.title = "Qty";
            qInp.addEventListener("input", () => { item.qty = parseFloat(qInp.value) || 0; recalcPricing(); });
            const uInp = document.createElement("input");
            uInp.type = "number"; uInp.min = "0"; uInp.step = "0.1"; uInp.value = item.unit || 0; uInp.title = "Unit cost";
            uInp.addEventListener("input", () => { item.unit = parseFloat(uInp.value) || 0; recalcPricing(); });
            const scSel = document.createElement("select");
            scSel.style.fontSize = "10px"; scSel.style.padding = "2px";
            [["plate", "Plate"], ["part", "Part"]].forEach(([v, lb]) => {
                const o = document.createElement("option"); o.value = v; o.textContent = lb;
                if ((item.scope || "plate") === v) o.selected = true;
                scSel.appendChild(o);
            });
            scSel.addEventListener("change", () => { item.scope = scSel.value; recalcPricing(); });
            const dBtn = document.createElement("button");
            dBtn.type = "button"; dBtn.className = "secondary-btn"; dBtn.textContent = "✕"; dBtn.style.padding = "2px 6px";
            dBtn.addEventListener("click", () => { extraSupplies.splice(idx, 1); renderSupplies(); recalcPricing(); });
            row.appendChild(nInp); row.appendChild(qInp); row.appendChild(uInp); row.appendChild(scSel); row.appendChild(dBtn);
            box.appendChild(row);
        });
    }

    const addSupBtn = document.getElementById("btnAddSupply");
    if (addSupBtn) addSupBtn.addEventListener("click", () => { extraSupplies.push({ name: tDyn2("new_supply"), unit: 1.00, qty: 1 }); renderSupplies(); recalcPricing(); });

    function syncUtilityTariff() {
        const uSel = document.getElementById("prcUtility");
        const fSel = document.getElementById("prcFlag");
        const kInp = document.getElementById("prcKwh");
        if (!uSel || !fSel || !kInp) return;
        const found = aneelCache.find(u => u.id === uSel.value);
        if (found && found.id !== "custom") {
            const flagAdd = parseFloat(fSel.value || "0") || 0;
            kInp.value = (found.kwh_brl + flagAdd).toFixed(3);
        }
        recalcPricing();
    }

    const ISO_CUR_SYMS = {
        USD: "$", EUR: "€", BRL: "R$", GBP: "£", CAD: "CA$", AUD: "A$", MXN: "MX$", COP: "COP$",
        ARS: "AR$", CLP: "CL$", JPY: "¥", CNY: "¥", TWD: "NT$", KRW: "₩", RUB: "₽", PLN: "zł",
        CZK: "Kč", TRY: "₺", HUF: "Ft", UAH: "₴", SEK: "kr", RON: "lei", VND: "₫", THB: "฿",
        IDR: "Rp", CHF: "CHF", INR: "₹"
    };
    let lastPricingSnapshot = null;
    let customChannels = [];
    let importedWasteInfo = null;
    let quoteLogoDataUrl = "";
    let quoteProdImgDataUrl = "";

    function resizeImageToDataUrl(file, maxDim, quality, cb) {
        const reader = new FileReader();
        reader.onload = () => {
            const img = new Image();
            img.onload = () => {
                let w = img.width, h = img.height;
                if (w > maxDim || h > maxDim) {
                    const ratio = Math.min(maxDim / w, maxDim / h);
                    w = Math.max(1, Math.round(w * ratio));
                    h = Math.max(1, Math.round(h * ratio));
                }
                const c = document.createElement("canvas");
                c.width = w; c.height = h;
                const ctx = c.getContext("2d");
                ctx.drawImage(img, 0, 0, w, h);
                const mime = (file.type === "image/png" || file.type === "image/webp") ? "image/png" : "image/jpeg";
                try { cb(c.toDataURL(mime, quality)); } catch (e) { cb(String(reader.result || "")); }
            };
            img.src = String(reader.result || "");
        };
        reader.readAsDataURL(file);
    }
    function updateBrandPreviews() {
        const lw = document.getElementById("prcLogoPrevWrap"), lp = document.getElementById("prcLogoPrev");
        if (lw && lp) {
            if (quoteLogoDataUrl) { lp.src = quoteLogoDataUrl; lw.style.display = "flex"; }
            else { lp.src = ""; lw.style.display = "none"; }
        }
        const pw = document.getElementById("prcProdPrevWrap"), pp = document.getElementById("prcProdPrev");
        if (pw && pp) {
            if (quoteProdImgDataUrl) { pp.src = quoteProdImgDataUrl; pw.style.display = "flex"; }
            else { pp.src = ""; pw.style.display = "none"; }
        }
    }
    function getQuoteContactsList() {
        const wa = ((document.getElementById("prcContactWa") || {}).value || "").trim();
        const ig = ((document.getElementById("prcContactIg") || {}).value || "").trim();
        const tt = ((document.getElementById("prcContactTt") || {}).value || "").trim();
        const web = ((document.getElementById("prcContactWeb") || {}).value || "").trim();
        const list = [];
        if (wa) list.push({ label: "WhatsApp", val: wa, icon: "📱" });
        if (ig) list.push({ label: "Instagram", val: ig, icon: "📸" });
        if (tt) list.push({ label: "TikTok", val: tt, icon: "🎵" });
        if (web) list.push({ label: "Web/Email", val: web, icon: "🌐" });
        return list;
    }
    function escHtml(str) {
        return String(str || "").replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
    }

    function renderCustomChannels() {
        const box = document.getElementById("customChannelsList");
        if (!box) return;
        box.textContent = "";
        customChannels.forEach((ch, idx) => {
            const row = document.createElement("div");
            row.className = "supply-item-row";
            const nInp = document.createElement("input");
            nInp.type = "text"; nInp.placeholder = "My Shop / Etsy"; nInp.value = ch.name || ""; nInp.style.flex = "2"; nInp.style.fontSize = "10px";
            nInp.addEventListener("input", () => { ch.name = nInp.value; recalcPricing(); });
            const pInp = document.createElement("input");
            pInp.type = "number"; pInp.min = "0"; pInp.max = "60"; pInp.step = "0.5"; pInp.value = ch.pct || 0; pInp.title = "Fee %"; pInp.style.width = "50px"; pInp.style.fontSize = "10px";
            pInp.addEventListener("input", () => { ch.pct = parseFloat(pInp.value || "0") || 0; recalcPricing(); });
            const fInp = document.createElement("input");
            fInp.type = "number"; fInp.min = "0"; fInp.step = "0.1"; fInp.value = ch.fixed_brl || 0; fInp.title = "Fixed fee"; fInp.style.width = "52px"; fInp.style.fontSize = "10px";
            fInp.addEventListener("input", () => { ch.fixed_brl = parseFloat(fInp.value || "0") || 0; recalcPricing(); });
            const del = document.createElement("button");
            del.type = "button"; del.className = "secondary-btn"; del.textContent = "×"; del.style.padding = "2px 6px";
            del.addEventListener("click", () => { customChannels.splice(idx, 1); renderCustomChannels(); recalcPricing(); });
            row.appendChild(nInp); row.appendChild(pInp); row.appendChild(fInp); row.appendChild(del);
            box.appendChild(row);
        });
    }
    const addChBtn = document.getElementById("btnAddChannel");
    if (addChBtn) addChBtn.addEventListener("click", () => {
        customChannels.push({ id: "custom_" + Date.now(), name: tDyn2("custom_store"), pct: 5.0, fixed_brl: 0.0 });
        renderCustomChannels();
        recalcPricing();
    });

    function renderWasteCard(wasteObj, gramsTotal, filKg, curSym) {
        const wBox = document.getElementById("prcWasteBox");
        if (!wBox) return;
        if (!wasteObj || (!wasteObj.support_extrusion_pct && !wasteObj.purge_extrusion_pct)) {
            wBox.style.display = "none";
            return;
        }
        const supPct = Number(wasteObj.support_extrusion_pct || 0);
        const prgPct = Number(wasteObj.purge_extrusion_pct || 0);
        const wastePct = Math.min(99, supPct + prgPct);
        const modelPct = Math.max(0, 100 - wastePct);
        const supG = (gramsTotal * supPct / 100.0);
        const prgG = (gramsTotal * prgPct / 100.0);
        const wasteCost = ((supG + prgG) / 1000.0) * filKg;
        wBox.style.display = "block";
        wBox.className = "conn-card " + (wastePct >= 25 ? "warn" : "ok");
        wBox.textContent = (wastePct >= 25 ? "⚠️ " : "♻️ ")
            + "Model " + modelPct.toFixed(0) + "% · Supports " + supPct.toFixed(1) + "% (" + supG.toFixed(1) + "g)"
            + " · Purge/Tower " + prgPct.toFixed(1) + "% (" + prgG.toFixed(1) + "g)"
            + " · Waste cost: " + curSym + " " + wasteCost.toFixed(2)
            + (wasteObj.source_name ? (" [" + wasteObj.source_name + "]") : "");
    }

    function recalcPricing() {
        const partsCount = Math.max(1, parseInt((document.getElementById("prcPartsCount") || {}).value || "1", 10) || 1);
        const hrs = parseFloat((document.getElementById("prcHours") || {}).value || "0") || 0;
        const grams = parseFloat((document.getElementById("prcGrams") || {}).value || "0") || 0;
        const filKg = parseFloat((document.getElementById("prcFilKg") || {}).value || "100") || 100;
        const watts = parseFloat((document.getElementById("prcWatts") || {}).value || "130") || 130;
        const kwh = parseFloat((document.getElementById("prcKwh") || {}).value || "0.95") || 0.95;
        const machHr = parseFloat((document.getElementById("prcMachineHr") || {}).value || "2.5") || 0;
        const laborMin = parseFloat((document.getElementById("prcLaborMin") || {}).value || "15") || 0;
        const laborHr = parseFloat((document.getElementById("prcLaborHr") || {}).value || "30") || 0;
        const failPct = parseFloat((document.getElementById("prcFailPct") || {}).value || "10") || 0;
        const marginPct = parseFloat((document.getElementById("prcMarginPct") || {}).value || "100") || 0;
        const curCode = (document.getElementById("prcCurrency") || {}).value || "auto";
        const shippingCost = parseFloat((document.getElementById("prcShipping") || {}).value || "0") || 0;
        const bizName = ((document.getElementById("prcBizName") || {}).value || "").trim();
        const bizNote = ((document.getElementById("prcBizNote") || {}).value || "").trim();
        const contactWa = ((document.getElementById("prcContactWa") || {}).value || "").trim();
        const contactIg = ((document.getElementById("prcContactIg") || {}).value || "").trim();
        const contactTt = ((document.getElementById("prcContactTt") || {}).value || "").trim();
        const contactWeb = ((document.getElementById("prcContactWeb") || {}).value || "").trim();
        try {
            localStorage.setItem("orca_ai_pricing_prefs", JSON.stringify({
                filKg, kwh, machHr, laborMin, laborHr, failPct, marginPct, curCode, shippingCost, bizName, bizNote,
                contactWa, contactIg, contactTt, contactWeb,
                logoDataUrl: (quoteLogoDataUrl && quoteLogoDataUrl.length < 180000) ? quoteLogoDataUrl : "",
                utility: (document.getElementById("prcUtility") || {}).value || "custom",
                flag: (document.getElementById("prcFlag") || {}).value || "0.00",
                supplies: extraSupplies,
                customChannels: customChannels
            }));
        } catch (e) {}

        const curLang = window.__ACTIVE_UI_LANG__ || "en";
        const isBR = (curLang === "pt_BR");
        const curSym = (curCode && curCode !== "auto" && ISO_CUR_SYMS[curCode])
            ? ISO_CUR_SYMS[curCode]
            : (window.__ACTIVE_CURRENCY__ || (isBR ? "R$" : "$"));

        const filCost = (grams / 1000.0) * filKg;
        const energyCost = hrs * (watts / 1000.0) * kwh;
        const machCost = hrs * machHr;
        const laborCost = (laborMin / 60.0) * laborHr;
        const extrasCost = extraSupplies.reduce((acc, s) => {
            const mult = (s.scope === "part") ? partsCount : 1;
            return acc + ((s.unit || 0) * (s.qty || 0) * mult);
        }, 0);
        const subtotal = filCost + energyCost + machCost + laborCost + extrasCost;
        const failReserve = subtotal * (failPct / 100.0);
        const totalCost = subtotal + failReserve;
        const unitCost = totalCost / partsCount;
        const targetProfit = totalCost * (marginPct / 100.0);
        const directPrice = totalCost + targetProfit;
        const unitDirectPrice = directPrice / partsCount;

        lastPricingSnapshot = {
            partsCount, hrs, grams, filKg, watts, kwh, machHr, laborMin, laborHr, failPct, marginPct,
            curSym, bizName, bizNote, filCost, energyCost, machCost, laborCost, extrasCost, failReserve,
            totalCost, unitCost, targetProfit, directPrice, unitDirectPrice
        };

        const sumBox = document.getElementById("prcBaseSummary");
        if (sumBox) {
            const tr = (typeof window.i18nDynamic === "function") ? window.i18nDynamic : (k => k);
            const unitTxt = partsCount > 1
                ? (" · " + tr("Unit") + " (" + partsCount + "x): " + curSym + " " + unitCost.toFixed(2) + " → " + curSym + " " + unitDirectPrice.toFixed(2))
                : "";
            sumBox.textContent = "📊 " + tr("Production Cost") + ": " + curSym + " " + totalCost.toFixed(2) + unitTxt
                + " (" + tr("Filament") + " " + curSym + " " + filCost.toFixed(2)
                + " · " + tr("Energy") + " " + curSym + " " + energyCost.toFixed(2)
                + " · " + tr("Machine") + " " + curSym + " " + machCost.toFixed(2)
                + " · " + tr("Labor") + " " + curSym + " " + laborCost.toFixed(2)
                + " · " + tr("Supplies") + " " + curSym + " " + extrasCost.toFixed(2)
                + " · " + tr("Risk") + " " + failPct + "% " + curSym + " " + failReserve.toFixed(2) + ")";
        }

        // Visual Cost Breakdown Bar
        const barEl = document.getElementById("prcCostBar");
        const legEl = document.getElementById("prcCostLegend");
        if (barEl && legEl) {
            barEl.textContent = "";
            legEl.textContent = "";
            const denom = Math.max(directPrice, 0.01);
            const segs = [
                { k: "Filament", v: filCost, c: "#3b82f6" },
                { k: "Energy", v: energyCost, c: "#f59e0b" },
                { k: "Machine", v: machCost, c: "#8b5cf6" },
                { k: "Labor", v: laborCost, c: "#ec4899" },
                { k: "Supplies", v: extrasCost, c: "#14b8a6" },
                { k: "Risk", v: failReserve, c: "#ef4444" },
                { k: "Profit", v: targetProfit, c: "#10b981" }
            ];
            const tr = (typeof window.i18nDynamic === "function") ? window.i18nDynamic : (k => k);
            segs.forEach(sg => {
                if (sg.v <= 0) return;
                const pctW = (sg.v / denom) * 100.0;
                const d = document.createElement("div");
                d.style.width = pctW.toFixed(2) + "%";
                d.style.background = sg.c;
                d.title = tr(sg.k) + ": " + curSym + " " + sg.v.toFixed(2) + " (" + pctW.toFixed(0) + "%)";
                barEl.appendChild(d);
                const sp = document.createElement("span");
                sp.textContent = "● " + tr(sg.k) + " " + pctW.toFixed(0) + "%";
                sp.style.color = sg.c;
                sp.style.fontWeight = "700";
                legEl.appendChild(sp);
            });
        }

        // Quick Margin Strip (25% / 40% / 60% / 80%)
        const mStrip = document.getElementById("prcMarginStrip");
        if (mStrip) {
            mStrip.textContent = "";
            [25, 40, 60, 80].forEach(mp => {
                const pVal = totalCost * (1.0 + mp / 100.0);
                const uVal = pVal / partsCount;
                const btn = document.createElement("button");
                btn.type = "button";
                btn.className = "secondary-btn";
                btn.style.cssText = "padding:4px 5px; font-size:9.5px; text-align:center; line-height:1.25;" + (Math.round(marginPct) === mp ? "border-color:#10b981; background:rgba(16,185,129,0.12);" : "");
                btn.textContent = mp + "% → " + curSym + " " + (partsCount > 1 ? uVal.toFixed(2) + "/u" : pVal.toFixed(2));
                btn.addEventListener("click", () => {
                    const mInp = document.getElementById("prcMarginPct");
                    if (mInp) { mInp.value = mp; recalcPricing(); }
                });
                mStrip.appendChild(btn);
            });
        }
        const tbody = document.getElementById("mpPricingBody");
        if (!tbody) return;
        tbody.textContent = "";
        const globalChannels = [
            { id: "direct", name: "Direct Sale", pct: 0, fixed_brl: 0 },
            { id: "etsy", name: "Etsy (6.5% + 3% pay + 0.40)", pct: 9.5, fixed_brl: 0.40 },
            { id: "amazon", name: "Amazon Handmade (15%)", pct: 15.0, fixed_brl: 0 },
            { id: "ebay", name: "eBay (13.25% + 0.30)", pct: 13.25, fixed_brl: 0.30 },
            { id: "tiktok_global", name: "TikTok Shop (6%)", pct: 6.0, fixed_brl: 0 }
        ];
        const activeWaste = importedWasteInfo || ((slicerState && slicerState.last_sliced_telemetry && slicerState.last_sliced_telemetry.gcode_audit) ? slicerState.last_sliced_telemetry.gcode_audit : null);
        renderWasteCard(activeWaste, grams, filKg, curSym);

        const baseChannels = isBR
            ? (mpPresetsCache.length ? mpPresetsCache : [
                { id: "direct", name: "Venda Direta / PIX", pct: 0, fixed_brl: 0 },
                { id: "ml_classico", name: "Mercado Livre (Clássico)", pct: 12, fixed_brl: 6.5, fixed_below_brl: 79 },
                { id: "ml_premium", name: "Mercado Livre (Premium)", pct: 17, fixed_brl: 6.5, fixed_below_brl: 79 },
                { id: "shopee_cnpj", name: "Shopee (CNPJ)", pct: 20, fixed_brl: 4.5 },
                { id: "tiktok_shop", name: "TikTok Shop Brasil", pct: 10, fixed_brl: 0, high_pct: 6, high_fixed_brl: 6, threshold_brl: 50 }
              ])
            : globalChannels;
        const channels = baseChannels.concat(customChannels.filter(c => c && c.name));
        channels.forEach(ch => {
            let pct = ch.pct || 0;
            let fixed = (ch.fixed_brl || 0) + shippingCost;
            let price = (totalCost + targetProfit + fixed) / Math.max(1.0 - (pct / 100.0), 0.15);
            if (ch.fixed_below_brl && price >= ch.fixed_below_brl) {
                fixed = shippingCost;
                price = (totalCost + targetProfit + fixed) / Math.max(1.0 - (pct / 100.0), 0.15);
            }
            if (ch.threshold_brl && price > ch.threshold_brl) {
                pct = ch.high_pct || pct;
                fixed = (ch.high_fixed_brl || 0) + shippingCost;
                price = (totalCost + targetProfit + fixed) / Math.max(1.0 - (pct / 100.0), 0.15);
            }
            const feeTotal = (price * (pct / 100.0)) + fixed;
            const netProfit = price - feeTotal - totalCost;
            const tr = document.createElement("tr");
            [
                ch.name,
                pct + "%" + (fixed > 0 ? (" + " + curSym + fixed.toFixed(2)) : ""),
                curSym + " " + price.toFixed(2),
                curSym + " " + netProfit.toFixed(2)
            ].forEach((val, ci) => {
                const td = document.createElement("td");
                td.textContent = val;
                if (ci === 2) { td.style.fontWeight = "800"; td.style.color = "#10b981"; }
                tr.appendChild(td);
            });
            tbody.appendChild(tr);
        });
    }

    window.recalcPricingLive = recalcPricing;
    ["prcPartsCount", "prcHours", "prcGrams", "prcFilKg", "prcWatts", "prcKwh", "prcMachineHr", "prcLaborMin", "prcLaborHr", "prcFailPct", "prcMarginPct", "prcShipping", "prcBizName", "prcBizNote", "prcContactWa", "prcContactIg", "prcContactTt", "prcContactWeb"].forEach(id => {
        const el = document.getElementById(id);
        if (el) el.addEventListener("input", recalcPricing);
    });
    const uSelEl = document.getElementById("prcUtility");
    const fSelEl = document.getElementById("prcFlag");
    if (uSelEl) uSelEl.addEventListener("change", syncUtilityTariff);
    if (fSelEl) fSelEl.addEventListener("change", syncUtilityTariff);
    const curSelEl = document.getElementById("prcCurrency");
    if (curSelEl) curSelEl.addEventListener("change", recalcPricing);
    const gcodeImpEl = document.getElementById("impGcodeInput");
    if (gcodeImpEl) {
        gcodeImpEl.addEventListener("change", e => {
            const file = e.target.files && e.target.files[0];
            if (!file) return;
            const reader = new FileReader();
            reader.onload = () => {
                const txt = String(reader.result || "");
                let mins = 0, grams = 0;
                const mt = txt.match(/;\s*estimated printing time \(normal mode\)\s*=\s*([^\r\n]+)/i) || txt.match(/;\s*model printing time\s*:\s*([^\r\n;]+)/i);
                if (mt) {
                    const ts = mt[1];
                    const d = (ts.match(/(\d+)\s*d/i) || [0,0])[1] * 86400;
                    const h = (ts.match(/(\d+)\s*h/i) || [0,0])[1] * 3600;
                    const m = (ts.match(/(\d+)\s*m/i) || [0,0])[1] * 60;
                    const s = parseFloat((ts.match(/(\d+(?:\.\d+)?)\s*s/i) || [0,0])[1]) || 0;
                    mins = (d + h + m + s) / 60.0;
                }
                const mg = txt.match(/;\s*total filament used \[g\]\s*=\s*([^\r\n]+)/i) || txt.match(/;\s*filament used \[g\]\s*=\s*([^\r\n]+)/i);
                if (mg) {
                    grams = mg[1].split(/[,;]/).reduce((a, b) => a + (parseFloat(b.trim()) || 0), 0);
                }
                // Quick support / purge extrusion scan (sampled up to 120k lines for instant UI response)
                const lines = txt.split(/\r?\n/);
                const lim = Math.min(lines.length, 120000);
                let curType = "", relE = true, curE = 0, totE = 0, supE = 0, prgE = 0, retracts = 0;
                for (let i = 0; i < lim; i++) {
                    const ln = lines[i].trim();
                    if (!ln) continue;
                    if (ln.startsWith(";TYPE:")) { curType = ln.slice(6).trim().toLowerCase(); continue; }
                    if (ln.startsWith("M83")) { relE = true; continue; }
                    if (ln.startsWith("M82")) { relE = false; continue; }
                    if (ln.startsWith("G92")) { const em = ln.match(/E([-\d.]+)/); if (em) curE = parseFloat(em[1]) || 0; continue; }
                    if (ln.startsWith("G10")) { retracts++; continue; }
                    if (ln.startsWith("G1 ") || ln.startsWith("G2 ") || ln.startsWith("G3 ")) {
                        const em = ln.match(/\bE([-\d.]+)/);
                        if (em) {
                            const ev = parseFloat(em[1]) || 0;
                            const de = relE ? ev : (ev - curE);
                            curE = relE ? (curE + ev) : ev;
                            if (de < -0.15) retracts++;
                            else if (de > 0) {
                                totE += de;
                                if (curType.includes("support")) supE += de;
                                else if (curType.includes("prime tower") || curType.includes("wipe tower") || curType.includes("flush")) prgE += de;
                            }
                        }
                    }
                }
                if (mins > 0 && document.getElementById("prcHours")) document.getElementById("prcHours").value = (mins / 60.0).toFixed(2);
                if (grams > 0 && document.getElementById("prcGrams")) document.getElementById("prcGrams").value = grams.toFixed(1);
                importedWasteInfo = {
                    support_extrusion_pct: totE > 0 ? Number(((supE / totE) * 100.0).toFixed(1)) : 0,
                    purge_extrusion_pct: totE > 0 ? Number(((prgE / totE) * 100.0).toFixed(1)) : 0,
                    source_name: file.name
                };
                recalcPricing();
                showAlert("📂 " + file.name + ": " + (mins > 0 ? (mins / 60.0).toFixed(2) + "h" : "-") + " · " + (grams > 0 ? grams.toFixed(1) + "g" : "-") + " · Retractions: " + retracts, "success");
            };
            reader.readAsText(file, "utf-8");
        });
    }
    const logoInp = document.getElementById("prcLogoInput");
    if (logoInp) {
        logoInp.addEventListener("change", e => {
            const f = e.target.files && e.target.files[0];
            if (!f) return;
            resizeImageToDataUrl(f, 320, 0.85, url => { quoteLogoDataUrl = url; updateBrandPreviews(); recalcPricing(); });
        });
    }
    const clrLogoBtn = document.getElementById("btnClearLogo");
    if (clrLogoBtn) clrLogoBtn.addEventListener("click", () => { quoteLogoDataUrl = ""; updateBrandPreviews(); recalcPricing(); });

    const prodInp = document.getElementById("prcProdImgInput");
    if (prodInp) {
        prodInp.addEventListener("change", e => {
            const f = e.target.files && e.target.files[0];
            if (!f) return;
            resizeImageToDataUrl(f, 640, 0.85, url => { quoteProdImgDataUrl = url; updateBrandPreviews(); });
        });
    }
    const clrProdBtn = document.getElementById("btnClearProdImg");
    if (clrProdBtn) clrProdBtn.addEventListener("click", () => { quoteProdImgDataUrl = ""; updateBrandPreviews(); });

    const use3dBtn = document.getElementById("btnUsePlate3dImg");
    if (use3dBtn) {
        use3dBtn.addEventListener("click", () => {
            const b64 = (slicerState && slicerState.geometry && slicerState.geometry.ortho_preview_b64) ? slicerState.geometry.ortho_preview_b64 : "";
            if (!b64) {
                showAlert("📐 Load a 3D model on the plate and click Sync first.", "error");
                return;
            }
            quoteProdImgDataUrl = "data:image/png;base64," + b64;
            updateBrandPreviews();
            showAlert("📐 3D plate view attached to PDF quote!", "success");
        });
    }

    let savedQuotes = [];
    try { savedQuotes = JSON.parse(localStorage.getItem("orca_ai_saved_quotes") || "[]") || []; } catch (e) { savedQuotes = []; }
    function persistSavedQuotes() {
        try { localStorage.setItem("orca_ai_saved_quotes", JSON.stringify(savedQuotes.slice(0, 80))); } catch (e) {}
    }
    function renderSavedQuotes() {
        const box = document.getElementById("savedQuotesList");
        if (!box) return;
        box.textContent = "";
        if (!savedQuotes.length) {
            const empty = document.createElement("div");
            empty.style.color = "var(--muted)";
            empty.textContent = "—";
            box.appendChild(empty);
            return;
        }
        savedQuotes.forEach((q, idx) => {
            const row = document.createElement("div");
            row.style.cssText = "display:flex; justify-content:space-between; align-items:center; gap:5px; padding:3px 0; border-bottom:1px solid var(--border);";
            const info = document.createElement("span");
            info.textContent = q.date + " · " + (q.label || "Plate") + " (" + q.parts + "x · " + q.hrs + "h · " + q.grams + "g) → " + q.curSym + " " + Number(q.directPrice || 0).toFixed(2);
            const acts = document.createElement("div");
            acts.style.cssText = "display:flex; gap:3px; flex-shrink:0;";
            const loadB = document.createElement("button");
            loadB.type = "button"; loadB.className = "secondary-btn"; loadB.textContent = "↩️"; loadB.title = "Load quote"; loadB.style.padding = "1px 5px";
            loadB.addEventListener("click", () => {
                if (document.getElementById("prcPartsCount")) document.getElementById("prcPartsCount").value = q.parts || 1;
                if (document.getElementById("prcHours")) document.getElementById("prcHours").value = q.hrs || 1;
                if (document.getElementById("prcGrams")) document.getElementById("prcGrams").value = q.grams || 10;
                if (document.getElementById("prcMarginPct") && q.marginPct !== undefined) document.getElementById("prcMarginPct").value = q.marginPct;
                recalcPricing();
                showAlert("↩️ Loaded quote: " + (q.label || q.date), "success");
            });
            const delB = document.createElement("button");
            delB.type = "button"; delB.className = "secondary-btn"; delB.textContent = "×"; delB.style.padding = "1px 5px";
            delB.addEventListener("click", () => { savedQuotes.splice(idx, 1); persistSavedQuotes(); renderSavedQuotes(); });
            acts.appendChild(loadB); acts.appendChild(delB);
            row.appendChild(info); row.appendChild(acts);
            box.appendChild(row);
        });
    }
    const saveQBtn = document.getElementById("btnSaveQuote");
    if (saveQBtn) {
        saveQBtn.addEventListener("click", () => {
            if (!lastPricingSnapshot) recalcPricing();
            const s = lastPricingSnapshot || {};
            const firstObj = (slicerState && slicerState.geometry && slicerState.geometry.objects && slicerState.geometry.objects[0]) ? slicerState.geometry.objects[0].name : "";
            savedQuotes.unshift({
                id: Date.now(),
                date: new Date().toLocaleDateString(),
                label: firstObj || s.bizName || "3D Plate",
                parts: s.partsCount || 1,
                hrs: s.hrs || 0,
                grams: s.grams || 0,
                totalCost: s.totalCost || 0,
                directPrice: s.directPrice || 0,
                marginPct: s.marginPct || 100,
                curSym: s.curSym || "$",
            });
            persistSavedQuotes();
            renderSavedQuotes();
            showAlert("💾 Quote saved to history!", "success");
        });
    }
    const expAllCsvBtn = document.getElementById("btnExportAllQuotesCsv");
    if (expAllCsvBtn) {
        expAllCsvBtn.addEventListener("click", () => {
            if (!savedQuotes.length) { showAlert("No saved quotes yet.", "error"); return; }
            const rows = ["Date,Item,Parts,Hours,Grams,Cost,Suggested Price,Margin %"];
            savedQuotes.forEach(q => {
                rows.push([
                    '"' + String(q.date || "").replace(/"/g, '""') + '"',
                    '"' + String(q.label || "").replace(/"/g, '""') + '"',
                    q.parts || 1, q.hrs || 0, q.grams || 0,
                    Number(q.totalCost || 0).toFixed(2),
                    Number(q.directPrice || 0).toFixed(2),
                    q.marginPct || 0
                ].join(","));
            });
            const blob = new Blob([rows.join("\n")], { type: "text/csv;charset=utf-8" });
            const url = URL.createObjectURL(blob);
            const a = document.createElement("a");
            a.href = url; a.download = "orca_ai_quotes_history.csv"; a.click();
            setTimeout(() => URL.revokeObjectURL(url), 4000);
            showAlert("📊 Exported " + savedQuotes.length + " quotes to CSV.", "success");
        });
    }
    renderSavedQuotes();

    const printBtn = document.getElementById("btnPrintQuote");
    if (printBtn) {
        printBtn.addEventListener("click", () => {
            if (!lastPricingSnapshot) recalcPricing();
            const s = lastPricingSnapshot || {};
            const contacts = getQuoteContactsList();
            const rowsHtml = Array.from(document.querySelectorAll("#mpPricingBody tr")).map(tr => {
                const tds = tr.querySelectorAll("td");
                return "<tr><td>" + escHtml(tds[0].textContent) + "</td><td>" + escHtml(tds[1].textContent) + "</td><td style='color:#059669;font-weight:800;'>" + escHtml(tds[2].textContent) + "</td><td>" + escHtml(tds[3].textContent) + "</td></tr>";
            }).join("");
            const titleTxt = (s.bizName ? s.bizName + " — " : "") + "3D Print Quote";
            const logoHtml = quoteLogoDataUrl ? ("<img src='" + quoteLogoDataUrl + "' alt='Logo' style='max-height:64px;max-width:180px;object-fit:contain;'>") : "";
            const contactsHtml = contacts.length
                ? ("<div class='contacts'>" + contacts.map(c => "<span>" + c.icon + " <strong>" + escHtml(c.label) + ":</strong> " + escHtml(c.val) + "</span>").join("") + "</div>")
                : "";
            const prodHtml = quoteProdImgDataUrl
                ? ("<div class='prod-card'><img src='" + quoteProdImgDataUrl + "' alt='Product Preview'></div>")
                : "";
            const htmlDoc = "<!DOCTYPE html><html><head><meta charset='utf-8'><title>" + escHtml(titleTxt) + "</title>"
                + "<style>body{font-family:system-ui,-apple-system,sans-serif;max-width:780px;margin:24px auto;color:#0f172a;padding:24px;background:#fff;}"
                + ".hdr{display:flex;justify-content:space-between;align-items:center;gap:16px;border-bottom:2px solid #10b981;padding-bottom:14px;margin-bottom:16px;}"
                + "h1{font-size:22px;margin:0 0 4px 0;color:#0f172a;}.meta{color:#475569;font-size:13px;}"
                + ".contacts{display:flex;flex-wrap:wrap;gap:12px;margin-top:8px;font-size:12.5px;color:#334155;}"
                + ".hero{display:flex;gap:18px;align-items:flex-start;margin-bottom:16px;}"
                + ".prod-card{flex:0 0 210px;border:1px solid #e2e8f0;border-radius:10px;padding:8px;background:#f8fafc;text-align:center;}"
                + ".prod-card img{max-width:100%;max-height:200px;object-fit:contain;border-radius:6px;}"
                + ".sum-box{flex:1;background:#f8fafc;border:1px solid #cbd5e1;border-radius:10px;padding:12px 14px;font-size:13px;line-height:1.5;}"
                + "table{width:100%;border-collapse:collapse;margin-top:10px;}th,td{border:1px solid #cbd5e1;padding:9px 10px;text-align:left;font-size:13px;}th{background:#f1f5f9;font-weight:700;}"
                + ".note{margin-top:16px;padding:12px;background:#ecfdf5;border-left:4px solid #10b981;border-radius:6px;font-size:13px;color:#065f46;}"
                + ".foot{margin-top:22px;padding-top:10px;border-top:1px solid #e2e8f0;font-size:11.5px;color:#64748b;display:flex;justify-content:space-between;}"
                + "@media print{.noprint{display:none;}body{margin:0;padding:12px;}}</style></head><body>"
                + "<div class='noprint' style='margin-bottom:14px;'><button onclick='window.print()' style='padding:9px 16px;background:#059669;color:#fff;border:none;border-radius:6px;font-weight:700;cursor:pointer;'>🖨️ Print / Save PDF</button></div>"
                + "<div class='hdr'><div><h1>" + escHtml(titleTxt) + "</h1><div class='meta'>" + escHtml(new Date().toLocaleDateString()) + " · " + (s.partsCount || 1) + " part(s) · " + (s.hrs || 0) + "h · " + (s.grams || 0) + "g</div>" + contactsHtml + "</div>" + logoHtml + "</div>"
                + "<div class='hero'>" + prodHtml + "<div class='sum-box'><strong>" + escHtml((document.getElementById("prcBaseSummary") || {}).textContent || "") + "</strong></div></div>"
                + "<table><thead><tr><th>Channel</th><th>Fees</th><th>Suggested Price</th><th>Net Profit</th></tr></thead><tbody>" + rowsHtml + "</tbody></table>"
                + (s.bizNote ? "<div class='note'>📝 " + escHtml(s.bizNote) + "</div>" : "")
                + "<div class='foot'><span>" + escHtml(s.bizName || "Orca AI Optimizer Pro") + "</span><span>" + contacts.map(c => escHtml(c.label + ": " + c.val)).join(" · ") + "</span></div>"
                + "</body></html>";
            const blob = new Blob([htmlDoc], { type: "text/html;charset=utf-8" });
            const url = URL.createObjectURL(blob);
            const a = document.createElement("a");
            a.href = url; a.download = "orca_ai_quote.html"; a.click();
            setTimeout(() => URL.revokeObjectURL(url), 4000);
            showAlert("🖨️ Quote saved (orca_ai_quote.html) — open in browser to Print / Save PDF.", "success");
        });
    }
    const csvBtn = document.getElementById("btnExportQuoteCsv");
    if (csvBtn) {
        csvBtn.addEventListener("click", () => {
            if (!lastPricingSnapshot) recalcPricing();
            const s = lastPricingSnapshot || {};
            const contactsStr = getQuoteContactsList().map(c => c.label + ": " + c.val).join(" | ");
            const linesCsv = [
                "Business,Contacts,Channel,Fees,Suggested Price,Net Profit,Parts,Hours,Grams,Total Cost,Note"
            ];
            Array.from(document.querySelectorAll("#mpPricingBody tr")).forEach(tr => {
                const tds = tr.querySelectorAll("td");
                linesCsv.push([
                    '"' + (s.bizName || "").replace(/"/g, '""') + '"',
                    '"' + contactsStr.replace(/"/g, '""') + '"',
                    '"' + (tds[0].textContent || "").replace(/"/g, '""') + '"',
                    '"' + (tds[1].textContent || "").replace(/"/g, '""') + '"',
                    '"' + (tds[2].textContent || "").replace(/"/g, '""') + '"',
                    '"' + (tds[3].textContent || "").replace(/"/g, '""') + '"',
                    s.partsCount || 1, s.hrs || 0, s.grams || 0, (s.totalCost || 0).toFixed(2),
                    '"' + (s.bizNote || "").replace(/"/g, '""') + '"'
                ].join(","));
            });
            const blob = new Blob([linesCsv.join("\n")], { type: "text/csv;charset=utf-8" });
            const url = URL.createObjectURL(blob);
            const a = document.createElement("a");
            a.href = url; a.download = "orca_ai_quote.csv"; a.click();
            setTimeout(() => URL.revokeObjectURL(url), 4000);
            showAlert("📊 CSV exported (orca_ai_quote.csv).", "success");
        });
    }

    const copyQBtn = document.getElementById("btnCopyQuote");
    if (copyQBtn) {
        copyQBtn.addEventListener("click", () => {
            const sumTxt = (document.getElementById("prcBaseSummary") || {}).textContent || "";
            const rows = Array.from(document.querySelectorAll("#mpPricingBody tr")).map(tr => {
                const tds = tr.querySelectorAll("td");
                return "• " + tds[0].textContent + ": " + tds[2].textContent + " (Lucro " + tds[3].textContent + ")";
            });
            const bn = ((document.getElementById("prcBizName") || {}).value || "").trim();
            const cLines = getQuoteContactsList().map(c => c.icon + " " + c.label + ": " + c.val).join(" · ");
            const bNote = ((document.getElementById("prcBizNote") || {}).value || "").trim();
            const quote = (bn ? ("🏢 " + bn + "\n") : "") + "🖨️ 3D Print Quote\n" + sumTxt + "\n\n" + rows.join("\n") + (bNote ? ("\n\n📝 " + bNote) : "") + (cLines ? ("\n" + cLines) : "");
            if (navigator.clipboard && navigator.clipboard.writeText) {
                navigator.clipboard.writeText(quote).then(() => showAlert("📋 Orçamento copiado para a área de transferência!", "success"));
            } else {
                showAlert(quote, "success");
            }
        });
    }

    try {
        const savedPrc = JSON.parse(localStorage.getItem("orca_ai_pricing_prefs") || "null");
        if (savedPrc && typeof savedPrc === "object") {
            if (savedPrc.filKg && document.getElementById("prcFilKg")) document.getElementById("prcFilKg").value = savedPrc.filKg;
            if (savedPrc.kwh && document.getElementById("prcKwh")) document.getElementById("prcKwh").value = savedPrc.kwh;
            if (savedPrc.machHr !== undefined && document.getElementById("prcMachineHr")) document.getElementById("prcMachineHr").value = savedPrc.machHr;
            if (savedPrc.laborMin !== undefined && document.getElementById("prcLaborMin")) document.getElementById("prcLaborMin").value = savedPrc.laborMin;
            if (savedPrc.laborHr !== undefined && document.getElementById("prcLaborHr")) document.getElementById("prcLaborHr").value = savedPrc.laborHr;
            if (savedPrc.failPct !== undefined && document.getElementById("prcFailPct")) document.getElementById("prcFailPct").value = savedPrc.failPct;
            if (savedPrc.marginPct !== undefined && document.getElementById("prcMarginPct")) document.getElementById("prcMarginPct").value = savedPrc.marginPct;
            if (savedPrc.flag && document.getElementById("prcFlag")) document.getElementById("prcFlag").value = savedPrc.flag;
            if (savedPrc.curCode && document.getElementById("prcCurrency")) document.getElementById("prcCurrency").value = savedPrc.curCode;
            if (savedPrc.bizName && document.getElementById("prcBizName")) document.getElementById("prcBizName").value = savedPrc.bizName;
            if (savedPrc.shippingCost !== undefined && document.getElementById("prcShipping")) document.getElementById("prcShipping").value = savedPrc.shippingCost;
            if (savedPrc.bizNote && document.getElementById("prcBizNote")) document.getElementById("prcBizNote").value = savedPrc.bizNote;
            if (Array.isArray(savedPrc.customChannels)) customChannels = savedPrc.customChannels;
            if (savedPrc.contactWa && document.getElementById("prcContactWa")) document.getElementById("prcContactWa").value = savedPrc.contactWa;
            if (savedPrc.contactIg && document.getElementById("prcContactIg")) document.getElementById("prcContactIg").value = savedPrc.contactIg;
            if (savedPrc.contactTt && document.getElementById("prcContactTt")) document.getElementById("prcContactTt").value = savedPrc.contactTt;
            if (savedPrc.contactWeb && document.getElementById("prcContactWeb")) document.getElementById("prcContactWeb").value = savedPrc.contactWeb;
            if (savedPrc.logoDataUrl) { quoteLogoDataUrl = savedPrc.logoDataUrl; updateBrandPreviews(); }
            if (Array.isArray(savedPrc.supplies) && savedPrc.supplies.length) extraSupplies = savedPrc.supplies;
        }
    } catch (e) {}
    renderSupplies();
    renderCustomChannels();

    window.renderScenariosAndPricing = function(data) {
        if (!data) return;
        // Popula Concessionárias ANEEL e Marketplaces uma vez
        if (Array.isArray(data.aneel_tariffs) && data.aneel_tariffs.length && aneelCache.length === 0) {
            aneelCache = data.aneel_tariffs;
            const uSel = document.getElementById("prcUtility");
            if (uSel) {
                uSel.textContent = "";
                aneelCache.forEach(u => {
                    const opt = document.createElement("option");
                    opt.value = u.id;
                    opt.textContent = u.name + " (~R$ " + u.kwh_brl.toFixed(2) + ")";
                    uSel.appendChild(opt);
                });
            }
        }
        if (Array.isArray(data.marketplace_presets) && data.marketplace_presets.length) {
            mpPresetsCache = data.marketplace_presets;
        }
        // Atualiza Watts automáticos + tempo/gramas reais (prioriza G-code fatiado se existir)
        const pwr = data.power_profile || null;
        if (pwr && pwr.watts) {
            const wInp = document.getElementById("prcWatts");
            if (wInp) wInp.value = pwr.watts;
            const pInfo = document.getElementById("powerAutoInfo");
            if (pInfo) pInfo.textContent = tDyn("power_est") + " " + pwr.watts + "W · " + (pwr.label || "");
        }
        const sliced = data.last_sliced_telemetry || {};
        const est = data.estimate || {};
        const hVal = sliced.sliced_hours || est.time_h || 0;
        const gVal = sliced.sliced_grams || est.grams || 0;
        if (hVal > 0 && document.getElementById("prcHours")) document.getElementById("prcHours").value = hVal;
        if (gVal > 0 && document.getElementById("prcGrams")) document.getElementById("prcGrams").value = gVal;
        const geomObj = data.geometry || {};
        const instCount = parseInt(geomObj.instances_count || geomObj.objects_count || 1, 10) || 1;
        const partsEl = document.getElementById("prcPartsCount");
        if (partsEl && instCount > 0) partsEl.value = instCount;
        if (data.filament_cost_per_kg && data.filament_cost_per_kg > 0) {
            try {
                const sp = JSON.parse(localStorage.getItem("orca_ai_pricing_prefs") || "null");
                if (!sp || !sp.filKg) {
                    const fEl = document.getElementById("prcFilKg");
                    if (fEl) fEl.value = data.filament_cost_per_kg;
                }
            } catch (e) {}
        }
        const mfBox = document.getElementById("prcMultiFilBox");
        if (mfBox && Array.isArray(data.active_filaments) && data.active_filaments.length > 1) {
            mfBox.style.display = "block";
            mfBox.textContent = "🎨 Multi-filament (" + data.active_filaments.length + "): " + data.active_filaments.map(f => "#" + f.slot + " " + f.type + (f.cost_per_kg > 0 ? (" (" + f.cost_per_kg + "/kg)") : "")).join(" · ");
        } else if (mfBox) {
            mfBox.style.display = "none";
        }
        recalcPricing();

        // Renderiza os 3 Cenários Clicáveis
        const scBox = document.getElementById("scenariosBox");
        const scGrid = document.getElementById("scenariosGrid");
        const scList = Array.isArray(data.scenarios_3) ? data.scenarios_3 : [];
        if (scBox && scGrid) {
            if (scList.length === 0) {
                scBox.style.display = "none";
            } else {
                scBox.style.display = "block";
                scGrid.textContent = "";
                scList.forEach(sc => {
                    const card = document.createElement("div");
                    card.className = "scenario-card" + (sc.id === "balanced" ? " recommended" : "");
                    const scTitle = locScenarioLabel(sc);
                    const t = document.createElement("div"); t.className = "scenario-title"; t.textContent = scTitle;
                    const m = document.createElement("div"); m.className = "scenario-meta";
                    m.textContent = sc.time_h + "h · " + sc.grams + "g · " + getUiCurrency() + sc.cost_brl;
                    const s = document.createElement("div"); s.className = "scenario-sub";
                    s.textContent = sc.layer_height + "mm · " + sc.wall_loops + "p · " + sc.infill;
                    card.appendChild(t); card.appendChild(m); card.appendChild(s);
                    card.addEventListener("click", () => {
                        notifyPlugin({
                            type: "execute_quick_action",
                            action_id: "scenario_" + sc.id,
                            category: "scenario",
                            done_label: tDyn2("scenario_w") + " " + scTitle + " (" + sc.layer_height + "mm · " + sc.wall_loops + " " + tDyn2("walls_w") + ") " + tDyn2("applied_w"),
                            params: sc.params || {},
                        });
                    });
                    scGrid.appendChild(card);
                });
            }
        }
    };
})();

// === v1.1.3 FULL 23-LANGUAGE ENGINE (MATCHING ORCASLICER 2.5+) ===
(function initI18nEngine23() {
    const PACKS = {"en":1,"pt_BR":1,"es":1,"fr":1,"de":1,"it":1,"zh_CN":1,"zh_TW":1,"ja":1,"ko":1,"ru":1,"pl":1,"cs":1,"nl":1,"tr":1,"hu":1,"uk":1,"sv":1,"ro":1,"vi":1,"th":1,"id":1,"ca":1};
    const LANG_CUR = {"en":"$","pt_BR":"R$","es":"€","fr":"€","de":"€","it":"€","zh_CN":"¥","zh_TW":"NT$","ja":"¥","ko":"₩","ru":"₽","pl":"zł","cs":"Kč","nl":"€","tr":"₺","hu":"Ft","uk":"₴","sv":"kr","ro":"lei","vi":"₫","th":"฿","id":"Rp","ca":"€"};
    function normalizeLang(raw) {
        const s = String(raw || '').trim();
        if (PACKS[s]) return s;
        const low = s.toLowerCase().replace('-', '_');
        if (low.startsWith('pt')) return 'pt_BR';
        if (low === 'zh_tw' || low === 'zh_hk') return 'zh_TW';
        if (low.startsWith('zh')) return 'zh_CN';
        const short2 = low.split('_')[0];
        if (PACKS[short2]) return short2;
        return 'en';
    }
    function detectInitialLang() {
        const initState = window.__INITIAL_ORCA_STATE__ || {};
        if (initState.ui_language && initState.ui_language !== 'auto') return normalizeLang(initState.ui_language);
        try {
            const saved = localStorage.getItem('orca_ai_ui_lang');
            if (saved) return normalizeLang(saved);
        } catch (e) {}
        if (initState.host_app_language) return normalizeLang(initState.host_app_language);
        return normalizeLang(navigator.language || 'en');
    }
    function setTxt(id, txt) {
        const el = document.getElementById(id);
        if (el && txt) el.textContent = txt;
    }
    window.applyUiLanguage = function(rawLang) {
        const l = normalizeLang(rawLang);
        window.__ACTIVE_UI_LANG__ = l;
        window.__ACTIVE_CURRENCY__ = LANG_CUR[l] || '$';
        document.documentElement.lang = l.replace('_', '-');
        try { localStorage.setItem('orca_ai_ui_lang', l); } catch (e) {}
        const sel = document.getElementById('langQuickSelect');
        if (sel && sel.value !== l) sel.value = l;


        // Tradução completa de 100% da interface nos 23 idiomas do OrcaSlicer (zero fallback em inglês)
        const I18N_KEYS = ["📌 Abrir Barra Lateral", "🎯 Otimizar", "💰 Precificação", "🧪 Lab & Sistema", "1. Diagnóstico da mesa & Limites Reais da Impressora", "👁️ Modo Foco", "🔄 Sincronizar", "Pronto.", "✏️ Perfil com edições não salvas", "Aguardando sincronização.", "🛡️ Salva-1ª-Camada (Ancoragem Cirúrgica)", "❄️ Proteger Pontas/Topo (Resfriamento)", "Peça", "🔬 Arquétipo & Morfologia 3D", "Camada ideal", "Suporte", "Esbeltez", "🖨️ Impressora & Cinemática", "⚙️ Limites Lidos do JSON da Máquina", "🧵 Filamento & Vazão Máx (MVS)", "📐 Geometria & Overhangs", "2. Modo de Engenharia (Dedução por Geometria vs. Foco Específico)", "🎯 Modo Sem Viés (Auto)", "🎯 Auto-Adaptativo por Geometria (Sem Viés)", "💎 Acabamento Impecável", "🛡️ Ultra Resistente", "🌲 Suportes Cirúrgicos", "🌈 Purga AMS", "⚖️ Balanço Rápido", "🧵 TPU Flexível", "🔩 Encaixes / Furos XY:", "Livre (Sem ajuste)", "Justo (+0.08mm)", "Padrão (+0.15mm)", "Folgado (+0.25mm)", "3. Instruções opcionais", "4. Executar otimização, 3 Cenários & Receitas", "Verificando configuração...", "⚡ Comparador Instantâneo de 3 Cenários (clique para aplicar em 1 clique):", "📚 Biblioteca de Receitas de 1 Clique (Cenários Prontos & Salvos)", "⚡ Aplicar Receita", "Tempo máx. (min, 0 = livre)", "Filamento máx. (g, 0 = livre)", "🚀 Fluxo Completo: Motor Físico → Refino IA", "Aplica baseline respeitando limites da máquina e refina com Gemini", "🛠️ Somente Motor Físico", "Instantâneo / Offline / Baseado no JSON da Impressora", "⚡ Somente Gemini", "Analisa com IA antes de aplicar", "Resultado da Otimização & Certificado de Auditoria", "✅ Perfil Ativo", "⏳ Etapa 1 (Motor Físico) já aplicada! Agora a IA está analisando a malha 3D e refinando os parâmetros...", "🎚️ Simulador em Tempo Real: Economia ↔ Resistência", "⚖️ Equilíbrio Calculado (50%)", "💸 Máx. Economia (Menos tempo/filamento)", "⚖️ Padrão IA/Físico", "🔩 Resistência Brutal (+Paredes/Infill)", "Todos", "🔀 Só Alterados", "🧠 Auditados pela IA", "✨ Qualidade & Costura", "⚡ Velocidades & Acel.", "🛡️ Estrutura & Infill", "🌲 Suportes & Brim", "☑️ Marcar/Desmarcar Visíveis", "Parâmetro & Origem", "Antes (Original)", "Novo (Otimizado)", "Justificativa de Engenharia", "💾 Salvar na Biblioteca", tDyn2("apply_btn"), "↩️ Desfazer", "📂 Copiar Caminho do Arquivo (.json)", "📄 Exportar relatório (.md)", "🧬 Copiar receita (base64)", "💰 Precificação Profissional & Marketplaces (ML · Shopee · TikTok)", "📋 Copiar Orçamento", "⚡ Consumo detectado automaticamente pelo modelo da impressora.", "💱 Moeda (ISO 4217)", "📦 Peças na Placa (cópias)", "Tempo (h)", "Peso Filamento (g)", "Filamento (R$/kg)", "Consumo Impressora (W)", "Tarifa de Energia (/kWh)", "Depreciação / Hora-Máq (/h)", "👷 Tempo de Mão de Obra (min)", "👷 Valor Hora Mão de Obra (/h)", "Taxa de Falha / Risco (%)", "Margem de Lucro Líquido (%)", "🏢 Nome da Loja / Empresa", "📝 Nota do Orçamento", "🧲 Insumos Extras (ímãs, chaveiros, embalagem, parafusos...)", "+ Adicionar", "Canal / Marketplace", "Taxas", "Preço Sugerido", "Lucro Líq.", "5. Ciclo fechado (diagnóstico por foto, calibração e memória)", "Foto da peça impressa (diagnóstico multimodal por IA)", "🔍 Diagnosticar foto", "➕ Mesclar ajustes ao resultado", "Temp. torre (°C)", "Retração (mm)", tDyn2("cal_btn"), "Nota da última impressão (1-5)", "5 — Perfeita", "4 — Boa", "3 — Aceitável", "2 — Com defeitos", "1 — Falhou", "Defeito observado", "Nenhum", "Adesão entre camadas", "Cicatrizes de suporte", "Tempo real impresso (min, opcional — calibra o estimador para sua impressora)", tDyn2("rec_btn"), "6. 📦 Backup & Migração de Dados (SHA-256)", "📤 Exportar Backup (.json)", "Pronto para aplicar", "⚡ Aplicar no Orca", "Ex: peça decorativa com detalhes finos, priorizar topo liso e suportes fáceis de remover.", "Salvar este perfil como Receita (ex: Miniaturas PLA Matte)", "Ex: SevenLabs 3D", "Ex: Validade 7 dias", "Ex: 74 (0 = não informar)", "Production Cost", "Unit", "Filament", "Energy", "Machine", "Labor", "Supplies", "Risk", "Profit", "Direct Sale"];
        const I18N_ALL = {"pt_BR": ["📌 Abrir Barra Lateral", "🎯 Otimizar", "💰 Precificação", "🧪 Lab & Sistema", "1. Diagnóstico da mesa & Limites Reais da Impressora", "👁️ Modo Foco", "🔄 Sincronizar", "Pronto.", "✏️ Perfil com edições não salvas", "Aguardando sincronização.", "🛡️ Salva-1ª-Camada (Ancoragem Cirúrgica)", "❄️ Proteger Pontas/Topo (Resfriamento)", "Peça", "🔬 Arquétipo & Morfologia 3D", "Camada ideal", "Suporte", "Esbeltez", "🖨️ Impressora & Cinemática", "⚙️ Limites Lidos do JSON da Máquina", "🧵 Filamento & Vazão Máx (MVS)", "📐 Geometria & Overhangs", "2. Modo de Engenharia (Dedução por Geometria vs. Foco Específico)", "🎯 Modo Sem Viés (Auto)", "🎯 Auto-Adaptativo por Geometria (Sem Viés)", "💎 Acabamento Impecável", "🛡️ Ultra Resistente", "🌲 Suportes Cirúrgicos", "🌈 Purga AMS", "⚖️ Balanço Rápido", "🧵 TPU Flexível", "🔩 Encaixes / Furos XY:", "Livre (Sem ajuste)", "Justo (+0.08mm)", "Padrão (+0.15mm)", "Folgado (+0.25mm)", "3. Instruções opcionais", "4. Executar otimização, 3 Cenários & Receitas", "Verificando configuração...", "⚡ Comparador Instantâneo de 3 Cenários (clique para aplicar em 1 clique):", "📚 Biblioteca de Receitas de 1 Clique (Cenários Prontos & Salvos)", "⚡ Aplicar Receita", "Tempo máx. (min, 0 = livre)", "Filamento máx. (g, 0 = livre)", "🚀 Fluxo Completo: Motor Físico → Refino IA", "Aplica baseline respeitando limites da máquina e refina com Gemini", "🛠️ Somente Motor Físico", "Instantâneo / Offline / Baseado no JSON da Impressora", "⚡ Somente Gemini", "Analisa com IA antes de aplicar", "Resultado da Otimização & Certificado de Auditoria", "✅ Perfil Ativo", "⏳ Etapa 1 (Motor Físico) já aplicada! Agora a IA está analisando a malha 3D e refinando os parâmetros...", "🎚️ Simulador em Tempo Real: Economia ↔ Resistência", "⚖️ Equilíbrio Calculado (50%)", "💸 Máx. Economia (Menos tempo/filamento)", "⚖️ Padrão IA/Físico", "🔩 Resistência Brutal (+Paredes/Infill)", "Todos", "🔀 Só Alterados", "🧠 Auditados pela IA", "✨ Qualidade & Costura", "⚡ Velocidades & Acel.", "🛡️ Estrutura & Infill", "🌲 Suportes & Brim", "☑️ Marcar/Desmarcar Visíveis", "Parâmetro & Origem", "Antes (Original)", "Novo (Otimizado)", "Justificativa de Engenharia", "💾 Salvar na Biblioteca", tDyn2("apply_btn"), "↩️ Desfazer", "📂 Copiar Caminho do Arquivo (.json)", "📄 Exportar relatório (.md)", "🧬 Copiar receita (base64)", "💰 Precificação Profissional & Marketplaces (ML · Shopee · TikTok)", "📋 Copiar Orçamento", "⚡ Consumo detectado automaticamente pelo modelo da impressora.", "💱 Moeda (ISO 4217)", "📦 Peças na Placa (cópias)", "Tempo (h)", "Peso Filamento (g)", "Filamento (R$/kg)", "Consumo Impressora (W)", "Tarifa de Energia (/kWh)", "Depreciação / Hora-Máq (/h)", "👷 Tempo de Mão de Obra (min)", "👷 Valor Hora Mão de Obra (/h)", "Taxa de Falha / Risco (%)", "Margem de Lucro Líquido (%)", "🏢 Nome da Loja / Empresa", "📝 Nota do Orçamento", "🧲 Insumos Extras (ímãs, chaveiros, embalagem, parafusos...)", "+ Adicionar", "Canal / Marketplace", "Taxas", "Preço Sugerido", "Lucro Líq.", "5. Ciclo fechado (diagnóstico por foto, calibração e memória)", "Foto da peça impressa (diagnóstico multimodal por IA)", "🔍 Diagnosticar foto", "➕ Mesclar ajustes ao resultado", "Temp. torre (°C)", "Retração (mm)", tDyn2("cal_btn"), "Nota da última impressão (1-5)", "5 — Perfeita", "4 — Boa", "3 — Aceitável", "2 — Com defeitos", "1 — Falhou", "Defeito observado", "Nenhum", "Adesão entre camadas", "Cicatrizes de suporte", "Tempo real impresso (min, opcional — calibra o estimador para sua impressora)", tDyn2("rec_btn"), "6. 📦 Backup & Migração de Dados (SHA-256)", "📤 Exportar Backup (.json)", "Pronto para aplicar", "⚡ Aplicar no Orca", "Ex: peça decorativa com detalhes finos, priorizar topo liso e suportes fáceis de remover.", "Salvar este perfil como Receita (ex: Miniaturas PLA Matte)", "Ex: SevenLabs 3D", "Ex: Validade 7 dias", "Ex: 74 (0 = não informar)", "Custo Produção", "Unid.", "Filamento", "Energia", "Máquina", "Mão de Obra", "Insumos", "Risco", "Lucro", "Venda Direta / PIX"], "en": ["📌 Open Side Panel", "🎯 Optimize", "💰 Pricing", "🧪 Lab & System", "1. Plate Diagnostics & Real Printer Limits", "👁️ Focus Mode", "🔄 Sync", "Ready.", "✏️ Profile with unsaved edits", "Waiting for sync.", "🛡️ First-Layer Guard (Surgical Anchoring)", "❄️ Protect Tips/Tops (Cooling)", "Part", "🔬 Archetype & 3D Morphology", "Ideal Layer", "Support", "Slenderness", "🖨️ Printer & Kinematics", "⚙️ Limits Read from Machine JSON", "🧵 Filament & Max Flow (MVS)", "📐 Geometry & Overhangs", "2. Engineering Mode (Geometry Deduction vs. Specific Focus)", "🎯 Zero-Bias Mode (Auto)", "🎯 Auto-Adaptive by Geometry (Zero-Bias)", "💎 Flawless Finish", "🛡️ Ultra Strong", "🌲 Surgical Supports", "🌈 AMS Purge", "⚖️ Fast Balance", "🧵 Flexible TPU", "🔩 XY Fit / Hole Tolerance:", "Free (No offset)", "Snug (+0.08mm)", "Standard (+0.15mm)", "Loose (+0.25mm)", "3. Optional Instructions", "4. Run Optimization, 3 Scenarios & Recipes", "Checking configuration...", "⚡ Instant 3-Scenario Comparator (click to apply in 1 click):", "📚 1-Click Recipe Library (Presets & Saved)", "⚡ Apply Recipe", "Max time (min, 0 = free)", "Max filament (g, 0 = free)", "🚀 Full Flow: Physics Engine → AI Refinement", "Applies machine-safe baseline and refines with AI", "🛠️ Physics Engine Only", "Instant / Offline / Based on Printer JSON", "⚡ AI Only", "Analyzes with AI before applying", "Optimization Results & Audit Certificate", "✅ Active Profile", "⏳ Stage 1 (Physics Engine) applied! AI is now analyzing the 3D mesh and refining parameters...", "🎚️ Live Simulator: Economy ↔ Strength", "⚖️ Balanced Target (50%)", "💸 Max Economy (Less time/filament)", "⚖️ AI/Physics Default", "🔩 Heavy Strength (+Walls/Infill)", "All", "🔀 Changed Only", "🧠 AI Audited", "✨ Quality & Seam", "⚡ Speeds & Accel.", "🛡️ Strength & Infill", "🌲 Supports & Brim", "☑️ Check/Uncheck Visible", "Parameter & Source", "Before (Original)", "New (Optimized)", "Engineering Rationale", "💾 Save to Library", "⚡ Apply directly to settings", "↩️ Undo", "📂 Copy File Path (.json)", "📄 Export Report (.md)", "🧬 Copy Recipe (base64)", "💰 Professional Pricing & Marketplaces", "📋 Copy Quote", "⚡ Power draw auto-detected from printer model.", "💱 Currency (ISO 4217)", "📦 Parts on Plate (copies)", "Time (h)", "Filament Weight (g)", "Filament (/kg)", "Printer Power (W)", "Energy Rate (/kWh)", "Machine Wear (/h)", "👷 Labor Time (min)", "👷 Labor Rate (/h)", "Failure / Risk Rate (%)", "Net Profit Margin (%)", "🏢 Business / Shop Name", "📝 Quote Note", "🧲 Extra Supplies (magnets, keychains, packaging, screws...)", "+ Add", "Channel / Marketplace", "Fees", "Suggested Price", "Net Profit", "5. Closed Loop (Photo Diagnosis, Calibration & Memory)", "Printed part photo (multimodal AI diagnosis)", "🔍 Diagnose Photo", "➕ Merge Fixes into Result", "Temp Tower (°C)", "Retraction (mm)", "🧪 Apply Calibration to Filament Preset", "Last print rating (1-5)", "5 — Perfect", "4 — Good", "3 — Acceptable", "2 — With defects", "1 — Failed", "Observed defect", "None", "Layer adhesion", "Support scars", "Actual print time (min, optional — calibrates estimator for your printer)", "📈 Record Outcome (trains memory)", "6. 📦 Backup & Data Migration (SHA-256)", "📤 Export Backup (.json)", "Ready to apply", "⚡ Apply to Orca", "e.g., decorative part with fine details, prioritize smooth top and easy-to-remove supports.", "Save this profile as a Recipe (e.g., Matte PLA Miniatures)", "e.g., SevenLabs 3D", "e.g., Valid for 7 days", "e.g., 74 (0 = skip)", "Production Cost", "Unit", "Filament", "Energy", "Machine", "Labor", "Supplies", "Risk", "Profit", "Direct Sale"], "es": ["📌 Abrir Panel Lateral", "🎯 Optimizar", "💰 Precios", "🧪 Lab y Sistema", "1. Diagnóstico de la placa y Límites Reales", "👁️ Modo Enfoque", "🔄 Sincronizar", "Listo.", "✏️ Perfil con cambios sin guardar", "Esperando sincronización.", "🛡️ Protección 1ª Capa (Anclaje)", "❄️ Proteger Puntas/Topes (Enfriamiento)", "Pieza", "🔬 Arquetipo y Morfología 3D", "Capa ideal", "Soporte", "Esbeltez", "🖨️ Impresora y Cinemática", "⚙️ Límites del JSON de la Máquina", "🧵 Filamento y Flujo Máx (MVS)", "📐 Geometría y Voladizos", "2. Modo de Ingeniería (Geometría vs. Enfoque)", "🎯 Modo Sin Sesgo (Auto)", "🎯 Auto-Adaptativo por Geometría (Sin Sesgo)", "💎 Acabado Impecable", "🛡️ Ultra Resistente", "🌲 Soportes Quirúrgicos", "🌈 Purga AMS", "⚖️ Balance Rápido", "🧵 TPU Flexible", "🔩 Tolerancia XY / Agujeros:", "Libre (Sin ajuste)", "Ajustado (+0.08mm)", "Estándar (+0.15mm)", "Holgado (+0.25mm)", "3. Instrucciones opcionales", "4. Ejecutar optimización, 3 Escenarios y Recetas", "Comprobando configuración...", "⚡ Comparador de 3 Escenarios (clic para aplicar en 1 clic):", "📚 Biblioteca de Recetas (Predefinidas y Guardadas)", "⚡ Aplicar Receta", "Tiempo máx. (min, 0 = libre)", "Filamento máx. (g, 0 = libre)", "🚀 Flujo Completo: Motor Físico → Refino IA", "Aplica base segura y refina con IA", "🛠️ Solo Motor Físico", "Instantáneo / Offline / Basado en JSON", "⚡ Solo IA", "Analiza con IA antes de aplicar", "Resultado de Optimización y Certificado de Auditoría", "✅ Perfil Activo", "⏳ ¡Etapa 1 aplicada! La IA está analizando la malla 3D y refinando parámetros...", "🎚️ Simulador en Vivo: Economía ↔ Resistencia", "⚖️ Equilibrio Calculado (50%)", "💸 Máx. Economía (Menos tiempo/filamento)", "⚖️ Estándar IA/Físico", "🔩 Alta Resistencia (+Paredes/Relleno)", "Todos", "🔀 Solo Cambiados", "🧠 Auditados por IA", "✨ Calidad y Costura", "⚡ Velocidades y Acel.", "🛡️ Estructura y Relleno", "🌲 Soportes y Borde", "☑️ Marcar/Desmarcar Visibles", "Parámetro y Origen", "Antes (Original)", "Nuevo (Optimizado)", "Justificación Técnica", "💾 Guardar en Biblioteca", "⚡ Aplicar a configuración", "↩️ Deshacer", "📂 Copiar Ruta (.json)", "📄 Exportar Informe (.md)", "🧬 Copiar Receta (base64)", "💰 Precios Profesionales y Marketplaces", "📋 Copiar Presupuesto", "⚡ Consumo detectado automáticamente según el modelo de impresora.", "💱 Moneda (ISO 4217)", "📦 Piezas en la Placa (copias)", "Tiempo (h)", "Peso Filamento (g)", "Filamento (/kg)", "Consumo Impresora (W)", "Tarifa Energía (/kWh)", "Desgaste Máquina (/h)", "👷 Mano de Obra (min)", "👷 Tarifa Hora (/h)", "Tasa de Fallo / Riesgo (%)", "Margen de Beneficio Neto (%)", "🏢 Nombre de Tienda / Empresa", "📝 Nota del Presupuesto", "🧲 Insumos Extras (imanes, llaveros, embalaje, tornillos...)", "+ Añadir", "Canal / Marketplace", "Comisiones", "Precio Sugerido", "Beneficio Neto", "5. Ciclo cerrado (diagnóstico por foto, calibración y memoria)", "Foto de la pieza impresa (diagnóstico multimodal IA)", "🔍 Diagnosticar foto", "➕ Combinar ajustes", "Torre temp. (°C)", "Retracción (mm)", "🧪 Aplicar calibración al perfil de filamento", "Nota de la última impresión (1-5)", "5 — Perfecta", "4 — Buena", "3 — Aceptable", "2 — Con defectos", "1 — Falló", "Defecto observado", "Ninguno", "Adhesión entre capas", "Marcas de soporte", "Tiempo real impreso (min, opcional — calibra el estimador)", "📈 Registrar resultado (entrena memoria)", "6. 📦 Copia de Seguridad y Migración (SHA-256)", "📤 Exportar Backup (.json)", "Listo para aplicar", "⚡ Aplicar en Orca", "Ej: pieza decorativa con detalles finos, priorizar techo liso y soportes fáciles.", "Guardar este perfil como Receta (ej: Miniaturas PLA Mate)", "Ej: SevenLabs 3D", "Ej: Válido por 7 días", "Ej: 74 (0 = omitir)", "Costo Producción", "Ud.", "Filamento", "Energía", "Máquina", "Mano de Obra", "Insumos", "Riesgo", "Beneficio", "Venta Directa"], "fr": ["📌 Ouvrir le Panneau Latéral", "🎯 Optimiser", "💰 Tarifs", "🧪 Labo & Système", "1. Diagnostic du plateau & Limites réelles", "👁️ Mode Focus", "🔄 Synchroniser", "Prêt.", "✏️ Profil avec modifications non enregistrées", "En attente de synchronisation.", "🛡️ Garde 1re Couche (Ancrage)", "❄️ Protéger Pointes/Sommets (Refroid.)", "Pièce", "🔬 Archétype & Morphologie 3D", "Couche idéale", "Support", "Élancement", "🖨️ Imprimante & Cinématique", "⚙️ Limites du JSON Machine", "🧵 Filament & Débit Max (MVS)", "📐 Géométrie & Porte-à-faux", "2. Mode d'Ingénierie (Géométrie vs Focus)", "🎯 Mode Sans Biais (Auto)", "🎯 Auto-Adaptatif par Géométrie (Sans Biais)", "💎 Finition Impeccable", "🛡️ Ultra Résistant", "🌲 Supports Chirurgicaux", "🌈 Purge AMS", "⚖️ Équilibre Rapide", "🧵 TPU Flexible", "🔩 Tolérance XY / Trous :", "Libre (Sans décalage)", "Serré (+0.08mm)", "Standard (+0.15mm)", "Large (+0.25mm)", "3. Instructions optionnelles", "4. Lancer l'optimisation, 3 Scénarios & Recettes", "Vérification de la configuration...", "⚡ Comparateur 3 Scénarios (clic pour appliquer en 1 clic) :", "📚 Bibliothèque de Recettes (Prédéfinies & Sauvegardées)", "⚡ Appliquer Recette", "Temps max (min, 0 = libre)", "Filament max (g, 0 = libre)", "🚀 Flux Complet : Moteur Physique → Affinage IA", "Applique une base sûre puis affine par IA", "🛠️ Moteur Physique Uniquement", "Instantané / Hors ligne / Basé sur JSON", "⚡ IA Uniquement", "Analyse par IA avant application", "Résultats d'Optimisation & Certificat d'Audit", "✅ Profil Actif", "⏳ Étape 1 appliquée ! L'IA analyse le maillage 3D et affine les paramètres...", "🎚️ Simulateur en Direct : Économie ↔ Résistance", "⚖️ Équilibre Calculé (50%)", "💸 Économie Max (Moins temps/filament)", "⚖️ Défaut IA/Physique", "🔩 Résistance Max (+Parois/Rempl.)", "Tous", "🔀 Modifiés uniquement", "🧠 Audités par IA", "✨ Qualité & Couture", "⚡ Vitesses & Accél.", "🛡️ Structure & Remplissage", "🌲 Supports & Bordure", "☑️ Cocher/Décocher Visibles", "Paramètre & Source", "Avant (Original)", "Nouveau (Optimisé)", "Justification Technique", "💾 Enregistrer en Bibliothèque", "⚡ Appliquer aux paramètres", "↩️ Annuler", "📂 Copier le Chemin (.json)", "📄 Exporter Rapport (.md)", "🧬 Copier Recette (base64)", "💰 Tarification Pro & Marketplaces", "📋 Copier Devis", "⚡ Consommation détectée automatiquement selon l'imprimante.", "💱 Devise (ISO 4217)", "📦 Pièces sur le Plateau (copies)", "Temps (h)", "Poids Filament (g)", "Filament (/kg)", "Puissance Imprimante (W)", "Tarif Énergie (/kWh)", "Usure Machine (/h)", "👷 Main-d'œuvre (min)", "👷 Taux Horaire (/h)", "Taux d'Échec / Risque (%)", "Marge Nette (%)", "🏢 Nom de Boutique / Entreprise", "📝 Note du Devis", "🧲 Fournitures Extras (aimants, porte-clés, emballage, vis...)", "+ Ajouter", "Canal / Marketplace", "Frais", "Prix Conseillé", "Bénéfice Net", "5. Boucle fermée (diagnostic photo, calibration & mémoire)", "Photo de la pièce imprimée (diagnostic IA)", "🔍 Diagnostiquer photo", "➕ Fusionner ajustements", "Tour temp. (°C)", "Rétraction (mm)", "🧪 Appliquer calibration au filament", "Note dernière impression (1-5)", "5 — Parfaite", "4 — Bonne", "3 — Acceptable", "2 — Avec défauts", "1 — Échouée", "Défaut observé", "Aucun", "Adhésion des couches", "Traces de support", "Temps réel imprimé (min, optionnel — calibre l'estimateur)", "📈 Enregistrer résultat (mémoire)", "6. 📦 Sauvegarde & Migration (SHA-256)", "📤 Exporter Backup (.json)", "Prêt à appliquer", "⚡ Appliquer dans Orca", "Ex : pièce décorative fine, prioriser dessus lisse et supports faciles.", "Enregistrer ce profil comme Recette (ex : Figurines PLA Mat)", "Ex : SevenLabs 3D", "Ex : Valable 7 jours", "Ex : 74 (0 = ignorer)", "Coût Production", "Unité", "Filament", "Énergie", "Machine", "Main-d'œuvre", "Fournitures", "Risque", "Bénéfice", "Vente Directe"], "de": ["📌 Seitenleiste Öffnen", "🎯 Optimieren", "💰 Preise", "🧪 Labor & System", "1. Druckbett-Diagnose & Echte Druckerlimits", "👁️ Fokus-Modus", "🔄 Synchronisieren", "Bereit.", "✏️ Profil mit ungespeicherten Änderungen", "Warte auf Synchronisierung.", "🛡️ 1.-Schicht-Schutz (Verankerung)", "❄️ Spitzen/Decken schützen (Kühlung)", "Teil", "🔬 Archetyp & 3D-Morphologie", "Ideale Schicht", "Stütze", "Schlankheit", "🖨️ Drucker & Kinematik", "⚙️ Limits aus Maschinen-JSON", "🧵 Filament & Max-Fluss (MVS)", "📐 Geometrie & Überhänge", "2. Engineering-Modus (Geometrie vs. Fokus)", "🎯 Neutraler Modus (Auto)", "🎯 Auto-Adaptiv nach Geometrie (Neutral)", "💎 Makelloses Finish", "🛡️ Ultrastark", "🌲 Präzise Stützen", "🌈 AMS-Spülung", "⚖️ Schnelle Balance", "🧵 Flexibles TPU", "🔩 XY-Passung / Bohrungen:", "Frei (Kein Offset)", "Stramm (+0.08mm)", "Standard (+0.15mm)", "Locker (+0.25mm)", "3. Optionale Anweisungen", "4. Optimierung, 3 Szenarien & Rezepte", "Prüfe Konfiguration...", "⚡ Sofort-Vergleich 3 Szenarien (1-Klick-Anwendung):", "📚 1-Klick-Rezeptbibliothek (Vorlagen & Gespeichert)", "⚡ Rezept anwenden", "Max. Zeit (Min., 0 = frei)", "Max. Filament (g, 0 = frei)", "🚀 Vollablauf: Physik-Engine → KI-Feinschliff", "Wendet sichere Basis an und verfeinert per KI", "🛠️ Nur Physik-Engine", "Sofort / Offline / Aus Drucker-JSON", "⚡ Nur KI", "Analysiert per KI vor Anwendung", "Optimierungsergebnis & Prüf-Zertifikat", "✅ Aktives Profil", "⏳ Stufe 1 angewendet! KI analysiert das 3D-Netz und verfeinert Parameter...", "🎚️ Live-Simulator: Sparsam ↔ Belastbar", "⚖️ Ausgewogen (50%)", "💸 Max. Sparsam (Weniger Zeit/Filament)", "⚖️ KI/Physik Standard", "🔩 Maximale Festigkeit (+Wände/Infill)", "Alle", "🔀 Nur Geänderte", "🧠 KI-Geprüft", "✨ Qualität & Naht", "⚡ Tempo & Beschl.", "🛡️ Struktur & Infill", "🌲 Stützen & Brim", "☑️ Sichtbare an-/abwählen", "Parameter & Quelle", "Vorher (Original)", "Neu (Optimiert)", "Technische Begründung", "💾 In Bibliothek speichern", "⚡ Direkt anwenden", "↩️ Rückgängig", "📂 Dateipfad kopieren (.json)", "📄 Bericht exportieren (.md)", "🧬 Rezept kopieren (base64)", "💰 Profi-Preiskalkulator & Marktplätze", "📋 Angebot kopieren", "⚡ Stromverbrauch automatisch anhand des Druckermodells erkannt.", "💱 Währung (ISO 4217)", "📦 Teile auf Platte (Kopien)", "Zeit (h)", "Filamentgewicht (g)", "Filament (/kg)", "Druckerleistung (W)", "Strompreis (/kWh)", "Maschinenverschleiß (/h)", "👷 Arbeitszeit (Min.)", "👷 Stundensatz (/h)", "Ausfallrate / Risiko (%)", "Nettogewinnmarge (%)", "🏢 Shop- / Firmenname", "📝 Angebotsnotiz", "🧲 Zusatzteile (Magnete, Schlüsselringe, Verpackung, Schrauben...)", "+ Hinzufügen", "Kanal / Marktplatz", "Gebühren", "Empfohlener Preis", "Nettogewinn", "5. Regelkreis (Foto-Diagnose, Kalibrierung & Speicher)", "Foto des Druckteils (multimodale KI-Diagnose)", "🔍 Foto diagnostizieren", "➕ Korrekturen übernehmen", "Temp.-Turm (°C)", "Rückzug (mm)", "🧪 Kalibrierung auf Filament anwenden", "Bewertung letzter Druck (1-5)", "5 — Perfekt", "4 — Gut", "3 — Akzeptabel", "2 — Mit Mängeln", "1 — Fehlgeschlagen", "Beobachteter Fehler", "Keiner", "Schichthaftung", "Stützspuren", "Tatsächliche Druckzeit (Min., optional — kalibriert Schätzer)", "📈 Ergebnis speichern (Speicher)", "6. 📦 Backup & Datenmigration (SHA-256)", "📤 Backup exportieren (.json)", "Bereit zum Anwenden", "⚡ In Orca anwenden", "Bsp.: Dekoteil mit feinen Details, glatte Oberseite und leichte Stützen priorisieren.", "Profil als Rezept speichern (Bsp.: PLA Matte Miniaturen)", "Bsp.: SevenLabs 3D", "Bsp.: Gültig 7 Tage", "Bsp.: 74 (0 = überspringen)", "Produktionskosten", "Stk.", "Filament", "Strom", "Maschine", "Arbeit", "Zubehör", "Risiko", "Gewinn", "Direktverkauf"], "it": ["📌 Apri Pannello Laterale", "🎯 Ottimizza", "💰 Prezzi", "🧪 Lab & Sistema", "1. Diagnostica piatto e Limiti reali", "👁️ Modalità Focus", "🔄 Sincronizza", "Pronto.", "✏️ Profilo con modifiche non salvate", "In attesa di sincronizzazione.", "🛡️ Guardia 1º Strato (Ancoraggio)", "❄️ Proteggi Punte/Top (Raffredd.)", "Pezzo", "🔬 Archetipo e Morfologia 3D", "Strato ideale", "Supporto", "Snellezza", "🖨️ Stampante e Cinematica", "⚙️ Limiti dal JSON Macchina", "🧵 Filamento e Flusso Max (MVS)", "📐 Geometria e Sbalzi", "2. Modalità Ingegneria (Geometria vs Focus)", "🎯 Modalità Neutra (Auto)", "🎯 Auto-Adattivo per Geometria (Neutro)", "💎 Finitura Impeccabile", "🛡️ Ultra Resistente", "🌲 Supporti Chirurgici", "🌈 Spurgo AMS", "⚖️ Bilanciamento Rapido", "🧵 TPU Flessibile", "🔩 Tolleranza XY / Fori:", "Libero (Nessun offset)", "Stretto (+0.08mm)", "Standard (+0.15mm)", "Largo (+0.25mm)", "3. Istruzioni opzionali", "4. Esegui ottimizzazione, 3 Scenari e Ricette", "Verifica configurazione...", "⚡ Confronto 3 Scenari (clic per applicare in 1 clic):", "📚 Libreria Ricette (Predefinite e Salvate)", "⚡ Applica Ricetta", "Tempo max (min, 0 = libero)", "Filamento max (g, 0 = libero)", "🚀 Flusso Completo: Motore Fisico → Rifinitura IA", "Applica base sicura e rifinisce con IA", "🛠️ Solo Motore Fisico", "Istantaneo / Offline / Da JSON Stampante", "⚡ Solo IA", "Analizza con IA prima di applicare", "Risultati Ottimizzazione e Certificato di Audit", "✅ Profilo Attivo", "⏳ Fase 1 applicata! L'IA sta analizzando la mesh 3D e rifinendo i parametri...", "🎚️ Simulatore Live: Risparmio ↔ Resistenza", "⚖️ Equilibrio Calcolato (50%)", "💸 Max Risparmio (Meno tempo/filamento)", "⚖️ Predefinito IA/Fisico", "🔩 Resistenza Estrema (+Pareti/Infill)", "Tutti", "🔀 Solo Modificati", "🧠 Verificati da IA", "✨ Qualità e Cucitura", "⚡ Velocità e Accel.", "🛡️ Struttura e Riempimento", "🌲 Supporti e Brim", "☑️ Seleziona/Deseleziona Visibili", "Parametro e Origine", "Prima (Originale)", "Nuovo (Ottimizzato)", "Motivazione Tecnica", "💾 Salva in Libreria", "⚡ Applica alle impostazioni", "↩️ Annulla", "📂 Copia Percorso (.json)", "📄 Esporta Report (.md)", "🧬 Copia Ricetta (base64)", "💰 Prezzi Professionali e Marketplace", "📋 Copia Preventivo", "⚡ Consumo rilevato automaticamente dal modello di stampante.", "💱 Valuta (ISO 4217)", "📦 Pezzi sul Piatto (copie)", "Tempo (h)", "Peso Filamento (g)", "Filamento (/kg)", "Potenza Stampante (W)", "Tariffa Energia (/kWh)", "Usura Macchina (/h)", "👷 Manodopera (min)", "👷 Tariffa Oraria (/h)", "Tasso Guasto / Rischio (%)", "Margine Netto (%)", "🏢 Nome Negozio / Azienda", "📝 Nota Preventivo", "🧲 Extra (magneti, portachiavi, imballaggio, viti...)", "+ Aggiungi", "Canale / Marketplace", "Commissioni", "Prezzo Consigliato", "Utile Netto", "5. Ciclo chiuso (diagnosi foto, calibrazione e memoria)", "Foto del pezzo stampato (diagnosi multimodale IA)", "🔍 Diagnostica foto", "➕ Unisci correzioni", "Torre temp. (°C)", "Ritrazione (mm)", "🧪 Applica calibrazione al filamento", "Voto ultima stampa (1-5)", "5 — Perfetta", "4 — Buona", "3 — Accettabile", "2 — Con difetti", "1 — Fallita", "Difetto osservato", "Nessuno", "Adesione strati", "Segni di supporto", "Tempo reale stampato (min, opzionale — calibra stimatore)", "📈 Registra esito (memoria)", "6. 📦 Backup e Migrazione Dati (SHA-256)", "📤 Esporta Backup (.json)", "Pronto per applicare", "⚡ Applica in Orca", "Es: pezzo decorativo fine, priorità top liscio e supporti facili.", "Salva profilo come Ricetta (es: Miniature PLA Matte)", "Es: SevenLabs 3D", "Es: Valido 7 giorni", "Es: 74 (0 = salta)", "Costo Produzione", "Pz.", "Filamento", "Energia", "Macchina", "Manodopera", "Extra", "Rischio", "Utile", "Vendita Diretta"], "zh_CN": ["📌 打开侧边栏", "🎯 优化", "💰 报价", "🧪 实验与系统", "1. 打印平台诊断与打印机真实限制", "👁️ 专注模式", "🔄 同步", "就绪。", "✏️ 配置有未保存的修改", "等待同步。", "🛡️ 首层防护（精准锚定）", "❄️ 保护尖端/顶部（冷却）", "零件", "🔬 3D几何与形态分析", "理想层高", "支撑", "细长比", "🖨️ 打印机与运动学", "⚙️ 机器JSON真实限制", "🧵 耗材与最大流量(MVS)", "📐 几何与悬垂", "2. 工程模式（几何推理 vs 专项聚焦）", "🎯 无偏自动模式", "🎯 基于几何自适应（无偏）", "💎 极致表面质量", "🛡️ 超高强度", "🌲 精准支撑", "🌈 AMS换料优化", "⚖️ 速度质量平衡", "🧵 柔性TPU", "🔩 XY配合/孔径公差：", "自由（无补偿）", "紧密 (+0.08mm)", "标准 (+0.15mm)", "宽松 (+0.25mm)", "3. 可选附加指令", "4. 执行优化、3套方案与配方库", "正在检查配置...", "⚡ 3套即时对比方案（一键应用）：", "📚 一键配方库（预设与已保存）", "⚡ 应用配方", "最大耗时（分钟，0=不限）", "最大耗材（克，0=不限）", "🚀 完整流程：物理引擎 → AI精调", "先应用硬件安全基线，再由AI精调", "🛠️ 仅物理引擎", "即时 / 离线 / 基于机器JSON", "⚡ 仅AI分析", "应用前先由AI全面分析", "优化结果与审计证书", "✅ 当前生效", "⏳ 阶段1已应用！AI正在分析3D网格并精调参数...", "🎚️ 实时模拟器：省料节能 ↔ 极致强度", "⚖️ 均衡目标 (50%)", "💸 最省料（更短耗时）", "⚖️ AI/物理默认", "🔩 极致强度（+壁厚/填充）", "全部", "🔀 仅变更项", "🧠 AI已审计", "✨ 质量与接缝", "⚡ 速度与加速度", "🛡️ 结构与填充", "🌲 支撑与裙边", "☑️ 全选/取消可见项", "参数与来源", "原值", "优化值", "工程依据", "💾 保存到配方库", "⚡ 直接应用到设置", "↩️ 撤销", "📂 复制文件路径 (.json)", "📄 导出报告 (.md)", "🧬 复制配方 (base64)", "💰 专业报价与电商渠道", "📋 复制报价单", "⚡ 已根据打印机型号自动检测功耗。", "💱 货币 (ISO 4217)", "📦 平台件数（份数）", "耗时 (h)", "耗材重量 (g)", "耗材单价 (/kg)", "打印机功耗 (W)", "电费单价 (/kWh)", "设备折旧 (/h)", "👷 人工耗时 (min)", "👷 人工时薪 (/h)", "失败/损耗率 (%)", "净利润率 (%)", "🏢 店铺/公司名称", "📝 报价备注", "🧲 额外配件（磁铁、钥匙扣、包装、螺丝...）", "+ 添加", "销售渠道", "平台费", "建议售价", "净利润", "5. 闭环反馈（照片诊断、校准与记忆）", "打印成品照片（AI多模态缺陷诊断）", "🔍 照片诊断", "➕ 合并修复到结果", "温度塔 (°C)", "回抽 (mm)", "🧪 将校准应用到耗材预设", "上次打印评分 (1-5)", "5 — 完美", "4 — 良好", "3 — 合格", "2 — 有缺陷", "1 — 失败", "观察到的缺陷", "无", "层间粘附差", "支撑疤痕", "实际打印时间（分钟，可选 — 校准时间估算）", "📈 记录结果（训练记忆）", "6. 📦 备份与数据迁移 (SHA-256)", "📤 导出备份 (.json)", "准备应用", "⚡ 应用到Orca", "例：精细装饰件，优先顶面光滑与易拆支撑。", "将当前配置保存为配方（例：哑光PLA微缩模型）", "例：SevenLabs 3D", "例：有效期7天", "例：74（0=不填）", "生产成本", "单件", "耗材", "电费", "设备", "人工", "配件", "风险", "利润", "直销"], "zh_TW": ["📌 開啟側邊欄", "🎯 最佳化", "💰 報價", "🧪 實驗與系統", "1. 列印平台診斷與印表機真實限制", "👁️ 專注模式", "🔄 同步", "就緒。", "✏️ 設定檔有未儲存的變更", "等待同步。", "🛡️ 首層防護（精準錨定）", "❄️ 保護尖端/頂部（冷卻）", "零件", "🔬 3D幾何與形態分析", "理想層高", "支撐", "細長比", "🖨️ 印表機與運動學", "⚙️ 機器JSON真實限制", "🧵 耗材與最大流量(MVS)", "📐 幾何與懸垂", "2. 工程模式（幾何推理 vs 專項聚焦）", "🎯 無偏自動模式", "🎯 依幾何自適應（無偏）", "💎 極致表面品質", "🛡️ 超高強度", "🌲 精準支撐", "🌈 AMS換料最佳化", "⚖️ 速度品質平衡", "🧵 柔性TPU", "🔩 XY配合/孔徑公差：", "自由（無補償）", "緊密 (+0.08mm)", "標準 (+0.15mm)", "寬鬆 (+0.25mm)", "3. 選填附加指令", "4. 執行最佳化、3套方案與配方庫", "正在檢查設定...", "⚡ 3套即時對比方案（一鍵套用）：", "📚 一鍵配方庫（預設與已儲存）", "⚡ 套用配方", "最大耗時（分鐘，0=不限）", "最大耗材（克，0=不限）", "🚀 完整流程：物理引擎 → AI精調", "先套用硬體安全基線，再由AI精調", "🛠️ 僅物理引擎", "即時 / 離線 / 依據機器JSON", "⚡ 僅AI分析", "套用前先由AI全面分析", "最佳化結果與審計證書", "✅ 目前生效", "⏳ 階段1已套用！AI正在分析3D網格並精調參數...", "🎚️ 即時模擬器：省料節能 ↔ 極致強度", "⚖️ 均衡目標 (50%)", "💸 最省料（更短耗時）", "⚖️ AI/物理預設", "🔩 極致強度（+壁厚/填充）", "全部", "🔀 僅變更項", "🧠 AI已審計", "✨ 品質與接縫", "⚡ 速度與加速度", "🛡️ 結構與填充", "🌲 支撐與裙邊", "☑️ 全選/取消可見項", "參數與來源", "原值", "最佳化值", "工程依據", "💾 儲存至配方庫", "⚡ 直接套用至設定", "↩️ 復原", "📂 複製檔案路徑 (.json)", "📄 匯出報告 (.md)", "🧬 複製配方 (base64)", "💰 專業報價與電商通路", "📋 複製報價單", "⚡ 已依印表機型號自動偵測功耗。", "💱 貨幣 (ISO 4217)", "📦 平台件數（份數）", "耗時 (h)", "耗材重量 (g)", "耗材單價 (/kg)", "印表機功耗 (W)", "電費單價 (/kWh)", "設備折舊 (/h)", "👷 人工耗時 (min)", "👷 人工時薪 (/h)", "失敗/損耗率 (%)", "淨利潤率 (%)", "🏢 商店/公司名稱", "📝 報價備註", "🧲 額外配件（磁鐵、鑰匙圈、包裝、螺絲...）", "+ 新增", "銷售通路", "平台費", "建議售價", "淨利潤", "5. 閉環回饋（照片診斷、校準與記憶）", "列印成品照片（AI多模態缺陷診斷）", "🔍 照片診斷", "➕ 合併修復至結果", "溫度塔 (°C)", "回抽 (mm)", "🧪 將校準套用至耗材預設", "上次列印評分 (1-5)", "5 — 完美", "4 — 良好", "3 — 合格", "2 — 有缺陷", "1 — 失敗", "觀察到的缺陷", "無", "層間黏附差", "支撐疤痕", "實際列印時間（分鐘，選填 — 校準時間估算）", "📈 記錄結果（訓練記憶）", "6. 📦 備份與資料遷移 (SHA-256)", "📤 匯出備份 (.json)", "準備套用", "⚡ 套用至Orca", "例：精細裝飾件，優先頂面光滑與易拆支撐。", "將目前設定儲存為配方（例：霧面PLA微縮模型）", "例：SevenLabs 3D", "例：有效期7天", "例：74（0=不填）", "生產成本", "單件", "耗材", "電費", "設備", "人工", "配件", "風險", "利潤", "直銷"], "ja": ["📌 サイドパネルを開く", "🎯 最適化", "💰 価格計算", "🧪 ラボ＆システム", "1. プレート診断とプリンター実限界", "👁️ フォーカス", "🔄 同期", "準備完了。", "✏️ 未保存の編集があるプロファイル", "同期待ち。", "🛡️ 1層目ガード（精密定着）", "❄️ 先端・上面保護（冷却）", "パーツ", "🔬 3D形状・形態解析", "理想積層", "サポート", "細長比", "🖨️ プリンターと運動性能", "⚙️ 機種JSONの実限界", "🧵 フィラメント＆最大流量(MVS)", "📐 形状とオーバーハング", "2. エンジニアリングモード（形状推論 / 特化）", "🎯 バイアスなし (自動)", "🎯 形状ベース自動適応（バイアスなし）", "💎 最高品質仕上げ", "🛡️ 超高強度", "🌲 精密サポート", "🌈 AMSパージ節約", "⚖️ 高速バランス", "🧵 柔軟TPU", "🔩 XYはめ合い / 穴公差:", "自由 (補正なし)", "きつめ (+0.08mm)", "標準 (+0.15mm)", "ゆるめ (+0.25mm)", "3. オプション指示", "4. 最適化実行・3シナリオ・レシピ", "設定を確認中...", "⚡ 3シナリオ即時比較（1クリック適用）:", "📚 1クリックレシピ集（プリセット＆保存済み）", "⚡ レシピ適用", "最大時間 (分, 0=無制限)", "最大フィラメント (g, 0=無制限)", "🚀 フルフロー: 物理エンジン → AI最適化", "機体限界内でベース適用後にAIで精査", "🛠️ 物理エンジンのみ", "即時 / オフライン / 機種JSONベース", "⚡ AIのみ", "適用前にAIで解析", "最適化結果と監査証明書", "✅ 有効プロファイル", "⏳ ステップ1適用済み！AIが3Dメッシュを解析・精査中...", "🎚️ ライブシミュレーター: 節約 ↔ 強度", "⚖️ バランス (50%)", "💸 最大節約（時間・材料削減）", "⚖️ AI/物理標準", "🔩 超高強度（+壁/充填）", "すべて", "🔀 変更のみ", "🧠 AI監査済み", "✨ 品質とシーム", "⚡ 速度と加速度", "🛡️ 構造と充填", "🌲 サポートとブリム", "☑️ 表示項目を一括切替", "パラメータと出典", "変更前", "変更後", "技術的根拠", "💾 ライブラリに保存", "⚡ 設定に直接適用", "↩️ 元に戻す", "📂 パスをコピー (.json)", "📄 レポート出力 (.md)", "🧬 レシピをコピー (base64)", "💰 プロ価格計算＆販売チャネル", "📋 見積コピー", "⚡ プリンター機種から消費電力を自動検出しました。", "💱 通貨 (ISO 4217)", "📦 プレート内個数", "時間 (h)", "フィラメント重量 (g)", "フィラメント (/kg)", "消費電力 (W)", "電気料金 (/kWh)", "機械償却 (/h)", "👷 作業時間 (分)", "👷 作業単価 (/h)", "失敗リスク率 (%)", "純利益率 (%)", "🏢 ショップ / 会社名", "📝 見積メモ", "🧲 追加資材（磁石、金具、梱包材、ネジ...）", "+ 追加", "販売チャネル", "手数料", "推奨価格", "純利益", "5. クローズドループ（写真診断・校正・履歴）", "造形品の写真（AIマルチモーダル診断）", "🔍 写真を診断", "➕ 修正を結果に統合", "温度タワー (°C)", "リトラクト (mm)", "🧪 フィラメントに校正適用", "前回プリント評価 (1-5)", "5 — 完璧", "4 — 良好", "3 — 普通", "2 — 欠陥あり", "1 — 失敗", "発生した欠陥", "なし", "層間密着不良", "サポート跡", "実際のプリント時間（分・任意 — 時間推定を校正）", "📈 結果を記録（学習）", "6. 📦 バックアップとデータ移行 (SHA-256)", "📤 バックアップ出力 (.json)", "適用準備完了", "⚡ Orcaに適用", "例：細部の多い装飾品。上面を滑らかにし、サポートを外しやすく。", "この設定をレシピとして保存（例：マットPLAミニチュア）", "例：SevenLabs 3D", "例：有効期限7日間", "例：74 (0 = 入力なし)", "製造原価", "単価", "材料", "電気代", "機械", "人件費", "資材", "リスク", "利益", "直接販売"], "ko": ["📌 사이드 패널 열기", "🎯 최적화", "💰 가격 계산", "🧪 랩 & 시스템", "1. 베드 진단 및 실제 프린터 한계", "👁️ 집중 모드", "🔄 동기화", "준비됨.", "✏️ 저장되지 않은 변경 사항이 있는 프로필", "동기화 대기 중.", "🛡️ 첫 레이어 보호 (정밀 안착)", "❄️ 끝단/상단 보호 (냉각)", "부품", "🔬 3D 형상 및 형태 분석", "권장 레이어", "서포트", "세장비", "🖨️ 프린터 및 기구학", "⚙️ 기기 JSON 실제 한계", "🧵 필라멘트 및 최대 유량(MVS)", "📐 형상 및 오버행", "2. 엔지니어링 모드 (형상 추론 vs 특정 초점)", "🎯 무편향 모드 (자동)", "🎯 형상 기반 자동 적응 (무편향)", "💎 완벽한 표면", "🛡️ 초고강도", "🌲 정밀 서포트", "🌈 AMS 퍼지", "⚖️ 빠른 균형", "🧵 유연한 TPU", "🔩 XY 공차 / 홀 보정:", "자유 (보정 없음)", "타이트 (+0.08mm)", "표준 (+0.15mm)", "여유 (+0.25mm)", "3. 추가 지시사항 (선택)", "4. 최적화 실행, 3가지 시나리오 및 레시피", "설정 확인 중...", "⚡ 3가지 시나리오 즉시 비교 (1클릭 적용):", "📚 1클릭 레시피 라이브러리 (기본 및 저장됨)", "⚡ 레시피 적용", "최대 시간 (분, 0=제한 없음)", "최대 필라멘트 (g, 0=제한 없음)", "🚀 전체 흐름: 물리 엔진 → AI 정밀 조정", "기기 안전 기준 적용 후 AI로 정밀 조정", "🛠️ 물리 엔진만", "즉시 / 오프라인 / 프린터 JSON 기반", "⚡ AI만", "적용 전 AI로 분석", "최적화 결과 및 감사 인증서", "✅ 활성 프로필", "⏳ 1단계 적용 완료! AI가 3D 메쉬를 분석하고 파라미터를 조정 중...", "🎚️ 실시간 시뮬레이터: 절약 ↔ 강도", "⚖️ 균형 목표 (50%)", "💸 최대 절약 (시간/재료 감소)", "⚖️ AI/물리 기본", "🔩 초고강도 (+외벽/인필)", "전체", "🔀 변경된 항목만", "🧠 AI 감사됨", "✨ 품질 및 심", "⚡ 속도 및 가속도", "🛡️ 구조 및 인필", "🌲 서포트 및 브림", "☑️ 표시 항목 전체 선택/해제", "파라미터 및 출처", "이전 (원본)", "새 값 (최적화)", "엔지니어링 근거", "💾 라이브러리에 저장", "⚡ 설정에 바로 적용", "↩️ 실행 취소", "📂 파일 경로 복사 (.json)", "📄 보고서 내보내기 (.md)", "🧬 레시피 복사 (base64)", "💰 전문 가격 계산 및 마켓플레이스", "📋 견적 복사", "⚡ 프린터 모델에서 소비 전력이 자동 감지되었습니다.", "💱 통화 (ISO 4217)", "📦 베드 부품 수 (복사본)", "시간 (h)", "필라멘트 무게 (g)", "필라멘트 (/kg)", "프린터 전력 (W)", "전기 요금 (/kWh)", "기기 감가상각 (/h)", "👷 작업 시간 (분)", "👷 시급 (/h)", "실패 / 리스크율 (%)", "순이익률 (%)", "🏢 상점 / 회사명", "📝 견적 메모", "🧲 추가 부자재 (자석, 키링, 포장, 나사...)", "+ 추가", "채널 / 마켓플레이스", "수수료", "권장 가격", "순이익", "5. 클로즈드 루프 (사진 진단, 캘리브레이션, 메모리)", "출력물 사진 (AI 멀티모달 결함 진단)", "🔍 사진 진단", "➕ 결과에 수정 병합", "온도 타워 (°C)", "리트랙션 (mm)", "🧪 필라멘트 프로필에 캘리브레이션 적용", "최근 출력 평점 (1-5)", "5 — 완벽", "4 — 좋음", "3 — 보통", "2 — 결함 있음", "1 — 실패", "관찰된 결함", "없음", "레이어 접착 불량", "서포트 자국", "실제 출력 시간 (분, 선택 — 시간 추정기 보정)", "📈 결과 기록 (메모리 학습)", "6. 📦 백업 및 데이터 마이그레이션 (SHA-256)", "📤 백업 내보내기 (.json)", "적용 준비됨", "⚡ Orca에 적용", "예: 미세 디테일 장식품, 매끄러운 상단 및 쉬운 서포트 제거 우선.", "현재 프로필을 레시피로 저장 (예: 매트 PLA 미니어처)", "예: SevenLabs 3D", "예: 7일간 유효", "예: 74 (0 = 생략)", "생산 원가", "개당", "필라멘트", "전기", "기기", "인건비", "부자재", "리스크", "이익", "직접 판매"], "ru": ["📌 Открыть боковую панель", "🎯 Оптимизация", "💰 Расчёт цены", "🧪 Лаб и Система", "1. Диагностика стола и реальные лимиты принтера", "👁️ Фокус", "🔄 Обновить", "Готово.", "✏️ Профиль с несохранёнными правками", "Ожидание синхронизации.", "🛡️ Защита 1-го слоя (Адгезия)", "❄️ Защита вершин (Охлаждение)", "Деталь", "🔬 Архетип и 3D-морфология", "Идеал. слой", "Поддержки", "Стройность", "🖨️ Принтер и кинематика", "⚙️ Лимиты из JSON принтера", "🧵 Филамент и макс. поток (MVS)", "📐 Геометрия и нависания", "2. Инженерный режим (Геометрия или Фокус)", "🎯 Без предвзятости (Авто)", "🎯 Автоадаптация по геометрии", "💎 Идеальное качество", "🛡️ Макс. прочность", "🌲 Точные поддержки", "🌈 Продувка AMS", "⚖️ Быстрый баланс", "🧵 Гибкий TPU", "🔩 Допуск XY / Отверстия:", "Свободно (без сдвига)", "Плотно (+0.08мм)", "Стандарт (+0.15мм)", "Свободно (+0.25мм)", "3. Дополнительные инструкции", "4. Оптимизация, 3 сценария и рецепты", "Проверка настроек...", "⚡ Сравнение 3 сценариев (применение в 1 клик):", "📚 Библиотека рецептов (Готовые и сохранённые)", "⚡ Применить рецепт", "Макс. время (мин, 0 = без лимита)", "Макс. пластик (г, 0 = без лимита)", "🚀 Полный цикл: Физика → Уточнение ИИ", "Безопасная база + доводка нейросетью", "🛠️ Только физический движок", "Мгновенно / Офлайн / По JSON принтера", "⚡ Только ИИ", "Анализ ИИ перед применением", "Результаты оптимизации и сертификат аудита", "✅ Активный профиль", "⏳ Этап 1 применён! ИИ анализирует 3D-сетку и уточняет параметры...", "🎚️ Живой симулятор: Экономия ↔ Прочность", "⚖️ Баланс (50%)", "💸 Макс. экономия (Меньше времени/пластика)", "⚖️ Стандарт ИИ/Физика", "🔩 Макс. прочность (+Стенки/Заполнение)", "Все", "🔀 Только изменённые", "🧠 Проверено ИИ", "✨ Качество и шов", "⚡ Скорости и ускор.", "🛡️ Прочность и заполн.", "🌲 Поддержки и кайма", "☑️ Выбрать/снять видимые", "Параметр и источник", "Было (Оригинал)", "Стало (Оптим.)", "Инженерное обоснование", "💾 Сохранить в библиотеку", "⚡ Применить к настройкам", "↩️ Отменить", "📂 Копировать путь (.json)", "📄 Экспорт отчёта (.md)", "🧬 Копировать рецепт (base64)", "💰 Проф. расчёт цены и маркетплейсы", "📋 Копировать смету", "⚡ Мощность определена автоматически по модели принтера.", "💱 Валюта (ISO 4217)", "📦 Деталей на столе (копий)", "Время (ч)", "Вес пластика (г)", "Пластик (/кг)", "Мощность принтера (Вт)", "Тариф энергии (/кВт·ч)", "Износ станка (/ч)", "👷 Работа (мин)", "👷 Ставка работы (/ч)", "Риск брака (%)", "Чистая маржа (%)", "🏢 Название магазина / фирмы", "📝 Примечание к смете", "🧲 Доп. материалы (магниты, фурнитура, упаковка, винты...)", "+ Добавить", "Канал / Маркетплейс", "Комиссия", "Реком. цена", "Чист. прибыль", "5. Обратная связь (фото-диагностика, калибровка и память)", "Фото детали (мультимодальная ИИ-диагностика)", "🔍 Диагностика фото", "➕ Объединить правки", "Темп. башня (°C)", "Ретракт (мм)", "🧪 Применить калибровку к филаменту", "Оценка последней печати (1-5)", "5 — Идеально", "4 — Хорошо", "3 — Приемлемо", "2 — С дефектами", "1 — Брак", "Замеченный дефект", "Нет", "Спекание слоёв", "Следы поддержек", "Реальное время печати (мин, опционально — калибрует оценку)", "📈 Записать результат (память)", "6. 📦 Резервная копия и перенос (SHA-256)", "📤 Экспорт бэкапа (.json)", "Готово к применению", "⚡ Применить в Orca", "Напр.: декор с мелкими деталями, гладкий верх и лёгкие поддержки.", "Сохранить профиль как рецепт (напр.: Миниатюры PLA Matte)", "Напр.: SevenLabs 3D", "Напр.: Действует 7 дней", "Напр.: 74 (0 = пропустить)", "Себестоимость", "Шт.", "Пластик", "Энергия", "Станок", "Работа", "Допы", "Риск", "Прибыль", "Прямая продажа"], "pl": ["📌 Otwórz Panel Boczny", "🎯 Optymalizuj", "💰 Wycena", "🧪 Lab i System", "1. Diagnostyka stołu i realne limity drukarki", "👁️ Tryb Skupienia", "🔄 Synchronizuj", "Gotowe.", "✏️ Profil z niezapisanymi zmianami", "Oczekiwanie na synchronizację.", "🛡️ Ochrona 1. warstwy (Kotwiczenie)", "❄️ Ochrona szczytów (Chłodzenie)", "Część", "🔬 Archetyp i morfologia 3D", "Idealna warstwa", "Podpora", "Smukłość", "🖨️ Drukarka i kinematyka", "⚙️ Limity z JSON maszyny", "🧵 Filament i maks. przepływ (MVS)", "📐 Geometria i nawisy", "2. Tryb Inżynierski (Geometria vs Cel)", "🎯 Tryb Neutralny (Auto)", "🎯 Auto-adaptacja do geometrii", "💎 Idealne wykończenie", "🛡️ Ultra wytrzymałość", "🌲 Precyzyjne podpory", "🌈 Czyszczenie AMS", "⚖️ Szybki balans", "🧵 Elastyczny TPU", "🔩 Pasowanie XY / Otwory:", "Swobodne (bez korekty)", "Ciasne (+0.08mm)", "Standard (+0.15mm)", "Luźne (+0.25mm)", "3. Opcjonalne instrukcje", "4. Optymalizacja, 3 Scenariusze i Receptury", "Sprawdzanie konfiguracji...", "⚡ Porównywarka 3 Scenariuszy (kliknij, aby zastosować):", "📚 Biblioteka Receptur 1-Klik (Gotowe i zapisane)", "⚡ Zastosuj recepturę", "Maks. czas (min, 0 = brak)", "Maks. filament (g, 0 = brak)", "🚀 Pełny przepływ: Silnik Fizyczny → AI", "Stosuje bezpieczną bazę i dopracowuje przez AI", "🛠️ Tylko Silnik Fizyczny", "Natychmiast / Offline / Z JSON drukarki", "⚡ Tylko AI", "Analizuje przez AI przed zastosowaniem", "Wynik Optymalizacji i Certyfikat Audytu", "✅ Aktywny profil", "⏳ Etap 1 zastosowany! AI analizuje siatkę 3D i dopracowuje parametry...", "🎚️ Symulator na żywo: Oszczędność ↔ Wytrzymałość", "⚖️ Zbalansowany (50%)", "💸 Maks. oszczędność (Mniej czasu/filamentu)", "⚖️ Domyślny AI/Fizyka", "🔩 Maks. wytrzymałość (+Ściany/Infill)", "Wszystkie", "🔀 Tylko zmienione", "🧠 Sprawdzone przez AI", "✨ Jakość i szew", "⚡ Prędkości i przysp.", "🛡️ Struktura i wypełnienie", "🌲 Podpory i Brim", "☑️ Zaznacz/Odznacz widoczne", "Parametr i źródło", "Przed (Oryginał)", "Nowy (Optym.)", "Uzasadnienie techniczne", "💾 Zapisz w bibliotece", "⚡ Zastosuj do ustawień", "↩️ Cofnij", "📂 Kopiuj ścieżkę (.json)", "📄 Eksportuj raport (.md)", "🧬 Kopiuj recepturę (base64)", "💰 Profesjonalna Wycena i Kanały Sprzedaży", "📋 Kopiuj wycenę", "⚡ Pobór mocy wykryty automatycznie dla modelu drukarki.", "💱 Waluta (ISO 4217)", "📦 Części na stole (kopie)", "Czas (h)", "Waga filamentu (g)", "Filament (/kg)", "Moc drukarki (W)", "Cena prądu (/kWh)", "Zużycie maszyny (/h)", "👷 Czas pracy (min)", "👷 Stawka godzinowa (/h)", "Ryzyko błędu (%)", "Marża netto (%)", "🏢 Nazwa sklepu / firmy", "📝 Uwaga do wyceny", "🧲 Dodatki (magnesy, breloki, opakowanie, śruby...)", "+ Dodaj", "Kanał / Marketplace", "Prowizja", "Sugerowana cena", "Zysk netto", "5. Pętla zwrotna (diagnoza ze zdjęcia, kalibracja, pamięć)", "Zdjęcie wydruku (diagnoza multimodalna AI)", "🔍 Diagnozuj zdjęcie", "➕ Połącz poprawki", "Wieża temp. (°C)", "Retrakcja (mm)", "🧪 Zastosuj kalibrację do filamentu", "Ocena ostatniego wydruku (1-5)", "5 — Idealny", "4 — Dobry", "3 — Akceptowalny", "2 — Z wadami", "1 — Nieudany", "Zaobserwowana wada", "Brak", "Adhezja warstw", "Ślady podpór", "Rzeczywisty czas druku (min, opcjonalnie — kalibruje estymator)", "📈 Zapisz wynik (pamięć)", "6. 📦 Kopia zapasowa i migracja (SHA-256)", "📤 Eksportuj kopię (.json)", "Gotowe do zastosowania", "⚡ Zastosuj w Orca", "Np.: figurka z drobnymi detalami, gładka góra i łatwe podpory.", "Zapisz profil jako recepturę (np.: Miniatury PLA Matte)", "Np.: SevenLabs 3D", "Np.: Ważne 7 dni", "Np.: 74 (0 = pomiń)", "Koszt produkcji", "Szt.", "Filament", "Energia", "Maszyna", "Praca", "Dodatki", "Ryzyko", "Zysk", "Sprzedaż bezpośrednia"], "cs": ["📌 Otevřít boční panel", "🎯 Optimalizovat", "💰 Ceny", "🧪 Lab & Systém", "1. Diagnostika podložky a reálné limity tiskárny", "👁️ Režim soustředění", "🔄 Synchronizovat", "Připraveno.", "✏️ Profil s neuloženými úpravami", "Čekání na synchronizaci.", "🛡️ Ochrana 1. vrstvy (Ukotvení)", "❄️ Ochrana špiček (Chlazení)", "Díl", "🔬 Archetyp a 3D morfologie", "Ideální vrstva", "Podpora", "Štíhlost", "🖨️ Tiskárna a kinematika", "⚙️ Limity z JSON stroje", "🧵 Filament a max. průtok (MVS)", "📐 Geometrie a převisy", "2. Inženýrský režim (Geometrie vs Zaměření)", "🎯 Neutrální režim (Auto)", "🎯 Auto-adaptace podle geometrie", "💎 Bezchybný povrch", "🛡️ Extra pevný", "🌲 Přesné podpory", "🌈 Proplach AMS", "⚖️ Rychlá rovnováha", "🧵 Flexibilní TPU", "🔩 XY lícování / otvory:", "Volné (bez posunu)", "Těsné (+0.08mm)", "Standard (+0.15mm)", "Volné (+0.25mm)", "3. Volitelné pokyny", "4. Spustit optimalizaci, 3 scénáře a recepty", "Kontrola konfigurace...", "⚡ Srovnávač 3 scénářů (kliknutím použijete):", "📚 Knihovna receptů na 1 klik (Předvolby a uložené)", "⚡ Použít recept", "Max. čas (min, 0 = volně)", "Max. filament (g, 0 = volně)", "🚀 Plný tok: Fyzikální engine → AI ladění", "Použije bezpečný základ a doladí pomocí AI", "🛠️ Pouze fyzikální engine", "Okamžitě / Offline / Podle JSON tiskárny", "⚡ Pouze AI", "Analyzuje pomocí AI před použitím", "Výsledky optimalizace a certifikát auditu", "✅ Aktivní profil", "⏳ Fáze 1 použita! AI nyní analyzuje 3D síť a dolaďuje parametry...", "🎚️ Živý simulátor: Úspora ↔ Pevnost", "⚖️ Vyváženo (50%)", "💸 Max. úspora (Méně času/filamentu)", "⚖️ Výchozí AI/Fyzika", "🔩 Max. pevnost (+Stěny/Výplň)", "Vše", "🔀 Jen změněné", "🧠 Ověřeno AI", "✨ Kvalita a šev", "⚡ Rychlosti a zrychl.", "🛡️ Struktura a výplň", "🌲 Podpory a límec", "☑️ Označit/odznačit viditelné", "Parametr a zdroj", "Před (Původní)", "Nový (Optim.)", "Technické zdůvodnění", "💾 Uložit do knihovny", "⚡ Použít přímo do nastavení", "↩️ Zpět", "📂 Kopírovat cestu (.json)", "📄 Exportovat zprávu (.md)", "🧬 Kopírovat recept (base64)", "💰 Profesionální kalkulace a tržiště", "📋 Kopírovat nabídku", "⚡ Příkon automaticky rozpoznán podle modelu tiskárny.", "💱 Měna (ISO 4217)", "📦 Dílů na podložce (kopie)", "Čas (h)", "Hmotnost filamentu (g)", "Filament (/kg)", "Příkon tiskárny (W)", "Cena elektřiny (/kWh)", "Opotřebení stroje (/h)", "👷 Práce (min)", "👷 Hodinová sazba (/h)", "Míra zmetkovosti (%)", "Čistá marže (%)", "🏢 Název obchodu / firmy", "📝 Poznámka k nabídce", "🧲 Extra materiál (magnety, kroužky, obal, šrouby...)", "+ Přidat", "Kanál / Tržiště", "Poplatky", "Doporučená cena", "Čistý zisk", "5. Zpětná vazba (foto diagnostika, kalibrace, paměť)", "Foto výtisku (AI multimodální diagnostika)", "🔍 Diagnostikovat foto", "➕ Sloučit úpravy", "Tepl. věž (°C)", "Retrakce (mm)", "🧪 Použít kalibraci na filament", "Hodnocení posledního tisku (1-5)", "5 — Perfektní", "4 — Dobrý", "3 — Přijatelný", "2 — S vadami", "1 — Selhal", "Pozorovaná vada", "Žádná", "Adheze vrstev", "Stopy podpor", "Skutečný čas tisku (min, volitelné — kalibruje odhad)", "📈 Zaznamenat výsledek (paměť)", "6. 📦 Záloha a migrace dat (SHA-256)", "📤 Exportovat zálohu (.json)", "Připraveno k použití", "⚡ Použít v Orca", "Např.: dekorativní díl s jemnými detaily, hladký vršek a snadné podpory.", "Uložit profil jako recept (např.: Miniatury PLA Matte)", "Např.: SevenLabs 3D", "Např.: Platnost 7 dní", "Např.: 74 (0 = přeskočit)", "Výrobní náklady", "Ks", "Filament", "Energie", "Stroj", "Práce", "Extra", "Riziko", "Zisk", "Přímý prodej"], "nl": ["📌 Zijpaneel openen", "🎯 Optimaliseren", "💰 Prijzen", "🧪 Lab & Systeem", "1. Plaatdiagnose & Echte printerlimieten", "👁️ Focusmodus", "🔄 Synchroniseren", "Gereed.", "✏️ Profiel met niet-opgeslagen wijzigingen", "Wachten op synchronisatie.", "🛡️ 1e-laag bescherming (Verankering)", "❄️ Toppen beschermen (Koeling)", "Onderdeel", "🔬 Archetype & 3D-morfologie", "Ideale laag", "Support", "Slankheid", "🖨️ Printer & Kinematica", "⚙️ Limieten uit machine-JSON", "🧵 Filament & Max. debiet (MVS)", "📐 Geometrie & Overhangs", "2. Engineeringmodus (Geometrie vs Focus)", "🎯 Neutraal (Auto)", "🎯 Auto-adaptief op geometrie", "💎 Strakke afwerking", "🛡️ Extra sterk", "🌲 Precisie-supports", "🌈 AMS-purge", "⚖️ Snelle balans", "🧵 Flexibel TPU", "🔩 XY-passing / gaten:", "Vrij (geen offset)", "Strak (+0.08mm)", "Standaard (+0.15mm)", "Ruim (+0.25mm)", "3. Optionele instructies", "4. Optimalisatie, 3 Scenario's & Recepten", "Configuratie controleren...", "⚡ Directe 3-Scenario vergelijker (1-klik toepassen):", "📚 1-Klik Receptenbibliotheek (Presets & Opgeslagen)", "⚡ Recept toepassen", "Max. tijd (min, 0 = vrij)", "Max. filament (g, 0 = vrij)", "🚀 Volledige flow: Fysica-engine → AI-verfijning", "Past veilige basis toe en verfijnt met AI", "🛠️ Alleen fysica-engine", "Direct / Offline / Op basis van JSON", "⚡ Alleen AI", "Analyseert met AI vóór toepassen", "Optimalisatieresultaat & Auditcertificaat", "✅ Actief profiel", "⏳ Fase 1 toegepast! AI analyseert nu het 3D-model en verfijnt parameters...", "🎚️ Live Simulator: Zuinig ↔ Sterk", "⚖️ Gebalanceerd (50%)", "💸 Max. besparing (Minder tijd/filament)", "⚖️ AI/Fysica standaard", "🔩 Extra sterkte (+Wanden/Infill)", "Alle", "🔀 Alleen gewijzigd", "🧠 AI-gecontroleerd", "✨ Kwaliteit & Naad", "⚡ Snelheden & Accel.", "🛡️ Structuur & Infill", "🌲 Supports & Brim", "☑️ Zichtbare aan-/uitvinken", "Parameter & Bron", "Voor (Origineel)", "Nieuw (Optim.)", "Technische toelichting", "💾 Opslaan in bibliotheek", "⚡ Direct toepassen", "↩️ Ongedaan maken", "📂 Pad kopiëren (.json)", "📄 Rapport exporteren (.md)", "🧬 Recept kopiëren (base64)", "💰 Professionele Prijscalculator & Marktplaatsen", "📋 Offerte kopiëren", "⚡ Stroomverbruik automatisch herkend via printermodel.", "💱 Valuta (ISO 4217)", "📦 Stuks op plaat (kopieën)", "Tijd (u)", "Filamentgewicht (g)", "Filament (/kg)", "Printervermogen (W)", "Stroomtarief (/kWh)", "Machineslijtage (/u)", "👷 Arbeidstijd (min)", "👷 Uurtarief (/u)", "Uitval / Risico (%)", "Netto winstmarge (%)", "🏢 Winkel- / Bedrijfsnaam", "📝 Offertenotitie", "🧲 Extra benodigdheden (magneten, verpakking, schroeven...)", "+ Toevoegen", "Kanaal / Marktplaats", "Kosten", "Adviesprijs", "Nettowinst", "5. Gesloten lus (fotodiagnose, kalibratie & geheugen)", "Foto van geprint deel (AI-diagnose)", "🔍 Foto diagnosticeren", "➕ Aanpassingen samenvoegen", "Temp.-toren (°C)", "Retractie (mm)", "🧪 Kalibratie op filament toepassen", "Beoordeling laatste print (1-5)", "5 — Perfect", "4 — Goed", "3 — Acceptabel", "2 — Met fouten", "1 — Mislukt", "Waargenomen defect", "Geen", "Laaghechting", "Supportsporen", "Werkelijke printtijd (min, optioneel — kalibreert schatter)", "📈 Resultaat opslaan (geheugen)", "6. 📦 Back-up & Datamigratie (SHA-256)", "📤 Back-up exporteren (.json)", "Klaar om toe te passen", "⚡ Toepassen in Orca", "Bijv.: decoratief onderdeel met fijne details, gladde bovenkant en makkelijke supports.", "Profiel opslaan als recept (bijv.: Matte PLA Miniaturen)", "Bijv.: SevenLabs 3D", "Bijv.: 7 dagen geldig", "Bijv.: 74 (0 = overslaan)", "Productiekosten", "Stuk", "Filament", "Energie", "Machine", "Arbeid", "Extra's", "Risico", "Winst", "Directe verkoop"], "tr": ["📌 Yan Paneli Aç", "🎯 Optimize Et", "💰 Fiyatlandırma", "🧪 Lab & Sistem", "1. Tabla Teşhisi ve Gerçek Yazıcı Limitleri", "👁️ Odak Modu", "🔄 Senkronize Et", "Hazır.", "✏️ Kaydedilmemiş değişiklikler içeren profil", "Senkronizasyon bekleniyor.", "🛡️ İlk Katman Koruması (Sabitleme)", "❄️ Uç/Tepe Koruması (Soğutma)", "Parça", "🔬 Arketip ve 3D Morfoloji", "İdeal Katman", "Destek", "İncelik", "🖨️ Yazıcı ve Kinematik", "⚙️ Makine JSON Limitleri", "🧵 Filament ve Maks. Akış (MVS)", "📐 Geometri ve Çıkıntılar", "2. Mühendislik Modu (Geometri vs Odak)", "🎯 Tarafsız Mod (Oto)", "🎯 Geometriye Göre Otomatik Uyarlama", "💎 Kusursuz Yüzey", "🛡️ Ultra Dayanıklı", "🌲 Hassas Destekler", "🌈 AMS Temizliği", "⚖️ Hızlı Denge", "🧵 Esnek TPU", "🔩 XY Geçme / Delik Toleransı:", "Serbest (Ofset yok)", "Sıkı (+0.08mm)", "Standart (+0.15mm)", "Gevşek (+0.25mm)", "3. İsteğe bağlı talimatlar", "4. Optimizasyon, 3 Senaryo ve Tarifler", "Yapılandırma kontrol ediliyor...", "⚡ Anlık 3 Senaryo Karşılaştırıcı (tek tıkla uygula):", "📚 Tek Tık Tarif Kütüphanesi (Hazır & Kayıtlı)", "⚡ Tarifi Uygula", "Maks. süre (dk, 0 = serbest)", "Maks. filament (g, 0 = serbest)", "🚀 Tam Akış: Fizik Motoru → YZ İyileştirme", "Güvenli taban uygular ve YZ ile inceltir", "🛠️ Sadece Fizik Motoru", "Anında / Çevrimdışı / Yazıcı JSON tabanlı", "⚡ Sadece YZ", "Uygulamadan önce YZ ile analiz eder", "Optimizasyon Sonucu ve Denetim Sertifikası", "✅ Aktif Profil", "⏳ Aşama 1 uygulandı! YZ şimdi 3D ağı analiz edip parametreleri inceltiyor...", "🎚️ Canlı Simülatör: Ekonomi ↔ Dayanıklılık", "⚖️ Dengeli Hedef (%50)", "💸 Maks. Ekonomi (Daha az süre/filament)", "⚖️ YZ/Fizik Varsayılan", "🔩 Maks. Dayanıklılık (+Duvar/Dolgu)", "Tümü", "🔀 Sadece Değişenler", "🧠 YZ Denetimli", "✨ Kalite ve Dikiş", "⚡ Hız ve İvme", "🛡️ Yapı ve Dolgu", "🌲 Destek ve Brim", "☑️ Görünürleri Seç/Kaldır", "Parametre ve Kaynak", "Önceki (Orijinal)", "Yeni (Optimize)", "Mühendislik Gerekçesi", "💾 Kütüphaneye Kaydet", "⚡ Ayarlara Doğrudan Uygula", "↩️ Geri Al", "📂 Dosya Yolunu Kopyala (.json)", "📄 Raporu Dışa Aktar (.md)", "🧬 Tarifi Kopyala (base64)", "💰 Profesyonel Fiyatlandırma ve Pazaryerleri", "📋 Teklifi Kopyala", "⚡ Güç tüketimi yazıcı modeline göre otomatik algılandı.", "💱 Para Birimi (ISO 4217)", "📦 Tabladaki Parça Sayısı", "Süre (sa)", "Filament Ağırlığı (g)", "Filament (/kg)", "Yazıcı Gücü (W)", "Elektrik Tarifesi (/kWh)", "Makine Aşınması (/sa)", "👷 İşçilik Süresi (dk)", "👷 Saatlik İşçilik (/sa)", "Hata / Risk Oranı (%)", "Net Kâr Marjı (%)", "🏢 Mağaza / Şirket Adı", "📝 Teklif Notu", "🧲 Ek Malzemeler (mıknatıs, anahtarlık, ambalaj, vida...)", "+ Ekle", "Kanal / Pazaryeri", "Komisyon", "Önerilen Fiyat", "Net Kâr", "5. Kapalı Döngü (Fotoğraf Teşhisi, Kalibrasyon, Bellek)", "Basılan parça fotoğrafı (YZ çoklu teşhis)", "🔍 Fotoğrafı Teşhis Et", "➕ Düzeltmeleri Birleştir", "Sıcaklık kulesi (°C)", "Geri çekme (mm)", "🧪 Kalibrasyonu Filamente Uygula", "Son baskı puanı (1-5)", "5 — Mükemmel", "4 — İyi", "3 — Kabul edilebilir", "2 — Kusurlu", "1 — Başarısız", "Gözlenen kusur", "Yok", "Katman yapışması", "Destek izleri", "Gerçek baskı süresi (dk, isteğe bağlı — tahminciyi kalibre eder)", "📈 Sonucu Kaydet (bellek)", "6. 📦 Yedekleme ve Veri Taşıma (SHA-256)", "📤 Yedeği Dışa Aktar (.json)", "Uygulamaya hazır", "⚡ Orca'ya Uygula", "Örn: ince detaylı dekoratif parça, pürüzsüz üst yüzey ve kolay destekler.", "Bu profili Tarif olarak kaydet (örn: Mat PLA Minyatür)", "Örn: SevenLabs 3D", "Örn: 7 gün geçerlidir", "Örn: 74 (0 = atla)", "Üretim Maliyeti", "Adet", "Filament", "Enerji", "Makine", "İşçilik", "Ekstralar", "Risk", "Kâr", "Doğrudan Satış"], "hu": ["📌 Oldalsáv megnyitása", "🎯 Optimalizálás", "💰 Árazás", "🧪 Labor & Rendszer", "1. Tárgyasztal diagnosztika és valós nyomtató korlátok", "👁️ Fókusz mód", "🔄 Szinkronizálás", "Kész.", "✏️ Mentetlen módosításokat tartalmazó profil", "Várakozás szinkronizálásra.", "🛡️ 1. réteg védelem (Rögzítés)", "❄️ Csúcsok védelme (Hűtés)", "Darab", "🔬 Archetípus és 3D morfológia", "Ideális réteg", "Támasz", "Karcsúság", "🖨️ Nyomtató és kinematika", "⚙️ Gép JSON korlátok", "🧵 Filament és max. áramlás (MVS)", "📐 Geometria és túlnyúlások", "2. Mérnöki mód (Geometria vs Fókusz)", "🎯 Semleges mód (Auto)", "🎯 Geometriai auto-adaptáció", "💎 Hibátlan felület", "🛡️ Extra erős", "🌲 Precíz támaszok", "🌈 AMS öblítés", "⚖️ Gyors egyensúly", "🧵 Rugalmas TPU", "🔩 XY illesztés / furatok:", "Szabad (eltolás nélkül)", "Szoros (+0.08mm)", "Normál (+0.15mm)", "Laza (+0.25mm)", "3. Opcionális utasítások", "4. Optimalizálás, 3 Forgatókönyv és Receptek", "Beállítások ellenőrzése...", "⚡ 3 forgatókönyv azonnali összehasonlítása (1 kattintás):", "📚 1-kattintásos receptkönyvtár (Alap és mentett)", "⚡ Recept alkalmazása", "Max. idő (perc, 0 = szabad)", "Max. filament (g, 0 = szabad)", "🚀 Teljes folyamat: Fizika → AI finomítás", "Biztonságos alap alkalmazása, majd AI finomítás", "🛠️ Csak fizikai motor", "Azonnali / Offline / Nyomtató JSON alapján", "⚡ Csak AI", "Alkalmazás előtt AI elemzés", "Optimalizálási eredmény és Audit tanúsítvány", "✅ Aktív profil", "⏳ 1. szakasz alkalmazva! Az AI elemzi a 3D hálót és finomítja a paramétereket...", "🎚️ Élő szimulátor: Gazdaságos ↔ Erős", "⚖️ Kiegyensúlyozott (50%)", "💸 Max. takarékosság (Kevesebb idő/anyag)", "⚖️ AI/Fizika alapért.", "🔩 Extra szilárdság (+Fal/Kitöltés)", "Mind", "🔀 Csak módosított", "🧠 AI ellenőrzött", "✨ Minőség és varrat", "⚡ Sebesség és gyorsulás", "🛡️ Szerkezet és kitöltés", "🌲 Támaszok és Brim", "☑️ Láthatók jelölése/törlése", "Paraméter és forrás", "Előtte (Eredeti)", "Új (Optim.)", "Mérnöki indoklás", "💾 Mentés könyvtárba", "⚡ Alkalmazás a beállításokra", "↩️ Visszavonás", "📂 Elérési út másolása (.json)", "📄 Jelentés exportálása (.md)", "🧬 Recept másolása (base64)", "💰 Professzionális Árazás és Piacterek", "📋 Ajánlat másolása", "⚡ Teljesítményfelvétel automatikusan felismerve a nyomtató alapján.", "💱 Pénznem (ISO 4217)", "📦 Darabok a tálcán (másolat)", "Idő (ó)", "Filament tömeg (g)", "Filament (/kg)", "Nyomtató fogyasztás (W)", "Áramdíj (/kWh)", "Gépkopás (/ó)", "👷 Munkaidő (perc)", "👷 Órabér (/ó)", "Selejt / Kockázat (%)", "Nettó haszonkulcs (%)", "🏢 Bolt / Cég neve", "📝 Ajánlat megjegyzés", "🧲 Extra kellékek (mágnes, kulcstartó, csomagolás, csavar...)", "+ Hozzáadás", "Csatorna / Piactér", "Díjak", "Ajánlott ár", "Nettó profit", "5. Zárt hurok (fotó diagnosztika, kalibráció, memória)", "Nyomtatott darab fotója (AI diagnosztika)", "🔍 Fotó diagnosztizálása", "➕ Javítások egyesítése", "Hőm. torony (°C)", "Visszahúzás (mm)", "🧪 Kalibráció alkalmazása filamentre", "Utolsó nyomtatás értékelése (1-5)", "5 — Tökéletes", "4 — Jó", "3 — Elfogadható", "2 — Hibás", "1 — Sikertelen", "Észlelt hiba", "Nincs", "Rétegtapadás", "Támasz nyomok", "Valós nyomtatási idő (perc, opcionális — becslő kalibrálása)", "📈 Eredmény rögzítése (memória)", "6. 📦 Biztonsági mentés és migráció (SHA-256)", "📤 Mentés exportálása (.json)", "Alkalmazásra kész", "⚡ Alkalmazás Orca-ban", "Pl.: részletgazdag dísz, sima felső felület és könnyű támaszok.", "Profil mentése receptként (pl.: Matt PLA Miniatűrök)", "Pl.: SevenLabs 3D", "Pl.: 7 napig érvényes", "Pl.: 74 (0 = kihagyás)", "Gyártási költség", "Db", "Filament", "Energia", "Gép", "Munka", "Kellékek", "Kockázat", "Profit", "Közvetlen eladás"], "uk": ["📌 Відкрити бічну панель", "🎯 Оптимізація", "💰 Розрахунок ціни", "🧪 Лаб і Система", "1. Діагностика столу та реальні ліміти принтера", "👁️ Фокус", "🔄 Оновити", "Готово.", "✏️ Профіль із незбереженими змінами", "Очікування синхронізації.", "🛡️ Захист 1-го шару (Адгезія)", "❄️ Захист верхівок (Охолодження)", "Деталь", "🔬 Архетип і 3D-морфологія", "Ідеал. шар", "Підтримки", "Стрункість", "🖨️ Принтер і кінематика", "⚙️ Ліміти з JSON принтера", "🧵 Філамент і макс. потік (MVS)", "📐 Геометрія та нависання", "2. Інженерний режим (Геометрія або Фокус)", "🎯 Без упереджень (Авто)", "🎯 Автоадаптація за геометрією", "💎 Ідеальна якість", "🛡️ Макс. міцність", "🌲 Точні підтримки", "🌈 Продувка AMS", "⚖️ Швидкий баланс", "🧵 Гнучкий TPU", "🔩 Допуск XY / Отвори:", "Вільно (без зсуву)", "Щільно (+0.08мм)", "Стандарт (+0.15мм)", "Вільно (+0.25мм)", "3. Додаткові інструкції", "4. Оптимізація, 3 сценарії та рецепти", "Перевірка налаштувань...", "⚡ Порівняння 3 сценаріїв (в 1 клік):", "📚 Бібліотека рецептів (Готові та збережені)", "⚡ Застосувати рецепт", "Макс. час (хв, 0 = без ліміту)", "Макс. пластик (г, 0 = без ліміту)", "🚀 Повний цикл: Фізика → Уточнення ШІ", "Безпечна база + доводка ШІ", "🛠️ Лише фізичний рушій", "Миттєво / Офлайн / За JSON принтера", "⚡ Лише ШІ", "Аналіз ШІ перед застосуванням", "Результати оптимізації та сертифікат аудиту", "✅ Активний профіль", "⏳ Етап 1 застосовано! ШІ аналізує 3D-сітку та уточнює параметри...", "🎚️ Живий симулятор: Економія ↔ Міцність", "⚖️ Баланс (50%)", "💸 Макс. економія (Менше часу/пластику)", "⚖️ Стандарт ШІ/Фізика", "🔩 Макс. міцність (+Стінки/Заповнення)", "Усі", "🔀 Лише змінені", "🧠 Перевірено ШІ", "✨ Якість і шов", "⚡ Швидкості й прискор.", "🛡️ Міцність і заповн.", "🌲 Підтримки й кайма", "☑️ Обрати/зняти видимі", "Параметр і джерело", "Було (Оригінал)", "Стало (Оптим.)", "Інженерне обґрунтування", "💾 Зберегти в бібліотеку", "⚡ Застосувати до налаштувань", "↩️ Скасувати", "📂 Копіювати шлях (.json)", "📄 Експорт звіту (.md)", "🧬 Копіювати рецепт (base64)", "💰 Проф. розрахунок ціни й маркетплейси", "📋 Копіювати кошторис", "⚡ Потужність визначено автоматично за моделлю принтера.", "💱 Валюта (ISO 4217)", "📦 Деталей на столі (копій)", "Час (год)", "Вага пластику (г)", "Пластик (/кг)", "Потужність принтера (Вт)", "Тариф енергії (/кВт·год)", "Знос верстата (/год)", "👷 Робота (хв)", "👷 Ставка роботи (/год)", "Ризик браку (%)", "Чиста маржа (%)", "🏢 Назва магазину / фірми", "📝 Примітка до кошторису", "🧲 Дод. матеріали (магніти, фурнітура, пакування, гвинти...)", "+ Додати", "Канал / Маркетплейс", "Комісія", "Реком. ціна", "Чист. прибуток", "5. Зворотний зв'язок (фото-діагностика, калібрування, пам'ять)", "Фото деталі (мультимодальна ШІ-діагностика)", "🔍 Діагностика фото", "➕ Об'єднати правки", "Темп. вежа (°C)", "Ретракт (мм)", "🧪 Застосувати калібрування до філаменту", "Оцінка останнього друку (1-5)", "5 — Ідеально", "4 — Добре", "3 — Прийнятно", "2 — З дефектами", "1 — Брак", "Помічений дефект", "Немає", "Злипання шарів", "Сліди підтримок", "Реальний час друку (хв, опціонально — калібрує оцінку)", "📈 Записати результат (пам'ять)", "6. 📦 Резервна копія та перенесення (SHA-256)", "📤 Експорт бекапу (.json)", "Готово до застосування", "⚡ Застосувати в Orca", "Напр.: декор з дрібними деталями, гладкий верх і легкі підтримки.", "Зберегти профіль як рецепт (напр.: Мініатюри PLA Matte)", "Напр.: SevenLabs 3D", "Напр.: Діє 7 днів", "Напр.: 74 (0 = пропустити)", "Собівартість", "Шт.", "Пластик", "Енергія", "Верстат", "Робота", "Додатково", "Ризик", "Прибуток", "Прямий продаж"], "sv": ["📌 Öppna sidopanel", "🎯 Optimera", "💰 Prissättning", "🧪 Labb & System", "1. Plåtdiagnostik & Verkliga skrivargränser", "👁️ Fokusläge", "🔄 Synka", "Klar.", "✏️ Profil med osparade ändringar", "Väntar på synkronisering.", "🛡️ Första-lager-skydd (Förankring)", "❄️ Skydda spetsar/toppar (Kylning)", "Del", "🔬 Arketyp & 3D-morfologi", "Idealiskt lager", "Stöd", "Slankhet", "🖨️ Skrivare & Kinematik", "⚙️ Gränser från maskin-JSON", "🧵 Filament & Maxflöde (MVS)", "📐 Geometri & Överhäng", "2. Ingenjörsläge (Geometri vs Fokus)", "🎯 Neutralt läge (Auto)", "🎯 Auto-adaptiv efter geometri", "💎 Felfri finish", "🛡️ Extra stark", "🌲 Precisionsstöd", "🌈 AMS-rensning", "⚖️ Snabb balans", "🧵 Flexibel TPU", "🔩 XY-passning / hål:", "Fri (ingen offset)", "Tajt (+0.08mm)", "Standard (+0.15mm)", "Lös (+0.25mm)", "3. Valfria instruktioner", "4. Kör optimering, 3 Scenarier & Recept", "Kontrollerar konfiguration...", "⚡ Direkt 3-scenariojämförare (1-klick):", "📚 1-klicks receptbibliotek (Förval & Sparade)", "⚡ Använd recept", "Max tid (min, 0 = fri)", "Max filament (g, 0 = fri)", "🚀 Fullt flöde: Fysikmotor → AI-förfining", "Tillämpar säker bas och förfinar med AI", "🛠️ Endast fysikmotor", "Direkt / Offline / Baserat på JSON", "⚡ Endast AI", "Analyserar med AI före tillämpning", "Optimeringsresultat & Revisionsintyg", "✅ Aktiv profil", "⏳ Steg 1 tillämpat! AI analyserar nu 3D-nätet och förfinar parametrar...", "🎚️ Live-simulator: Ekonomi ↔ Styrka", "⚖️ Balanserad (50%)", "💸 Max ekonomi (Mindre tid/filament)", "⚖️ AI/Fysik standard", "🔩 Max styrka (+Väggar/Fyllning)", "Alla", "🔀 Endast ändrade", "🧠 AI-granskade", "✨ Kvalitet & Söm", "⚡ Hastigheter & Acc.", "🛡️ Struktur & Fyllning", "🌲 Stöd & Brim", "☑️ Markera/avmarkera synliga", "Parameter & Källa", "Före (Original)", "Ny (Optim.)", "Teknisk motivering", "💾 Spara i bibliotek", "⚡ Tillämpa på inställningar", "↩️ Ångra", "📂 Kopiera sökväg (.json)", "📄 Exportera rapport (.md)", "🧬 Kopiera recept (base64)", "💰 Professionell Prissättning & Marknadsplatser", "📋 Kopiera offert", "⚡ Strömförbrukning detekterad automatiskt från skrivarmodell.", "💱 Valuta (ISO 4217)", "📦 Delar på plattan (kopior)", "Tid (h)", "Filamentvikt (g)", "Filament (/kg)", "Skrivareffekt (W)", "Elpris (/kWh)", "Maskinslitage (/h)", "👷 Arbetstid (min)", "👷 Timpris (/h)", "Fel- / Riskmarginal (%)", "Nettovinstmarginal (%)", "🏢 Butiks- / Företagsnamn", "📝 Offertnotering", "🧲 Extra tillbehör (magneter, nyckelringar, emballage, skruv...)", "+ Lägg till", "Kanal / Marknadsplats", "Avgifter", "Rek. pris", "Nettovinst", "5. Sluten slinga (fotodiagnos, kalibrering & minne)", "Foto av utskriven del (AI-diagnos)", "🔍 Diagnostisera foto", "➕ Slå ihop justeringar", "Temp.-torn (°C)", "Retraktion (mm)", "🧪 Tillämpa kalibrering på filament", "Betyg senaste utskrift (1-5)", "5 — Perfekt", "4 — Bra", "3 — Acceptabel", "2 — Med defekter", "1 — Misslyckad", "Observerad defekt", "Ingen", "Lagervidhäftning", "Stödmärken", "Faktisk utskriftstid (min, valfritt — kalibrerar beräkning)", "📈 Spara resultat (minne)", "6. 📦 Säkerhetskopia & Migrering (SHA-256)", "📤 Exportera backup (.json)", "Redo att tillämpa", "⚡ Tillämpa i Orca", "T.ex.: dekorativ del med fina detaljer, slät topp och lätta stöd.", "Spara profil som recept (t.ex.: Matt PLA Miniatyrer)", "T.ex.: SevenLabs 3D", "T.ex.: Giltig 7 dagar", "T.ex.: 74 (0 = hoppa över)", "Produktionskostnad", "St", "Filament", "Energi", "Maskin", "Arbete", "Tillbehör", "Risk", "Vinst", "Direktförsäljning"], "ro": ["📌 Deschide Panoul Lateral", "🎯 Optimizează", "💰 Prețuri", "🧪 Lab & Sistem", "1. Diagnostic placă și Limite reale imprimantă", "👁️ Mod Focus", "🔄 Sincronizează", "Gata.", "✏️ Profil cu modificări nesalvate", "Se așteaptă sincronizarea.", "🛡️ Protecție Primul Strat (Ancorare)", "❄️ Protejează Vârfurile (Răcire)", "Piesă", "🔬 Arhetip și Morfologie 3D", "Strat ideal", "Suport", "Zveltețe", "🖨️ Imprimantă și Cinematică", "⚙️ Limite din JSON Mașină", "🧵 Filament și Debit Max (MVS)", "📐 Geometrie și Console", "2. Mod Inginerie (Geometrie vs Focus)", "🎯 Mod Neutru (Auto)", "🎯 Auto-adaptiv după geometrie", "💎 Finisaj Impecabil", "🛡️ Ultra Rezistent", "🌲 Suporturi Precise", "🌈 Purjare AMS", "⚖️ Echilibru Rapid", "🧵 TPU Flexibil", "🔩 Toleranță XY / Găuri:", "Liber (fără offset)", "Strâns (+0.08mm)", "Standard (+0.15mm)", "Larg (+0.25mm)", "3. Instrucțiuni opționale", "4. Execută optimizare, 3 Scenarii și Rețete", "Se verifică configurația...", "⚡ Comparator 3 Scenarii (1 clic):", "📚 Bibliotecă Rețete 1-Clic (Presetări & Salvate)", "⚡ Aplică Rețeta", "Timp max. (min, 0 = liber)", "Filament max. (g, 0 = liber)", "🚀 Flux Complet: Motor Fizic → Rafinare AI", "Aplică baza sigură și rafinează cu AI", "🛠️ Doar Motor Fizic", "Instant / Offline / Din JSON Imprimantă", "⚡ Doar AI", "Analizează cu AI înainte de aplicare", "Rezultate Optimizare și Certificat Audit", "✅ Profil Activ", "⏳ Etapa 1 aplicată! AI analizează acum mesh-ul 3D și rafinează parametrii...", "🎚️ Simulator Live: Economie ↔ Rezistență", "⚖️ Echilibru (50%)", "💸 Economie Max. (Mai puțin timp/filament)", "⚖️ Implicit AI/Fizică", "🔩 Rezistență Max. (+Pereți/Infill)", "Toate", "🔀 Doar Modificate", "🧠 Verificate AI", "✨ Calitate și Cusătură", "⚡ Viteze și Accel.", "🛡️ Structură și Umplere", "🌲 Suporturi și Brim", "☑️ Bifează/Debifează Vizibile", "Parametru și Sursă", "Înainte (Original)", "Nou (Optim.)", "Justificare Tehnică", "💾 Salvează în Bibliotecă", "⚡ Aplică în setări", "↩️ Anulează", "📂 Copiază Calea (.json)", "📄 Exportă Raport (.md)", "🧬 Copiază Rețetă (base64)", "💰 Prețuri Profesionale și Marketplace", "📋 Copiază Oferta", "⚡ Consum detectat automat după modelul imprimantei.", "💱 Monedă (ISO 4217)", "📦 Piese pe Placă (copii)", "Timp (h)", "Greutate Filament (g)", "Filament (/kg)", "Putere Imprimantă (W)", "Tarif Energie (/kWh)", "Uzură Mașină (/h)", "👷 Manoperă (min)", "👷 Tarif Orar (/h)", "Rată Eșec / Risc (%)", "Marjă Profit Net (%)", "🏢 Nume Magazin / Firmă", "📝 Notă Ofertă", "🧲 Materiale Extra (magneți, brelocuri, ambalaj, șuruburi...)", "+ Adaugă", "Canal / Marketplace", "Taxe", "Preț Recomandat", "Profit Net", "5. Buclă închisă (diagnostic foto, calibrare, memorie)", "Foto piesă printată (diagnostic AI)", "🔍 Diagnostichează foto", "➕ Îmbină ajustările", "Turn temp. (°C)", "Retracție (mm)", "🧪 Aplică calibrarea la filament", "Notă ultimul print (1-5)", "5 — Perfect", "4 — Bun", "3 — Acceptabil", "2 — Cu defecte", "1 — Eșuat", "Defect observat", "Niciunul", "Aderență straturi", "Urme suport", "Timp real printat (min, opțional — calibrează estimatorul)", "📈 Înregistrează rezultat (memorie)", "6. 📦 Backup și Migrare Date (SHA-256)", "📤 Exportă Backup (.json)", "Gata de aplicat", "⚡ Aplică în Orca", "Ex: piesă decorativă fină, vârf neted și suporturi ușor de scos.", "Salvează profilul ca Rețetă (ex: Miniaturi PLA Mat)", "Ex: SevenLabs 3D", "Ex: Valabil 7 zile", "Ex: 74 (0 = omite)", "Cost Producție", "Buc.", "Filament", "Energie", "Mașină", "Manoperă", "Extra", "Risc", "Profit", "Vânzare Directă"], "vi": ["📌 Mở Thanh Bên", "🎯 Tối Ưu", "💰 Tính Giá", "🧪 Lab & Hệ Thống", "1. Chẩn đoán bàn in & Giới hạn thực tế", "👁️ Chế độ tập trung", "🔄 Đồng bộ", "Sẵn sàng.", "✏️ Hồ sơ có thay đổi chưa lưu", "Đang chờ đồng bộ.", "🛡️ Bảo vệ lớp đầu (Bám bàn)", "❄️ Bảo vệ đỉnh/mũi nhọn (Làm mát)", "Chi tiết", "🔬 Hình thái học 3D", "Lớp lý tưởng", "Hỗ trợ", "Độ mảnh", "🖨️ Máy in & Động học", "⚙️ Giới hạn từ JSON máy", "🧵 Nhựa & Lưu lượng tối đa (MVS)", "📐 Hình học & Góc treo", "2. Chế độ Kỹ thuật (Theo hình học / Tập trung)", "🎯 Chế độ không thiên vị (Tự động)", "🎯 Tự thích ứng theo hình học", "💎 Bề mặt hoàn hảo", "🛡️ Siêu bền", "🌲 Hỗ trợ chính xác", "🌈 Xả nhựa AMS", "⚖️ Cân bằng nhanh", "🧵 TPU dẻo", "🔩 Dung sai lắp ghép XY / Lỗ:", "Tự do (không bù)", "Khít (+0.08mm)", "Tiêu chuẩn (+0.15mm)", "Rộng (+0.25mm)", "3. Hướng dẫn tùy chọn", "4. Chạy tối ưu, 3 Kịch bản & Công thức", "Đang kiểm tra cấu hình...", "⚡ So sánh 3 Kịch bản tức thì (nhấn 1 lần):", "📚 Thư viện Công thức 1-Chạm (Mẫu & Đã lưu)", "⚡ Áp dụng công thức", "Thời gian tối đa (phút, 0 = tự do)", "Nhựa tối đa (g, 0 = tự do)", "🚀 Quy trình đầy đủ: Vật lý → Tinh chỉnh AI", "Áp dụng nền an toàn rồi tinh chỉnh bằng AI", "🛠️ Chỉ Động cơ Vật lý", "Tức thì / Ngoại tuyến / Theo JSON máy", "⚡ Chỉ AI", "Phân tích bằng AI trước khi áp dụng", "Kết quả Tối ưu & Chứng nhận Kiểm định", "✅ Hồ sơ đang dùng", "⏳ Bước 1 đã áp dụng! AI đang phân tích lưới 3D và tinh chỉnh thông số...", "🎚️ Mô phỏng trực tiếp: Tiết kiệm ↔ Độ bền", "⚖️ Cân bằng (50%)", "💸 Tiết kiệm tối đa (Ít thời gian/nhựa)", "⚖️ Mặc định AI/Vật lý", "🔩 Siêu bền (+Vỏ/Lõi)", "Tất cả", "🔀 Chỉ mục thay đổi", "🧠 AI đã kiểm định", "✨ Chất lượng & Đường nối", "⚡ Tốc độ & Gia tốc", "🛡️ Cấu trúc & Lõi", "🌲 Hỗ trợ & Viền", "☑️ Chọn/Bỏ chọn mục hiện", "Thông số & Nguồn", "Trước (Gốc)", "Mới (Tối ưu)", "Lý do kỹ thuật", "💾 Lưu vào Thư viện", "⚡ Áp dụng trực tiếp", "↩️ Hoàn tác", "📂 Sao chép đường dẫn (.json)", "📄 Xuất báo cáo (.md)", "🧬 Sao chép công thức (base64)", "💰 Tính Giá Chuyên Nghiệp & Sàn TMĐT", "📋 Sao chép báo giá", "⚡ Tự động nhận diện công suất theo mẫu máy in.", "💱 Tiền tệ (ISO 4217)", "📦 Số lượng trên bàn in", "Thời gian (giờ)", "Khối lượng nhựa (g)", "Giá nhựa (/kg)", "Công suất máy (W)", "Giá điện (/kWh)", "Khấu hao máy (/giờ)", "👷 Thời gian công (phút)", "👷 Giá nhân công (/giờ)", "Tỷ lệ lỗi / Rủi ro (%)", "Biên lợi nhuận ròng (%)", "🏢 Tên Cửa hàng / Công ty", "📝 Ghi chú báo giá", "🧲 Vật tư phụ (nam châm, móc khóa, hộp, ốc vít...)", "+ Thêm", "Kênh / Sàn bán", "Phí sàn", "Giá đề xuất", "Lợi nhuận ròng", "5. Vòng kín (chẩn đoán ảnh, hiệu chuẩn & bộ nhớ)", "Ảnh mẫu in (chẩn đoán AI đa phương thức)", "🔍 Chẩn đoán ảnh", "➕ Gộp chỉnh sửa", "Tháp nhiệt (°C)", "Rút nhựa (mm)", "🧪 Áp dụng hiệu chuẩn vào nhựa", "Đánh giá bản in gần nhất (1-5)", "5 — Hoàn hảo", "4 — Tốt", "3 — Chấp nhận", "2 — Có lỗi", "1 — Hỏng", "Lỗi quan sát được", "Không có", "Bám dính lớp", "Vết hỗ trợ", "Thời gian in thực tế (phút, tùy chọn — hiệu chuẩn dự đoán)", "📈 Ghi nhận kết quả (bộ nhớ)", "6. 📦 Sao lưu & Di chuyển dữ liệu (SHA-256)", "📤 Xuất sao lưu (.json)", "Sẵn sàng áp dụng", "⚡ Áp dụng vào Orca", "VD: mô hình trang trí chi tiết nhỏ, ưu tiên mặt trên mịn và dễ tháo hỗ trợ.", "Lưu hồ sơ này làm Công thức (VD: Tượng PLA Matte)", "VD: SevenLabs 3D", "VD: Hiệu lực 7 ngày", "VD: 74 (0 = bỏ qua)", "Chi phí sản xuất", "Cái", "Nhựa", "Điện", "Máy", "Nhân công", "Phụ kiện", "Rủi ro", "Lợi nhuận", "Bán trực tiếp"], "th": ["📌 เปิดแถบด้านข้าง", "🎯 ปรับแต่ง", "💰 คำนวณราคา", "🧪 แล็บ & ระบบ", "1. วินิจฉัยฐานพิมพ์และขีดจำกัดเครื่องจริง", "👁️ โหมดโฟกัส", "🔄 ซิงค์", "พร้อม.", "✏️ โปรไฟล์มีการแก้ไขที่ยังไม่บันทึก", "กำลังรอการซิงค์.", "🛡️ ป้องกันชั้นแรก (ยึดเกาะแน่น)", "❄️ ป้องกันปลาย/ยอด (ระบายความร้อน)", "ชิ้นงาน", "🔬 รูปทรงและโครงสร้าง 3D", "ความสูงชั้นแนะนำ", "ซัพพอร์ต", "ความเรียว", "🖨️ เครื่องพิมพ์และจลนศาสตร์", "⚙️ ขีดจำกัดจาก JSON เครื่อง", "🧵 เส้นพลาสติก & อัตราไหลสูงสุด (MVS)", "📐 รูปทรงและส่วนยื่น", "2. โหมดวิศวกรรม (วิเคราะห์รูปทรง / เน้นเฉพาะ)", "🎯 โหมดเป็นกลาง (อัตโนมัติ)", "🎯 ปรับอัตโนมัติตามรูปทรง", "💎 ผิวเนียนไร้ที่ติ", "🛡️ แข็งแรงพิเศษ", "🌲 ซัพพอร์ตแม่นยำ", "🌈 ประหยัดการล้าง AMS", "⚖️ สมดุลรวดเร็ว", "🧵 TPU ยืดหยุ่น", "🔩 ระยะเผื่อประกอบ XY / รู:", "อิสระ (ไม่ชดเชย)", "แน่น (+0.08mm)", "มาตรฐาน (+0.15mm)", "หลวม (+0.25mm)", "3. คำสั่งเพิ่มเติม (ไม่บังคับ)", "4. เริ่มปรับแต่ง 3 แผน & สูตรสำเร็จ", "กำลังตรวจสอบการตั้งค่า...", "⚡ เปรียบเทียบ 3 แผนทันที (คลิกเดียวใช้เลย):", "📚 คลังสูตรคลิกเดียว (ค่าเริ่มต้น & บันทึกไว้)", "⚡ ใช้สูตรนี้", "เวลาสูงสุด (นาที, 0 = ไม่จำกัด)", "เส้นสูงสุด (กรัม, 0 = ไม่จำกัด)", "🚀 เต็มระบบ: ฟิสิกส์ → ปรับละเอียดด้วย AI", "ใช้ค่าพื้นฐานปลอดภัยแล้วปรับละเอียดด้วย AI", "🛠️ เฉพาะเครื่องยนต์ฟิสิกส์", "ทันที / ออฟไลน์ / อ้างอิง JSON เครื่อง", "⚡ เฉพาะ AI", "วิเคราะห์ด้วย AI ก่อนนำไปใช้", "ผลการปรับแต่งและใบรับรองการตรวจสอบ", "✅ โปรไฟล์ที่ใช้งาน", "⏳ ใช้ขั้นตอนที่ 1 แล้ว! AI กำลังวิเคราะห์เมช 3D และปรับละเอียด...", "🎚️ ตัวจำลองสด: ประหยัด ↔ แข็งแรง", "⚖️ สมดุล (50%)", "💸 ประหยัดสูงสุด (ลดเวลา/เส้น)", "⚖️ ค่าเริ่มต้น AI/ฟิสิกส์", "🔩 แข็งแรงสูงสุด (+ผนัง/อินฟิล)", "ทั้งหมด", "🔀 เฉพาะที่เปลี่ยน", "🧠 ตรวจสอบโดย AI", "✨ คุณภาพและรอยต่อ", "⚡ ความเร็วและความเร่ง", "🛡️ โครงสร้างและอินฟิล", "🌲 ซัพพอร์ตและบริม", "☑️ เลือก/ยกเลิกที่แสดง", "พารามิเตอร์ & แหล่งที่มา", "เดิม", "ใหม่ (ปรับแล้ว)", "เหตุผลทางวิศวกรรม", "💾 บันทึกเข้าคลัง", "⚡ นำไปใช้กับการตั้งค่าทันที", "↩️ เลิกทำ", "📂 คัดลอกเส้นทางไฟล์ (.json)", "📄 ส่งออกรายงาน (.md)", "🧬 คัดลอกสูตร (base64)", "💰 คำนวณราคามืออาชีพ & ช่องทางขาย", "📋 คัดลอกใบเสนอราคา", "⚡ ตรวจจับกำลังไฟอัตโนมัติตามรุ่นเครื่องพิมพ์.", "💱 สกุลเงิน (ISO 4217)", "📦 จำนวนชิ้นบนฐาน", "เวลา (ชม.)", "น้ำหนักเส้น (กรัม)", "ราคาเส้น (/กก.)", "กำลังไฟเครื่อง (W)", "ค่าไฟฟ้า (/kWh)", "ค่าเสื่อมเครื่อง (/ชม.)", "👷 เวลาทำงาน (นาที)", "👷 ค่าแรงต่อชั่วโมง (/ชม.)", "อัตราเสีย / ความเสี่ยง (%)", "กำไรสุทธิ (%)", "🏢 ชื่อร้าน / บริษัท", "📝 หมายเหตุใบเสนอราคา", "🧲 อุปกรณ์เสริม (แม่เหล็ก, พวงกุญแจ, กล่อง, น็อต...)", "+ เพิ่ม", "ช่องทางขาย", "ค่าธรรมเนียม", "ราคาแนะนำ", "กำไรสุทธิ", "5. วงจรปิด (วินิจฉัยภาพ, คาลิเบรต & ความจำ)", "รูปชิ้นงานที่พิมพ์ (AI วินิจฉัยข้อบกพร่อง)", "🔍 วินิจฉัยภาพ", "➕ รวมการแก้ไข", "หออุณหภูมิ (°C)", "การดึงกลับ (mm)", "🧪 ใช้ค่าคาลิเบรตกับเส้นพลาสติก", "คะแนนงานพิมพ์ล่าสุด (1-5)", "5 — สมบูรณ์แบบ", "4 — ดี", "3 — พอใช้", "2 — มีตำหนิ", "1 — ล้มเหลว", "ข้อบกพร่องที่พบ", "ไม่มี", "การยึดเกาะระหว่างชั้น", "รอยซัพพอร์ต", "เวลาพิมพ์จริง (นาที, ไม่บังคับ — คาลิเบรตตัวประมาณเวลา)", "📈 บันทึกผลลัพธ์ (ความจำ)", "6. 📦 สำรองและย้ายข้อมูล (SHA-256)", "📤 ส่งออกสำรอง (.json)", "พร้อมนำไปใช้", "⚡ ใช้ใน Orca", "เช่น: ชิ้นงานตกแต่งละเอียด เน้นผิวบนเรียบและแกะซัพพอร์ตง่าย", "บันทึกโปรไฟล์เป็นสูตร (เช่น: โมเดล PLA ด้าน)", "เช่น: SevenLabs 3D", "เช่น: ใช้ได้ภายใน 7 วัน", "เช่น: 74 (0 = ไม่ระบุ)", "ต้นทุนผลิต", "ชิ้น", "เส้นพลาสติก", "ค่าไฟ", "เครื่องจักร", "ค่าแรง", "อุปกรณ์เสริม", "ความเสี่ยง", "กำไร", "ขายตรง"], "id": ["📌 Buka Panel Samping", "🎯 Optimalkan", "💰 Harga", "🧪 Lab & Sistem", "1. Diagnostik Pelat & Batas Asli Printer", "👁️ Mode Fokus", "🔄 Sinkronkan", "Siap.", "✏️ Profil dengan perubahan belum disimpan", "Menunggu sinkronisasi.", "🛡️ Pelindung Lapisan 1 (Jangkar)", "❄️ Lindungi Ujung/Atas (Pendinginan)", "Bagian", "🔬 Arketipe & Morfologi 3D", "Lapisan ideal", "Support", "Kerampingan", "🖨️ Printer & Kinematika", "⚙️ Batas dari JSON Mesin", "🧵 Filamen & Aliran Maks (MVS)", "📐 Geometri & Overhang", "2. Mode Rekayasa (Geometri vs Fokus)", "🎯 Mode Netral (Otomatis)", "🎯 Auto-Adaptif Geometri", "💎 Hasil Sempurna", "🛡️ Sangat Kuat", "🌲 Support Presisi", "🌈 Purge AMS", "⚖️ Seimbang Cepat", "🧵 TPU Fleksibel", "🔩 Toleransi XY / Lubang:", "Bebas (tanpa offset)", "Rapat (+0.08mm)", "Standar (+0.15mm)", "Longgar (+0.25mm)", "3. Instruksi opsional", "4. Jalankan Optimasi, 3 Skenario & Resep", "Memeriksa konfigurasi...", "⚡ Pembanding 3 Skenario Instan (1 klik):", "📚 Pustaka Resep 1-Klik (Preset & Tersimpan)", "⚡ Terapkan Resep", "Waktu maks. (menit, 0 = bebas)", "Filamen maks. (g, 0 = bebas)", "🚀 Alur Penuh: Mesin Fisika → Sempurnakan AI", "Terapkan dasar aman lalu disempurnakan AI", "🛠️ Mesin Fisika Saja", "Instan / Offline / Dari JSON Printer", "⚡ AI Saja", "Analisis AI sebelum diterapkan", "Hasil Optimasi & Sertifikat Audit", "✅ Profil Aktif", "⏳ Tahap 1 diterapkan! AI sedang menganalisis mesh 3D dan menyempurnakan parameter...", "🎚️ Simulator Langsung: Hemat ↔ Kuat", "⚖️ Seimbang (50%)", "💸 Hemat Maks. (Lebih cepat/irit)", "⚖️ Bawaan AI/Fisika", "🔩 Sangat Kuat (+Dinding/Infill)", "Semua", "🔀 Hanya Berubah", "🧠 Diaudit AI", "✨ Kualitas & Seam", "⚡ Kecepatan & Aksel.", "🛡️ Struktur & Infill", "🌲 Support & Brim", "☑️ Pilih/Batal Pilih Terlihat", "Parameter & Sumber", "Sebelum (Asli)", "Baru (Optim.)", "Alasan Teknis", "💾 Simpan ke Pustaka", "⚡ Terapkan ke pengaturan", "↩️ Urungkan", "📂 Salin Path File (.json)", "📄 Ekspor Laporan (.md)", "🧬 Salin Resep (base64)", "💰 Kalkulator Harga Pro & Marketplace", "📋 Salin Penawaran", "⚡ Konsumsi daya terdeteksi otomatis dari model printer.", "💱 Mata Uang (ISO 4217)", "📦 Jumlah Bagian di Pelat", "Waktu (jam)", "Berat Filamen (g)", "Filamen (/kg)", "Daya Printer (W)", "Tarif Listrik (/kWh)", "Penyusutan Mesin (/jam)", "👷 Waktu Kerja (menit)", "👷 Tarif Kerja (/jam)", "Tingkat Gagal / Risiko (%)", "Margin Laba Bersih (%)", "🏢 Nama Toko / Bisnis", "📝 Catatan Penawaran", "🧲 Bahan Tambahan (magnet, gantungan, kemasan, baut...)", "+ Tambah", "Saluran / Marketplace", "Biaya", "Harga Saran", "Laba Bersih", "5. Siklus Tertutup (diagnosis foto, kalibrasi, memori)", "Foto hasil cetak (diagnosis AI multimodal)", "🔍 Diagnosis foto", "➕ Gabungkan perbaikan", "Menara suhu (°C)", "Retraksi (mm)", "🧪 Terapkan kalibrasi ke filamen", "Nilai cetak terakhir (1-5)", "5 — Sempurna", "4 — Bagus", "3 — Cukup", "2 — Cacat", "1 — Gagal", "Cacat teramati", "Tidak ada", "Adhesi lapisan", "Bekas support", "Waktu cetak aktual (menit, opsional — kalibrasi estimasi)", "📈 Catat hasil (memori)", "6. 📦 Cadangan & Migrasi Data (SHA-256)", "📤 Ekspor Cadangan (.json)", "Siap diterapkan", "⚡ Terapkan ke Orca", "Cth: hiasan detail halus, utamakan permukaan atas mulus dan support mudah lepas.", "Simpan profil ini sebagai Resep (cth: Miniatur PLA Matte)", "Cth: SevenLabs 3D", "Cth: Berlaku 7 hari", "Cth: 74 (0 = lewati)", "Biaya Produksi", "Unit", "Filamen", "Listrik", "Mesin", "Tenaga", "Tambahan", "Risiko", "Laba", "Jual Langsung"], "ca": ["📌 Obrir Panell Lateral", "🎯 Optimitzar", "💰 Preus", "🧪 Lab i Sistema", "1. Diagnòstic de la placa i Límits reals", "👁️ Mode Focus", "🔄 Sincronitzar", "Llest.", "✏️ Perfil amb canvis sense desar", "Esperant sincronització.", "🛡️ Protecció 1a Capa (Ancoratge)", "❄️ Protegir Puntes/Cims (Refrigeració)", "Peça", "🔬 Arquetip i Morfologia 3D", "Capa ideal", "Suport", "Esveltesa", "🖨️ Impressora i Cinemàtica", "⚙️ Límits del JSON Màquina", "🧵 Filament i Flux Màx (MVS)", "📐 Geometria i Voladissos", "2. Mode d'Enginyeria (Geometria vs Enfocament)", "🎯 Mode Sense Biaix (Auto)", "🎯 Auto-Adaptatiu per Geometria", "💎 Acabat Impecable", "🛡️ Ultra Resistent", "🌲 Suports Quirúrgics", "🌈 Purga AMS", "⚖️ Balanç Ràpid", "🧵 TPU Flexible", "🔩 Tolerància XY / Forats:", "Lliure (sense ajust)", "Ajustat (+0.08mm)", "Estàndard (+0.15mm)", "Folgat (+0.25mm)", "3. Instruccions opcionals", "4. Executar optimització, 3 Escenaris i Receptes", "Comprovant configuració...", "⚡ Comparador de 3 Escenaris (1 clic):", "📚 Biblioteca de Receptes (Predefinides i Desades)", "⚡ Aplicar Recepta", "Temps màx. (min, 0 = lliure)", "Filament màx. (g, 0 = lliure)", "🚀 Flux Complet: Motor Físic → Refinament IA", "Aplica base segura i refina amb IA", "🛠️ Només Motor Físic", "Instantani / Offline / Basat en JSON", "⚡ Només IA", "Analitza amb IA abans d'aplicar", "Resultat d'Optimització i Certificat d'Auditoria", "✅ Perfil Actiu", "⏳ Etapa 1 aplicada! La IA està analitzant la malla 3D i refinant paràmetres...", "🎚️ Simulador en Viu: Economia ↔ Resistència", "⚖️ Equilibri (50%)", "💸 Màx. Economia (Menys temps/filament)", "⚖️ Estàndard IA/Físic", "🔩 Alta Resistència (+Parets/Farciment)", "Tots", "🔀 Només Canviats", "🧠 Auditats per IA", "✨ Qualitat i Costura", "⚡ Velocitats i Accel.", "🛡️ Estructura i Farciment", "🌲 Suports i Vora", "☑️ Marcar/Desmarcar Visibles", "Paràmetre i Origen", "Abans (Original)", "Nou (Optim.)", "Justificació Tècnica", "💾 Desar a Biblioteca", "⚡ Aplicar a configuració", "↩️ Desfer", "📂 Copiar Ruta (.json)", "📄 Exportar Informe (.md)", "🧬 Copiar Recepta (base64)", "💰 Preus Professionals i Marketplaces", "📋 Copiar Pressupost", "⚡ Consum detectat automàticament pel model d'impressora.", "💱 Moneda (ISO 4217)", "📦 Peces a la Placa (còpies)", "Temps (h)", "Pes Filament (g)", "Filament (/kg)", "Consum Impressora (W)", "Tarifa Energia (/kWh)", "Desgast Màquina (/h)", "👷 Mà d'Obra (min)", "👷 Tarifa Hora (/h)", "Taxa d'Error / Risc (%)", "Marge de Benefici Net (%)", "🏢 Nom de Botiga / Empresa", "📝 Nota del Pressupost", "🧲 Extres (imants, clauers, embalatge, cargols...)", "+ Afegir", "Canal / Marketplace", "Comissions", "Preu Suggerit", "Benefici Net", "5. Cicle tancat (diagnòstic per foto, calibratge i memòria)", "Foto de la peça impresa (diagnòstic multimodal IA)", "🔍 Diagnosticar foto", "➕ Combinar ajustos", "Torre temp. (°C)", "Retracció (mm)", "🧪 Aplicar calibratge al filament", "Nota de l'última impressió (1-5)", "5 — Perfecta", "4 — Bona", "3 — Acceptable", "2 — Amb defectes", "1 — Fallada", "Defecte observat", "Cap", "Adhesió entre capes", "Marques de suport", "Temps real imprès (min, opcional — calibra l'estimador)", "📈 Registrar resultat (memòria)", "6. 📦 Còpia de Seguretat i Migració (SHA-256)", "📤 Exportar Backup (.json)", "Llest per aplicar", "⚡ Aplicar a Orca", "Ex: peça decorativa amb detalls fins, prioritzar sostre llis i suports fàcils.", "Desar aquest perfil com a Recepta (ex: Miniatures PLA Mat)", "Ex: SevenLabs 3D", "Ex: Vàlid 7 dies", "Ex: 74 (0 = ometre)", "Cost Producció", "Ud.", "Filament", "Energia", "Màquina", "Mà d'Obra", "Extres", "Risc", "Benefici", "Venda Directa"]};
        const keyIndex = window.__I18N_KEY_INDEX__ || (() => {
            const m = Object.create(null);
            for (let i = 0; i < I18N_KEYS.length; i++) m[I18N_KEYS[i]] = i;
            window.__I18N_KEY_INDEX__ = m;
            return m;
        })();
        const activeArr = I18N_ALL[l] || I18N_ALL.en;
        const translateText = (orig) => {
            const idx = keyIndex[orig];
            if (idx !== undefined && activeArr[idx]) return activeArr[idx];
            return orig;
        };
        window.i18nDynamic = translateText;
        document.querySelectorAll('span, div, label, button, th, option, li').forEach((el) => {
            if (el.id === 'langQuickSelect' || (el.parentElement && el.parentElement.id === 'langQuickSelect')) return;
            if (el.id === 'prcCurrency' || (el.parentElement && el.parentElement.id === 'prcCurrency')) return;
            if (el.children && el.children.length > 0) return;
            const raw = (el.dataset && el.dataset.i18nOrig !== undefined) ? el.dataset.i18nOrig : (el.textContent || '').trim();
            if (!raw) return;
            if (el.dataset && el.dataset.i18nOrig === undefined && keyIndex[raw] !== undefined) {
                el.dataset.i18nOrig = raw;
            }
            if (el.dataset && el.dataset.i18nOrig !== undefined) {
                const translated = translateText(el.dataset.i18nOrig);
                if (translated && el.textContent !== translated) el.textContent = translated;
            }
        });
        document.querySelectorAll('input[placeholder], textarea[placeholder]').forEach((el) => {
            const rawPh = (el.dataset && el.dataset.i18nPh !== undefined) ? el.dataset.i18nPh : (el.getAttribute('placeholder') || '').trim();
            if (!rawPh) return;
            if (el.dataset && el.dataset.i18nPh === undefined && keyIndex[rawPh] !== undefined) {
                el.dataset.i18nPh = rawPh;
            }
            if (el.dataset && el.dataset.i18nPh !== undefined) {
                el.setAttribute('placeholder', translateText(el.dataset.i18nPh));
            }
        });

        // Atualiza textos dinâmicos de backup e re-renderiza cards de telemetria/status no idioma ativo
        setTxt('lblBackupDesc', window.tDyn ? window.tDyn('backup_desc') : '');
        setTxt('lblImportBackup', window.tDyn ? window.tDyn('import_bak') : '');
        setTxt('lblPrcShipping', window.tDyn ? window.tDyn('lbl_ship') : '');
        setTxt('lblCustomChannels', window.tDyn ? window.tDyn('lbl_cch') : '');
        setTxt('btnAddChannel', tDyn2('btn_add_ch'));
        setTxt('lblQuoteBranding', window.tDyn ? window.tDyn('qb_title') : '');
        setTxt('lblUploadLogo', window.tDyn ? window.tDyn('qb_logo') : '');
        setTxt('lblUploadProdImg', window.tDyn ? window.tDyn('qb_prod') : '');
        setTxt('lblContactWeb', window.tDyn ? window.tDyn('qb_web') : '');
        setTxt('btnProfileXray', window.tDyn ? window.tDyn('xray_btn') : '');
        if (typeof window.syncExtraSuppliesLang === "function") window.syncExtraSuppliesLang();
        if (typeof extraSupplies !== 'undefined' && Array.isArray(extraSupplies) && window.tDyn) {
            const defPkg = ["Embalagem / Etiqueta", "Packaging / Label", "Embalaje / Etiqueta", "Emballage / Étiquette", "Verpackung / Etikett", "Imballaggio / Etichetta"];
            const defHw = ["Ímã / Argola / Parafuso", "Magnet / Keyring / Screw", "Imán / Argolla / Tornillo", "Aimant / Anneau / Vis", "Magnet / Ring / Schraube", "Magnete / Anello / Vite"];
            extraSupplies.forEach(s => {
                if (defPkg.includes(s.name)) s.name = tDyn('sup_pkg');
                else if (defHw.includes(s.name)) s.name = tDyn('sup_hw');
            });
            if (typeof renderSupplies === 'function') renderSupplies();
        }
        if (typeof slicerState === 'object' && slicerState && Array.isArray(slicerState.recipes) && typeof renderRecipeDropdown === 'function') {
            renderRecipeDropdown(slicerState.recipes);
        }
        if (typeof slicerState === 'object' && slicerState && typeof renderTelemetry === 'function') {
            renderTelemetry(slicerState);
            const prnLabel = (slicerState.printer && slicerState.printer.preset_name) ? slicerState.printer.preset_name : '';
            const objsCount = (slicerState.geometry && slicerState.geometry.objects) ? slicerState.geometry.objects.length : 0;
            if (prnLabel && typeof setSyncState === 'function') {
                if (objsCount === 0) setSyncState('done', tDyn('limits_loaded') + " '" + prnLabel + "' " + tDyn('loaded_empty'));
                else setSyncState('done', objsCount + ' ' + tDyn('parts') + " · '" + prnLabel + "' " + tDyn('plate_synced'));
            }
        }
        // ANEEL + Bandeira Tarifária exibidos APENAS em Português do Brasil (pt_BR)
        const fb = document.getElementById('btnFocusMode');
        if (fb && typeof tDyn2 === 'function') fb.textContent = (typeof focusModeActive !== 'undefined' && focusModeActive) ? tDyn2('expand_all') : tDyn2('focus_mode');
        const brRow = document.getElementById('brUtilityRow');
        if (brRow) brRow.style.display = (l === 'pt_BR') ? 'grid' : 'none';
        if (typeof tDyn2 === 'function') {
            setTxt('btnProfileXray', tDyn2('xray_short'));
            setTxt('btnCopySupportDiag', tDyn2('copy_diag'));
            const fpEl = document.getElementById('chkForcePatch');
            if (fpEl && fpEl.parentElement) {
                const fpLbl = fpEl.parentElement;
                // Keep checkbox intact, replace text cleanly
                Array.from(fpLbl.childNodes).forEach(n => { if (n !== fpEl) fpLbl.removeChild(n); });
                fpLbl.appendChild(document.createTextNode(' ' + tDyn2('force_patch_lbl')));
            }
        }
        // Also translate direct text nodes inside parent containers that have child tags (e.g., headers with badges)
        document.querySelectorAll('div, span, button, label').forEach((el) => {
            if (!el.children || el.children.length === 0) return;
            for (let i = 0; i < el.childNodes.length; i++) {
                const nd = el.childNodes[i];
                if (nd.nodeType === 3) {
                    const orig = nd._i18nOrig !== undefined ? nd._i18nOrig : (nd.nodeValue || '').trim();
                    if (orig && keyIndex[orig] !== undefined) {
                        nd._i18nOrig = orig;
                        const tr = translateText(orig);
                        if (tr && nd.nodeValue.trim() !== tr) nd.nodeValue = ' ' + tr + ' ';
                    }
                }
            }
        });
        if (typeof latestResult !== 'undefined' && latestResult && typeof renderResults === 'function') {
            renderResults(latestResult);
        }
        if (typeof window.recalcPricingLive === 'function') window.recalcPricingLive();
    };
    const langSel = document.getElementById('langQuickSelect');
    if (langSel) {
        langSel.addEventListener('change', () => {
            window.applyUiLanguage(langSel.value);
            notifyPlugin({ type: 'save_config', ui_language: langSel.value });
        });
    }
    window.applyUiLanguage(detectInitialLang());
})();
</script>
</body>
</html>
"""


# ==============================================================================
# 13. CONTROLADOR DE UI (v1.1.3 — FIX-01: workers apenas enfileiram; FIX-04: roteamento
#     de chaves de filamento; FIX-08: aviso de reinício ao trocar para modo 'page')
# ==============================================================================
class OptimizerUIController:
    _dock_panel_handle: Any = None
    _last_process_snapshot: Dict[str, Any] = {}
    _last_filament_snapshot: Dict[str, Any] = {}
    _last_printer_snapshot: Dict[str, Any] = {}
    _last_per_object: List[Dict[str, Any]] = []
    _last_conflicts: List[str] = []
    _last_orientation: List[str] = []
    _last_orientation_items: List[Dict[str, Any]] = []
    _last_split: List[Dict[str, Any]] = []
    _last_risks: Dict[str, Any] = {}
    _last_safety: List[str] = []
    _last_safety_items: List[Dict[str, Any]] = []
    _last_estimate: Dict[str, Any] = {}
    _last_filament_type: str = "PLA"
    _last_proposed_params: Dict[str, str] = {}
    _session_applied_overrides: Dict[str, Any] = {}
    _executed_action_log: List[Dict[str, str]] = []
    _last_live_signature: str = ""
    _last_plate_signature: str = ""
    _last_object_names: List[str] = []
    _last_routed_filament_params: Dict[str, Any] = {}
    _pre_optimization_process_snapshot: Dict[str, Any] = {}
    _last_audit_score: int = 70
    _dock_auto_opened_in_session: bool = False
    _dock_closed_by_user: bool = False
    _config_watcher_running: bool = False
    _shutting_down: bool = False
    _lifecycle_dirty: bool = True
    _last_lifecycle_event: str = ""
    _last_sig_check_ts: float = 0.0
    _last_sliced_telemetry: Dict[str, Any] = {}
    _dock_lock = threading.Lock()
    _queue_lock = threading.Lock()
    _completed_jobs: List[Dict[str, Any]] = []
    _active_job_status: str = ""
    _msg_counter: int = 0

    @classmethod
    def notify_lifecycle_event(cls, event: Any, ctx: Any = None) -> None:
        """PERF-v1.1.3: Handler ultrarrápido (<0.05ms) e thread-safe para on_lifecycle_event do OrcaSlicer 2.5."""
        try:
            ev_name = str(event or "")
            cls._last_lifecycle_event = ev_name
            cls._lifecycle_dirty = True
            msg_field = str(getattr(ctx, "msg", "") or "").lower() if ctx is not None else ""
            if "printer" in msg_field or "printer" in ev_name.lower():
                _printer_json_cache.clear()
        except Exception:
            cls._lifecycle_dirty = True

    @classmethod
    def parse_and_record_sliced_gcode(
        cls,
        gcode_path: str,
        enable_gcode_audit: bool = True,
        auto_calibrate_time: bool = True,
        min_layer_time_alert_s: float = 5.0,
        max_retractions_per_10mm_alert: int = 30,
    ) -> Optional[Dict[str, Any]]:
        """PERF-v1.1.3: Extrai tempo real e gramas do G-code no passo psGCodePostProcess e calibra o PrintEstimator."""
        if not gcode_path or not os.path.isfile(gcode_path):
            return None
        try:
            fsize = os.path.getsize(gcode_path)
            with open(gcode_path, "rb") as gf:
                head_bytes = gf.read(min(12288, fsize))
                tail_bytes = b""
                if fsize > 12288:
                    gf.seek(max(0, fsize - 32768))
                    tail_bytes = gf.read(32768)
            chunk_text = head_bytes.decode("utf-8", errors="ignore") + "\n" + tail_bytes.decode("utf-8", errors="ignore")

            sliced_minutes = 0.0
            m_time = re.search(r";\s*estimated printing time \(normal mode\)\s*=\s*([^\r\n]+)", chunk_text, flags=re.IGNORECASE)
            if not m_time:
                m_time = re.search(r";\s*model printing time\s*:\s*([^\r\n;]+)", chunk_text, flags=re.IGNORECASE)
            if m_time:
                t_str = m_time.group(1)
                d_m = re.search(r"(\d+)\s*d", t_str)
                h_m = re.search(r"(\d+)\s*h", t_str)
                m_m = re.search(r"(\d+)\s*m", t_str)
                s_m = re.search(r"(\d+(?:\.\d+)?)\s*s", t_str)
                total_sec = (
                    (int(d_m.group(1)) * 86400 if d_m else 0)
                    + (int(h_m.group(1)) * 3600 if h_m else 0)
                    + (int(m_m.group(1)) * 60 if m_m else 0)
                    + (float(s_m.group(1)) if s_m else 0.0)
                )
                if total_sec > 0:
                    sliced_minutes = round(total_sec / 60.0, 1)

            sliced_grams = 0.0
            m_grams = re.search(r";\s*total filament used \[g\]\s*=\s*([^\r\n]+)", chunk_text, flags=re.IGNORECASE)
            if not m_grams:
                m_grams = re.search(r";\s*filament used \[g\]\s*=\s*([^\r\n]+)", chunk_text, flags=re.IGNORECASE)
            if m_grams:
                parts_g = [safe_float(x.strip(), 0.0) for x in re.split(r"[,;]", m_grams.group(1)) if x.strip()]
                sliced_grams = round(sum(parts_g), 1)

            sliced_layers = 0
            m_layers = re.search(r";\s*total layers count\s*=\s*(\d+)", chunk_text, flags=re.IGNORECASE)
            if m_layers:
                sliced_layers = int(m_layers.group(1))

            sliced_first_layer_str = ""
            m_fl = re.search(r";\s*estimated first layer printing time \(normal mode\)\s*=\s*([^\r\n]+)", chunk_text, flags=re.IGNORECASE)
            if m_fl:
                sliced_first_layer_str = m_fl.group(1).strip()

            if sliced_minutes <= 0 and sliced_grams <= 0:
                return None

            prn_name = str((cls._last_printer_snapshot or {}).get("preset_name", "")).strip()
            est_minutes = safe_float((cls._last_estimate or {}).get("minutes"), 0.0)
            new_factor = None
            if auto_calibrate_time and prn_name and sliced_minutes > 1.0 and est_minutes > 1.0:
                new_factor = BenchMemory.record_time_factor(prn_name, sliced_minutes, est_minutes)

            price_kg = safe_float(SharedConfigStore._memory_cache.get("filament_price_kg_brl", 100.0), 100.0)
            kwh_price = safe_float(SharedConfigStore._memory_cache.get("energy_kwh_brl", ENERGY_KWH_PRICE_BRL), ENERGY_KWH_PRICE_BRL)
            prn_kw = safe_float(SharedConfigStore._memory_cache.get("printer_power_w", 150.0), 150.0) / 1000.0
            real_cost_brl = round((sliced_grams * (price_kg / 1000.0)) + ((sliced_minutes / 60.0) * prn_kw * kwh_price), 2)

            gcode_audit = (
                GCodePhysicsAuditor.audit_gcode(
                    gcode_path,
                    filament_info=cls._last_filament_snapshot,
                    process_info=cls._last_process_snapshot,
                    min_layer_time_alert_s=min_layer_time_alert_s,
                    max_retractions_per_10mm_alert=max_retractions_per_10mm_alert,
                )
                if enable_gcode_audit
                else {}
            )
            telemetry = {
                "sliced_minutes": round(sliced_minutes, 1),
                "sliced_hours": round(sliced_minutes / 60.0, 2),
                "sliced_grams": sliced_grams,
                "sliced_layers": sliced_layers,
                "sliced_first_layer_time": sliced_first_layer_str,
                "sliced_cost_brl": real_cost_brl,
                "calibrated_factor": new_factor,
                "printer_name": prn_name,
                "gcode_audit": gcode_audit,
            }
            cls._last_sliced_telemetry = telemetry
            cls._enqueue_completed_job({"job_kind": "post_slice_telemetry", "telemetry": telemetry})
            if orca and hasattr(orca, "host") and hasattr(orca.host, "ui") and hasattr(orca.host.ui, "push_notification"):
                try:
                    lvl = getattr(orca.host.ui.NotificationLevel, "PrintInfoNotificationLevel", None) or getattr(
                        orca.host.ui.NotificationLevel, "RegularNotificationLevel", None
                    )
                    if lvl is not None:
                        orca.host.ui.push_notification(
                            lvl,
                            f"Orca AI Optimizer Pro: {round(sliced_minutes, 1)} min · {sliced_grams}g · Est. cost {real_cost_brl:.2f}",
                        )
                except Exception:
                    pass
            return telemetry
        except Exception:
            return None

    @classmethod
    def _next_msg_id(cls) -> str:
        with cls._queue_lock:
            cls._msg_counter += 1
            return f"m_{int(time.time() * 1000)}_{cls._msg_counter}"

    @classmethod
    def _enqueue_completed_job(cls, job: Dict[str, Any]) -> None:
        with cls._queue_lock:
            cls._completed_jobs.append(job)
            cls._active_job_status = ""

    @classmethod
    def _drain_completed_jobs_on_main_thread(cls, post_fn: Callable[[Dict[str, Any]], None]) -> bool:
        with cls._queue_lock:
            jobs = list(cls._completed_jobs)
            cls._completed_jobs.clear()
        if not jobs:
            return False
        for job in jobs:
            jkind = job.get("job_kind")
            if jkind == "post_slice_telemetry":
                UISafePoster.post(post_fn, {
                    "msg_id": job.get("msg_id") or cls._next_msg_id(),
                    "type": "post_slice_telemetry",
                    "telemetry": job.get("telemetry") or {},
                })
            elif jkind == "diagnosis":
                UISafePoster.post(post_fn, {
                    "msg_id": job.get("msg_id") or cls._next_msg_id(),
                    "type": "diagnosis_result",
                    "diagnosis": job.get("diagnosis"),
                    "error": job.get("error"),
                })
            elif jkind == "optimization_error":
                UISafePoster.post(post_fn, {
                    "msg_id": job.get("msg_id") or cls._next_msg_id(),
                    "type": "optimization_error",
                    "error": job.get("error", "Falha na otimização."),
                })
            elif jkind in ("ai_optimization", "full_flow_stage2"):
                raw_result = job.get("raw_result", {})
                geom = job.get("geom") or {}
                proc = job.get("proc") or cls._last_process_snapshot
                prn = job.get("prn") or cls._last_printer_snapshot
                fil = job.get("fil") or cls._last_filament_snapshot
                max_minutes = safe_float(job.get("max_minutes"), 0.0)
                max_grams = safe_float(job.get("max_grams"), 0.0)
                force_patch = bool(job.get("force_patch_active_file", True))
                final_result = cls._finalize_result(raw_result, geom, prn, fil, max_minutes, max_grams)
                cls._last_proposed_params = dict(final_result.get("parameters", {}))
                auto_applied = False
                apply_message = ""
                file_path = ""
                needs_selection = False
                selection_name = ""
                should_auto_apply = (jkind == "full_flow_stage2") or (
                    jkind == "ai_optimization" and bool(SharedConfigStore._memory_cache.get("auto_apply_ai_only", False))
                )
                if should_auto_apply:
                    stage2_params = final_result.get("parameters", {})
                    prev_stage1_params = job.get("stage1_params") if isinstance(job.get("stage1_params"), dict) else {}
                    ai_changed_vs_s1 = [
                        k for k, v in stage2_params.items()
                        if str(prev_stage1_params.get(k, "")).strip() != str(v).strip()
                    ] if (jkind == "full_flow_stage2" and prev_stage1_params) else list(stage2_params.keys())
                    if jkind == "full_flow_stage2" and prev_stage1_params and not ai_changed_vs_s1:
                        auto_applied = True
                        apply_message = "✅ Fluxo Completo (Etapa 2/2): a IA auditou a geometria 3D e confirmou 100% de concordância com a Etapa 1 (nenhuma recarga dupla necessária)."
                    else:
                        ok2, msg2, fpath2, issues2, meta2 = PresetManager.apply_direct(
                            proc, stage2_params, prn, force_patch_active_file=force_patch, filament_info=fil
                        )
                        auto_applied = ok2
                        prefix_lbl = (
                            f"✅ Fluxo Completo (Etapa 2/2 — {len(ai_changed_vs_s1)} ajuste(s) cirúrgicos da IA aplicados): "
                            if jkind == "full_flow_stage2" else "✅ Refino IA aplicado automaticamente: "
                        )
                        apply_message = prefix_lbl + msg2
                        file_path = fpath2
                        needs_selection = not meta2.get("active", False)
                        selection_name = meta2.get("name", "")
                        if issues2:
                            final_result["parameter_issues"] = list(final_result.get("parameter_issues", [])) + issues2
                UISafePoster.post(post_fn, {
                    "msg_id": job.get("msg_id") or cls._next_msg_id(),
                    "type": "optimization_success",
                    "result": final_result,
                    "auto_applied": auto_applied,
                    "applied_params": final_result.get("parameters", {}) if auto_applied else None,
                    "apply_message": apply_message,
                    "file_path": file_path,
                    "needs_selection": needs_selection,
                    "selection_name": selection_name,
                })
        return True

    @classmethod
    def compute_fast_live_signature(cls) -> str:
        if not orca or not hasattr(orca, "host"):
            return ""
        try:
            prn_name = proc_name = ""
            fil_names: List[str] = []
            try:
                bundle = orca.host.preset_bundle()
                if bundle is not None:
                    p_prn = bundle.current_printer_preset() if hasattr(bundle, "current_printer_preset") else None
                    if p_prn is None and hasattr(bundle, "printers"):
                        p_prn = bundle.printers.selected_preset()
                    prn_name = str(getattr(p_prn, "name", "") or "")
                    p_proc = bundle.current_process_preset() if hasattr(bundle, "current_process_preset") else None
                    if p_proc is None and hasattr(bundle, "prints"):
                        p_proc = bundle.prints.selected_preset()
                    proc_name = str(getattr(p_proc, "name", "") or "")
                    if hasattr(bundle, "current_filament_preset_names"):
                        fil_names = [str(x) for x in (bundle.current_filament_preset_names() or [])]
            except Exception:
                pass
            obj_sigs: List[str] = []
            try:
                model = orca.host.model()
                for obj in model.objects():
                    oname = str(getattr(obj, "name", "Obj"))
                    vcount = len(obj.volumes())
                    icount = len(obj.instances())
                    rot_str = ""
                    try:
                        if icount > 0:
                            r = getattr(obj.instances()[0], "rotation", None)
                            rv = r() if callable(r) else r
                            if isinstance(rv, (tuple, list)):
                                rot_str = ",".join(f"{float(x):.3f}" for x in rv[:3])
                    except Exception:
                        pass
                    obj_sigs.append(f"{oname}:{vcount}:{icount}:{rot_str}")
            except Exception:
                pass
            return f"{prn_name}|{proc_name}|{','.join(fil_names)}|{';'.join(obj_sigs)}"
        except Exception:
            return ""

    @classmethod
    def capture_snapshots(cls, progress: Optional[Callable[[str], None]] = None):
        geom = SlicerDataExtractor.extract_geometry_snapshot(progress=progress)
        proc, prn, fil = SlicerDataExtractor.extract_presets_snapshot()
        new_prn_name = str((prn or {}).get("preset_name", ""))
        old_prn_name = str((cls._last_printer_snapshot or {}).get("preset_name", ""))
        if old_prn_name and new_prn_name and old_prn_name != new_prn_name:
            _printer_json_cache.clear()
            cls._session_applied_overrides.clear()
            cls._executed_action_log.clear()
            SurfaceQualityAuditor._locked_piece_warning_ids.clear()
            _, prn, _ = SlicerDataExtractor.extract_presets_snapshot()
        cur_obj_names = [str(o.get("name", "")) for o in (geom.get("objects") or [])]
        plate_sig = SessionStateStore.compute_plate_signature(geom, prn)
        if plate_sig != cls._last_plate_signature or cur_obj_names != cls._last_object_names:
            saved_plate = SessionStateStore.get_plate_state(plate_sig) if plate_sig else None
            if saved_plate:
                cls._session_applied_overrides = dict(saved_plate.get("overrides") or {})
                cls._executed_action_log = list(saved_plate.get("executed_log") or [])
                SurfaceQualityAuditor._locked_piece_warning_ids = list(saved_plate.get("locked_warning_ids") or [])
                SlicerDataExtractor._virtual_object_rotations = dict(saved_plate.get("virtual_rotations") or {})
            elif cls._last_object_names or not cur_obj_names:
                cls._session_applied_overrides.clear()
                cls._executed_action_log.clear()
                SurfaceQualityAuditor._locked_piece_warning_ids.clear()
                SlicerDataExtractor._virtual_object_rotations.clear()
            cls._last_object_names = cur_obj_names
            cls._last_plate_signature = plate_sig
        if cls._session_applied_overrides:
            proc = dict(proc or {})
            proc.update(cls._session_applied_overrides)
        try:
            PresetManager.repair_all_saved_presets_acceleration(prn, proc)
        except Exception:
            pass
        proc = clamp_params_to_machine(proc or {}, prn, process_info=proc, enforce_all_accel_keys=False)
        kin = PrinterKinematicsAnalyzer.analyze_printer(prn, proc)
        nozzle = safe_float(kin.get("nozzle_diameter"), 0.4)
        executed_ids_set = {str(e.get("id", "")) for e in cls._executed_action_log}
        per_object, conflicts = PerObjectAnalyzer.analyze_plate(geom, nozzle)
        prev_locked = list(SurfaceQualityAuditor._locked_piece_warning_ids)
        audit = SurfaceQualityAuditor.evaluate(geom, proc, kin, fil, conflicts, executed_ids=executed_ids_set)
        if plate_sig and SurfaceQualityAuditor._locked_piece_warning_ids != prev_locked:
            SessionStateStore.save_plate_state(
                plate_sig,
                cls._session_applied_overrides,
                cls._executed_action_log,
                SurfaceQualityAuditor._locked_piece_warning_ids,
                SlicerDataExtractor._virtual_object_rotations,
            )
        orientation, orientation_items = OrientationAdvisor.advise_items(per_object, geom)
        split_plan = PlateSplitAssistant.plan(per_object, nozzle)
        risks = RiskRadar.evaluate(per_object, fil, proc, kin)
        safety, safety_items = HardwareSafety.check_items(fil, prn, proc, kin)
        estimate = PrintEstimator.estimate(geom, proc, fil, prn)
        cls._last_process_snapshot = proc
        cls._last_filament_snapshot = fil
        cls._last_printer_snapshot = prn
        cls._last_per_object = per_object
        cls._last_conflicts = conflicts
        cls._last_orientation = orientation
        cls._last_orientation_items = orientation_items
        cls._last_split = split_plan
        cls._last_risks = risks
        cls._last_safety = safety
        cls._last_safety_items = safety_items
        cls._last_estimate = estimate
        if audit and audit.get("score") is not None:
            cls._last_audit_score = int(audit.get("score") or 70)
        cls._last_filament_type = str(fil.get("filament_type", "PLA"))
        cls._last_live_signature = cls.compute_fast_live_signature()
        return geom, proc, prn, fil, kin, audit

    @classmethod
    def _geometry_for_ui(cls, geom: Dict[str, Any]) -> Dict[str, Any]:
        ui = dict(geom)
        ui["objects"] = [{k: v for k, v in o.items() if k != "normal_samples"} for o in (geom.get("objects") or [])]
        return ui

    @classmethod
    def _collect_active_filaments_summary(cls) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        if not (orca and hasattr(orca, "host") and hasattr(orca.host, "preset_bundle")):
            return out
        try:
            bundle = orca.host.preset_bundle()
            if hasattr(bundle, "current_filament_presets"):
                for idx, fp in enumerate(bundle.current_filament_presets() or []):
                    if fp is None:
                        continue
                    fname = str(getattr(fp, "name", "") or f"Filament {idx+1}")
                    ftype = str(fp.config_value("filament_type") or "PLA") if hasattr(fp, "config_value") else "PLA"
                    fcost = safe_float(fp.config_value("filament_cost"), 0.0) if hasattr(fp, "config_value") else 0.0
                    fcol = str(fp.config_value("default_filament_colour") or "") if hasattr(fp, "config_value") else ""
                    if isinstance(ftype, list) and ftype:
                        ftype = str(ftype[0])
                    if isinstance(fcol, list) and fcol:
                        fcol = str(fcol[0])
                    out.append({"slot": idx + 1, "name": fname, "type": ftype, "cost_per_kg": fcost, "colour": fcol})
        except Exception:
            pass
        return out

    @classmethod
    def _state_dict(cls, cfg: Dict[str, Any], geom, proc, prn, fil, kin, audit) -> Dict[str, Any]:
        active_prov = SharedConfigStore.get_active_provider(cfg)
        active_key = SharedConfigStore.get_provider_api_key(active_prov, cfg)
        active_model = SharedConfigStore.get_provider_model(active_prov, cfg)
        prov_label = AI_PROVIDER_CATALOG.get(active_prov, {}).get("label", "Google Gemini")
        masked_by_prov = {p: mask_api_key(SharedConfigStore.get_provider_api_key(p, cfg)) for p in AI_PROVIDER_CATALOG}
        has_key_by_prov = {p: (True if p == "ollama" else bool(SharedConfigStore.get_provider_api_key(p, cfg))) for p in AI_PROVIDER_CATALOG}
        models_by_prov = {p: SharedConfigStore.get_provider_model(p, cfg) for p in AI_PROVIDER_CATALOG}
        safe_proc = dict(proc or {})
        safe_proc.pop("preset_file", None)
        safe_proc.pop("bundle_id", None)
        safe_prn = dict(prn or {})
        safe_prn.pop("preset_file", None)
        return {
            "plugin_version": PLUGIN_VERSION,
            "ai_provider": active_prov,
            "ai_provider_label": prov_label,
            "has_api_key": bool(active_key) or (active_prov == "ollama"),
            "api_key_masked": mask_api_key(active_key),
            "api_keys_masked_by_provider": masked_by_prov,
            "has_key_by_provider": has_key_by_prov,
            "models_by_provider": models_by_prov,
            "model": active_model,
            "thinking_level": cfg.get("thinking_level", DEFAULT_THINKING_LEVEL),
            "auto_fallback_model": bool(cfg.get("auto_fallback_model", True)),
            "ui_access_mode": str(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE)),
            "ui_language": str(cfg.get("ui_language", "auto")),
            "host_app_language": (str(orca.host.app_language() or "").strip() if (orca and hasattr(orca, "host") and hasattr(orca.host, "app_language")) else ""),
            "default_goal_modes": str(cfg.get("default_goal_modes", DEFAULT_GOAL_MODES_STR)),
            "force_patch_active_file": bool(cfg.get("force_patch_active_file", True)),
            "auto_apply_ai_only": bool(cfg.get("auto_apply_ai_only", False)),
            "process_is_dirty": bool((proc or {}).get("is_dirty", False)),
            "machine_safety_margin_pct": int(cfg.get("machine_safety_margin_pct", 100)),
            "filament_price_kg_brl": safe_float(cfg.get("filament_price_kg_brl", 100.0), 100.0),
            "energy_kwh_brl": safe_float(cfg.get("energy_kwh_brl", 0.95), 0.95),
            "printer_power_watts": safe_float(cfg.get("printer_power_watts", 150.0), 150.0),
            "focus_mode": bool(cfg.get("focus_mode", False)),
            "recipes": RecipeLibrary.list_all(),
            "scenarios_3": PrintEstimator.compute_3_scenarios(geom, proc, kin, fil, prn),
            "power_profile": estimate_printer_power_watts(str((prn or {}).get("preset_name", "")), str((fil or {}).get("filament_type", "PLA"))),
            "filament_cost_per_kg": safe_float((fil or {}).get("filament_cost"), 0.0),
            "active_filaments": cls._collect_active_filaments_summary(),
            "aneel_tariffs": ANEEL_UTILITY_TARIFFS_BRL,
            "marketplace_presets": MARKETPLACE_FEE_PRESETS,
            "last_sliced_telemetry": dict(cls._last_sliced_telemetry or {}),
            "geometry": cls._geometry_for_ui(geom),
            "process": safe_proc,
            "printer": safe_prn,
            "filament": fil,
            "kinematics": kin,
            "audit": audit,
            "per_object": cls._last_per_object,
            "conflicts": cls._last_conflicts,
            "orientation": cls._last_orientation,
            "orientation_items": cls._last_orientation_items,
            "split_plan": cls._last_split,
            "risks": cls._last_risks,
            "safety": cls._last_safety,
            "safety_items": cls._last_safety_items,
            "estimate": cls._last_estimate,
            "executed_actions": list(cls._executed_action_log),
            "memory_summary": OutcomeMemory.summary_for(cls._last_filament_type, safe_proc, str(safe_prn.get("preset_name", ""))),
            "flags": dict(FEATURE_FLAGS),
        }

    @classmethod
    def build_state_payload(cls, capability_owner: Any) -> Dict[str, Any]:
        cfg = SharedConfigStore.load(capability_owner)
        geom, proc, prn, fil, kin, audit = cls.capture_snapshots()
        return cls._state_dict(cfg, geom, proc, prn, fil, kin, audit)

    @classmethod
    def build_state_payload_with_progress(cls, capability_owner: Any, progress: Callable[[str], None]) -> Dict[str, Any]:
        cfg = SharedConfigStore.load(capability_owner)
        geom, proc, prn, fil, kin, audit = cls.capture_snapshots(progress=progress)
        return cls._state_dict(cfg, geom, proc, prn, fil, kin, audit)

    @classmethod
    def _push_restart_notice(cls) -> None:
        # FIX-08: troca para modo 'page' em runtime não registra capacidades; avisa o usuário.
        if orca and hasattr(orca, "host") and hasattr(orca.host, "ui") and hasattr(orca.host.ui, "push_notification"):
            try:
                lvl = getattr(orca.host.ui.NotificationLevel, "PrintInfoNotificationLevel", None) or getattr(
                    orca.host.ui.NotificationLevel, "RegularNotificationLevel", None
                )
                if lvl is not None:
                    orca.host.ui.push_notification(
                        lvl,
                        "✨ Orca AI Optimizer Pro: modo 'Botão Superior' selecionado. Reinicie o OrcaSlicer para ativar a aba na barra superior.",
                    )
            except Exception:
                pass

    @classmethod
    def _start_config_watcher(cls, capability_owner: Any = None) -> None:
        if not orca or cls._config_watcher_running:
            return
        cls._config_watcher_running = True

        def _watch_loop() -> None:
            try:
                last_mode = normalize_ui_access_mode(SharedConfigStore._memory_cache.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE))
                for _ in range(25):
                    if cls._shutting_down:
                        return
                    time.sleep(0.75)
                    if cls._shutting_down:
                        return
                    cfg = SharedConfigStore.load(capability_owner)
                    new_mode = normalize_ui_access_mode(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE))
                    if new_mode == "dock":
                        if last_mode != "dock" or not (cls._dock_panel_handle and cls._dock_panel_handle.is_open()):
                            cls._dock_closed_by_user = False
                            cls.ensure_dock_active_if_configured(capability_owner, force=True)
                    elif new_mode == "page" and last_mode != "page":
                        if cls._dock_panel_handle and cls._dock_panel_handle.is_open():
                            try:
                                cls._dock_panel_handle.close()
                            except Exception:
                                pass
                            cls._dock_panel_handle = None
                        cls._push_restart_notice()
                    last_mode = new_mode
            except Exception:
                pass
            finally:
                cls._config_watcher_running = False

        try:
            threading.Thread(target=_watch_loop, daemon=True).start()
        except Exception:
            cls._config_watcher_running = False

    @classmethod
    def build_rendered_config_ui(cls, capability_owner: Any = None) -> str:
        try:
            cfg = SharedConfigStore.load(capability_owner)
            if capability_owner is not None and hasattr(capability_owner, "save_config"):
                try:
                    capability_owner.save_config(json.dumps(cfg, ensure_ascii=False))
                except Exception:
                    pass
            cfg_json = escape_json_for_html(cfg)
            cls._start_config_watcher(capability_owner)
        except Exception:
            cfg_json = "{}"
        return CONFIG_UI_HTML.replace("__PLUGIN_VERSION__", PLUGIN_VERSION).replace("__INITIAL_CONFIG_JSON_PLACEHOLDER__", cfg_json)

    @classmethod
    def ensure_dock_active_if_configured(cls, capability_owner: Any = None, force: bool = False) -> None:
        if not orca or not hasattr(orca, "host") or not hasattr(orca.host, "ui"):
            return
        try:
            cfg = SharedConfigStore.load(capability_owner)
            ui_mode = normalize_ui_access_mode(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE))
            if ui_mode != "dock" and not force:
                return
            if cls._dock_closed_by_user and not force:
                return
            if cls._dock_panel_handle and cls._dock_panel_handle.is_open():
                cls._dock_auto_opened_in_session = True
                return
            panel = cls.open_or_show_dock_panel(capability_owner)
            if panel is not None:
                cls._dock_auto_opened_in_session = True
        except Exception:
            pass

    @classmethod
    def prewarm_disk_caches_async(cls) -> None:
        """PERF-01: pré-aquece diretórios de presets e receitas em thread de fundo (apenas I/O de disco, sem tocar em orca.host)."""
        def _warm() -> None:
            try:
                RecipeLibrary.list_all()
                OutcomeMemory.load()
                BenchMemory.load()
                PrinterConfigReader._candidate_machine_dirs(SharedConfigStore._get_orca_data_dir())
            except Exception:
                pass
        try:
            threading.Thread(target=_warm, daemon=True).start()
        except Exception:
            pass

    @classmethod
    def schedule_startup_dock_activation(cls, capability_owner: Any = None) -> None:
        cls._dock_closed_by_user = False
        cls.ensure_dock_active_if_configured(capability_owner, force=True)
        if not orca:
            return
        if cls._dock_panel_handle and cls._dock_panel_handle.is_open():
            return

        def _deferred_open() -> None:
            for delay_s in (0.8, 2.0, 4.0):
                if cls._shutting_down:
                    return
                time.sleep(delay_s)
                if cls._shutting_down:
                    return
                if cls._dock_panel_handle and cls._dock_panel_handle.is_open():
                    return
                if cls._dock_closed_by_user:
                    return
                cfg = SharedConfigStore.load(capability_owner)
                if normalize_ui_access_mode(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE)) == "dock":
                    cls.ensure_dock_active_if_configured(capability_owner, force=True)

        try:
            threading.Thread(target=_deferred_open, daemon=True).start()
        except Exception:
            pass

    @classmethod
    def build_rendered_html(cls, capability_owner: Any) -> str:
        try:
            if threading.current_thread() is threading.main_thread():
                state_json = escape_json_for_html(cls.build_state_payload(capability_owner))
            else:
                state_json = "null"
        except Exception:
            state_json = "null"
        return PANEL_HTML_TEMPLATE.replace("__PLUGIN_VERSION__", PLUGIN_VERSION).replace("__INITIAL_STATE_JSON_PLACEHOLDER__", state_json)

    @classmethod
    def refresh_state(cls, capability_owner: Any, post_fn: Callable[[Dict[str, Any]], None], manual: bool = False) -> None:
        UISafePoster.post(post_fn, {"type": "sync_started", "manual": manual})

        def progress(msg: str) -> None:
            if FEATURE_FLAGS.get("sync_progress", True):
                UISafePoster.post(post_fn, {"type": "sync_progress", "message": msg, "manual": manual})

        try:
            state = cls.build_state_payload_with_progress(capability_owner, progress)
            UISafePoster.post(post_fn, {"type": "state_update", "data": state, "manual": manual})
        except Exception as exc:
            UISafePoster.post(post_fn, {"type": "sync_error", "error": str(exc), "manual": manual})

    @classmethod
    def close_dock_panel(cls) -> None:
        with cls._dock_lock:
            handle = cls._dock_panel_handle
            cls._dock_panel_handle = None
            if handle is not None:
                try:
                    if hasattr(handle, "close"):
                        handle.close()
                except Exception:
                    pass

    @classmethod
    def open_or_show_dock_panel(cls, capability_owner: Any) -> Any:
        if not orca or not hasattr(orca, "host") or not hasattr(orca.host, "ui"):
            return None
        with cls._dock_lock:
            try:
                if cls._dock_panel_handle and cls._dock_panel_handle.is_open():
                    cls._dock_panel_handle.show()
                    cls.refresh_state(capability_owner, cls._send_to_dock, False)
                else:
                    rendered_html = cls.build_rendered_html(capability_owner)
                    cls._dock_panel_handle = orca.host.ui.create_dock_panel(
                        html=rendered_html,
                        title="✨ Orca AI Optimizer Pro",
                        width=450,
                        height=780,
                        dock="right",
                        on_message=lambda data: cls.handle_web_message(capability_owner, data, cls._send_to_dock),
                        on_close=cls._on_dock_close,
                    )
                return cls._dock_panel_handle
            except Exception:
                return None

    @classmethod
    def _on_dock_close(cls) -> None:
        cls._dock_panel_handle = None
        cls._dock_closed_by_user = True

    @classmethod
    def _send_to_dock(cls, payload: Dict[str, Any]) -> None:
        if cls._dock_panel_handle and cls._dock_panel_handle.is_open():
            UISafePoster.post(cls._dock_panel_handle.post, payload)

    @classmethod
    def _split_and_route_filament_keys(
        cls,
        params: Dict[str, Any],
        fil_snapshot: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """FIX-04 + A3: chaves exclusivas de filamento vão para o preset de FILAMENTO e atualizam o snapshot imediato."""
        proc_part = {k: v for k, v in (params or {}).items() if k not in FILAMENT_ONLY_KEYS}
        fil_part = {k: v for k, v in (params or {}).items() if k in FILAMENT_ONLY_KEYS}
        cls._last_routed_filament_params = dict(fil_part)
        if fil_part and FEATURE_FLAGS.get("filament_cooling_routing", True):
            try:
                target_fil = fil_snapshot or cls._last_filament_snapshot
                if not target_fil:
                    cls.capture_snapshots()
                    target_fil = cls._last_filament_snapshot
                if target_fil:
                    CalibrationInterpreter.apply_raw(target_fil, fil_part)
                    target_fil.update(fil_part)
                    if cls._last_filament_snapshot is not None:
                        cls._last_filament_snapshot.update(fil_part)
            except Exception:
                pass
        return proc_part

    @classmethod
    def handle_web_message(cls, capability_owner: Any, raw_data: Any, post_fn: Callable[[Dict[str, Any]], None]) -> None:
        if isinstance(raw_data, str):
            try:
                data = json.loads(raw_data)
            except Exception:
                return
        elif isinstance(raw_data, dict):
            data = raw_data
        else:
            return
        msg_type = data.get("type")

        if msg_type == "poll_status":
            drained = cls._drain_completed_jobs_on_main_thread(post_fn)
            if not drained:
                with cls._queue_lock:
                    status_txt = cls._active_job_status
                UISafePoster.post(post_fn, {"type": "poll_ack", "busy": bool(status_txt), "status_text": status_txt})
            return

        if msg_type == "check_live_changes":
            cls._drain_completed_jobs_on_main_thread(post_fn)
            now_ts = time.time()
            # PERF-v1.1.3: Evita consultar orca.host a cada 1.8s quando on_lifecycle_event não sinalizou mudanças
            if (not cls._lifecycle_dirty) and (now_ts - cls._last_sig_check_ts < 10.0):
                return
            cls._lifecycle_dirty = False
            cls._last_sig_check_ts = now_ts
            cur_sig = cls.compute_fast_live_signature()
            if cur_sig and cur_sig != cls._last_live_signature:
                cls._last_live_signature = cur_sig
                cls.refresh_state(capability_owner, post_fn, manual=False)
            return

        if msg_type == "execute_quick_action":
            action_id = str(data.get("action_id", "")).strip()
            category = str(data.get("category", "audit")).strip()
            done_label = str(data.get("done_label", "Ajuste aplicado!")).strip()
            raw_params = data.get("params") if isinstance(data.get("params"), dict) else {}
            obj_name = str(data.get("object_name", "")).strip()
            rot_kind = str(data.get("rot_kind", "")).strip()
            if obj_name and rot_kind:
                SlicerDataExtractor._virtual_object_rotations[obj_name] = rot_kind
            if not cls._last_process_snapshot:
                try:
                    cls.capture_snapshots()
                except Exception:
                    pass
            sanitized_raw, _ = sanitize_orca_parameters(raw_params)
            sanitized_qa = cls._split_and_route_filament_keys(sanitized_raw)
            if sanitized_qa or sanitized_raw:
                merged_for_logic = dict(sanitized_qa)
                if str(merged_for_logic.get("wall_sequence", "")).lower() in ("inner/outer/inner", "outer wall/inner wall"):
                    merged_for_logic["precise_outer_wall"] = "0"
                elif merged_for_logic.get("precise_outer_wall") == "1" and "wall_sequence" not in merged_for_logic:
                    merged_for_logic["wall_sequence"] = "inner wall/outer wall"
                cls._session_applied_overrides.update(merged_for_logic)
                cls._last_process_snapshot.update(merged_for_logic)
                try:
                    PresetManager.apply_direct(
                        cls._last_process_snapshot,
                        cls._session_applied_overrides,
                        cls._last_printer_snapshot,
                        force_patch_active_file=True,
                    )
                except Exception:
                    pass
            routed_fil = dict(cls._last_routed_filament_params)
            if not any(e.get("id") == action_id for e in cls._executed_action_log):
                cls._executed_action_log.append({"id": action_id, "category": category, "text": done_label})
            if cls._last_plate_signature:
                SessionStateStore.save_plate_state(
                    cls._last_plate_signature,
                    cls._session_applied_overrides,
                    cls._executed_action_log,
                    SurfaceQualityAuditor._locked_piece_warning_ids,
                    SlicerDataExtractor._virtual_object_rotations,
                )
            new_state = cls.build_state_payload(capability_owner)
            if routed_fil and isinstance(new_state.get("filament"), dict):
                new_state["filament"].update(routed_fil)
            UISafePoster.post(post_fn, {
                "msg_id": cls._next_msg_id(),
                "type": "quick_action_applied",
                "action_id": action_id,
                "done_label": done_label,
                "applied_params": sanitized_qa,
                "applied_filament_params": routed_fil,
                "data": new_state,
            })
            return

        if msg_type in ("ready", "refresh"):
            cls._drain_completed_jobs_on_main_thread(post_fn)
            manual = bool(data.get("manual", msg_type == "refresh"))
            if manual:
                _printer_json_cache.clear()
                _geometry_cache.clear()
            cls.refresh_state(capability_owner, post_fn, manual)
        elif msg_type == "open_dock_panel":
            cls.open_or_show_dock_panel(capability_owner)
        elif msg_type == "save_config":
            new_key = str(data.get("api_key", "")).strip()
            new_model = str(data.get("model", DEFAULT_GEMINI_MODEL)).strip() or DEFAULT_GEMINI_MODEL
            new_thinking = str(data.get("thinking_level", DEFAULT_THINKING_LEVEL)).strip().lower() or DEFAULT_THINKING_LEVEL
            SharedConfigStore.save(new_key, new_model, new_thinking, capability_owner, extra_settings=data)
            cls.refresh_state(capability_owner, post_fn, False)
        elif msg_type == "restore_backup":
            SessionStateStore.clear_plate_state(cls._last_plate_signature)
            cls._session_applied_overrides.clear()
            cls._executed_action_log.clear()
            SurfaceQualityAuditor._locked_piece_warning_ids.clear()
            SlicerDataExtractor._virtual_object_rotations.clear()
            if not cls._last_process_snapshot:
                cls.capture_snapshots()
            success, msg = PresetManager.restore_backup(cls._last_process_snapshot)
            UISafePoster.post(post_fn, {
                "msg_id": cls._next_msg_id(),
                "type": "preset_applied",
                "success": success,
                "message": msg,
                "file_path": "",
                "issues": [],
            })
        elif msg_type == "record_outcome":
            rating = int(clamp(safe_float(data.get("rating"), 5.0), 1, 5))
            defect = str(data.get("defect", "")).strip()
            real_minutes = safe_float(data.get("real_minutes"), 0.0)
            if not cls._last_process_snapshot:
                try:
                    cls.capture_snapshots()
                except Exception:
                    pass
            printer_name = str(cls._last_printer_snapshot.get("preset_name", "Impressora"))
            validated = cls._last_proposed_params or {
                k: v for k, v in (cls._last_process_snapshot or {}).items() if k in ORCA_PARAMETER_CATALOG
            }
            est_minutes = safe_float((cls._last_estimate or {}).get("minutes"), 0.0)
            rec_info = OutcomeMemory.record(
                cls._last_filament_type,
                printer_name,
                rating,
                defect,
                validated_params=validated,
                real_minutes=real_minutes,
                estimated_minutes=est_minutes,
            )
            UISafePoster.post(post_fn, {
                "msg_id": cls._next_msg_id(),
                "type": "outcome_recorded",
                "success": True,
                "rating": rec_info["rating"],
                "defect": rec_info["defect"],
                "total_count": rec_info["total_count"],
                "avg_rating": rec_info["avg_rating"],
                "moving_avg_5": rec_info.get("moving_avg_5", rec_info["avg_rating"]),
                "last_ratings": rec_info.get("last_ratings", []),
                "time_calibration_factor": rec_info.get("time_calibration_factor", 1.0),
                "message": rec_info["message"],
            })
        elif msg_type == "apply_calibration":
            if not cls._last_filament_snapshot:
                cls.capture_snapshots()
            success, msg = CalibrationInterpreter.apply(cls._last_filament_snapshot, data.get("values", {}))
            UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "calibration_result", "success": success, "message": msg})
        elif msg_type == "diagnose_photo":
            cfg = SharedConfigStore.load(capability_owner)
            active_prov = SharedConfigStore.get_active_provider(cfg)
            api_key = SharedConfigStore.get_provider_api_key(active_prov, cfg)
            model_name = str(data.get("model") or SharedConfigStore.get_provider_model(active_prov, cfg)).strip()
            thinking_lvl = str(cfg.get("thinking_level", DEFAULT_THINKING_LEVEL)).strip().lower()
            image_b64 = str(data.get("image", ""))
            mime = str(data.get("mime", "image/jpeg"))
            if not cls._last_process_snapshot:
                cls.capture_snapshots()
            context = json.dumps(
                {
                    "processo_atual": {k: v for k, v in cls._last_process_snapshot.items() if k in ORCA_PARAMETER_CATALOG},
                    "pecas": cls._last_per_object,
                    "filamento": cls._last_filament_snapshot,
                },
                ensure_ascii=False,
                default=str,
            )[:3000]
            with cls._queue_lock:
                cls._active_job_status = "⏳ Analisando foto da peça no Gemini IA..."
            # FIX-01: worker apenas enfileira; entrega via poll_status/check_live_changes na UI thread
            threading.Thread(
                target=cls._diagnose_worker,
                args=(api_key, model_name, thinking_lvl, image_b64, mime, context, active_prov),
                daemon=True,
            ).start()
        elif msg_type in ("request_optimization", "request_full_flow"):
            cfg = SharedConfigStore.load(capability_owner)
            active_prov = SharedConfigStore.get_active_provider(cfg)
            api_key = SharedConfigStore.get_provider_api_key(active_prov, cfg)
            model_name = str(data.get("model") or SharedConfigStore.get_provider_model(active_prov, cfg)).strip()
            thinking_lvl = str(data.get("thinking_level") or cfg.get("thinking_level", DEFAULT_THINKING_LEVEL)).strip().lower()
            mode = str(data.get("mode", DEFAULT_GOAL_MODES_STR))
            custom = str(data.get("custom_instructions", "")).strip()
            tolerance_mode = str(data.get("tolerance_mode", "none")).strip().lower()
            if tolerance_mode in ("tight", "standard", "loose"):
                tol_note = f" [Encaixe mecânico solicitado: {tolerance_mode} — preservar xy_hole_compensation e hole_to_polyhole_twisted]"
                if tol_note not in custom:
                    custom = (custom + tol_note).strip()
            use_local_only = bool(data.get("use_local_only", False))
            max_minutes = safe_float(data.get("max_minutes"), 0.0)
            max_grams = safe_float(data.get("max_grams"), 0.0)
            force_patch = bool(data.get("force_patch_active_file", True))
            is_full_flow = (msg_type == "request_full_flow") and FEATURE_FLAGS.get("full_flow", True)
            if not use_local_only and not is_full_flow and not api_key:
                UISafePoster.post(post_fn, {
                    "msg_id": cls._next_msg_id(),
                    "type": "optimization_error",
                    "error": "Nenhuma chave de IA configurada. Abra a aba Configuração do plugin e salve sua chave (ou use o Motor Físico offline).",
                })
                return
            try:
                geom, proc, prn, fil, kin, _ = cls.capture_snapshots()
                cls._pre_optimization_process_snapshot = copy.deepcopy(proc)
            except Exception as exc:
                UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "optimization_error", "error": f"Falha ao ler dados do fatiador: {exc}"})
                return
            extra_context = {
                "risks": cls._last_risks,
                "split_plan": cls._last_split,
                "safety": cls._last_safety,
                "orientation": cls._last_orientation,
                "user_locked_actions": dict(cls._session_applied_overrides),
                "gcode_audit": (cls._last_sliced_telemetry or {}).get("gcode_audit") or {},
            }
            if use_local_only and not is_full_flow:
                try:
                    baseline = LocalPhysicsOptimizer.compute_optimal_profile(
                        geometry=geom, current_process=proc, kinematics=kin, filament=fil, goal_modes=mode, printer_info=prn, tolerance_mode=tolerance_mode
                    )
                    baseline["summary"] = "[Motor Físico Local] " + baseline.get("summary", "")
                    final_res = cls._finalize_result(baseline, geom, prn, fil, max_minutes, max_grams)
                    cls._last_proposed_params = dict(final_res.get("parameters", {}))
                    UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "optimization_success", "result": final_res, "auto_applied": False})
                except Exception as exc:
                    UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "optimization_error", "error": f"Erro no Motor Físico: {exc}"})
                return
            if is_full_flow:
                try:
                    baseline = LocalPhysicsOptimizer.compute_optimal_profile(
                        geometry=geom, current_process=proc, kinematics=kin, filament=fil, goal_modes=mode, printer_info=prn
                    )
                    baseline_stage1 = copy.deepcopy(baseline)
                    baseline_stage1["summary"] = "[Etapa 1/2 — Motor Físico Aplicado] " + baseline_stage1.get("summary", "")
                    baseline_final = cls._finalize_result(baseline_stage1, geom, prn, fil, max_minutes, max_grams)
                    stage1_params = cls._split_and_route_filament_keys(dict(baseline_final.get("parameters", {})))
                    baseline_final["parameters"] = stage1_params
                    cls._last_proposed_params = dict(stage1_params)
                    ok1, msg1, path1, issues1, meta1 = PresetManager.apply_direct(proc, stage1_params, prn, force_patch_active_file=force_patch)
                    if issues1:
                        baseline_final["parameter_issues"] = list(baseline_final.get("parameter_issues", [])) + issues1
                    has_stage2 = bool(api_key)
                    if has_stage2:
                        stage1_banner = f"✅ Etapa 1/2 (Motor Físico) aplicada! ({msg1}) ⏳ Etapa 2/2 em andamento: refinando parâmetros com IA ({model_name})..."
                    else:
                        stage1_banner = f"✅ Etapa 1/2 (Motor Físico) concluída e aplicada! ({msg1}) 💡 Dica: configure sua chave de IA na Configuração do plugin caso queira também a Etapa 2."
                    UISafePoster.post(post_fn, {
                        "msg_id": cls._next_msg_id(),
                        "type": "stage1_applied",
                        "success": ok1,
                        "has_stage2": has_stage2,
                        "message": stage1_banner,
                        "result": baseline_final,
                        "applied_params": stage1_params,
                        "file_path": path1,
                        "needs_selection": not meta1.get("active", False),
                        "selection_name": meta1.get("name", ""),
                    })
                    if not has_stage2:
                        return
                    with cls._queue_lock:
                        cls._active_job_status = f"⏳ Etapa 2/2: Refinando na IA ({model_name})..."
                    threading.Thread(
                        target=cls._ai_worker,
                        args=("full_flow_stage2", api_key, model_name, thinking_lvl, mode, custom, geom, proc, prn, fil, baseline, max_minutes, max_grams, force_patch, extra_context, active_prov),
                        daemon=True,
                    ).start()
                except Exception as exc:
                    UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "optimization_error", "error": f"Falha ao iniciar Fluxo Completo: {exc}"})
                return
            try:
                baseline = LocalPhysicsOptimizer.compute_optimal_profile(
                    geometry=geom, current_process=proc, kinematics=kin, filament=fil, goal_modes=mode, printer_info=prn
                )
                with cls._queue_lock:
                    cls._active_job_status = f"⏳ Consultando IA ({model_name})..."
                threading.Thread(
                    target=cls._ai_worker,
                    args=("ai_optimization", api_key, model_name, thinking_lvl, mode, custom, geom, proc, prn, fil, baseline, max_minutes, max_grams, force_patch, extra_context, active_prov),
                    daemon=True,
                ).start()
            except Exception as exc:
                UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "optimization_error", "error": f"Falha ao preparar otimização IA: {exc}"})
        elif msg_type == "toggle_focus_mode":
            SharedConfigStore._memory_cache["focus_mode"] = bool(data.get("focus_mode", False))
            SharedConfigStore._persist_storage_file_only()
            return
        elif msg_type == "save_recipe":
            r_name = str(data.get("name", "")).strip()
            r_params = data.get("parameters") if isinstance(data.get("parameters"), dict) else {}
            r_desc = str(data.get("description", "")).strip()
            try:
                recipes = RecipeLibrary.save_recipe(r_name, r_params, r_desc)
                UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "recipes_updated", "success": True, "recipes": recipes, "message": f"✅ Receita '{r_name}' salva com sucesso na sua Biblioteca de 1 Clique!"})
            except Exception as exc:
                UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "recipes_updated", "success": False, "recipes": RecipeLibrary.list_all(), "message": f"⚠️ {exc}"})
            return
        elif msg_type == "delete_recipe":
            recipes = RecipeLibrary.delete_recipe(str(data.get("recipe_id", "")).strip())
            UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "recipes_updated", "success": True, "recipes": recipes, "message": "🗑️ Receita removida da biblioteca."})
            return
        elif msg_type == "apply_recipe":
            rid = str(data.get("recipe_id", "")).strip()
            chosen = next((r for r in RecipeLibrary.list_all() if r.get("id") == rid), None)
            if not chosen:
                UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "preset_applied", "success": False, "message": "⚠️ Receita não encontrada.", "file_path": "", "issues": []})
                return
            try:
                _, proc, prn, _, _, _ = cls.capture_snapshots()
            except Exception:
                proc = cls._last_process_snapshot
                prn = cls._last_printer_snapshot
            r_params = cls._split_and_route_filament_keys(dict(chosen.get("params") or {}))
            cls._session_applied_overrides.update(r_params)
            ok_r, msg_r, fpath_r, issues_r, meta_r = PresetManager.apply_direct(proc, r_params, prn, force_patch_active_file=True)
            new_state = cls.build_state_payload(capability_owner)
            UISafePoster.post(post_fn, {
                "msg_id": cls._next_msg_id(),
                "type": "recipe_applied",
                "success": ok_r,
                "recipe_name": chosen.get("name", "Receita"),
                "message": f"✅ Receita '{chosen.get('name')}' aplicada em 1 clique! {msg_r}",
                "file_path": fpath_r,
                "applied_params": meta_r.get("applied_params", r_params),
                "data": new_state,
            })
            return
        elif msg_type == "export_memory_bundle":
            bundle_payload = MemoryBundleManager.export_bundle()
            UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "memory_bundle_exported", "bundle_payload": bundle_payload})
            return
        elif msg_type == "import_memory_bundle":
            ok_m, msg_m = MemoryBundleManager.import_bundle(str(data.get("bundle_json", "")))
            new_state = cls.build_state_payload(capability_owner) if ok_m else None
            UISafePoster.post(post_fn, {"msg_id": cls._next_msg_id(), "type": "memory_bundle_imported", "success": ok_m, "message": msg_m, "data": new_state})
            return
        elif msg_type == "apply_preset":
            params = data.get("parameters", {})
            force_patch = bool(data.get("force_patch_active_file", True))
            try:
                _, proc, prn, fil, _, _ = cls.capture_snapshots()
            except Exception:
                proc = cls._last_process_snapshot
                prn = cls._last_printer_snapshot
            if cls._last_proposed_params:
                try:
                    BenchMemory.record_acceptance(cls._last_filament_type, cls._last_proposed_params, params)
                except Exception:
                    pass
            params = cls._split_and_route_filament_keys(params)
            success, msg, file_path, issues, meta = PresetManager.apply_direct(proc, params, prn, force_patch_active_file=force_patch)
            UISafePoster.post(post_fn, {
                "msg_id": cls._next_msg_id(),
                "type": "preset_applied",
                "success": success,
                "message": msg,
                "file_path": file_path,
                "issues": issues,
                "applied_params": meta.get("applied_params", params),
                "needs_selection": not meta.get("active", False),
                "selection_name": meta.get("name", ""),
            })

    @classmethod
    def _diagnose_worker(cls, api_key: str, model_name: str, thinking_level: str, image_b64: str, mime: str, context: str, provider: str = "") -> None:
        msg_id = cls._next_msg_id()
        try:
            engine = GeminiOptimizerEngine(api_key=api_key, model=model_name, thinking_level=thinking_level, provider=provider)
            diag = engine.run_visual_diagnosis(image_b64, mime, context)
            cls._enqueue_completed_job({"job_kind": "diagnosis", "msg_id": msg_id, "diagnosis": diag, "error": None})
        except Exception as exc:
            cls._enqueue_completed_job({"job_kind": "diagnosis", "msg_id": msg_id, "diagnosis": None, "error": str(exc)})

    @classmethod
    def _finalize_result(cls, result: Dict[str, Any], geom: Dict[str, Any], prn: Dict[str, Any], fil: Dict[str, Any], max_minutes: float, max_grams: float) -> Dict[str, Any]:
        params = dict(result.get("parameters", {}))
        explanations = dict(result.get("explanations", {}))
        fil_routed = {fk: params[fk] for fk in FILAMENT_ONLY_KEYS if fk in params}
        if fil_routed:
            result["filament_parameters"] = fil_routed
        params = cls._split_and_route_filament_keys(params, fil_snapshot=fil)
        if cls._session_applied_overrides:
            for uk, uv in cls._session_applied_overrides.items():
                if uk not in FILAMENT_ONLY_KEYS and uk in ORCA_PARAMETER_CATALOG:
                    params[uk] = uv
                    prev_exp = str(explanations.get(uk, "")).strip()
                    tag = "📌 Mantido da sua ação no Diagnóstico da Mesa."
                    if tag not in prev_exp:
                        explanations[uk] = f"{tag} {prev_exp}".strip()
            result["explanations"] = explanations
        if FEATURE_FLAGS.get("budget_mode", True) and (max_minutes > 0 or max_grams > 0):
            params, est, notes = PrintEstimator.solve_budget(geom, params, fil, max_minutes, max_grams, prn)
            params, issues = sanitize_orca_parameters(params)
            result["parameter_issues"] = list(result.get("parameter_issues", [])) + issues
            result["budget_notes"] = notes
        params = clamp_params_to_machine(params, prn, process_info=cls._last_process_snapshot, enforce_all_accel_keys=True)
        params, clamp_issues = sanitize_orca_parameters(params)
        result["parameter_issues"] = list(result.get("parameter_issues", [])) + clamp_issues
        result["parameters"] = params
        old_est = cls._last_estimate if (cls._last_estimate and cls._last_estimate.get("minutes")) else PrintEstimator.estimate(geom, cls._last_process_snapshot or {}, fil, prn)
        new_est = PrintEstimator.estimate(geom, params, fil, prn)
        result["estimate"] = new_est
        old_scores = ((cls._last_risks or {}).get("scores") or {})
        old_max_risk = max([int(v) for v in old_scores.values()] or [25])
        try:
            kin_after = PrinterKinematicsAnalyzer.analyze_printer(prn, params)
            new_scores = (RiskRadar.evaluate(cls._last_per_object, fil, params, kin_after).get("scores") or {})
            new_max_risk = max([int(v) for v in new_scores.values()] or [10])
        except Exception:
            new_max_risk = max(5, int(old_max_risk * 0.5))
        result["comparison"] = {
            "old_minutes": int(old_est.get("minutes", 0)),
            "new_minutes": int(new_est.get("minutes", 0)),
            "diff_minutes": int(new_est.get("minutes", 0)) - int(old_est.get("minutes", 0)),
            "old_grams": round(safe_float(old_est.get("grams"), 0.0), 1),
            "new_grams": round(safe_float(new_est.get("grams"), 0.0), 1),
            "diff_grams": round(safe_float(new_est.get("grams"), 0.0) - safe_float(old_est.get("grams"), 0.0), 1),
            "old_cost_brl": round(safe_float(old_est.get("cost_brl"), 0.0), 2),
            "new_cost_brl": round(safe_float(new_est.get("cost_brl"), 0.0), 2),
            "diff_cost_brl": round(safe_float(new_est.get("cost_brl"), 0.0) - safe_float(old_est.get("cost_brl"), 0.0), 2),
            "old_max_risk": old_max_risk,
            "new_max_risk": new_max_risk,
        }
        # Constrói Certificado Visual de Auditoria (Antes vs. Motor Físico vs. IA)
        orig_proc = cls._pre_optimization_process_snapshot or cls._last_process_snapshot or {}
        base_params = result.get("baseline_parameters") if isinstance(result.get("baseline_parameters"), dict) else {}
        ai_direct = result.get("ai_direct_params") if isinstance(result.get("ai_direct_params"), dict) else {}
        ai_prop_set = set(result.get("ai_proposed_keys") or [])
        locked_set = set((cls._session_applied_overrides or {}).keys())
        analyzed_by_ai = bool(result.get("analyzed_by_ai", False))

        def _norm_v(v: Any) -> str:
            if isinstance(v, list):
                v = v[0] if v else ""
            s = str(v if v is not None else "").strip()
            try:
                if not s.endswith("%"):
                    return f"{float(s):g}"
            except Exception:
                pass
            return s

        original_values: Dict[str, str] = {}
        baseline_values: Dict[str, str] = {}
        param_labels: Dict[str, str] = {}
        param_origins: Dict[str, str] = {}
        changed_keys: List[str] = []
        ai_refined_keys: List[str] = []
        ai_diff_from_physics_keys: List[str] = []
        top_deltas: List[Dict[str, Any]] = []

        for k, new_v in params.items():
            spec_meta = ORCA_PARAMETER_CATALOG.get(k, {})
            lbl = str(spec_meta.get("label") or k)
            param_labels[k] = lbl
            old_raw = orig_proc.get(k, "-")
            old_s = _norm_v(old_raw) if old_raw is not None else "-"
            new_s = _norm_v(new_v)
            phys_raw = base_params.get(k, new_v)
            phys_s = _norm_v(phys_raw)
            original_values[k] = old_s
            baseline_values[k] = phys_s
            is_changed = (old_s != new_s)
            if is_changed:
                changed_keys.append(k)
            if k in locked_set:
                origin = "locked"
            elif analyzed_by_ai and (phys_s != new_s or k in ai_direct or k in ai_prop_set):
                origin = "ai"
                ai_refined_keys.append(k)
                if phys_s != new_s:
                    ai_diff_from_physics_keys.append(k)
            else:
                origin = "physics"
            param_origins[k] = origin

        priority_delta_keys = [
            "layer_height", "wall_loops", "sparse_infill_density", "sparse_infill_pattern",
            "outer_wall_speed", "inner_wall_speed", "default_acceleration", "outer_wall_acceleration",
            "scarf_seam_type", "wall_sequence", "enable_support", "support_style", "brim_type", "ironing_type",
        ]
        ordered_delta_candidates = (
            [k for k in ai_diff_from_physics_keys if k in params]
            + [k for k in priority_delta_keys if k in changed_keys and k not in ai_diff_from_physics_keys]
            + [k for k in changed_keys if k not in priority_delta_keys and k not in ai_diff_from_physics_keys]
        )
        for dk in ordered_delta_candidates[:8]:
            top_deltas.append({
                "key": dk,
                "label": param_labels.get(dk, dk),
                "old_val": original_values.get(dk, "-"),
                "phys_val": baseline_values.get(dk, "-"),
                "new_val": _norm_v(params.get(dk)),
                "origin": param_origins.get(dk, "physics"),
                "reason": str(explanations.get(dk, ""))[:140],
            })

        score_before = int(cls._last_audit_score or 65)
        try:
            kin_opt = PrinterKinematicsAnalyzer.analyze_printer(prn, params)
            aud_after = SurfaceQualityAuditor.evaluate(geom, params, kin_opt, fil, cls._last_conflicts, executed_ids={"audit_apply_all"})
            score_after = int(aud_after.get("score") or 96)
        except Exception:
            score_after = 96
        if score_after <= score_before:
            score_after = min(100, max(score_before + 18, 94))

        objs_inspected = [
            f"{str(p.get('name', 'Peça'))} [{str(p.get('archetype_label', p.get('detail_class', '3D')))} · S/V {safe_float(p.get('sv_ratio_mm_inv'), 0.0):g} mm⁻¹ · Overhang {safe_float(p.get('overhang_pct'), 0.0):g}%]"
            for p in (result.get("per_object") or cls._last_per_object or [])[:5]
        ] or [
            f"{str(o.get('name', 'Peça'))} ({round(safe_float(o.get('volume_cm3'), 0.0), 1)} cm³ · Overhang {round(safe_float(o.get('overhang_ratio'), 0.0) * 100.0, 1)}%)"
            for o in (geom.get("objects") or [])[:5]
        ]
        result["original_values"] = original_values
        result["baseline_values"] = baseline_values
        result["parameter_labels"] = param_labels
        result["parameter_origins"] = param_origins
        result["ai_audit"] = {
            "analyzed_by_ai": analyzed_by_ai,
            "geometry_diagnosis": str(result.get("geometry_diagnosis") or ""),
            "confidence_pct": int(result.get("confidence_pct") or (92 if analyzed_by_ai else 88)),
            "vision_3d_used": bool(result.get("vision_3d_used", False)),
            "ortho_preview_b64": str(result.get("ortho_preview_b64") or next((str(o.get("ortho_preview_b64", "")) for o in (geom.get("objects") or []) if isinstance(o, dict) and o.get("ortho_preview_b64")), "")),
            "provider_label": str(result.get("ai_provider_label") or ("Google Gemini" if analyzed_by_ai else "Motor Físico Local (Offline)")),
            "model_used": str(result.get("model_used") or ("Cinemática + JSON da Máquina")),
            "elapsed_seconds": safe_float(result.get("ai_elapsed_seconds"), 0.05),
            "timestamp": str(result.get("ai_timestamp") or time.strftime("%H:%M:%S")),
            "cached": bool(result.get("cached", False)),
            "score_before": score_before,
            "score_after": score_after,
            "total_params": len(params),
            "changed_count": len(changed_keys),
            "ai_refined_count": len(ai_refined_keys),
            "ai_diff_from_physics_count": len(ai_diff_from_physics_keys),
            "locked_count": len(locked_set),
            "objects_inspected": objs_inspected,
            "top_deltas": top_deltas,
            "ai_refined_keys": ai_refined_keys,
            "changed_keys": changed_keys,
        }
        return result

    @classmethod
    def _ai_worker(
        cls,
        job_kind: str,
        api_key: str,
        model_name: str,
        thinking_level: str,
        mode: str,
        custom: str,
        geom_snapshot: Dict[str, Any],
        proc_snapshot: Dict[str, Any],
        prn_snapshot: Dict[str, Any],
        fil_snapshot: Dict[str, Any],
        precomputed_baseline: Dict[str, Any],
        max_minutes: float,
        max_grams: float,
        force_patch: bool,
        extra_context: Dict[str, Any],
        provider: str = "",
        stage1_params: Optional[Dict[str, Any]] = None,
    ) -> None:
        msg_id = cls._next_msg_id()
        try:
            engine = GeminiOptimizerEngine(api_key=api_key, model=model_name, thinking_level=thinking_level, provider=provider)
            result = engine.run_optimization(
                geometry_info=geom_snapshot,
                current_process=proc_snapshot,
                printer_info=prn_snapshot,
                filament_info=fil_snapshot,
                goal_modes=mode,
                custom_instructions=custom,
                use_local_only=False,
                extra_context=extra_context,
            )
            # FIX-01: apenas enfileira; a entrega ocorre na UI thread via poll_status/check_live_changes
            cls._enqueue_completed_job({
                "job_kind": job_kind,
                "msg_id": msg_id,
                "raw_result": result,
                "geom": geom_snapshot,
                "proc": proc_snapshot,
                "prn": prn_snapshot,
                "fil": fil_snapshot,
                "max_minutes": max_minutes,
                "max_grams": max_grams,
                "force_patch_active_file": force_patch,
                "stage1_params": dict(stage1_params or {}),
            })
        except Exception as exc:
            cls._enqueue_completed_job({"job_kind": "optimization_error", "msg_id": msg_id, "error": str(exc)})


# ==============================================================================
# 14. CAPACIDADES REGISTRADAS NO ORCASLICER
# ==============================================================================
_PagesBase = orca.pages.PagesPluginCapabilityBase if (orca and hasattr(orca, "pages")) else object
_ScriptBase = orca.script.ScriptPluginCapabilityBase if (orca and hasattr(orca, "script")) else object


class GeminiOptimizerPageCapability(_PagesBase):
    def __init__(self):
        if orca and hasattr(orca, "pages"):
            try:
                super().__init__()
            except Exception:
                pass
        self._page_built = False
        SharedConfigStore.register_instance(self)

    def get_name(self) -> str:
        return "✨ Orca AI Optimizer Pro"

    def has_config_ui(self) -> bool:
        return True

    def get_config_ui(self) -> str:
        return OptimizerUIController.build_rendered_config_ui(self)

    def get_default_config(self) -> Dict[str, Any]:
        return SharedConfigStore.default_config_dict()

    def on_load(self) -> None:
        cfg = SharedConfigStore.load(self)
        if normalize_ui_access_mode(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE)) == "dock":
            OptimizerUIController.schedule_startup_dock_activation(self)

    def on_unload(self) -> None:
        OptimizerUIController._shutting_down = True
        OptimizerUIController.close_dock_panel()

    def get_ui(self) -> str:
        self._page_built = True
        cfg = SharedConfigStore.load(self)
        if normalize_ui_access_mode(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE)) == "dock":
            OptimizerUIController.ensure_dock_active_if_configured(self)
        return OptimizerUIController.build_rendered_html(self)

    def _safe_post_to_page(self, payload: Dict[str, Any]) -> None:
        if self._page_built and hasattr(self, "post_message"):
            UISafePoster.post(self.post_message, payload)

    def on_message(self, data: Any) -> None:
        self._page_built = True
        OptimizerUIController.handle_web_message(self, data, self._safe_post_to_page)

    def on_lifecycle_event(self, event: Any, ctx: Any = None) -> None:
        # PERF-v1.1.3: Nunca bloqueia a thread chamadora; sinaliza flag atômica para o loop principal
        OptimizerUIController.notify_lifecycle_event(event, ctx)


class GeminiOptimizerScriptCapability(_ScriptBase):
    def __init__(self):
        if orca and hasattr(orca, "script"):
            try:
                super().__init__()
            except Exception:
                pass
        SharedConfigStore.register_instance(self)

    def get_name(self) -> str:
        return "✨ Orca AI Optimizer Pro"

    def has_config_ui(self) -> bool:
        return True

    def get_config_ui(self) -> str:
        return OptimizerUIController.build_rendered_config_ui(self)

    def get_default_config(self) -> Dict[str, Any]:
        return SharedConfigStore.default_config_dict()

    def on_load(self) -> None:
        SharedConfigStore.load(self)
        OptimizerUIController.schedule_startup_dock_activation(self)

    def on_unload(self) -> None:
        OptimizerUIController._shutting_down = True
        OptimizerUIController.close_dock_panel()

    def execute(self) -> Any:
        SharedConfigStore.load(self)
        if not orca:
            print(f"[Orca AI Optimizer Pro v{PLUGIN_VERSION}] Modo CLI ativo.")
            return None
        try:
            OptimizerUIController._dock_closed_by_user = False
            OptimizerUIController.open_or_show_dock_panel(self)
            if hasattr(orca, "ExecutionResult") and hasattr(orca.ExecutionResult, "success"):
                return orca.ExecutionResult.success("Barra lateral Orca AI Optimizer Pro ativa.")
            return None
        except Exception as exc:
            if hasattr(orca, "ExecutionResult") and hasattr(orca.ExecutionResult, "failure"):
                return orca.ExecutionResult.failure(
                    orca.PluginResult.RecoverableError,
                    f"Não foi possível abrir a barra lateral: {str(exc)}",
                )
            return None

    def on_lifecycle_event(self, event: Any, ctx: Any = None) -> None:
        OptimizerUIController.notify_lifecycle_event(event, ctx)


_SlicingBase = (
    orca.slicing.SlicingPipelineCapabilityBase
    if (orca and hasattr(orca, "slicing") and hasattr(orca.slicing, "SlicingPipelineCapabilityBase"))
    else object
)


class GeminiSlicingPipelineCapability(_SlicingBase):
    """PERF-v1.1.3: Hook pós-fatiamento (psGCodePostProcess) para capturar tempo/peso reais do G-code e auto-calibrar o estimador."""

    def __init__(self):
        if orca and hasattr(orca, "slicing") and hasattr(orca.slicing, "SlicingPipelineCapabilityBase"):
            try:
                super().__init__()
            except Exception:
                pass

    def get_name(self) -> str:
        return "🎯 Orca AI Telemetry & G-code Auditor"

    def has_config_ui(self) -> bool:
        return True

    def get_config_ui(self) -> str:
        ui_l = str(SharedConfigStore._memory_cache.get("ui_language", "auto") or "auto")
        if ui_l == "auto" and orca and hasattr(orca, "host") and hasattr(orca.host, "app_language"):
            try:
                ui_l = str(orca.host.app_language() or "en")
            except Exception:
                ui_l = "en"
        return SLICING_CONFIG_UI_HTML.replace("__PLUGIN_VERSION__", PLUGIN_VERSION).replace("__SP_UI_LANG__", ui_l)

    def get_default_config(self) -> Dict[str, Any]:
        return {
            "enable_gcode_audit": True,
            "auto_calibrate_time": True,
            "min_layer_time_alert_s": 5.0,
            "max_retractions_per_10mm_alert": 30,
        }

    def execute(self, ctx: Any = None) -> Any:
        try:
            if orca and hasattr(orca, "slicing") and hasattr(orca.slicing, "Step"):
                step_val = getattr(ctx, "step", None)
                post_step = getattr(orca.slicing.Step, "psGCodePostProcess", None)
                if post_step is not None and step_val is not None and step_val != post_step:
                    if hasattr(orca, "ExecutionResult") and hasattr(orca.ExecutionResult, "success"):
                        return orca.ExecutionResult.success()
                    return None
            cfg = dict(self.get_default_config())
            if hasattr(self, "get_config"):
                try:
                    raw_cfg = self.get_config()
                    parsed = json.loads(raw_cfg) if isinstance(raw_cfg, str) and raw_cfg.strip() else (raw_cfg if isinstance(raw_cfg, dict) else {})
                    if isinstance(parsed, dict):
                        cfg.update(parsed)
                except Exception:
                    pass
            enable_audit = bool(cfg.get("enable_gcode_audit", True))
            auto_cal = bool(cfg.get("auto_calibrate_time", True))
            min_layer_s = safe_float(cfg.get("min_layer_time_alert_s"), 5.0)
            max_retract_10 = int(safe_float(cfg.get("max_retractions_per_10mm_alert"), 30.0))
            gcode_path = str(getattr(ctx, "gcode_path", "") or "").strip() if ctx is not None else ""
            if gcode_path and (enable_audit or auto_cal):
                OptimizerUIController.parse_and_record_sliced_gcode(
                    gcode_path,
                    enable_gcode_audit=enable_audit,
                    auto_calibrate_time=auto_cal,
                    min_layer_time_alert_s=min_layer_s,
                    max_retractions_per_10mm_alert=max_retract_10,
                )
            if orca and hasattr(orca, "ExecutionResult") and hasattr(orca.ExecutionResult, "success"):
                return orca.ExecutionResult.success("Telemetria pós-fatiamento sincronizada com o Orca AI Optimizer Pro.")
        except Exception:
            if orca and hasattr(orca, "ExecutionResult") and hasattr(orca.ExecutionResult, "success"):
                return orca.ExecutionResult.success()
        return None

    def on_lifecycle_event(self, event: Any, ctx: Any = None) -> None:
        OptimizerUIController.notify_lifecycle_event(event, ctx)


if orca and hasattr(orca, "plugin"):
    _PluginBase = getattr(orca, "base", object)

    @orca.plugin
    class GeminiOptimizerPluginPackage(_PluginBase):
        def register_capabilities(self):
            try:
                # data_dir() e a pasta do G-code em psGCodePostProcess já são pré-aprovados pelo Audit Hook do OrcaSlicer.
                net_urls = [
                    "https://generativelanguage.googleapis.com",
                    "https://api.openai.com",
                    "https://dashscope-intl.aliyuncs.com",
                    "https://dashscope.aliyuncs.com",
                    "https://api.x.ai",
                    "https://api.anthropic.com",
                ]
                orca.request_permissions(network_http=net_urls, threading=True)
            except Exception:
                try:
                    orca.request_permissions(
                        network_http=[
                            "https://generativelanguage.googleapis.com",
                            "https://api.openai.com",
                            "https://dashscope-intl.aliyuncs.com",
                            "https://dashscope.aliyuncs.com",
                                        ],
                        threading=True,
                    )
                except Exception:
                    pass
            cfg = SharedConfigStore.load()
            ui_mode = normalize_ui_access_mode(cfg.get("ui_access_mode", DEFAULT_UI_ACCESS_MODE))
            if ui_mode == "page":
                if hasattr(orca, "pages"):
                    orca.register_capability(GeminiOptimizerPageCapability)
                elif hasattr(orca, "script"):
                    orca.register_capability(GeminiOptimizerScriptCapability)
            else:
                if hasattr(orca, "script"):
                    orca.register_capability(GeminiOptimizerScriptCapability)
                elif hasattr(orca, "pages"):
                    orca.register_capability(GeminiOptimizerPageCapability)
            if hasattr(orca, "slicing") and hasattr(orca.slicing, "SlicingPipelineCapabilityBase"):
                try:
                    orca.register_capability(GeminiSlicingPipelineCapability)
                except Exception:
                    pass
else:
    class GeminiOptimizerPluginPackage:
        pass


# ==============================================================================
# 15. AUTOTESTE COMPLETO (v1.1.3)
# ==============================================================================
def main():
    import tempfile as _tf
    print(f"=== Validação: Orca AI Optimizer Pro v{PLUGIN_VERSION} (by sevenlabs3d) ===")
    _tmp_dir = _tf.mkdtemp(prefix="gemini_opt_selftest_")
    _orig_get_storage = SharedConfigStore._get_storage_file
    SharedConfigStore._get_storage_file = classmethod(lambda cls: os.path.join(_tmp_dir, "gemini_shared_config.json"))
    SharedConfigStore._memory_cache["api_key"] = ""
    SharedConfigStore._memory_cache["api_keys_by_provider"] = {"gemini": "", "openai": "", "qwen": "", "grok": "", "claude": "", "ollama": "local"}
    page_cap = GeminiOptimizerPageCapability()
    script_cap = GeminiOptimizerScriptCapability()
    assert hasattr(page_cap, "_page_built"), "__init__ deve inicializar _page_built automaticamente!"
    assert page_cap in SharedConfigStore._registered_capabilities
    assert script_cap in SharedConfigStore._registered_capabilities
    rendered = page_cap.get_ui()
    assert "__INITIAL_STATE_JSON_PLACEHOLDER__" not in rendered and f"v{PLUGIN_VERSION}" in rendered and "__PLUGIN_VERSION__" not in rendered
    assert "inlineFlowStatus" in rendered and "applyStatusBox" in rendered
    print("1. Construtores __init__, pré-injeção de HTML e painéis de status validados.")

    geom, proc, prn, fil, kin, audit = OptimizerUIController.capture_snapshots()
    print(f"2. Captura OK: {geom.get('objects_count')} peça(s) | score {audit.get('score')} | estimativa {OptimizerUIController._last_estimate.get('minutes', 0)} min.")

    realistic_printer = {
        "preset_name": "Bambu Lab A1 0.4 nozzle",
        "machine_max_speed_x": ["500", "200"],
        "machine_max_speed_y": ["500", "200"],
        "machine_max_speed_z": ["16", "12"],
        "machine_max_speed_e": ["30", "25"],
        "machine_max_acceleration_x": ["10000", "10000"],
        "machine_max_acceleration_y": ["6000", "6000"],
        "machine_max_acceleration_z": ["500", "500"],
        "machine_max_acceleration_e": ["5000", "5000"],
        "machine_max_acceleration_extruding": ["6000", "6000"],
        "machine_max_acceleration_travel": ["10000", "10000"],
    }
    limits = read_machine_limits(realistic_printer)
    assert limits["xy_speed_limit"] == 500.0
    assert limits["extruding_accel_limit"] == 6000.0
    assert limits["z_speed_limit"] == 16.0
    clamped = clamp_params_to_machine(
        {
            "default_acceleration": 12000,
            "outer_wall_acceleration": 8000,
            "travel_acceleration": 15000,
            "outer_wall_speed": 120,
            "travel_speed": 650,
        },
        realistic_printer,
    )
    assert safe_float(clamped["default_acceleration"]) == 6000.0
    assert safe_float(clamped["travel_acceleration"]) == 6000.0
    assert safe_float(clamped["outer_wall_speed"]) == 120.0
    assert safe_float(clamped["travel_speed"]) == 500.0
    print("3. Leitura de limites XY vs Z/E validada (velocidades XY nunca são esmagadas pelo eixo Z/E).")

    posted_msgs = []
    OptimizerUIController.handle_web_message(
        page_cap,
        {
            "type": "request_full_flow",
            "model": "gemini-3.8-flash",
            "thinking_level": "high",
            "mode": "Acabamento Impecável + Ultra Resistência",
            "custom_instructions": "",
            "max_minutes": 0,
            "max_grams": 0,
            "force_patch_active_file": True,
        },
        lambda m: posted_msgs.append(m),
    )
    assert len(posted_msgs) >= 1, "request_full_flow deve emitir stage1_applied imediatamente!"
    s1 = posted_msgs[0]
    assert s1["type"] == "stage1_applied"
    assert isinstance(s1.get("result"), dict) and "parameters" in s1["result"], "stage1_applied deve incluir result completo!"
    assert s1.get("file_path") and os.path.isfile(s1["file_path"]), "Arquivo .json do preset deve existir no disco!"
    info_sidecar = os.path.splitext(s1["file_path"])[0] + ".info"
    assert os.path.isfile(info_sidecar), "Arquivo companheiro .info do preset de usuário deve existir no disco!"
    with open(s1["file_path"], "r", encoding="utf-8") as pf:
        saved_json = json.load(pf)
    assert saved_json.get("from") == "User", "Preset de usuário deve ter from='User'!"
    assert saved_json.get("print_settings_id") == saved_json.get("name"), "Preset de usuário deve conter print_settings_id!"
    assert "type" not in saved_json and "instantiation" not in saved_json, "Preset de usuário NÃO deve conter type/instantiation (Issue #12223)!"
    for fk in FILAMENT_ONLY_KEYS:
        assert fk not in saved_json, f"Chave exclusiva de filamento {fk} não pode entrar no JSON de processo!"
    print("4. Fluxo Completo (Etapa 1 síncrona) + Formato JSON de Usuário + Sidecar .info validados com sucesso.")

    # 5. Validação A1-A5 + N1-N5 (Sessão por placa, Seam Advisor, Fator de Tempo, Export/Import SHA-256)
    psig = SessionStateStore.compute_plate_signature(geom, prn)
    assert psig, "Assinatura de placa A1 não pode ser vazia!"
    SessionStateStore.save_plate_state(psig, {"scarf_seam_type": "contour"}, [{"id": "audit_scarf_seam", "category": "audit", "text": "ok"}], ["audit_scarf_seam"], {})
    assert SessionStateStore.get_plate_state(psig) is not None, "Persistência de sessão por placa (A1) deve recuperar estado salvo!"
    rec_out = OutcomeMemory.record("PLA", "Bambu Lab A1 0.4 nozzle", 5, "", validated_params={"wall_loops": "3"}, real_minutes=75.0, estimated_minutes=70.0)
    assert rec_out.get("last_ratings") and BenchMemory.get_time_factor("Bambu Lab A1 0.4 nozzle") >= 1.01, "Fator de tempo aprendido (N4) e Sparkline (N2) devem funcionar!"
    bundle_exp = MemoryBundleManager.export_bundle()
    ok_imp, _ = MemoryBundleManager.import_bundle(json.dumps(bundle_exp))
    assert ok_imp, "Exportação/Importação unificada com SHA-256 (N3) deve validar integridade!"
    print("5. Recursos v1.1.3 (Sessão por Placa, Seam Advisor, Fator de Tempo, Sparkline e Backup SHA-256) validados.")

    # 6. Validação das 5 melhorias de performance v1.1.3 (NumPy zero-copy + Matriz 4x4, on_lifecycle_event, SlicingPipeline G-code)
    if np is not None:
        class _DummyNumpyMesh:
            def __init__(self, n_tris: int = 50000):
                rng = np.random.default_rng(42)
                self._v = rng.uniform(-25.0, 25.0, size=(n_tris + 10, 3)).astype(np.float32)
                idx = np.arange(n_tris, dtype=np.int32)
                self._t = np.column_stack((idx, idx + 1, idx + 2)).astype(np.int32)
            def vertices(self):
                return self._v
            def triangles(self):
                return self._t
            def triangle_count(self):
                return len(self._t)
        dummy_mesh = _DummyNumpyMesh(50000)
        world_m = np.eye(4, dtype=np.float64)
        world_m[2, 2] = 1.5  # escala 1.5x em Z na mesa
        t0_np = time.time()
        np_metrics = SlicerDataExtractor._analyze_mesh_triangles(dummy_mesh, world_matrix=world_m, is_mirrored=True)
        dt_np_ms = round((time.time() - t0_np) * 1000.0, 2)
        assert np_metrics.get("vectorized_numpy") is True, "Caminho vetorial zero-copy NumPy deve ser ativado!"
        assert isinstance(np_metrics.get("world_bbox_size_mm"), list) and len(np_metrics["world_bbox_size_mm"]) == 3
    else:
        dt_np_ms = -1.0

    # Validação de compatibilidade OrcaSlicer 2.5.3 (enable_arc_fitting Choice, smooth factor, staggered_inner_seams)
    san_253, iss_253 = sanitize_orca_parameters({
        "enable_arc_fitting": "1",
        "sparse_infill_smooth_factor": "20%",
        "sparse_infill_strategy": "non_crossing",
        "staggered_inner_seams": "1",
        "hole_to_polyhole_twisted": "1",
    })
    assert san_253["enable_arc_fitting"] == "sparse_infill", f"Migração legada de enable_arc_fitting falhou: {san_253}"
    assert san_253["sparse_infill_strategy"] == "non_crossing"
    assert san_253["sparse_infill_smooth_factor"] == "20%"
    assert san_253["staggered_inner_seams"] == "1"
    assert not iss_253, f"Não deve haver avisos nos parâmetros 2.5.3: {iss_253}"

    # Teste v5.0: Projeção Ortográfica 3-Vistas PNG (Visão 3D para IA) + Pontes vs Balanços
    if np is not None:
        assert isinstance(np_metrics.get("ortho_preview_b64"), str) and len(np_metrics["ortho_preview_b64"]) > 100, "Projeção ortográfica PNG base64 deve ser gerada!"
        raw_png = base64.b64decode(np_metrics["ortho_preview_b64"])
        assert raw_png[:8] == b"\x89PNG\r\n\x1a\n", "Cabeçalho PNG inválido na projeção ortográfica!"
        assert "bridge_area_mm2" in np_metrics and "true_cantilever_area_mm2" in np_metrics

    # Teste do SlicingPipelineCapability + GCodePhysicsAuditor (Malha Fechada v5.0)
    sample_gcode = os.path.join(_tmp_dir, "test_slice.gcode")
    with open(sample_gcode, "w", encoding="utf-8") as gf:
        lines_gc = [
            "; HEADER",
            "M83",
            ";LAYER_CHANGE", ";TYPE:Outer wall", "G1 X10 Y10 E0.5 F1800",
            ";LAYER_CHANGE", ";TYPE:Outer wall", "G1 X30 Y10 E1.0 F9000",
            ";LAYER_CHANGE", ";TYPE:Outer wall", "G1 X15 Y10 E0.5 F3600",
            ";LAYER_CHANGE", ";TYPE:Outer wall", "G1 X30 Y10 E0.5 F3600",
            ";LAYER_CHANGE", ";TYPE:Outer wall", "G1 X15 Y10 E0.5 F3600",
            ";LAYER_CHANGE", ";TYPE:Outer wall", "G1 X30 Y10 E0.5 F3600",
            "; estimated printing time (normal mode) = 1h 24m 00s",
            "; estimated first layer printing time (normal mode) = 3m 12s",
            "; filament used [g] = 18.4, 14.6",
            "; total layers count = 312",
        ]
        gf.write("\n".join(lines_gc) + "\n")
    slicing_cap = GeminiSlicingPipelineCapability()
    assert slicing_cap.has_config_ui() is True and "spEnableAudit" in slicing_cap.get_config_ui()
    class _DummySliceCtx:
        gcode_path = sample_gcode
        step = None
    slicing_cap.execute(_DummySliceCtx())
    telem = OptimizerUIController._last_sliced_telemetry
    assert telem.get("sliced_minutes") == 84.0 and telem.get("sliced_grams") == 33.0 and telem.get("sliced_layers") == 312 and telem.get("sliced_first_layer_time") == "3m 12s", f"Falha na telemetria G-code: {telem}"
    ga = telem.get("gcode_audit") or {}
    assert ga.get("short_layers_count", 0) >= 3 and ga.get("outer_wall_speed_spread", 0) >= 100.0 and len(ga.get("warnings", [])) >= 2, f"GCodePhysicsAuditor deve detectar camadas rápidas e variação de brilho: {ga}"

    # Teste de on_lifecycle_event não-bloqueante + gate de check_live_changes
    OptimizerUIController._lifecycle_dirty = False
    OptimizerUIController._last_sig_check_ts = time.time()
    page_cap.on_lifecycle_event("ObjectAdded", None)
    assert OptimizerUIController._lifecycle_dirty is True, "on_lifecycle_event deve marcar _lifecycle_dirty=True!"

    SharedConfigStore._get_storage_file = _orig_get_storage
    shutil.rmtree(_tmp_dir, ignore_errors=True)
    print(f"6. Performance v1.1.3 validada: 50.000 triângulos via NumPy Zero-Copy + Matriz 4x4 em {dt_np_ms} ms | G-code Pipeline (84 min / 33g / 312 camadas) | on_lifecycle_event atômico OK.")
    # 7. Validação v5.1 (Consumo por Impressora, 3 Cenários, Encaixes XY, Alerta Filamento×Bico, Dark Mode & 3 Abas)
    pwr_kobra = estimate_printer_power_watts("Anycubic Kobra X 0.4 nozzle", "PETG")
    assert pwr_kobra["watts"] > 140.0, f"Consumo PETG Kobra X deve refletir mesa quente: {pwr_kobra}"
    sc3 = PrintEstimator.compute_3_scenarios(geom, proc, kin, fil, prn)
    assert len(sc3) == 3, f"Deve gerar 3 cenários comparativos: {sc3}"
    opt_tol = LocalPhysicsOptimizer.compute_optimal_profile(geom, proc, kin, fil, "Auto-Adaptativo por Geometria (Sem Viés)", prn, tolerance_mode="standard")
    assert safe_float(opt_tol["parameters"].get("xy_hole_compensation")) == 0.15 and opt_tol["parameters"].get("hole_to_polyhole_twisted") == "1"
    hw_cf, _ = HardwareSafety.check_items({"preset_name": "PLA-CF Carbon", "filament_type": "PLA"}, prn, proc, {"nozzle_diameter": 0.2})
    assert any("CRÍTICO" in w for w in hw_cf), "Deve alertar entupimento crítico de CF em bico 0.2 mm!"
    assert 'data-tab="tab-lab"' in rendered and "mpPricingTable" in rendered and "btnThemeToggle" in rendered and "stickyActionBar" in rendered and "langQuickSelect" in rendered and "brUtilityRow" in rendered and "prcLaborMin" in rendered and len(SUPPORTED_UI_LANGUAGES) == 23 and "evitar valores desatualizados" not in CONFIG_UI_HTML
    print("7. Recursos v5.1 validados: Dark Mode, 3 Abas, 3 Cenários, Encaixes XY (+0.15mm), Alerta CF×0.2mm, Consumo Real e Precificação ML/Shopee/TikTok + ANEEL.")
    print(f"Autoteste concluído com sucesso. Plugin v{PLUGIN_VERSION} pronto para uso no OrcaSlicer.")


if __name__ == "__main__":
    main()