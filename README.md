# ✨ Orca Customizer Studio (v2.0.0)

**100% Offline Parametric 3D Customizer Studio for OrcaSlicer 2.5+** — built by **SevenLabs 3D** (`@sevenlabs3d`).

Pure Python + NumPy watertight multicolor **`.3MF`** & binary **`.STL`** engine with live Python-driven **WYSIWYG vector preview**, a built-in **Multicolor PNG/JPG/WebP/SVG Image Importer** (K-Means 2–6 real colors + border flood-fill **BG Cut**), permanent `.TTF` font & `.SVG` icon libraries, and strictly **Low Risk** architecture (zero network calls, zero subprocesses, zero external dependencies beyond NumPy).

![Orca Customizer Studio v2.0.0 — Cake Topper 2.0](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/caketopper.png)

## ✨ Highlights in v2.0.0

- **🖼 Multicolor Image Importer (PNG / JPG / WebP / SVG):** Extracts 2–6 real AMS/ACE Pro color layers via client-side Canvas K-Means + smart border flood-fill background/shadow removal (`BG Cut 0–100%`) or `1-Color Logo` mode (`Contrast`, `Invert`, `Detail`).
- **🎂 Cake Topper Studio 2.0:** 5 structural styles (`3-Layer Organic`, `Circular Wreath/Hoop`, `Hexagonal Frame`, `Big Age + Name`, `Solid Backing Plaque`), up to **6 simultaneous characters** with individual Position, Size, X/Y, Rotation, Colors & BG Cut, plus vertical raycast-locked stakes.
- **🍪 Cookie Cutter & Fondant Embosser Studio:** 4-tier tapered cutting blade (flange → shoulder → `0.75 mm` edge, support-free) + 2-Piece Kit with matching inset mirrored embosser stamp.
- **📜 Paper Embosser / Blind Debosser Studio:** Calibrated Male + Female mirrored dies for `75–100 gsm`, `160–200 gsm`, and `240–300 gsm` paper, in **3D-Printed Manual Press** (alignment pins + holes) or **Metal Press Inserts**.
- **🔑 Keychains & 🪧 Signs Multicolor Logos:** Upload custom characters/logos directly onto Auto-Contour / geometric keychains and Wall/Desk/Magnetic/Stamp signs.
- **🌍 Complete 7-Language Localization:** EN, PT-BR, ES, DE, FR, ZH, JA across both main panel and Settings UI.

## 📸 Studio Showcase

| Cake Topper 2.0 (Multicolor AMS) | Cookie Cutter & Fondant Embosser |
| :---: | :---: |
| ![Cake Topper](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/caketopper.png) | ![Cookie Cutter](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/c_cutter.png) |

| Paper Embosser (Male + Female Dies) | Keychains & 3D Name Art (5 Modes) |
| :---: | :---: |
| ![Paper Embosser](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/paperemb.png) | ![Keychains](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/keychains.png) |

| Signs & Mirrored Rubber/TPU Stamps | Hollow Channel Letters / LED Lightboxes |
| :---: | :---: |
| ![Signs & Stamps](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/signs.png) | ![Channel Letters](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/c_letter.png) |

| Scannable 3D QR Plaques | Preferences & Settings (7 Languages) |
| :---: | :---: |
| ![3D QR Plaque](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/3dqr.png) | ![Settings](https://raw.githubusercontent.com/hdonin/orca-customizer-studio/main/img/config.png) |

## 🧪 Automated Self-Test & Verification

```bash
python3 orca_customizer_studio_any.py
```

Runs all **22 built-in automated geometry & multicolor `.3MF` tests** covering every studio, mode, rotated multi-character stake raycast, tapered cookie cutter, calibrated paper embosser, and multicolor image mask pipeline.

## 🔒 Security & Low-Risk Architecture

- 100% offline — zero network requests (`urllib`/`requests`/`socket` absent).
- Zero subprocesses, dynamic code execution, or OS privilege hooks (`subprocess`/`ctypes`/`eval`/`exec`/`os.environ` absent).
- Strictly DOM-safe UI (`textContent` / `createElement`, zero `.innerHTML`).
- Never writes `Metadata/project_settings.config` into `.3MF` exports, so your OrcaSlicer printer and filament profiles remain untouched.

## 📄 License

MIT License — © SevenLabs 3D (`@sevenlabs3d`).
