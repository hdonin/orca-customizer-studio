# Changelog

## [4.3.0] - 2026-12-27

### Added
- **Installed System Fonts Scanner (Windows / macOS / Linux):** Automatically lists up to 250 installed `.TTF`/`.OTF` fonts from your computer directly inside the font dropdown (zero permission popups during listing; chosen fonts are cached in memory for instant 3D extrusion while preserving custom `.TTF`/`.OTF` upload).
- **1-Click Font Contour Keychain Template & Recipe:** New flagship preset (`Font Contour Keychain`) that automatically hugs the exact silhouette of any text and font, paired with a smart **auto-docked keyring loop** welded cleanly to the real left contour edge (never floats or clips letters regardless of name length or cursive font).
- **Optional Custom Export Folder:** Save `.3MF` and `.STL` exports directly to a custom folder on disk (localized in all 7 languages) with automatic fallback to Instant Download.

## [4.2.1] - 2026-12-25
### Fixed
- **Custom TTF/OTF Font Compatibility (Script & DaFont TTFs):** Added graceful WebView2 `FontFace` fallback (so fonts rejected by Chromium OTS still extrude via Python `fontTools`), fixed TrueType all-off-curve `qCurveTo(..., None)` contours (dots/loops in cursive fonts like *Hello Valentina*), and switched to `DecomposingRecordingPen` for accented/composite glyphs.
- **Printer-Preserving `.3MF` Export:** Removed `Metadata/project_settings.config` from single-model and batch-plate `.3MF` exports so OrcaSlicer never rejects the archive with *"Invalid configuration file"* / *"No geometry data"* or overwrites active printer, filament, and process presets. Multicolor extruder assignments are preserved cleanly via `Metadata/model_settings.config`.

## [4.2.0] - 2026-12-25
### Fixed
- **Windows 11 / OrcaSlicer 2.5.4 Activation Reliability**: Replaced the legacy `rectpack` sdist-only dependency with a built-in pure-Python **MaxRects-BSSF** 2D plate nesting engine (zero sdist build step during `uv` activation).

### Security Hardening & Dependency Updates
- **Removed `orjson` Dependency**: Replaced `orjson` with Python's built-in `json` module (with NumPy-safe encoding, a 20 MiB payload size guard, and recursion-depth protection), eliminating exposure to unpatched third-party JSON vulnerabilities. All WebGL2 3D previews continue using fast binary Float32 + Base64 transport.
- **Updated Dependency Pins**: Added minimum security versions for `lxml` (`>=6.2.1`) and `fonttools` (`>=4.69.1`) and pinned `manifold3d` (`<4`) for stable boolean geometry compatibility.

## [4.1.0] - 2026-12-21
- **Zero-Popup Runtime Hardening:** Preloaded `copy`, `encodings.cp437`, and `xml.etree.ElementTree` at module startup (alongside `numpy.ma`) to guarantee 0 runtime filesystem `open` audit hooks across all 26 parametric templates and `.3mf` exports.


## [4.0.0] - 2026-12-20
### Added
- **Unified Native 3D-First Studio (26 Templates)**: Hardware-accelerated WebGL2 3D viewport (`3/4 View`, `Top`, `Front`, `Bottom PEI`, `Explode Z`, `Spin Gears`, `Flip ±45°`) is now the default editor across all 26 templates—no 2D/3D mode split.
- **Direct 3D Manipulation & Real-Time Updates**: Click-select, drag-move, corner-resize, top-handle rotate, magnetic center snap, and keyboard arrow nudging (`0.5 mm` / `2 mm`) directly over the 3D model with automatic live mesh regeneration on every change.
- **5 New Viral Parametric 3D Builders**:
  - **Spinning Gear Name Keychain (45° V-Groove PIP)**: Print-in-place involute gears with configurable teeth, module, hub clearance, and up to 14 characters.
  - **Flexi Articulated Name Keychain (PIP)**: Print-in-place articulated letter links with up to 16 characters.
  - **Dual Name Illusion (Flip Ambigram)**: Two-word 45° optical illusion sign with grounded 4× diagonal-bridged glyphs and zero floating fragments.
  - **Layered Shape Keychains**: Multi-tier Flower, Paw, Sports Jersey, Heart, and Star keychains.
  - **Music / Wi-Fi QR Player Plaque**: Dual-mode plaque with **Music Player** (draggable timeline progress slider, Play/Pause/None center button, Prev/Next toggle) and **Wi-Fi Network Sign** (auto-encodes `WIFI:T:...;S:...;P:...;;` and hides player controls).
- **Bit-Exact ISO/IEC 18004 QR Code Extrusion**: Run-merged box geometry with full 4-module white Quiet Zone for instant smartphone scanning (YouTube URLs, Wi-Fi credentials, vCards, menus).
- **Persistent Custom Font Library (`.TTF` / `.OTF`)**: Installed custom fonts persist in `localStorage` across sessions, auto-load on startup, sync natively to `fonttools`, and appear under **Installed Custom Fonts** across all 26 modules until removed.
- **Contextual Left Sidebar**: Each of the 26 modules automatically enables only compatible elements (`Text`, `Image`, `QR Code`, `Icon`, `Shape/Hole`, `Loop`, `Hole`, `NFC / Mag`).
- **Adaptive Auto Light / Dark Theme** + **1-Nozzle Swap Layer Guide (`0.20 mm`)** + **60-Item Batch `.3MF` Auto-Nest (`rectpack`)**.

### Fixed
- Fixed Cake Topper missing base & stakes (`cake_stake`), Heart base (`heart_poly`), and Paw shape (`paw`) polygon winding in `manifold3d` (all 20 base and special polygons now strictly CCW and Shapely-validated).
- Added vertical internal support spine to Cake Topper Wreath / Hoop so crown and text layers remain 100% fused to the hoop with zero floating islands.
- Fixed 3D gizmo offset and X-mirroring alignment on side-by-side and mirrored builders (`Cookie Cutter + Fondant Stamp`, `Parametric Box + Snap-Fit Lid`, `LED Lightbox`, `Café Napkin Caddy`, `Rubber Stamp`, and `Face-Down PEI`).
- Fixed `manifold3d` read-only NumPy vertex buffer error (`MeshData.from_manifold` writable copy) and raised 3D preview triangle cap (`35,000` tris) to eliminate letter voxel collapse.

### Known Print Limitations
- **Spinning Gear & Flexi PIP Keychains**: Designed for `0.4 mm` nozzle / `0.20 mm` layer height with `0.30 mm` default hub clearance; poorly calibrated flow or elephant's foot may require increasing clearance by `+0.05–0.10 mm` or enabling elephant-foot compensation.
- **Scannable 3D QR Codes**: Use high-contrast filament pairs (e.g., matte black on matte white) and keep QR width `>= 36 mm` for reliable camera autofocus.

## [3.5.0] - 2026-12-13
### Added
- **Interactive Real 3D Viewport**: Shaded 3D orbit canvas (`Orbit`, `Top`, `Front`, `Bottom PEI`, scroll zoom, `Z = 0` build plate grid, and **Explode Z** layer inspector).
- **Custom `.TTF` / `.OTF` Font Upload**: Live 2D preview via browser `FontFace` + native 3D vector extrusion via `fonttools`.
- **Visual Batch Generator (`rectpack`)**: Live plate nesting preview (`Spacing`, `Bed W`, `Bed H`), independent per-item multicolor `.3MF` assemblies, 10 mm safe bed margins, and **Raised 3D Letters on Top** toggle.
- **Draggable `+ Hole` & Custom `NFC / Mag`**: Through/blind holes with optional eyelet rim, custom NFC/magnet diameter/depth/sealed cavity, and real-time `< 1.8 mm` edge-proximity warning.
- **Geometry Autonomy**: 1-click **Sticker Outline** (`auto_contour`) and stepped **Base Bevel (`0.0–1.5 mm`)**.
- **Paracord Charm Beads & Full Accents**: Full accented Latin typography (`ÁÉÍÓÚÃÕÂÊÔÇÑÜ`) on Paracord Letter Beads + automatic Ø4.5 mm Charm Bead generation for images/icons.
- **Portable Projects**: Multi-project named gallery in `localStorage` + `.JSON` Export/Import + prominent export toast notification.

### Fixed
- Fixed `contourpy` Y-flip polygon winding inversion (restoring CCW outer / CW hole winding for `manifold3d.CrossSection` across all text, icon, QR, and image layers).
- Fixed `numpy.float32` JSON serialization in `preview_3d` mesh bounds.

## [3.1.0] - 2026-12-13
- Added `manifold3d` + `edt` + `shapely` + `contourpy` + `segno` + `fonttools`, 5 1-click recipes, `localStorage` Save/Load, live PLA estimator, and ultrawide UI.
