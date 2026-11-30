# Orca Customizer Studio (v1.0.0)

**100% Offline, Low-Risk Parametric Customizer Studio for OrcaSlicer 2.5+ with True WYSIWYG Preview** — by `sevenlabs3d`.

Design and export pre-aligned, auto-centered **multicolor multi-object `.3MF`** and watertight **`.STL`** models directly inside OrcaSlicer with zero OpenSCAD, zero cloud accounts, and zero external dependencies beyond NumPy.

## 5 Built-In Parametric Studios

1. **🔑 Keychains & 3D Name Art (5 Structural Styles)**:
   - **Auto-Contour & 11 Geometric Shapes** (`Auto-Contour`, `Pill`, `Rectangle`, `Chamfered Octagon`, `Hexagon`, `Cloud`, `Dog Bone Pet Tag`, `Shield`, `Heart`, `Star`, `Medal`, `Luggage Tag`) with **Embossed**, **Flush Inlay (Face-Down)**, and **Snap-Fit (No AMS)** modes — plus **Batch Mode** (comma-separated names on one plate!).
   - **Monogram Initial + Script Name Keychain** (3-color layered serif initial + outline + script name).
   - **Stand-Up 3D Initial + Rotatable Name (`0°–360°`)** (freestanding desk sculpture with full name rotated to any angle).
   - **Articulated Flexi Print-in-Place Keychain** (linked letter blocks with calibrated cylindrical knuckle hinges).
   - **Paracord Letter Beads** (rounded-XY chunky letter blocks with support-free horizontal cord channels).
2. **🪧 Signs, Nameplates & Stamps**: 7 geometric shapes, Wall/Desk/Magnetic pockets, plus **Mirrored Rubber/TPU Stamp** mode with ergonomic handle.
3. **🎂 3-Layer Cake Toppers**: Organic zero-pinhole silhouette backing + mid outline + raised text/icon + 1–2 smartly anchored tapered stakes (anchors to Line 1 or Line 2 automatically) + **Flat Face-Down** option for holographic plates.
4. **💡 Channel Letters / Lightboxes**: Hollow shells for single letters or connected words, back **keyhole wall mount** + LED wire hole, and a **separate snap-fit diffuser lid** placed flat beside the shell on `Z=0`.
5. **📱 3D QR Code Plaques & Keychains**: Offline ISO/IEC 18004 QR generator (URL, Wi-Fi, WhatsApp, Instagram, Pix) with real matrix preview and pre-separated multicolor `.3MF`.

## Key Highlights

- **True WYSIWYG Vector Preview**: Live preview renders exact Python geometry (all 5 built-in fonts, custom `.TTF` fonts, 8 built-in icons, custom `.SVG` logos, shapes, rotation angles, hinges, and real QR matrices).
- **Permanent Local `.TTF` Font & `.SVG` Icon Library**: Imported `.TTF` fonts and `.SVG` icons (with full W3C elliptical arc `A/a` & smooth Bézier `S/s`/`T/t` support) are saved permanently inside the plugin's storage directory and appear right inside the dropdowns.
- **Exact Millimeter Sizing (`Piece Width mm`)**: Override exact XY width on any module while preserving exact Z thickness.
- **Printer-Safe Multicolor `.3MF`**: Uses 3MF `<components>` assembly + `<m:colorgroup>` + `Metadata/model_settings.config` (auto-centered on your active build plate) so it **never** overwrites your printer or process preset.
- **Strictly Low Risk**: 100% offline, zero network calls, zero external processes, zero `.innerHTML`.

## Local Verification

```bash
python3 orca_customizer_studio_any.py
```
