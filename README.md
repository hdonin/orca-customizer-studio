# Orca Customizer Studio v3.5.0

**100% Offline Visual Drag-and-Drop 3D Studio for OrcaSlicer 2.5+** by [@sevenlabs3d](https://cloud.orcaslicer.com/).

Design, preview in real 3D, and export watertight multicolor `.3MF` & `.STL` models (`0 open edges`) directly inside OrcaSlicer — zero cloud, zero popups, strictly Low-Risk.

## What's New in v3.5.0 (3D Pro Studio & User Autonomy)
- **Interactive Real 3D Viewport (`2D Editor` ↔ `3D Preview`)**: Shaded 3D orbit canvas with real AMS filament colors, camera presets (`Orbit`, `Top`, `Front`, `Bottom PEI`), `Z = 0` PEI grid, and an **Explode Z** slider to inspect stacked layers and internal pockets.
- **Custom `.TTF` / `.OTF` Font Upload**: Drag or upload any font file, preview live in 2D via `FontFace`, and extrude crisp 3D vector geometry via `fonttools` (including in Batch mode).
- **Visual Batch Generator (`rectpack` Auto-Nest)**: Paste 1–30 lines (`Name` or `Name | QR_URL`), preview the live build-plate layout with customizable Bed W/H & Spacing, and export each item as an **independent multicolor assembly** with safe 10 mm plate margins and optional **Raised 3D Letters on Top**.
- **Geometry & Hardware Autonomy**:
  - 1-click **Sticker Outline** (`auto_contour`) + stepped **Base Bevel (`0.0–1.5 mm`)**.
  - Draggable **`+ Hole`** (through-hole or blind recess + optional `Eyelet Rim Ø`) and custom **`NFC / Mag`** (`Ø`, `Depth`, `Sealed Cavity`) with real-time `< 1.8 mm` edge-clearance alerts.
  - **Paracord Charm Beads**: Adding any Image, Icon, QR, or Shape to Paracord Beads automatically creates a matching Ø4.5 mm through-hole Charm Bead, with full Unicode/accented letter support (`ÁÉÍÓÚÃÕÂÊÔÇÑÜ`).
- **Portable Projects**: Multi-project named gallery in `localStorage` + `.JSON` Export/Import.

## Architecture & Libraries
- **Single-file PEP 723 Plugin** (`286.6 KB`, strictly Low-Risk, `0` `"open"` popups).
- Powered by `numpy`, `manifold3d`, `edt`, `shapely`, `contourpy`, `segno`, `fonttools`, and `rectpack`.
- Validated with 16 automated native geometry & serialization tests (`0 open edges`).

## License
MIT License — Copyright (c) 2026 SevenLabs 3D (`@sevenlabs3d`).
