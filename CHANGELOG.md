# Changelog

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
