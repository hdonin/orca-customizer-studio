# Orca Customizer Studio (v4.2.0)

**100% Offline, Native 3D-First Product & Customizer Ecosystem inside OrcaSlicer 2.5+** — by **SevenLabs 3D** (`@sevenlabs3d`).

Design, customize, and export **watertight multicolor `.3MF` and `.STL`** files directly inside OrcaSlicer with **0 open edges**, **zero cloud uploads**, **zero runtime file-open popups**, and a strictly **Low-Risk** single-file architecture (`~414 KiB`).

## What's New in v4.2.0

- **Native 3D-First WebGL2 Viewport**: Real-time shaded 3D editing (`3/4 View`, `Top`, `Front`, `Bottom PEI`, `Explode Z`, `Spin Gears`, `Flip ±45°`) across all **26 templates**.
- **Direct 3D Manipulation**: Click to select, drag to move, resize corners, rotate via top handle, magnetic center snap, and arrow-key nudge (`0.5 mm` / `2 mm`) directly on the 3D model—with automatic real-time mesh updates.
- **5 New Parametric 3D Builders**:
  1. **Spinning Gear Name Keychain (45° V-Groove PIP)** — up to 14 letters, customizable teeth, module & clearance.
  2. **Flexi Articulated Name Keychain (PIP)** — up to 16 articulated print-in-place links.
  3. **Dual Name Illusion (Flip Ambigram)** — 45° two-word optical illusion sign with zero floating fragments.
  4. **Layered Shape Keychains** — Flower, Paw, Sports Jersey, Heart, and Star multi-tier builders.
  5. **Music / Wi-Fi QR Player Plaque** — Switch between Music Player (timeline slider, Play/Pause/None, Prev/Next) and Wi-Fi Sign (auto-encoded `WIFI:` QR, player hidden).
- **Bit-Exact Scannable 3D QR Codes**: ISO/IEC 18004 run-merged extrusion with full 4-module Quiet Zone.
- **Persistent Custom `.TTF` / `.OTF` Font Library**: Install once, use across all 26 modules until removed (`fonttools` native vector extrusion).
- **Smart Contextual Sidebar**: Automatically enables only elements compatible with the active 3D module.
- **60-Item Visual Batch `.3MF` (`built-in MaxRects-BSSF`)**: Auto-nest personalized sets with independent multicolor assemblies and 1-nozzle filament swap layer guides (`0.20 mm`).

## Included 26 Templates

| Category | Templates |
|---|---|
| **Parametric 3D Keychains** | Spinning Gear (45° V-Groove PIP), Flexi Articulated Name (PIP), Layered Flower / Paw / Jersey / Heart, Bubble Puffy 3D, Paracord Letter Beads |
| **Signs, Plaques & Illusion** | Dual Name Illusion (Flip Ambigram), Music / Wi-Fi QR Player Plaque, Café Wi-Fi QR Stand, Desk Name Sign, LED Lightbox + Diffuser, Door Hanger |
| **Events, Kitchen & Crafts** | Cake Topper (Cloud / Freeform + Fused Stakes), Cake Topper Wreath / Hoop, Cookie Cutter + Fondant Stamp, Paper Embosser (Male + Female Dies), Rubber / TPU Stamp |
| **Functional & Everyday** | Parametric Box + Snap-Fit Lid, Café Napkin & Sugar Caddy, Luggage Tag, Pet Dog Bone Tag, Coaster + Stacker Holder, Bookmark Page Clip, NFC / Magnet Tap Tag |

## Security & Architecture

- **100% Offline & Single-File (`414 KiB`)**: Well under the `990 KiB` Low-Risk scanner threshold.
- **Zero Forbidden APIs / Zero `"open"` Audit Popups**: Pure in-memory geometry using `numpy`, `manifold3d`, `edt`, `shapely`, `contourpy`, `segno`, `fonttools`, `built-in MaxRects-BSSF`, and `lxml`.
- **Verified Quality**: `22/22` automated self-tests pass with **0 open edges** across every builder and batch assembly.

## License

MIT License — © SevenLabs 3D (`@sevenlabs3d`).

---

☕ **Enjoying SevenLabs 3D plugins?** Support ongoing free updates and new tools on [Ko-fi](https://ko-fi.com/sevenlabs3d).
