# Changelog

## [3.0.0] - 2026-12-09
### Added
- **100% Native Unified Visual Drag-and-Drop 3D Studio (Canva + `manifold3d`):** Completely rebuilt into a single lightweight (`216.5 KB`), 100% offline drag-and-drop 3D studio powered by `manifold3d` CSG booleans and smooth Marching-Squares + Chaikin + Ramer-Douglas-Peucker vectorization — zero open edges, strictly Low-Risk.
- **21 Grouped Starter Templates across 5 Categories:**
  - *Keychains, Beads & Tags (6):* Keychain / Name Tag, Pet Tag (Dog Bone), Monogram Keychain, **Bubble / Puffy 3D Name Keychain**, Stand-Up 3D Initial / Name Display, and Paracord Letter Beads.
  - *Cake Toppers (2):* Cake Topper (fused stakes) and Cake Wreath Topper.
  - *Signs, QR, Home & Business (8):* Café / Wi-Fi QR + NFC Stand, **Café Napkin & Sugar Caddy** (new native 3D caddy builder), Desk Name Sign, Business Card Holder, Drink Coaster (+ optional 4-Coaster Stacker Holder), Bookmark (with U-slot page clip), Wall Art Sign, and Blank Canvas.
  - *3D Lightboxes & Boxes (2):* LED Lightbox (Diffuser + Housing with rear USB cable notch) and Parametric Box + Custom Snap-Fit Lid.
  - *Monochrome Geometry Kits (3):* Paper Embosser (Male + Female Dies), Cookie Cutter + Fondant Stamp Kit, and Rubber / TPU Stamp (Mirrored + Handle).
- **True Continuous SDF Pillow-Dome Engine for Bubble / Puffy 3D:** Smooth marshmallow-style 3D pillow dome on base, text, icons, and multicolor uploaded images with automatic diagonal non-manifold pinch elimination (`0 open edges`) and stray-fragment sanitization.
- **Smart Chroma-Aware Monochrome Relief (Auto Smart):** Automatically preserves dark and saturated colors while punching out near-white neutral cutouts and removing 1-px dust specks for Paper Embossers, Cookie Cutters, and Rubber Stamps.
- **Native Multicolor `.3MF` Export (AMS / ACE Pro Ready):** Embeds `<m:colorgroup>` per-triangle colors, groups parts into a single `<components>` assembly (eliminating OrcaSlicer's multi-height import dialog), and writes `Metadata/model_settings.config` with per-part extruder slots (`1..N`) without overriding user printer/filament presets.
- **Strictly Contextual Right-Side Inspector:** Displays only relevant base shapes, accessories, and options for the active template.
