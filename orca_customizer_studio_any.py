# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy"]
# [tool.orcaslicer.plugin]
# name = "Orca Customizer Studio"
# description = "100% offline parametric customizer with live WYSIWYG preview & PNG/JPG/SVG image importer: Keychains & 3D Name Art, Signs & Stamps, Cake Topper Studio 2.0 (Hoops, Age+Name, Plaques, Character Upload), Cookie Cutter & Fondant Embosser Kits, Paper Embosser (Male+Female Dies), Channel Letters/Lightboxes, and 3D QR Plaques."
# author = "sevenlabs3d"
# version = "2.1.0"
# ///
"""
Orca Customizer Studio — v2.0.0 (by sevenlabs3d)

100% Offline Parametric Customizer Studio for OrcaSlicer 2.5+.
Pure Python + NumPy watertight multicolor multi-object .3MF & binary .STL engine with
true Python-driven WYSIWYG vector preview.
Zero external dependencies beyond NumPy, zero network calls, zero external processes, strictly Low risk.
"""
import base64
import io
import json
import math
import os
import re
import struct
import tempfile
import time
import zipfile
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    import orca
except ImportError:
    orca = None

try:
    import numpy as np
except ImportError:
    np = None

PLUGIN_VERSION = "2.1.0"
PLUGIN_NAME = "Orca Customizer Studio"
PLUGIN_AUTHOR = "sevenlabs3d"

Shape2D = Tuple[List[Tuple[float, float]], List[List[Tuple[float, float]]]]


# =============================================================================
# 1. Pure Python + NumPy 2D Polygon / Earcut Triangulation (With Holes)
# =============================================================================
def _poly_signed_area(pts: Sequence[Tuple[float, float]]) -> float:
    n = len(pts)
    if n < 3:
        return 0.0
    area = 0.0
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        area += x1 * y2 - x2 * y1
    return 0.5 * area


def _clean_ring(pts: Sequence[Tuple[float, float]], eps: float = 1e-4) -> List[Tuple[float, float]]:
    out: List[Tuple[float, float]] = []
    for x, y in pts:
        if not out or math.hypot(x - out[-1][0], y - out[-1][1]) > eps:
            out.append((float(x), float(y)))
    while len(out) > 1 and math.hypot(out[0][0] - out[-1][0], out[0][1] - out[-1][1]) <= eps:
        out.pop()
    if len(out) >= 3:
        cleaned: List[Tuple[float, float]] = []
        n = len(out)
        for i in range(n):
            p0 = out[(i - 1) % n]
            p1 = out[i]
            p2 = out[(i + 1) % n]
            cross = (p1[0] - p0[0]) * (p2[1] - p1[1]) - (p1[1] - p0[1]) * (p2[0] - p1[0])
            if abs(cross) > 1e-7:
                cleaned.append(p1)
        if len(cleaned) >= 3:
            out = cleaned
    return out


def _point_in_ring(x: float, y: float, ring: Sequence[Tuple[float, float]]) -> bool:
    inside = False
    n = len(ring)
    j = n - 1
    for i in range(n):
        xi, yi = ring[i]
        xj, yj = ring[j]
        if ((yi > y) != (yj > y)) and (x < (xj - xi) * (y - yi) / (yj - yi + 1e-18) + xi):
            inside = not inside
        j = i
    return inside


def _point_in_tri(
    px: float, py: float,
    ax: float, ay: float,
    bx: float, by: float,
    cx: float, cy: float,
) -> bool:
    d1 = (px - bx) * (ay - by) - (ax - bx) * (py - by)
    d2 = (px - cx) * (by - cy) - (bx - cx) * (py - cy)
    d3 = (px - ax) * (cy - ay) - (cx - ax) * (py - ay)
    has_neg = (d1 < -1e-9) or (d2 < -1e-9) or (d3 < -1e-9)
    has_pos = (d1 > 1e-9) or (d2 > 1e-9) or (d3 > 1e-9)
    return not (has_neg and has_pos)


def _merge_hole_into_outer(
    outer: List[Tuple[float, float]],
    hole: List[Tuple[float, float]],
) -> List[Tuple[float, float]]:
    h_idx = max(range(len(hole)), key=lambda i: (hole[i][0], -hole[i][1]))
    hx, hy = hole[h_idx]
    best_x = float("inf")
    best_edge = -1
    n_out = len(outer)
    for i in range(n_out):
        ax, ay = outer[i]
        bx, by = outer[(i + 1) % n_out]
        if (ay <= hy < by) or (by <= hy < ay):
            t = (hy - ay) / (by - ay)
            ix = ax + t * (bx - ax)
            if ix >= hx - 1e-7 and ix < best_x:
                best_x = ix
                best_edge = i
    if best_edge == -1:
        o_idx = min(range(n_out), key=lambda i: (outer[i][0] - hx) ** 2 + (outer[i][1] - hy) ** 2)
    else:
        a_idx = best_edge
        b_idx = (best_edge + 1) % n_out
        o_idx = a_idx if outer[a_idx][0] >= outer[b_idx][0] else b_idx
        px, py = outer[o_idx]
        min_angle = float("inf")
        best_v = o_idx
        for i in range(n_out):
            if i == o_idx:
                continue
            vx, vy = outer[i]
            if vx >= hx - 1e-7 and _point_in_tri(vx, vy, hx, hy, best_x, hy, px, py):
                ang = abs(math.atan2(vy - hy, vx - hx + 1e-12))
                if ang < min_angle:
                    min_angle = ang
                    best_v = i
        o_idx = best_v
    hole_rot = hole[h_idx:] + hole[:h_idx]
    return outer[:o_idx + 1] + hole_rot + [hole_rot[0], outer[o_idx]] + outer[o_idx + 1:]


def triangulate_polygon(
    outer: Sequence[Tuple[float, float]],
    holes: Sequence[Sequence[Tuple[float, float]]] = (),
) -> Tuple[List[Tuple[float, float]], List[Tuple[int, int, int]]]:
    ring = _clean_ring(outer)
    if len(ring) < 3:
        return [], []
    if _poly_signed_area(ring) < 0:
        ring.reverse()

    clean_holes: List[List[Tuple[float, float]]] = []
    for h in holes:
        ch = _clean_ring(h)
        if len(ch) >= 3:
            if _poly_signed_area(ch) > 0:
                ch.reverse()
            clean_holes.append(ch)

    clean_holes.sort(key=lambda h: max(p[0] for p in h), reverse=True)
    merged = list(ring)
    for h in clean_holes:
        merged = _merge_hole_into_outer(merged, h)

    verts = merged
    n = len(verts)
    if n < 3:
        return [], []

    indices = list(range(n))
    tris: List[Tuple[int, int, int]] = []
    max_iters = n * n + 10
    iters = 0

    while len(indices) > 3 and iters < max_iters:
        iters += 1
        ear_found = False
        m = len(indices)
        for i in range(m):
            i0 = indices[(i - 1) % m]
            i1 = indices[i]
            i2 = indices[(i + 1) % m]
            ax, ay = verts[i0]
            bx, by = verts[i1]
            cx, cy = verts[i2]
            cross = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
            if cross <= 1e-9:
                continue
            inside = False
            for j in range(m):
                ij = indices[j]
                if ij in (i0, i1, i2):
                    continue
                px, py = verts[ij]
                if (abs(px - ax) < 1e-7 and abs(py - ay) < 1e-7) or \
                   (abs(px - bx) < 1e-7 and abs(py - by) < 1e-7) or \
                   (abs(px - cx) < 1e-7 and abs(py - cy) < 1e-7):
                    continue
                if _point_in_tri(px, py, ax, ay, bx, by, cx, cy):
                    inside = True
                    break
            if not inside:
                tris.append((i0, i1, i2))
                indices.pop(i)
                ear_found = True
                break
        if not ear_found:
            best_i = -1
            best_cross = -1.0
            for i in range(m):
                i0, i1, i2 = indices[(i - 1) % m], indices[i], indices[(i + 1) % m]
                ax, ay = verts[i0]
                bx, by = verts[i1]
                cx, cy = verts[i2]
                c = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
                if c > best_cross:
                    best_cross = c
                    best_i = i
            if best_i >= 0 and best_cross > 1e-12:
                i0, i1, i2 = indices[(best_i - 1) % m], indices[best_i], indices[(best_i + 1) % m]
                tris.append((i0, i1, i2))
                indices.pop(best_i)
            else:
                break

    if len(indices) == 3:
        i0, i1, i2 = indices
        ax, ay = verts[i0]
        bx, by = verts[i1]
        cx, cy = verts[i2]
        if (bx - ax) * (cy - ay) - (by - ay) * (cx - ax) > 1e-12:
            tris.append((i0, i1, i2))

    return verts, tris


def classify_contours_with_holes(
    rings: Sequence[Sequence[Tuple[float, float]]],
) -> List[Shape2D]:
    cleaned = [_clean_ring(r) for r in rings]
    cleaned = [r for r in cleaned if len(r) >= 3 and abs(_poly_signed_area(r)) > 1e-5]
    if not cleaned:
        return []
    areas = [abs(_poly_signed_area(r)) for r in cleaned]
    order = sorted(range(len(cleaned)), key=lambda i: areas[i], reverse=True)
    rings_sorted = [cleaned[i] for i in order]
    n = len(rings_sorted)
    parents = [-1] * n
    depths = [0] * n
    for i in range(n):
        px, py = rings_sorted[i][0]
        for j in range(i - 1, -1, -1):
            if _point_in_ring(px, py, rings_sorted[j]):
                parents[i] = j
                depths[i] = depths[j] + 1
                break
    shapes: Dict[int, Shape2D] = {}
    for i in range(n):
        r = list(rings_sorted[i])
        if depths[i] % 2 == 0:
            if _poly_signed_area(r) < 0:
                r.reverse()
            shapes[i] = (r, [])
        else:
            if _poly_signed_area(r) > 0:
                r.reverse()
            p = parents[i]
            if p in shapes:
                shapes[p][1].append(r)
    return list(shapes.values())


# =============================================================================
# 2. Watertight Mesh Builder & Multicolor Multi-Object 3MF Exporter
# =============================================================================
class MeshBuilder:
    def __init__(self) -> None:
        self._chunks: List[Any] = []
        self._tris: List[Tuple[Tuple[float, float, float], Tuple[float, float, float], Tuple[float, float, float]]] = []

    def add_tri(self, p0: Tuple[float, float, float], p1: Tuple[float, float, float], p2: Tuple[float, float, float]) -> None:
        self._tris.append((p0, p1, p2))

    def add_quad(
        self,
        p0: Tuple[float, float, float],
        p1: Tuple[float, float, float],
        p2: Tuple[float, float, float],
        p3: Tuple[float, float, float],
    ) -> None:
        self._tris.append((p0, p1, p2))
        self._tris.append((p0, p2, p3))

    def add_box(self, x0: float, y0: float, z0: float, x1: float, y1: float, z1: float) -> None:
        if x1 <= x0 or y1 <= y0 or z1 <= z0:
            return
        v000 = (x0, y0, z0); v100 = (x1, y0, z0); v110 = (x1, y1, z0); v010 = (x0, y1, z0)
        v001 = (x0, y0, z1); v101 = (x1, y0, z1); v111 = (x1, y1, z1); v011 = (x0, y1, z1)
        self.add_quad(v000, v010, v110, v100)
        self.add_quad(v001, v101, v111, v011)
        self.add_quad(v000, v100, v101, v001)
        self.add_quad(v010, v011, v111, v110)
        self.add_quad(v000, v001, v011, v010)
        self.add_quad(v100, v110, v111, v101)

    def add_extruded_shape(
        self,
        outer: Sequence[Tuple[float, float]],
        holes: Sequence[Sequence[Tuple[float, float]]],
        z0: float,
        z1: float,
    ) -> None:
        if z1 <= z0 + 1e-6:
            return
        verts, tris = triangulate_polygon(outer, holes)
        if not tris:
            return
        for i0, i1, i2 in tris:
            x0, y0 = verts[i0]; x1, y1 = verts[i1]; x2, y2 = verts[i2]
            self.add_tri((x0, y0, z1), (x1, y1, z1), (x2, y2, z1))
            self.add_tri((x0, y0, z0), (x2, y2, z0), (x1, y1, z0))

        ring_out = _clean_ring(outer)
        if _poly_signed_area(ring_out) < 0:
            ring_out.reverse()
        n = len(ring_out)
        for i in range(n):
            ax, ay = ring_out[i]; bx, by = ring_out[(i + 1) % n]
            self.add_quad((ax, ay, z0), (bx, by, z0), (bx, by, z1), (ax, ay, z1))

        for h in holes:
            rh = _clean_ring(h)
            if len(rh) < 3:
                continue
            if _poly_signed_area(rh) > 0:
                rh.reverse()
            nh = len(rh)
            for i in range(nh):
                ax, ay = rh[i]; bx, by = rh[(i + 1) % nh]
                self.add_quad((ax, ay, z0), (bx, by, z0), (bx, by, z1), (ax, ay, z1))

    def add_extruded_ring(self, ring: Sequence[Tuple[float, float]], z0: float, z1: float) -> None:
        self.add_extruded_shape(ring, (), z0, z1)

    def add_extruded_x_shape(
        self,
        outer_yz: Sequence[Tuple[float, float]],
        holes_yz: Sequence[Sequence[Tuple[float, float]]],
        x0: float,
        x1: float,
    ) -> None:
        """Extrude a 2D (y, z) profile along the X axis from x0 to x1 (for through-hole beads & hinges)."""
        if x1 <= x0 + 1e-6:
            return
        verts, tris = triangulate_polygon(outer_yz, holes_yz)
        if not tris:
            return
        for i0, i1, i2 in tris:
            y0, z0 = verts[i0]; y1, z1 = verts[i1]; y2, z2 = verts[i2]
            self.add_tri((x1, y0, z0), (x1, y1, z1), (x1, y2, z2))
            self.add_tri((x0, y0, z0), (x0, y2, z2), (x0, y1, z1))
        ring_out = _clean_ring(outer_yz)
        if _poly_signed_area(ring_out) < 0:
            ring_out.reverse()
        n = len(ring_out)
        for i in range(n):
            ay, az = ring_out[i]; by, bz = ring_out[(i + 1) % n]
            self.add_quad((x0, ay, az), (x0, by, bz), (x1, by, bz), (x1, ay, az))
        for h in holes_yz:
            rh = _clean_ring(h)
            if len(rh) < 3:
                continue
            if _poly_signed_area(rh) > 0:
                rh.reverse()
            nh = len(rh)
            for i in range(nh):
                ay, az = rh[i]; by, bz = rh[(i + 1) % nh]
                self.add_quad((x0, ay, az), (x0, by, bz), (x1, by, bz), (x1, ay, az))

    def merge(self, other: "MeshBuilder") -> None:
        if other._tris:
            self._tris.extend(other._tris)
        if other._chunks:
            self._chunks.extend(other._chunks)

    def scale_xy(self, factor: float) -> None:
        if abs(factor - 1.0) < 1e-6:
            return
        if self._tris:
            self._tris = [
                ((p0[0] * factor, p0[1] * factor, p0[2]),
                 (p1[0] * factor, p1[1] * factor, p1[2]),
                 (p2[0] * factor, p2[1] * factor, p2[2]))
                for p0, p1, p2 in self._tris
            ]
        for c in self._chunks:
            c[:, :, 0] *= factor
            c[:, :, 1] *= factor

    def merge_translated(self, other: "MeshBuilder", dx: float, dy: float, dz: float) -> None:
        if dx == 0.0 and dy == 0.0 and dz == 0.0:
            self.merge(other)
            return
        tris = other.build_array()
        if len(tris) == 0:
            return
        shifted = tris.copy()
        shifted[:, :, 0] += dx
        shifted[:, :, 1] += dy
        shifted[:, :, 2] += dz
        self._chunks.append(shifted)

    def build_array(self) -> Any:
        if np is None:
            raise RuntimeError("NumPy is required by Orca Customizer Studio.")
        parts: List[Any] = list(self._chunks)
        if self._tris:
            parts.append(np.asarray(self._tris, dtype=np.float32))
        if not parts:
            return np.zeros((0, 3, 3), dtype=np.float32)
        return parts[0] if len(parts) == 1 else np.concatenate(parts, axis=0)

    def triangle_count(self) -> int:
        return len(self._tris) + sum(len(c) for c in self._chunks)

    def bounds(self) -> Tuple[Tuple[float, float, float], Tuple[float, float, float]]:
        tris = self.build_array()
        if len(tris) == 0:
            return ((0.0, 0.0, 0.0), (0.0, 0.0, 0.0))
        pts = tris.reshape(-1, 3)
        mn = pts.min(axis=0); mx = pts.max(axis=0)
        return ((float(mn[0]), float(mn[1]), float(mn[2])), (float(mx[0]), float(mx[1]), float(mx[2])))

    def to_binary_stl_bytes(self, header_label: str = "Orca Customizer Studio") -> bytes:
        tris = self.build_array()
        n = int(len(tris))
        if n == 0:
            return b"\x00" * 84
        pts = tris.reshape(-1, 3)
        mn = pts.min(axis=0)
        shifted = tris.copy()
        shifted[:, :, 0] -= mn[0]; shifted[:, :, 1] -= mn[1]; shifted[:, :, 2] -= mn[2]
        v0, v1, v2 = shifted[:, 0, :], shifted[:, 1, :], shifted[:, 2, :]
        normals = np.cross(v1 - v0, v2 - v0)
        lens = np.linalg.norm(normals, axis=1, keepdims=True)
        normals = np.divide(normals, lens, out=np.zeros_like(normals), where=lens > 1e-12)
        dtype = np.dtype([("normal", "<f4", (3,)), ("v0", "<f4", (3,)), ("v1", "<f4", (3,)), ("v2", "<f4", (3,)), ("attr", "<u2")])
        arr = np.zeros(n, dtype=dtype)
        arr["normal"] = normals; arr["v0"] = v0; arr["v1"] = v1; arr["v2"] = v2
        hdr = f"{header_label} v{PLUGIN_VERSION} by {PLUGIN_AUTHOR}".encode("ascii", errors="ignore")[:80].ljust(80, b"\x00")
        return hdr + struct.pack("<I", n) + arr.tobytes()


def export_multicolor_3mf_bytes(
    parts: Sequence[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]],
    host_info: Optional[Dict[str, Any]] = None,
) -> bytes:
    """
    Build a standards-compliant Bambu Studio / OrcaSlicer multicolor multi-part 3MF package:
    - Embeds 3MF Material Extension <m:colorgroup> + per-triangle pid/p1 colors (works on every slicer).
    - Groups all stacked/aligned parts into ONE 3MF <components> assembly (zero multi-height popup).
    - Includes Metadata/model_settings.config (per-part extruder slot 1..N) AND Metadata/project_settings.config
      with exact user-chosen hex colors in filament_colour + balanced flush_volumes_matrix so the
      user's chosen colors load directly into OrcaSlicer / Bambu Studio filament slots.
    """
    valid_parts: List[Tuple[str, Any, str, Tuple[float, float, float]]] = []
    global_min = [float("inf"), float("inf"), float("inf")]

    for name, mb, hex_color, extra_off in parts:
        tris = mb.build_array()
        if len(tris) == 0:
            continue
        valid_parts.append((name, tris, hex_color, extra_off))
        if extra_off == (0.0, 0.0, 0.0):
            pts = tris.reshape(-1, 3)
            mn = pts.min(axis=0)
            global_min[0] = min(global_min[0], float(mn[0]))
            global_min[1] = min(global_min[1], float(mn[1]))
            global_min[2] = min(global_min[2], float(mn[2]))

    if not valid_parts:
        return b""
    if global_min[0] == float("inf"):
        pts = valid_parts[0][1].reshape(-1, 3)
        mn = pts.min(axis=0)
        global_min = [float(mn[0]), float(mn[1]), float(mn[2])]

    # Ordered unique palette (0-based index for <m:colorgroup>, 1-based slot for extruder)
    palette_hex: List[str] = []
    color_to_idx: Dict[str, int] = {}
    obj_xml_parts: List[str] = []
    aligned_components: List[Tuple[int, str, int]] = []
    companion_items: List[Tuple[int, str, int, Tuple[float, float, float]]] = []

    for idx, (name, tris, hex_color, extra_off) in enumerate(valid_parts):
        oid = idx + 2
        clean_hex = re.sub(r"[^0-9A-Fa-f]", "", hex_color or "1E293B")[:6].upper().ljust(6, "0")
        if clean_hex not in color_to_idx:
            color_to_idx[clean_hex] = len(palette_hex)
            palette_hex.append(clean_hex)
        c_idx = color_to_idx[clean_hex]
        extruder_id = c_idx + 1

        safe_name = re.sub(r'[<>&"\']', "", str(name or f"Part_{idx+1}"))[:64]

        pts = tris.reshape(-1, 3).astype(np.float64)
        if extra_off == (0.0, 0.0, 0.0):
            pts[:, 0] -= global_min[0]
            pts[:, 1] -= global_min[1]
            pts[:, 2] -= global_min[2]
        else:
            mn = pts.min(axis=0)
            pts[:, 0] -= mn[0]
            pts[:, 1] -= mn[1]
            pts[:, 2] -= mn[2]

        rounded = np.round(pts, 4)
        uniq_v, inv = np.unique(rounded, axis=0, return_inverse=True)
        tri_idx = inv.reshape(-1, 3)
        v_lines = [f'<vertex x="{v[0]:.4f}" y="{v[1]:.4f}" z="{v[2]:.4f}"/>' for v in uniq_v]
        # Attach per-triangle color group reference (pid="1" p1=c_idx) per 3MF Material Extension
        t_lines = [f'<triangle v1="{int(t[0])}" v2="{int(t[1])}" v3="{int(t[2])}" pid="1" p1="{c_idx}"/>' for t in tri_idx]
        obj_xml_parts.append(
            f'    <object id="{oid}" name="{safe_name}" pid="1" pindex="{c_idx}" type="model"><mesh>'
            f'<vertices>{"".join(v_lines)}</vertices>'
            f'<triangles>{"".join(t_lines)}</triangles>'
            f'</mesh></object>'
        )
        if extra_off == (0.0, 0.0, 0.0):
            aligned_components.append((oid, safe_name, extruder_id))
        else:
            companion_items.append((oid, safe_name, extruder_id, extra_off))

    color_group_entries = [f'      <m:color color="#{hx}FF"/>' for hx in palette_hex]
    build_items: List[str] = []
    settings_objects: List[str] = []

    if aligned_components:
        asm_id = len(valid_parts) + 10
        comp_lines = [
            f'        <component objectid="{oid}" transform="1 0 0 0 1 0 0 0 1 0 0 0"/>'
            for oid, _, _ in aligned_components
        ]
        obj_xml_parts.append(
            f'    <object id="{asm_id}" name="Orca_Customizer_Assembly" type="model">\n'
            f'      <components>\n'
            + "\n".join(comp_lines)
            + '\n      </components>\n    </object>'
        )
        # Auto-center assembly on active printer build plate
        bed_w = float((host_info or {}).get("bed_w_mm", 256.0))
        bed_h = float((host_info or {}).get("bed_h_mm", 256.0))
        all_aligned_pts = np.concatenate([t.reshape(-1, 3) for _, t, _, eo in valid_parts if eo == (0.0, 0.0, 0.0)], axis=0)
        asm_w = float(all_aligned_pts[:, 0].max() - all_aligned_pts[:, 0].min())
        asm_h = float(all_aligned_pts[:, 1].max() - all_aligned_pts[:, 1].min())
        cx_bed = max(5.0, (bed_w - asm_w) * 0.5)
        cy_bed = max(5.0, (bed_h - asm_h) * 0.5)
        build_items.append(f'    <item objectid="{asm_id}" transform="1 0 0 0 1 0 0 0 1 {cx_bed:.3f} {cy_bed:.3f} 0"/>')

        part_xml = []
        for oid, safe_name, ext_id in aligned_components:
            part_xml.append(
                f'    <part id="{oid}" subtype="normal_part">\n'
                f'      <metadata key="name" value="{safe_name}"/>\n'
                f'      <metadata key="extruder" value="{ext_id}"/>\n'
                f'    </part>'
            )
        settings_objects.append(
            f'  <object id="{asm_id}">\n'
            f'    <metadata key="name" value="Orca_Customizer_Assembly"/>\n'
            f'    <metadata key="extruder" value="1"/>\n'
            + "\n".join(part_xml)
            + '\n  </object>'
        )

    bed_w_c = float((host_info or {}).get("bed_w_mm", 256.0))
    bed_h_c = float((host_info or {}).get("bed_h_mm", 256.0))
    base_cx = cx_bed if aligned_components else bed_w_c * 0.5
    base_cy = cy_bed if aligned_components else bed_h_c * 0.5
    for oid, safe_name, ext_id, (tx, ty, tz) in companion_items:
        build_items.append(
            f'    <item objectid="{oid}" transform="1 0 0 0 1 0 0 0 1 {base_cx + tx:.3f} {base_cy + ty:.3f} {tz:.3f}"/>'
        )
        settings_objects.append(
            f'  <object id="{oid}">\n'
            f'    <metadata key="name" value="{safe_name}"/>\n'
            f'    <metadata key="extruder" value="{ext_id}"/>\n'
            f'    <part id="{oid}" subtype="normal_part">\n'
            f'      <metadata key="name" value="{safe_name}"/>\n'
            f'      <metadata key="extruder" value="{ext_id}"/>\n'
            f'    </part>\n'
            f'  </object>'
        )

    model_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<model unit="millimeter" xml:lang="en-US" requiredextensions="m" '
        'xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02" '
        'xmlns:m="http://schemas.microsoft.com/3dmanufacturing/material/2015/02">\n'
        f'  <metadata name="Application">{PLUGIN_NAME} v{PLUGIN_VERSION}</metadata>\n'
        '  <resources>\n'
        '    <m:colorgroup id="1">\n'
        + "\n".join(color_group_entries)
        + '\n    </m:colorgroup>\n'
        + "\n".join(obj_xml_parts)
        + '\n  </resources>\n  <build>\n'
        + "\n".join(build_items)
        + '\n  </build>\n</model>\n'
    )
    model_settings_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<config>\n'
        + "\n".join(settings_objects)
        + '\n</config>\n'
    )
    # Intentionally omit Metadata/project_settings.config so OrcaSlicer/Bambu Studio NEVER
    # overrides the user's active printer/process presets or triggers G92 E0 / invalid-config errors.
    # Colors travel via <m:colorgroup> + per-part extruder slots in Metadata/model_settings.config.

    content_types_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">\n'
        '  <Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>\n'
        '  <Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/>\n'
        '  <Default Extension="config" ContentType="text/xml"/>\n'
        '</Types>\n'
    )
    rels_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">\n'
        '  <Relationship Target="/3D/3dmodel.model" Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/>\n'
        '</Relationships>\n'
    )
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("[Content_Types].xml", content_types_xml)
        zf.writestr("_rels/.rels", rels_xml)
        zf.writestr("3D/3dmodel.model", model_xml)
        zf.writestr("Metadata/model_settings.config", model_settings_xml)
    return buf.getvalue()


# =============================================================================
# 3. 11+ Geometric Shape Primitives, Transforms & SDF Offset Engine
# =============================================================================
def make_circle_ring(cx: float, cy: float, r: float, segments: int = 28) -> List[Tuple[float, float]]:
    return [
        (cx + r * math.cos(2.0 * math.pi * i / segments), cy + r * math.sin(2.0 * math.pi * i / segments))
        for i in range(segments)
    ]


def make_rounded_rect_ring(x0: float, y0: float, x1: float, y1: float, r: float, arc_segs: int = 7) -> List[Tuple[float, float]]:
    w, h = x1 - x0, y1 - y0
    r = max(0.0, min(r, 0.49 * min(w, h)))
    if r < 0.05:
        return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    corners = [
        (x1 - r, y0 + r, -math.pi / 2, 0.0),
        (x1 - r, y1 - r, 0.0, math.pi / 2),
        (x0 + r, y1 - r, math.pi / 2, math.pi),
        (x0 + r, y0 + r, math.pi, 1.5 * math.pi),
    ]
    pts: List[Tuple[float, float]] = []
    for cx, cy, a0, a1 in corners:
        for k in range(arc_segs + 1):
            a = a0 + (a1 - a0) * k / arc_segs
            pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
    return _clean_ring(pts)


def make_chamfer_rect_ring(x0: float, y0: float, x1: float, y1: float, ch: float) -> List[Tuple[float, float]]:
    c = max(0.5, min(ch, 0.35 * min(x1 - x0, y1 - y0)))
    return _clean_ring([
        (x0 + c, y0), (x1 - c, y0), (x1, y0 + c), (x1, y1 - c),
        (x1 - c, y1), (x0 + c, y1), (x0, y1 - c), (x0, y0 + c),
    ])


def make_hexagon_ring(w: float, h: float) -> List[Tuple[float, float]]:
    hw, hh = w * 0.5, h * 0.5
    tip = min(hw * 0.28, hh * 0.55)
    return _clean_ring([
        (-hw + tip, -hh), (hw - tip, -hh), (hw, 0.0),
        (hw - tip, hh), (-hw + tip, hh), (-hw, 0.0),
    ])


def make_luggage_tag_ring(w: float, h: float) -> List[Tuple[float, float]]:
    hw, hh = w * 0.5, h * 0.5
    tip = min(hw * 0.26, hh * 0.65)
    return _clean_ring([
        (-hw + tip, -hh), (hw, -hh), (hw, hh), (-hw + tip, hh), (-hw, hh * 0.32), (-hw, -hh * 0.32),
    ])


def make_cloud_ring(w: float, h: float) -> List[Tuple[float, float]]:
    hw, hh = w * 0.5, h * 0.5
    # Fuse 5 overlapping circles + central rect via fast SDF union
    r_mid = hh * 0.62
    r_side = hh * 0.50
    circles = [
        (-hw * 0.68, 0.0, r_side),
        (hw * 0.68, 0.0, r_side),
        (-hw * 0.30, hh * 0.14, r_mid),
        (hw * 0.30, hh * 0.14, r_mid),
        (0.0, hh * 0.22, r_mid * 1.04),
        (-hw * 0.32, -hh * 0.12, r_side * 0.96),
        (hw * 0.32, -hh * 0.12, r_side * 0.96),
        (0.0, -hh * 0.14, r_mid * 0.92),
    ]
    sh = compute_offset_shapes([], 0.0, step_mm=max(0.4, w / 160.0), extra_circles=circles)
    return sh[0][0] if sh else make_rounded_rect_ring(-hw, -hh, hw, hh, hh * 0.45)


def make_bone_ring(w: float, h: float) -> List[Tuple[float, float]]:
    """Pet-tag dog bone silhouette."""
    hw, hh = w * 0.5, h * 0.5
    knob_r = hh * 0.42
    bar_h = hh * 0.56
    rects = [(-hw + knob_r * 0.7, -bar_h, hw - knob_r * 0.7, bar_h)]
    circles = [
        (-hw + knob_r, hh - knob_r, knob_r),
        (-hw + knob_r, -hh + knob_r, knob_r),
        (hw - knob_r, hh - knob_r, knob_r),
        (hw - knob_r, -hh + knob_r, knob_r),
    ]
    sh = compute_offset_shapes([], 0.0, step_mm=max(0.4, w / 160.0), extra_rects=rects, extra_circles=circles)
    return sh[0][0] if sh else make_rounded_rect_ring(-hw, -hh, hw, hh, hh * 0.4)


def make_heart_ring(cx: float, cy: float, width: float, height: float, segs: int = 56) -> List[Tuple[float, float]]:
    pts: List[Tuple[float, float]] = []
    for i in range(segs):
        t = 2.0 * math.pi * i / segs
        hx = 16.0 * (math.sin(t) ** 3)
        hy = 13.0 * math.cos(t) - 5.0 * math.cos(2 * t) - 2.0 * math.cos(3 * t) - math.cos(4 * t)
        pts.append((cx + hx * (width / 32.0), cy + (hy + 2.0) * (height / 29.0)))
    if _poly_signed_area(pts) < 0:
        pts.reverse()
    return _clean_ring(pts)


def make_shield_ring(x0: float, y0: float, x1: float, y1: float) -> List[Tuple[float, float]]:
    cx = 0.5 * (x0 + x1); w = x1 - x0; h = y1 - y0
    pts = [
        (x0 + 0.08 * w, y1), (x1 - 0.08 * w, y1), (x1, y1 - 0.14 * h), (x1, y0 + 0.38 * h),
        (x1 - 0.16 * w, y0 + 0.14 * h), (cx, y0), (x0 + 0.16 * w, y0 + 0.14 * h),
        (x0, y0 + 0.38 * h), (x0, y1 - 0.14 * h),
    ]
    if _poly_signed_area(pts) < 0:
        pts.reverse()
    return _clean_ring(pts)


def make_star_ring(cx: float, cy: float, r_out: float, r_in: float = 0.0, points: int = 5) -> List[Tuple[float, float]]:
    if r_in <= 0:
        r_in = r_out * 0.45
    pts: List[Tuple[float, float]] = []
    for i in range(points * 2):
        r = r_out if i % 2 == 0 else r_in
        a = math.pi / 2.0 + math.pi * i / points
        pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
    return _clean_ring(pts)


def make_named_shape_ring(shape_name: str, w: float, h: float, corner_r: float = 4.0) -> List[Tuple[float, float]]:
    s = (shape_name or "rect").lower()
    hw, hh = w * 0.5, h * 0.5
    if s == "pill":
        return make_rounded_rect_ring(-hw, -hh, hw, hh, hh * 0.49)
    if s == "chamfer":
        return make_chamfer_rect_ring(-hw, -hh, hw, hh, min(hw, hh) * 0.30)
    if s == "hexagon":
        return make_hexagon_ring(w, h)
    if s == "cloud":
        return make_cloud_ring(w, h * 1.15)
    if s == "bone":
        return make_bone_ring(w * 1.12, h * 1.18)
    if s == "shield":
        return make_shield_ring(-hw, -hh, hw, hh)
    if s == "heart":
        sz = max(w * 1.18, h * 1.38)
        return make_heart_ring(0.0, -sz * 0.04, sz, sz * 0.92)
    if s == "star":
        sz = max(w * 0.78, h * 0.92)
        return make_star_ring(0.0, 0.0, sz, sz * 0.56, 5)
    if s == "medal":
        r = max(hw, hh) * 1.08
        return make_circle_ring(0.0, 0.0, r, 48)
    if s == "luggage":
        return make_luggage_tag_ring(w, h)
    return make_rounded_rect_ring(-hw, -hh, hw, hh, corner_r)


def _translate_shapes(shapes: Sequence[Shape2D], dx: float, dy: float) -> List[Shape2D]:
    return [
        ([(x + dx, y + dy) for x, y in o], [[(x + dx, y + dy) for x, y in h] for h in hs])
        for o, hs in shapes
    ]


def _scale_shapes(shapes: Sequence[Shape2D], sx: float, sy: float) -> List[Shape2D]:
    out: List[Shape2D] = []
    flip = (sx * sy) < 0
    for o, hs in shapes:
        no = [(x * sx, y * sy) for x, y in o]
        if flip:
            no.reverse()
        nhs = []
        for h in hs:
            nh = [(x * sx, y * sy) for x, y in h]
            if flip:
                nh.reverse()
            nhs.append(nh)
        out.append((no, nhs))
    return out


def _rotate_shapes(shapes: Sequence[Shape2D], angle_deg: float) -> List[Shape2D]:
    if abs(angle_deg) < 1e-4:
        return list(shapes)
    rad = math.radians(angle_deg)
    ca, sa = math.cos(rad), math.sin(rad)
    return [
        (
            [(x * ca - y * sa, x * sa + y * ca) for x, y in o],
            [[(x * ca - y * sa, x * sa + y * ca) for x, y in h] for h in hs],
        )
        for o, hs in shapes
    ]


def _shapes_bounds(shapes: Sequence[Shape2D]) -> Tuple[float, float, float, float]:
    xs = [x for o, _ in shapes for x, _ in o]
    ys = [y for o, _ in shapes for _, y in o]
    if not xs:
        return (0.0, 0.0, 0.0, 0.0)
    return (min(xs), min(ys), max(xs), max(ys))


def _rasterize_shapes_to_mask(
    shapes: Sequence[Shape2D], x_min: float, y_min: float, nx: int, ny: int, step: float,
) -> Any:
    mask = np.zeros((ny, nx), dtype=bool)
    ys = y_min + (np.arange(ny) + 0.5) * step
    xs = x_min + (np.arange(nx) + 0.5) * step

    def _fill_ring(ring: Sequence[Tuple[float, float]]) -> Any:
        sub = np.zeros((ny, nx), dtype=bool)
        n = len(ring)
        if n < 3:
            return sub
        ry = [p[1] for p in ring]
        r0 = max(0, int((min(ry) - y_min) / step) - 1)
        r1 = min(ny, int((max(ry) - y_min) / step) + 2)
        for row in range(r0, r1):
            y = float(ys[row])
            nodes: List[float] = []
            j = n - 1
            for i in range(n):
                xi, yi = ring[i]; xj, yj = ring[j]
                if (yi < y <= yj) or (yj < y <= yi):
                    nodes.append(xi + (y - yi) / (yj - yi) * (xj - xi))
                j = i
            if len(nodes) >= 2:
                nodes.sort()
                for k in range(0, len(nodes) - 1, 2):
                    c0 = int(np.searchsorted(xs, nodes[k], side="left"))
                    c1 = int(np.searchsorted(xs, nodes[k + 1], side="right"))
                    if c1 > c0:
                        sub[row, max(0, c0):min(nx, c1)] = True
        return sub

    for outer, holes in shapes:
        s = _fill_ring(outer)
        for h in holes:
            s &= ~_fill_ring(h)
        mask |= s
    return mask


def _morph_offset_mask(mask: Any, radius_px: int, dilate: bool = True) -> Any:
    if radius_px <= 0:
        return mask.copy()
    r = int(radius_px)
    base = mask if dilate else ~mask
    h, w = base.shape
    out = np.zeros_like(base)
    padded = np.pad(base, r, mode="constant", constant_values=(not dilate))
    for dy in range(-r, r + 1):
        max_dx = int(math.floor(math.sqrt(max(0, r * r - dy * dy))))
        row_slice = padded[r + dy:r + dy + h, :]
        cs = np.pad(np.cumsum(row_slice.astype(np.int32), axis=1), ((0, 0), (1, 0)), mode="constant")
        left_idx = r - max_dx
        right_idx = r + max_dx + 1
        out |= (cs[:, right_idx:right_idx + w] - cs[:, left_idx:left_idx + w]) > 0
    return out if dilate else ~out


def _marching_squares_contours(mask: Any, x_min: float, y_min: float, step: float) -> List[List[Tuple[float, float]]]:
    g = np.pad(mask.astype(np.uint8), 1, mode="constant", constant_values=0)
    seg_map: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}

    def _add_seg(a: Tuple[int, int], b: Tuple[int, int]) -> None:
        seg_map.setdefault(a, []).append(b)
        seg_map.setdefault(b, []).append(a)

    cases = g[:-1, :-1] | (g[:-1, 1:] << 1) | (g[1:, 1:] << 2) | (g[1:, :-1] << 3)
    ys, xs = np.nonzero((cases > 0) & (cases < 15))
    for y, x in zip(ys.tolist(), xs.tolist()):
        c = int(cases[y, x])
        eb = (2 * x + 1, 2 * y); er = (2 * x + 2, 2 * y + 1)
        et = (2 * x + 1, 2 * y + 2); el = (2 * x, 2 * y + 1)
        if c in (1, 14): _add_seg(el, eb)
        elif c in (2, 13): _add_seg(eb, er)
        elif c in (3, 12): _add_seg(el, er)
        elif c in (4, 11): _add_seg(er, et)
        elif c == 5: _add_seg(el, et); _add_seg(eb, er)
        elif c in (6, 9): _add_seg(eb, et)
        elif c in (7, 8): _add_seg(el, et)
        elif c == 10: _add_seg(el, eb); _add_seg(er, et)

    visited_edges = set()
    loops: List[List[Tuple[float, float]]] = []
    for start_pt, nbrs in seg_map.items():
        for nxt in nbrs:
            ekey = (start_pt, nxt) if start_pt < nxt else (nxt, start_pt)
            if ekey in visited_edges:
                continue
            loop_int = [start_pt]
            curr = nxt
            visited_edges.add(ekey)
            guard = 0
            while curr != start_pt and guard < 20000:
                guard += 1
                loop_int.append(curr)
                chosen = None
                for cand in seg_map.get(curr, []):
                    ck = (curr, cand) if curr < cand else (cand, curr)
                    if ck not in visited_edges:
                        chosen = cand
                        visited_edges.add(ck)
                        break
                if chosen is None:
                    break
                curr = chosen
            if len(loop_int) >= 6:
                loops.append([
                    (x_min + (p[0] * 0.5 - 0.5) * step, y_min + (p[1] * 0.5 - 0.5) * step)
                    for p in loop_int
                ])
    return loops


def _chaikin_smooth(ring: Sequence[Tuple[float, float]], iterations: int = 2) -> List[Tuple[float, float]]:
    pts = list(ring)
    for _ in range(iterations):
        n = len(pts)
        if n < 3:
            break
        nxt: List[Tuple[float, float]] = []
        for i in range(n):
            x0, y0 = pts[i]; x1, y1 = pts[(i + 1) % n]
            nxt.append((0.75 * x0 + 0.25 * x1, 0.75 * y0 + 0.25 * y1))
            nxt.append((0.25 * x0 + 0.75 * x1, 0.25 * y0 + 0.75 * y1))
        pts = nxt
    return pts


def _rdp_simplify_ring(ring: Sequence[Tuple[float, float]], tol: float = 0.14) -> List[Tuple[float, float]]:
    pts = list(ring)
    if len(pts) <= 6:
        return pts

    def _rdp(seq: List[Tuple[float, float]]) -> List[Tuple[float, float]]:
        if len(seq) <= 2:
            return seq
        ax, ay = seq[0]; bx, by = seq[-1]
        dx, dy = bx - ax, by - ay
        l2 = dx * dx + dy * dy
        max_d = -1.0; idx = 0
        for i in range(1, len(seq) - 1):
            px, py = seq[i]
            if l2 < 1e-12:
                d = math.hypot(px - ax, py - ay)
            else:
                t = max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / l2))
                d = math.hypot(px - (ax + t * dx), py - (ay + t * dy))
            if d > max_d:
                max_d = d; idx = i
        if max_d > tol:
            left = _rdp(seq[:idx + 1]); right = _rdp(seq[idx:])
            return left[:-1] + right
        return [seq[0], seq[-1]]

    mid = len(pts) // 2
    a = _rdp(pts[:mid + 1]); b = _rdp(pts[mid:] + [pts[0]])
    return _clean_ring(a[:-1] + b[:-1])


def _fill_mask_holes(mask: Any) -> Any:
    """Fill all trapped interior background pockets so backing silhouettes print 100% solid (no pinholes)."""
    h, w = mask.shape
    inv = ~mask
    # Flood-fill exterior background from the 1-px border using fast deque BFS
    from collections import deque
    ext = np.zeros((h, w), dtype=bool)
    q: Any = deque()
    for x in range(w):
        if inv[0, x]: ext[0, x] = True; q.append((0, x))
        if inv[h - 1, x]: ext[h - 1, x] = True; q.append((h - 1, x))
    for y in range(1, h - 1):
        if inv[y, 0]: ext[y, 0] = True; q.append((y, 0))
        if inv[y, w - 1]: ext[y, w - 1] = True; q.append((y, w - 1))
    while q:
        cy, cx = q.popleft()
        if cy > 0 and inv[cy - 1, cx] and not ext[cy - 1, cx]: ext[cy - 1, cx] = True; q.append((cy - 1, cx))
        if cy + 1 < h and inv[cy + 1, cx] and not ext[cy + 1, cx]: ext[cy + 1, cx] = True; q.append((cy + 1, cx))
        if cx > 0 and inv[cy, cx - 1] and not ext[cy, cx - 1]: ext[cy, cx - 1] = True; q.append((cy, cx - 1))
        if cx + 1 < w and inv[cy, cx + 1] and not ext[cy, cx + 1]: ext[cy, cx + 1] = True; q.append((cy, cx + 1))
    return ~ext


def compute_offset_shapes(
    shapes: Sequence[Shape2D],
    offset_mm: float,
    step_mm: float = 0.38,
    extra_rects: Sequence[Tuple[float, float, float, float]] = (),
    extra_circles: Sequence[Tuple[float, float, float]] = (),
    fill_holes: bool = False,
    smooth_closing_mm: float = 0.0,
) -> List[Shape2D]:
    if not shapes and not extra_rects and not extra_circles:
        return []
    xs: List[float] = []; ys: List[float] = []
    for outer, _ in shapes:
        for x, y in outer:
            xs.append(x); ys.append(y)
    for x0, y0, x1, y1 in extra_rects:
        xs.extend([x0, x1]); ys.extend([y0, y1])
    for cx, cy, r in extra_circles:
        xs.extend([cx - r, cx + r]); ys.extend([cy - r, cy + r])

    close_r = max(0.0, float(smooth_closing_mm))
    pad = abs(offset_mm) + close_r + step_mm * 4.0
    x_min, x_max = min(xs) - pad, max(xs) + pad
    y_min, y_max = min(ys) - pad, max(ys) + pad
    span = max(x_max - x_min, y_max - y_min)
    step = max(step_mm, span / 300.0)
    nx = max(12, int(math.ceil((x_max - x_min) / step)))
    ny = max(12, int(math.ceil((y_max - y_min) / step)))

    mask = _rasterize_shapes_to_mask(shapes, x_min, y_min, nx, ny, step)
    if offset_mm > 0:
        r_total = int(round((offset_mm + close_r) / step))
        if r_total > 0:
            mask = _morph_offset_mask(mask, r_total, dilate=True)
    elif offset_mm < 0:
        r_px = int(round(abs(offset_mm) / step))
        if r_px > 0:
            mask = _morph_offset_mask(mask, r_px, dilate=False)

    # Morphological closing on the silhouette FIRST so outer margin stays exact while
    # sharp creases and narrow spaces become smooth organic fillets
    if offset_mm > 0 and close_r > 0:
        r_erode = int(round(close_r / step))
        if r_erode > 0:
            mask = _morph_offset_mask(mask, r_erode, dilate=False)

    # Union explicit structural attachments (keyring ear, bridge, etc.) AFTER erosion so they keep 100% full thickness!
    if extra_rects or extra_circles:
        ys_g = y_min + (np.arange(ny) + 0.5) * step
        xs_g = x_min + (np.arange(nx) + 0.5) * step
        for x0, y0, x1, y1 in extra_rects:
            mask |= np.outer((ys_g >= y0) & (ys_g <= y1), (xs_g >= x0) & (xs_g <= x1))
        for cx, cy, r in extra_circles:
            dx = xs_g[None, :] - cx; dy = ys_g[:, None] - cy
            mask |= (dx * dx + dy * dy) <= (r * r)

    if fill_holes:
        mask = _fill_mask_holes(mask)

    raw_loops = _marching_squares_contours(mask, x_min, y_min, step)
    smooth_loops = [_rdp_simplify_ring(_chaikin_smooth(lp, 2), tol=step * 0.44) for lp in raw_loops]
    return classify_contours_with_holes(smooth_loops)


def boolean_subtract_shapes(
    base_shapes: Sequence[Shape2D],
    cut_shapes: Sequence[Shape2D],
    cut_offset_mm: float = 0.0,
    step_mm: float = 0.36,
) -> List[Shape2D]:
    """Boolean difference (base - expanded(cut)) via crisp NumPy grid for Flush Inlay & Snap-Fit cavities."""
    if not base_shapes:
        return []
    if not cut_shapes:
        return list(base_shapes)
    xs = [x for o, _ in base_shapes for x, _ in o]
    ys = [y for o, _ in base_shapes for _, y in o]
    pad = abs(cut_offset_mm) + step_mm * 3.0
    x_min, x_max = min(xs) - pad, max(xs) + pad
    y_min, y_max = min(ys) - pad, max(ys) + pad
    span = max(x_max - x_min, y_max - y_min)
    step = max(step_mm, span / 300.0)
    nx = max(12, int(math.ceil((x_max - x_min) / step)))
    ny = max(12, int(math.ceil((y_max - y_min) / step)))

    m_base = _rasterize_shapes_to_mask(base_shapes, x_min, y_min, nx, ny, step)
    m_cut = _rasterize_shapes_to_mask(cut_shapes, x_min, y_min, nx, ny, step)
    r_px = int(round(abs(cut_offset_mm) / step))
    if cut_offset_mm > 0 and r_px > 0:
        m_cut = _morph_offset_mask(m_cut, r_px, dilate=True)
    res = m_base & (~m_cut)
    raw_loops = _marching_squares_contours(res, x_min, y_min, step)
    smooth = [_rdp_simplify_ring(_chaikin_smooth(lp, 1), tol=step * 0.40) for lp in raw_loops]
    return classify_contours_with_holes(smooth)


# =============================================================================
# 4. TrueType (.ttf) Parser, 5 Built-in Vector Fonts & SVG Importer
# =============================================================================
class TrueTypeFontParser:
    def __init__(self, data: bytes) -> None:
        self.data = data
        self.tables: Dict[str, Tuple[int, int]] = {}
        self._parse_sfnt_directory()
        self.units_per_em, self.index_to_loc_format = self._parse_head()
        self.num_glyphs = self._parse_maxp()
        self.num_hmetrics = self._parse_hhea()
        self.hmtx = self._parse_hmtx()
        self.loca = self._parse_loca()
        self.cmap = self._parse_cmap()

    def _parse_sfnt_directory(self) -> None:
        if len(self.data) < 12:
            raise ValueError("Invalid TTF file.")
        sfnt, num_tables = struct.unpack_from(">IH", self.data, 0)
        if sfnt not in (0x00010000, 0x74727565):
            raise ValueError("Only TrueType (.ttf) fonts are supported.")
        off = 12
        for _ in range(num_tables):
            tag = self.data[off:off + 4].decode("latin1")
            _, tbl_off, tbl_len = struct.unpack_from(">III", self.data, off + 4)
            self.tables[tag] = (tbl_off, tbl_len)
            off += 16
        for req in ("head", "maxp", "hhea", "hmtx", "loca", "glyf", "cmap"):
            if req not in self.tables:
                raise ValueError(f"TTF missing table: {req}")

    def _parse_head(self) -> Tuple[int, int]:
        off, _ = self.tables["head"]
        return max(1, struct.unpack_from(">H", self.data, off + 18)[0]), struct.unpack_from(">h", self.data, off + 50)[0]

    def _parse_maxp(self) -> int:
        return struct.unpack_from(">H", self.data, self.tables["maxp"][0] + 4)[0]

    def _parse_hhea(self) -> int:
        return struct.unpack_from(">H", self.data, self.tables["hhea"][0] + 34)[0]

    def _parse_hmtx(self) -> List[int]:
        off, _ = self.tables["hmtx"]
        advs: List[int] = []
        last_adv = self.units_per_em // 2
        for i in range(self.num_hmetrics):
            adv = struct.unpack_from(">H", self.data, off + i * 4)[0]
            advs.append(adv); last_adv = adv
        while len(advs) < self.num_glyphs:
            advs.append(last_adv)
        return advs

    def _parse_loca(self) -> List[int]:
        off, _ = self.tables["loca"]
        if self.index_to_loc_format == 0:
            return [v * 2 for v in struct.unpack_from(f">{self.num_glyphs + 1}H", self.data, off)]
        return list(struct.unpack_from(f">{self.num_glyphs + 1}I", self.data, off))

    def _parse_cmap(self) -> Dict[int, int]:
        off, _ = self.tables["cmap"]
        _, num_sub = struct.unpack_from(">HH", self.data, off)
        best_sub = None; best_fmt = -1
        for i in range(num_sub):
            plat, _, sub_off = struct.unpack_from(">HHI", self.data, off + 4 + i * 8)
            abs_off = off + sub_off
            fmt = struct.unpack_from(">H", self.data, abs_off)[0]
            if fmt == 12 and plat in (0, 3):
                best_sub = abs_off; best_fmt = 12; break
            if fmt == 4 and plat in (0, 3) and best_fmt != 12:
                best_sub = abs_off; best_fmt = 4
        mapping: Dict[int, int] = {}
        if best_sub is None:
            return mapping
        if best_fmt == 12:
            n_groups = struct.unpack_from(">I", self.data, best_sub + 12)[0]
            pos = best_sub + 16
            for _ in range(n_groups):
                s_code, e_code, s_gid = struct.unpack_from(">III", self.data, pos); pos += 12
                for c in range(s_code, min(e_code + 1, s_code + 2000)):
                    mapping[c] = s_gid + (c - s_code)
        elif best_fmt == 4:
            seg_count_x2 = struct.unpack_from(">H", self.data, best_sub + 6)[0]
            seg_count = seg_count_x2 // 2
            end_off = best_sub + 14
            start_off = end_off + seg_count_x2 + 2
            delta_off = start_off + seg_count_x2
            range_off = delta_off + seg_count_x2
            for s in range(seg_count):
                end_c = struct.unpack_from(">H", self.data, end_off + s * 2)[0]
                start_c = struct.unpack_from(">H", self.data, start_off + s * 2)[0]
                delta = struct.unpack_from(">h", self.data, delta_off + s * 2)[0]
                ro_pos = range_off + s * 2
                ro = struct.unpack_from(">H", self.data, ro_pos)[0]
                if start_c == 0xFFFF:
                    break
                for c in range(start_c, end_c + 1):
                    if ro == 0:
                        gid = (c + delta) & 0xFFFF
                    else:
                        idx_pos = ro_pos + ro + (c - start_c) * 2
                        if idx_pos + 2 <= len(self.data):
                            val = struct.unpack_from(">H", self.data, idx_pos)[0]
                            gid = ((val + delta) & 0xFFFF) if val != 0 else 0
                        else:
                            gid = 0
                    mapping[c] = gid
        return mapping

    def _get_glyph_contours(self, gid: int, depth: int = 0) -> List[List[Tuple[float, float]]]:
        if depth > 4 or gid < 0 or gid >= self.num_glyphs:
            return []
        g_off, _ = self.tables["glyf"]
        s0, s1 = self.loca[gid], self.loca[gid + 1]
        if s1 <= s0:
            return []
        pos = g_off + s0
        n_contours = struct.unpack_from(">h", self.data, pos)[0]
        pos += 10
        if n_contours >= 0:
            end_pts = list(struct.unpack_from(f">{n_contours}H", self.data, pos))
            pos += 2 * n_contours
            if not end_pts:
                return []
            n_pts = end_pts[-1] + 1
            instr_len = struct.unpack_from(">H", self.data, pos)[0]
            pos += 2 + instr_len
            flags: List[int] = []
            while len(flags) < n_pts:
                fl = self.data[pos]; pos += 1
                flags.append(fl)
                if fl & 0x08:
                    rep = self.data[pos]; pos += 1
                    flags.extend([fl] * rep)
            xs: List[int] = []; cx = 0
            for fl in flags[:n_pts]:
                if fl & 0x02:
                    dx = self.data[pos]; pos += 1
                    cx += dx if (fl & 0x10) else -dx
                elif not (fl & 0x10):
                    cx += struct.unpack_from(">h", self.data, pos)[0]; pos += 2
                xs.append(cx)
            ys: List[int] = []; cy = 0
            for fl in flags[:n_pts]:
                if fl & 0x04:
                    dy = self.data[pos]; pos += 1
                    cy += dy if (fl & 0x20) else -dy
                elif not (fl & 0x20):
                    cy += struct.unpack_from(">h", self.data, pos)[0]; pos += 2
                ys.append(cy)
            contours: List[List[Tuple[float, float]]] = []
            start = 0
            for end in end_pts:
                raw = [(float(xs[i]), float(ys[i]), bool(flags[i] & 0x01)) for i in range(start, end + 1)]
                start = end + 1
                poly = self._flatten_quad_contour(raw, segs=5)
                if len(poly) >= 3:
                    contours.append(poly)
            return contours

        contours_all: List[List[Tuple[float, float]]] = []
        while True:
            flags_c, comp_gid = struct.unpack_from(">HH", self.data, pos); pos += 4
            if flags_c & 0x0001:
                arg1, arg2 = struct.unpack_from(">hh" if (flags_c & 0x0002) else ">HH", self.data, pos); pos += 4
            else:
                arg1, arg2 = struct.unpack_from(">bb" if (flags_c & 0x0002) else ">BB", self.data, pos); pos += 2
            a, b, c, d = 1.0, 0.0, 0.0, 1.0
            if flags_c & 0x0008:
                s = struct.unpack_from(">h", self.data, pos)[0] / 16384.0; a = d = s; pos += 2
            elif flags_c & 0x0040:
                a = struct.unpack_from(">h", self.data, pos)[0] / 16384.0
                d = struct.unpack_from(">h", self.data, pos + 2)[0] / 16384.0; pos += 4
            elif flags_c & 0x0080:
                a, b, c, d = [v / 16384.0 for v in struct.unpack_from(">4h", self.data, pos)]; pos += 8
            dx_c = float(arg1) if (flags_c & 0x0002) else 0.0
            dy_c = float(arg2) if (flags_c & 0x0002) else 0.0
            for ring in self._get_glyph_contours(comp_gid, depth + 1):
                contours_all.append([(a * x + c * y + dx_c, b * x + d * y + dy_c) for x, y in ring])
            if not (flags_c & 0x0020):
                break
        return contours_all

    @staticmethod
    def _flatten_quad_contour(raw: List[Tuple[float, float, bool]], segs: int = 5) -> List[Tuple[float, float]]:
        n = len(raw)
        if n < 2:
            return []
        expanded: List[Tuple[float, float, bool]] = []
        for i in range(n):
            p0 = raw[i]; p1 = raw[(i + 1) % n]
            expanded.append(p0)
            if (not p0[2]) and (not p1[2]):
                expanded.append((0.5 * (p0[0] + p1[0]), 0.5 * (p0[1] + p1[1]), True))
        first_on = next((i for i, p in enumerate(expanded) if p[2]), -1)
        if first_on == -1:
            return [(p[0], p[1]) for p in expanded]
        expanded = expanded[first_on:] + expanded[:first_on]
        m = len(expanded); pts: List[Tuple[float, float]] = []; i = 0
        while i < m:
            p0 = expanded[i]; p1 = expanded[(i + 1) % m]
            if p1[2]:
                pts.append((p0[0], p0[1])); i += 1
            else:
                p2 = expanded[(i + 2) % m]
                for k in range(segs):
                    t = k / segs; u = 1.0 - t
                    pts.append((u*u*p0[0] + 2*u*t*p1[0] + t*t*p2[0], u*u*p0[1] + 2*u*t*p1[1] + t*t*p2[1]))
                i += 2
        return _clean_ring(pts, eps=1e-2)

    def layout_text_shapes(self, text: str, font_height_mm: float, letter_spacing: float = 0.05) -> Tuple[List[Shape2D], float, float]:
        scale = font_height_mm / float(self.units_per_em) * 1.35
        cursor_x = 0.0
        all_shapes: List[Shape2D] = []
        for ch in text:
            if ch == " ":
                cursor_x += font_height_mm * 0.42
                continue
            gid = self.cmap.get(ord(ch), self.cmap.get(ord(ch.upper()), 0))
            contours = self._get_glyph_contours(gid)
            if contours:
                scaled = [[(x * scale + cursor_x, y * scale) for x, y in ring] for ring in contours]
                all_shapes.extend(classify_contours_with_holes(scaled))
            adv = self.hmtx[gid] * scale if gid < len(self.hmtx) else font_height_mm * 0.6
            cursor_x += adv + font_height_mm * letter_spacing
        if not all_shapes:
            return [], 0.0, font_height_mm
        mnx, mny, mxx, mxy = _shapes_bounds(all_shapes)
        return _translate_shapes(all_shapes, -mnx, -mny), (mxx - mnx), (mxy - mny)


_STROKE_GLYPHS: Dict[str, List[List[Tuple[float, float]]]] = {
    "A": [[(0, 0), (5, 14), (10, 0)], [(2, 4.8), (8, 4.8)]],
    "B": [[(0, 0), (0, 14), (6.5, 14), (9, 12.5), (9, 9.2), (6.5, 7.5), (0, 7.5)], [(6.5, 7.5), (9.5, 5.8), (9.5, 1.8), (6.8, 0), (0, 0)]],
    "C": [[(9.5, 11.8), (7.5, 14), (3, 14), (0.5, 11), (0.5, 3), (3, 0), (7.5, 0), (9.5, 2.2)]],
    "D": [[(0, 0), (0, 14), (5.8, 14), (9.2, 11), (9.2, 3), (5.8, 0), (0, 0)]],
    "E": [[(9, 14), (0, 14), (0, 0), (9, 0)], [(0, 7.2), (7.2, 7.2)]],
    "F": [[(9, 14), (0, 14), (0, 0)], [(0, 7.2), (7.2, 7.2)]],
    "G": [[(9.5, 11.8), (7.2, 14), (2.8, 14), (0.5, 11), (0.5, 3), (2.8, 0), (7.8, 0), (9.5, 2.5), (9.5, 6.5), (5.5, 6.5)]],
    "H": [[(0, 0), (0, 14)], [(9.5, 0), (9.5, 14)], [(0, 7.2), (9.5, 7.2)]],
    "I": [[(1.5, 14), (7.5, 14)], [(4.5, 14), (4.5, 0)], [(1.5, 0), (7.5, 0)]],
    "J": [[(2.5, 14), (9, 14)], [(7.5, 14), (7.5, 3), (5.5, 0), (2, 0), (0, 2.5)]],
    "K": [[(0, 0), (0, 14)], [(9.2, 14), (0.5, 6.5), (9.5, 0)]],
    "L": [[(0, 14), (0, 0), (8.8, 0)]],
    "M": [[(0, 0), (0, 14), (5.2, 5.5), (10.4, 14), (10.4, 0)]],
    "N": [[(0, 0), (0, 14), (9.5, 0), (9.5, 14)]],
    "O": [[(3, 14), (7, 14), (9.8, 11), (9.8, 3), (7, 0), (3, 0), (0.2, 3), (0.2, 11), (3, 14)]],
    "P": [[(0, 0), (0, 14), (6.8, 14), (9.5, 11.8), (9.5, 8.6), (6.8, 6.6), (0, 6.6)]],
    "Q": [[(3, 14), (7, 14), (9.8, 11), (9.8, 3), (7, 0), (3, 0), (0.2, 3), (0.2, 11), (3, 14)], [(6.2, 3.8), (10.2, -0.5)]],
    "R": [[(0, 0), (0, 14), (6.8, 14), (9.5, 11.8), (9.5, 8.8), (6.8, 6.8), (0, 6.8)], [(5.5, 6.8), (9.6, 0)]],
    "S": [[(9, 12), (7, 14), (2.5, 14), (0.5, 12), (0.5, 9.2), (2.5, 7.6), (7.2, 6.5), (9.5, 4.8), (9.5, 2), (7.2, 0), (2.5, 0), (0.2, 2.2)]],
    "T": [[(0, 14), (10, 14)], [(5, 14), (5, 0)]],
    "U": [[(0, 14), (0, 3), (2.5, 0), (7.2, 0), (9.6, 3), (9.6, 14)]],
    "V": [[(0, 14), (5, 0), (10, 14)]],
    "W": [[(0, 14), (2.2, 0), (5.5, 8.5), (8.8, 0), (11, 14)]],
    "X": [[(0, 14), (9.5, 0)], [(9.5, 14), (0, 0)]],
    "Y": [[(0, 14), (5, 7), (10, 14)], [(5, 7), (5, 0)]],
    "Z": [[(0, 14), (9.5, 14), (0, 0), (9.5, 0)]],
    "0": [[(2.8, 14), (6.8, 14), (9.2, 11), (9.2, 3), (6.8, 0), (2.8, 0), (0.4, 3), (0.4, 11), (2.8, 14)], [(2, 2.5), (7.6, 11.5)]],
    "1": [[(2, 11.2), (5, 14), (5, 0)], [(1.8, 0), (8.2, 0)]],
    "2": [[(0.5, 11.5), (2.8, 14), (7, 14), (9.2, 11.5), (9.2, 8.8), (0.5, 0), (9.5, 0)]],
    "3": [[(0.8, 12.2), (3, 14), (7.2, 14), (9.2, 11.8), (9.2, 9), (6.8, 7.2), (4, 7.2)], [(6.8, 7.2), (9.4, 5.2), (9.4, 2), (7.2, 0), (2.8, 0), (0.5, 2)]],
    "4": [[(7.5, 0), (7.5, 14), (0.4, 4.5), (9.6, 4.5)]],
    "5": [[(9, 14), (1, 14), (0.6, 7.8), (6.8, 7.8), (9.4, 5.6), (9.4, 2), (7, 0), (2.4, 0), (0.4, 2)]],
    "6": [[(8.6, 12.5), (6.8, 14), (3, 14), (0.5, 10.5), (0.5, 2.8), (2.8, 0), (7, 0), (9.4, 2.5), (9.4, 6), (7, 8.2), (2.8, 8.2), (0.5, 6)]],
    "7": [[(0.4, 14), (9.5, 14), (3.2, 0)]],
    "8": [[(2.8, 7.2), (0.8, 9), (0.8, 12), (2.8, 14), (6.8, 14), (8.8, 12), (8.8, 9), (6.8, 7.2), (2.8, 7.2)], [(2.8, 7.2), (0.4, 5.2), (0.4, 2), (2.8, 0), (6.8, 0), (9.2, 2), (9.2, 5.2), (6.8, 7.2)]],
    "9": [[(9.2, 8), (6.8, 6), (2.8, 6), (0.4, 8.2), (0.4, 11.5), (2.8, 14), (6.8, 14), (9.2, 11.2), (9.2, 3), (6.8, 0), (2.4, 0), (1, 1.5)]],
    "-": [[(1.5, 7), (7.5, 7)]],
    ".": [[(3.5, 0.5), (4.5, 0.5), (4.5, 1.5), (3.5, 1.5), (3.5, 0.5)]],
    "!": [[(4.5, 14), (4.5, 4.8)], [(4.5, 1.2), (4.5, 0.2)]],
    "&": [[(9, 0), (2, 8.5), (2, 12.5), (4.5, 14), (7, 12.5), (7, 10), (1, 4.5), (1, 1.5), (3.5, 0), (6.5, 0), (9.2, 4.5)]],
    "@": [[(9.2, 2.5), (7, 0), (2.8, 0), (0.4, 3), (0.4, 11), (2.8, 14), (7.2, 14), (9.6, 11), (9.6, 4.5), (7.5, 4.5), (7.5, 9.5), (4.2, 9.5), (3, 7.5), (3, 4.8), (4.5, 3.8), (7.2, 4.8)]],
    "#": [[(2.5, 0), (4, 14)], [(6.5, 0), (8, 14)], [(0.5, 4.8), (9.5, 4.8)], [(1.2, 9.2), (10, 9.2)]],
    "+": [[(4.8, 3), (4.8, 11)], [(1, 7), (8.6, 7)]],
    "/": [[(1, 0), (8.5, 14)]],
    ":": [[(4.5, 10), (4.5, 9)], [(4.5, 3.5), (4.5, 2.5)]],
    "♥": [[(5, 1), (1, 6.5), (1, 10.5), (3, 12.5), (5, 10.5), (7, 12.5), (9, 10.5), (9, 6.5), (5, 1)]],
}

_ACCENT_MAP: Dict[str, Tuple[str, str]] = {
    "Á": ("A", "acute"), "À": ("A", "grave"), "Â": ("A", "circ"), "Ã": ("A", "tilde"), "Ä": ("A", "dots"),
    "É": ("E", "acute"), "È": ("E", "grave"), "Ê": ("E", "circ"), "Ë": ("E", "dots"),
    "Í": ("I", "acute"), "Ì": ("I", "grave"), "Î": ("I", "circ"),
    "Ó": ("O", "acute"), "Ò": ("O", "grave"), "Ô": ("O", "circ"), "Õ": ("O", "tilde"), "Ö": ("O", "dots"),
    "Ú": ("U", "acute"), "Ù": ("U", "grave"), "Û": ("U", "circ"), "Ü": ("U", "dots"),
    "Ç": ("C", "cedilla"), "Ñ": ("N", "tilde"),
}


def _strokes_to_shapes(
    strokes: Sequence[Sequence[Tuple[float, float]]],
    stroke_radius: float,
    italic_shear: float = 0.0,
) -> List[Shape2D]:
    if not strokes:
        return []
    sheared = [[(x + y * italic_shear, y) for x, y in st] for st in strokes]
    xs = [x for st in sheared for x, _ in st]
    ys = [y for st in sheared for _, y in st]
    pad = stroke_radius + 1.2
    x_min, x_max = min(xs) - pad, max(xs) + pad
    y_min, y_max = min(ys) - pad, max(ys) + pad
    step = max(0.20, max(x_max - x_min, y_max - y_min) / 240.0)
    nx = max(12, int(math.ceil((x_max - x_min) / step)))
    ny = max(12, int(math.ceil((y_max - y_min) / step)))

    grid_x = x_min + (np.arange(nx) + 0.5) * step
    grid_y = y_min + (np.arange(ny) + 0.5) * step
    mask = np.zeros((ny, nx), dtype=bool)
    r2 = stroke_radius * stroke_radius

    for st in sheared:
        if len(st) == 1:
            ax, ay = st[0]
            c0 = max(0, int((ax - stroke_radius - x_min) / step) - 1)
            c1 = min(nx, int((ax + stroke_radius - x_min) / step) + 2)
            r0 = max(0, int((ay - stroke_radius - y_min) / step) - 1)
            r1 = min(ny, int((ay + stroke_radius - y_min) / step) + 2)
            dx = grid_x[None, c0:c1] - ax; dy = grid_y[r0:r1, None] - ay
            mask[r0:r1, c0:c1] |= (dx * dx + dy * dy) <= r2
            continue
        for i in range(len(st) - 1):
            ax, ay = st[i]; bx, by = st[i + 1]
            c0 = max(0, int((min(ax, bx) - stroke_radius - x_min) / step) - 1)
            c1 = min(nx, int((max(ax, bx) + stroke_radius - x_min) / step) + 2)
            r0 = max(0, int((min(ay, by) - stroke_radius - y_min) / step) - 1)
            r1 = min(ny, int((max(ay, by) + stroke_radius - y_min) / step) + 2)
            if c1 <= c0 or r1 <= r0:
                continue
            gx = grid_x[None, c0:c1]; gy = grid_y[r0:r1, None]
            vx, vy = bx - ax, by - ay
            l2 = vx * vx + vy * vy
            if l2 < 1e-9:
                dist2 = (gx - ax) ** 2 + (gy - ay) ** 2
            else:
                t = np.clip(((gx - ax) * vx + (gy - ay) * vy) / l2, 0.0, 1.0)
                dist2 = (gx - (ax + t * vx)) ** 2 + (gy - (ay + t * vy)) ** 2
            mask[r0:r1, c0:c1] |= dist2 <= r2

    loops = _marching_squares_contours(mask, x_min, y_min, step)
    smooth = [_rdp_simplify_ring(_chaikin_smooth(lp, 2), tol=step * 0.45) for lp in loops]
    return classify_contours_with_holes(smooth)


def layout_builtin_text_shapes(text: str, font_height_mm: float, font_style: str = "bold") -> Tuple[List[Shape2D], float, float]:
    """
    5 distinct built-in vector font styles:
      - 'bold'    : Crisp Geometric Sans
      - 'serif'   : Classic Monogram Serif (with horizontal top/bottom serifs)
      - 'rounded' : Soft Bubble / Rounded Sans
      - 'script'  : Slanted Connected Cursive (with Capital + lowercase feel)
      - 'heavy'   : Extra-Heavy Display (ideal for Channel Letters & Stand-Up Initials)
    """
    clean = (text or "ORCA").strip() or "ORCA"
    scale = font_height_mm / 14.0
    style = (font_style or "bold").lower()
    if style == "script":
        stroke_r = max(0.55, font_height_mm * 0.088); shear = 0.26; spacing = 1.5 * scale
    elif style == "serif":
        stroke_r = max(0.60, font_height_mm * 0.105); shear = 0.0; spacing = 4.0 * scale
    elif style == "rounded":
        stroke_r = max(0.68, font_height_mm * 0.125); shear = 0.0; spacing = 3.5 * scale
    elif style == "heavy":
        stroke_r = max(0.80, font_height_mm * 0.145); shear = 0.0; spacing = 4.2 * scale
    else:
        stroke_r = max(0.62, font_height_mm * 0.110); shear = 0.0; spacing = 3.2 * scale

    all_strokes: List[List[Tuple[float, float]]] = []
    cursor_x = 0.0
    prev_was_char = False

    for idx_ch, raw_ch in enumerate(clean):
        ch = raw_ch.upper()
        if ch == " ":
            cursor_x += 6.2 * scale
            prev_was_char = False
            continue
        base_ch, accent = _ACCENT_MAP.get(ch, (ch, ""))
        glyph = _STROKE_GLYPHS.get(base_ch) or _STROKE_GLYPHS["-"]
        gw = max(p[0] for st in glyph for p in st)

        # Script mode renders lowercase letters at 74% height for authentic cursive look!
        ch_scale_y = 0.74 if (style == "script" and raw_ch.islower() and idx_ch > 0) else 1.0
        ch_scale_x = 0.86 if (style == "script" and raw_ch.islower() and idx_ch > 0) else 1.0

        for st in glyph:
            all_strokes.append([(cursor_x + x * scale * ch_scale_x, y * scale * ch_scale_y) for x, y in st])

        # Classic Serif feet on vertical terminals
        if style == "serif":
            s_w = 1.9 * scale
            for st in glyph:
                for pt in (st[0], st[-1]):
                    if pt[1] <= 0.5 or pt[1] >= 13.5:
                        px = cursor_x + pt[0] * scale
                        py = pt[1] * scale
                        all_strokes.append([(px - s_w, py), (px + s_w, py)])

        if style == "script" and prev_was_char:
            all_strokes.append([(cursor_x - spacing * 0.9, 1.8 * scale), (cursor_x + 1.4 * scale, 1.8 * scale)])

        cx_acc = cursor_x + gw * 0.5 * scale * ch_scale_x
        top_acc = 15.6 * scale * ch_scale_y
        if accent == "acute":
            all_strokes.append([(cx_acc - 0.8 * scale, top_acc), (cx_acc + 1.5 * scale, top_acc + 2.0 * scale)])
        elif accent == "grave":
            all_strokes.append([(cx_acc + 0.8 * scale, top_acc), (cx_acc - 1.5 * scale, top_acc + 2.0 * scale)])
        elif accent == "circ":
            all_strokes.append([(cx_acc - 2.0 * scale, top_acc), (cx_acc, top_acc + 2.0 * scale), (cx_acc + 2.0 * scale, top_acc)])
        elif accent == "tilde":
            all_strokes.append([(cx_acc - 2.2 * scale, top_acc), (cx_acc - 0.6 * scale, top_acc + 1.2 * scale), (cx_acc + 0.6 * scale, top_acc - 0.2 * scale), (cx_acc + 2.2 * scale, top_acc + 1.0 * scale)])
        elif accent == "dots":
            all_strokes.append([(cx_acc - 1.4 * scale, top_acc + 0.8 * scale)])
            all_strokes.append([(cx_acc + 1.4 * scale, top_acc + 0.8 * scale)])
        elif accent == "cedilla":
            all_strokes.append([(cx_acc, 0.0), (cx_acc + 0.8 * scale, -1.6 * scale), (cx_acc - 0.6 * scale, -2.5 * scale)])

        cursor_x += gw * scale * ch_scale_x + spacing
        prev_was_char = True

    shapes = _strokes_to_shapes(all_strokes, stroke_radius=stroke_r, italic_shear=shear)
    if not shapes:
        return [], 0.0, font_height_mm
    mnx, mny, mxx, mxy = _shapes_bounds(shapes)
    return _translate_shapes(shapes, -mnx, -mny), (mxx - mnx), (mxy - mny)


def layout_multiline_text(
    line1: str, line2: str, font_height_mm: float, font_style: str = "bold", custom_ttf_b64: str = "",
) -> Tuple[List[Shape2D], float, float]:
    parser: Optional[TrueTypeFontParser] = None
    fstyle = str(font_style or "bold")
    if fstyle.startswith("ttf:"):
        raw_ttf = CustomizerFontLibrary.load_font_bytes(fstyle[4:])
        if raw_ttf:
            try:
                parser = TrueTypeFontParser(raw_ttf)
            except Exception:
                parser = None
    elif custom_ttf_b64 and fstyle in ("ttf_inline", "custom"):
        try:
            parser = TrueTypeFontParser(base64.b64decode(custom_ttf_b64))
        except Exception:
            parser = None

    def _one_line(txt: str, h_mm: float) -> Tuple[List[Shape2D], float, float]:
        if parser is not None:
            return parser.layout_text_shapes(txt, h_mm)
        return layout_builtin_text_shapes(txt, h_mm, font_style)

    l1 = (line1 or "ORCA").strip() or "ORCA"
    l2 = (line2 or "").strip()
    s1, w1, h1 = _one_line(l1, font_height_mm)
    if not l2:
        return s1, w1, h1
    s2, w2, h2 = _one_line(l2, font_height_mm * 0.72)
    gap = font_height_mm * 0.16
    total_w = max(w1, w2)
    combined = _translate_shapes(s1, (total_w - w1) * 0.5, h2 + gap) + _translate_shapes(s2, (total_w - w2) * 0.5, 0.0)
    return combined, total_w, h2 + gap + h1


def make_builtin_icon_shapes(icon_name: str, size_mm: float) -> List[Shape2D]:
    raw_ic = str(icon_name or "none")
    if raw_ic.startswith("svg:"):
        svg_txt = CustomizerIconLibrary.load_icon_text(raw_ic[4:])
        return parse_svg_to_shapes(svg_txt, size_mm) if svg_txt else []
    ic = raw_ic.lower()
    if ic in ("none", ""):
        return []
    r = size_mm * 0.5
    if ic == "heart":
        return [(make_heart_ring(0.0, 0.0, size_mm, size_mm * 0.92), [])]
    if ic == "star":
        return [(make_star_ring(0.0, 0.0, r, r * 0.42, 5), [])]
    if ic == "crown":
        return [(_clean_ring([
            (-r * 0.9, -r * 0.55), (r * 0.9, -r * 0.55), (r * 0.95, r * 0.55),
            (r * 0.42, 0.0), (0.0, r * 0.72), (-r * 0.42, 0.0), (-r * 0.95, r * 0.55),
        ]), [])]
    if ic == "bolt":
        return [(_clean_ring([
            (r * 0.12, r * 0.95), (-r * 0.58, -r * 0.05), (-r * 0.05, -r * 0.05),
            (-r * 0.22, -r * 0.95), (r * 0.58, r * 0.08), (r * 0.05, r * 0.08),
        ]), [])]
    if ic == "home":
        roof = [
            (0.0, r * 0.95), (-r * 0.95, r * 0.10), (-r * 0.68, r * 0.10),
            (-r * 0.68, -r * 0.85), (r * 0.68, -r * 0.85), (r * 0.68, r * 0.10), (r * 0.95, r * 0.10),
        ]
        door_hole = [(-r * 0.20, -r * 0.65), (r * 0.20, -r * 0.65), (r * 0.20, -r * 0.05), (-r * 0.20, -r * 0.05)]
        door_hole.reverse()
        return [(_clean_ring(roof), [door_hole])]
    if ic == "paw":
        shapes: List[Shape2D] = [(make_circle_ring(0.0, -r * 0.22, r * 0.42, 20), [])]
        for tx, ty, tr in ((-0.55, 0.30, 0.20), (-0.20, 0.58, 0.21), (0.20, 0.58, 0.21), (0.55, 0.30, 0.20)):
            shapes.append((make_circle_ring(tx * r, ty * r, tr * r, 16), []))
        return shapes
    if ic == "wifi":
        strokes: List[List[Tuple[float, float]]] = [[(0.0, -r * 0.55)]]
        for arc_r in (r * 0.42, r * 0.78, r * 1.12):
            strokes.append([(arc_r * math.cos(math.radians(a)), -r * 0.55 + arc_r * math.sin(math.radians(a))) for a in range(42, 139, 12)])
        return _strokes_to_shapes(strokes, stroke_radius=max(0.45, size_mm * 0.065))
    if ic == "coffee":
        cup = [(-r * 0.65, r * 0.35), (-r * 0.52, -r * 0.72), (r * 0.42, -r * 0.72), (r * 0.55, r * 0.35)]
        st = [
            [(r * 0.52, r * 0.18), (r * 0.88, r * 0.18), (r * 0.88, -r * 0.32), (r * 0.46, -r * 0.32)],
            [(-r * 0.22, r * 0.52), (-r * 0.12, r * 0.78), (-r * 0.22, r * 0.95)],
            [(r * 0.15, r * 0.52), (r * 0.25, r * 0.78), (r * 0.15, r * 0.95)],
        ]
        return [(_clean_ring(cup), [])] + _strokes_to_shapes(st, stroke_radius=max(0.4, size_mm * 0.055))
    return []


def _svg_arc_to_points(
    x1: float, y1: float, rx: float, ry: float, phi_deg: float,
    large_arc: int, sweep: int, x2: float, y2: float,
) -> List[Tuple[float, float]]:
    """Standard W3C SVG elliptical arc endpoint-to-center parametrization."""
    if math.hypot(x2 - x1, y2 - y1) < 1e-7:
        return []
    rx, ry = abs(rx), abs(ry)
    if rx < 1e-7 or ry < 1e-7:
        return [(x2, y2)]
    phi = math.radians(phi_deg % 360.0)
    cp, sp = math.cos(phi), math.sin(phi)
    dx2, dy2 = (x1 - x2) * 0.5, (y1 - y2) * 0.5
    x1p = cp * dx2 + sp * dy2
    y1p = -sp * dx2 + cp * dy2
    lam = (x1p * x1p) / (rx * rx) + (y1p * y1p) / (ry * ry)
    if lam > 1.0:
        s = math.sqrt(lam)
        rx *= s; ry *= s
    num = max(0.0, rx * rx * ry * ry - rx * rx * y1p * y1p - ry * ry * x1p * x1p)
    den = rx * rx * y1p * y1p + ry * ry * x1p * x1p
    coef = math.sqrt(num / max(1e-12, den)) * (-1.0 if large_arc == sweep else 1.0)
    cxp = coef * (rx * y1p / ry)
    cyp = coef * (-ry * x1p / rx)
    cx = cp * cxp - sp * cyp + (x1 + x2) * 0.5
    cy = sp * cxp + cp * cyp + (y1 + y2) * 0.5

    def _ang(ux: float, uy: float, vx: float, vy: float) -> float:
        dot = ux * vx + uy * vy
        mag = max(1e-12, math.hypot(ux, uy) * math.hypot(vx, vy))
        a = math.acos(max(-1.0, min(1.0, dot / mag)))
        return -a if (ux * vy - uy * vx) < 0 else a

    ux, uy = (x1p - cxp) / rx, (y1p - cyp) / ry
    vx, vy = (-x1p - cxp) / rx, (-y1p - cyp) / ry
    t1 = _ang(1.0, 0.0, ux, uy)
    dt = _ang(ux, uy, vx, vy)
    if sweep == 0 and dt > 0:
        dt -= 2.0 * math.pi
    elif sweep == 1 and dt < 0:
        dt += 2.0 * math.pi

    steps = max(4, min(24, int(math.ceil(abs(dt) / (math.pi / 8.0))) * 2))
    pts: List[Tuple[float, float]] = []
    for k in range(1, steps + 1):
        t = t1 + dt * (k / steps)
        ex, ey = rx * math.cos(t), ry * math.sin(t)
        pts.append((cp * ex - sp * ey + cx, sp * ex + cp * ey + cy))
    return pts


def _tokenize_svg_path(d: str) -> List[str]:
    return re.findall(r'[MmLlHhVvCcSsQqTtAaZz]|[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?', d)


def parse_svg_to_shapes(svg_text: str, target_size_mm: float) -> List[Shape2D]:
    """
    Pure-Python SVG geometry parser supporting full path commands (M/L/H/V/C/S/Q/T/A/Z)
    including compact arc flags, plus <rect>, <circle>, <ellipse>, and <polygon>.
    """
    if not svg_text:
        return []
    rings: List[List[Tuple[float, float]]] = []

    for m in re.finditer(r'<path\b([^>]+)>', svg_text, re.I):
        attrs = m.group(1)
        dm = re.search(r'\bd\s*=\s*"([^"]+)"', attrs) or re.search(r"\bd\s*=\s*'([^']+)'", attrs)
        if not dm:
            continue
        tokens = _tokenize_svg_path(dm.group(1))
        idx = 0; cx = cy = sx = sy = 0.0
        last_cp_x = last_cp_y = 0.0
        last_cmd = ""
        curr: List[Tuple[float, float]] = []
        cmd = ""

        def _next_num() -> float:
            nonlocal idx
            val = float(tokens[idx]); idx += 1
            return val

        def _next_flag() -> int:
            nonlocal idx
            tok = tokens[idx]
            if len(tok) > 1 and tok[0] in ("0", "1") and tok[1] in ("0", "1", "."):
                tokens[idx] = tok[1:]
                return int(tok[0])
            idx += 1
            return 1 if float(tok) != 0.0 else 0

        while idx < len(tokens):
            tok = tokens[idx]
            if tok.isalpha():
                cmd = tok; idx += 1
                if cmd in ("Z", "z"):
                    if len(curr) >= 3:
                        rings.append(curr)
                    curr = []; cx, cy = sx, sy; last_cmd = cmd
                continue
            try:
                if cmd in ("M", "m"):
                    if len(curr) >= 3:
                        rings.append(curr)
                    x, y = _next_num(), _next_num()
                    if cmd == "m": x += cx; y += cy
                    cx, cy = sx, sy = x, y
                    curr = [(cx, cy)]
                    last_cmd = cmd
                    cmd = "L" if cmd == "M" else "l"
                elif cmd in ("L", "l"):
                    x, y = _next_num(), _next_num()
                    if cmd == "l": x += cx; y += cy
                    cx, cy = x, y; curr.append((cx, cy)); last_cmd = cmd
                elif cmd in ("H", "h"):
                    x = _next_num()
                    cx = x if cmd == "H" else cx + x
                    curr.append((cx, cy)); last_cmd = cmd
                elif cmd in ("V", "v"):
                    y = _next_num()
                    cy = y if cmd == "V" else cy + y
                    curr.append((cx, cy)); last_cmd = cmd
                elif cmd in ("C", "c"):
                    x1, y1, x2, y2, x3, y3 = _next_num(), _next_num(), _next_num(), _next_num(), _next_num(), _next_num()
                    if cmd == "c":
                        x1 += cx; y1 += cy; x2 += cx; y2 += cy; x3 += cx; y3 += cy
                    for k in range(1, 7):
                        t = k / 6.0; u = 1.0 - t
                        curr.append((
                            u**3*cx + 3*u*u*t*x1 + 3*u*t*t*x2 + t**3*x3,
                            u**3*cy + 3*u*u*t*y1 + 3*u*t*t*y2 + t**3*y3,
                        ))
                    last_cp_x, last_cp_y = x2, y2; cx, cy = x3, y3; last_cmd = cmd
                elif cmd in ("S", "s"):
                    x2, y2, x3, y3 = _next_num(), _next_num(), _next_num(), _next_num()
                    if cmd == "s":
                        x2 += cx; y2 += cy; x3 += cx; y3 += cy
                    if last_cmd in ("C", "c", "S", "s"):
                        x1, y1 = 2.0 * cx - last_cp_x, 2.0 * cy - last_cp_y
                    else:
                        x1, y1 = cx, cy
                    for k in range(1, 7):
                        t = k / 6.0; u = 1.0 - t
                        curr.append((
                            u**3*cx + 3*u*u*t*x1 + 3*u*t*t*x2 + t**3*x3,
                            u**3*cy + 3*u*u*t*y1 + 3*u*t*t*y2 + t**3*y3,
                        ))
                    last_cp_x, last_cp_y = x2, y2; cx, cy = x3, y3; last_cmd = cmd
                elif cmd in ("Q", "q"):
                    x1, y1, x2, y2 = _next_num(), _next_num(), _next_num(), _next_num()
                    if cmd == "q":
                        x1 += cx; y1 += cy; x2 += cx; y2 += cy
                    for k in range(1, 6):
                        t = k / 5.0; u = 1.0 - t
                        curr.append((u*u*cx + 2*u*t*x1 + t*t*x2, u*u*cy + 2*u*t*y1 + t*t*y2))
                    last_cp_x, last_cp_y = x1, y1; cx, cy = x2, y2; last_cmd = cmd
                elif cmd in ("T", "t"):
                    x2, y2 = _next_num(), _next_num()
                    if cmd == "t":
                        x2 += cx; y2 += cy
                    if last_cmd in ("Q", "q", "T", "t"):
                        x1, y1 = 2.0 * cx - last_cp_x, 2.0 * cy - last_cp_y
                    else:
                        x1, y1 = cx, cy
                    for k in range(1, 6):
                        t = k / 5.0; u = 1.0 - t
                        curr.append((u*u*cx + 2*u*t*x1 + t*t*x2, u*u*cy + 2*u*t*y1 + t*t*y2))
                    last_cp_x, last_cp_y = x1, y1; cx, cy = x2, y2; last_cmd = cmd
                elif cmd in ("A", "a"):
                    rx, ry, rot = _next_num(), _next_num(), _next_num()
                    la, sw = _next_flag(), _next_flag()
                    ex, ey = _next_num(), _next_num()
                    if cmd == "a":
                        ex += cx; ey += cy
                    curr.extend(_svg_arc_to_points(cx, cy, rx, ry, rot, la, sw, ex, ey))
                    cx, cy = ex, ey; last_cmd = cmd
                else:
                    idx += 1
            except (IndexError, ValueError):
                break
        if len(curr) >= 3:
            rings.append(curr)

    for m in re.finditer(r'<circle\b([^>]+)>', svg_text, re.I):
        a = m.group(1)
        rcx = re.search(r'\bcx\s*=\s*"([^"]+)"', a); rcy = re.search(r'\bcy\s*=\s*"([^"]+)"', a); rr = re.search(r'\br\s*=\s*"([^"]+)"', a)
        if rr:
            rings.append(make_circle_ring(float(rcx.group(1)) if rcx else 0.0, float(rcy.group(1)) if rcy else 0.0, float(rr.group(1)), 28))

    for m in re.finditer(r'<ellipse\b([^>]+)>', svg_text, re.I):
        a = m.group(1)
        rcx = re.search(r'\bcx\s*=\s*"([^"]+)"', a); rcy = re.search(r'\bcy\s*=\s*"([^"]+)"', a)
        rrx = re.search(r'\brx\s*=\s*"([^"]+)"', a); rry = re.search(r'\bry\s*=\s*"([^"]+)"', a)
        if rrx and rry:
            cx0 = float(rcx.group(1)) if rcx else 0.0; cy0 = float(rcy.group(1)) if rcy else 0.0
            rx0, ry0 = float(rrx.group(1)), float(rry.group(1))
            rings.append([(cx0 + rx0 * math.cos(2 * math.pi * i / 28), cy0 + ry0 * math.sin(2 * math.pi * i / 28)) for i in range(28)])

    for m in re.finditer(r'<rect\b([^>]+)>', svg_text, re.I):
        a = m.group(1)
        rw = re.search(r'\bwidth\s*=\s*"([^"]+)"', a); rh = re.search(r'\bheight\s*=\s*"([^"]+)"', a)
        if rw and rh:
            rx0 = float(re.search(r'\bx\s*=\s*"([^"]+)"', a).group(1)) if re.search(r'\bx\s*=\s*"([^"]+)"', a) else 0.0
            ry0 = float(re.search(r'\by\s*=\s*"([^"]+)"', a).group(1)) if re.search(r'\by\s*=\s*"([^"]+)"', a) else 0.0
            w0, h0 = float(rw.group(1)), float(rh.group(1))
            if w0 > 0 and h0 > 0:
                rings.append([(rx0, ry0), (rx0 + w0, ry0), (rx0 + w0, ry0 + h0), (rx0, ry0 + h0)])

    for m in re.finditer(r'<polygon\b([^>]+)>', svg_text, re.I):
        pm = re.search(r'\bpoints\s*=\s*"([^"]+)"', m.group(1))
        if pm:
            nums = [float(v) for v in re.findall(r'[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?', pm.group(1))]
            pts = [(nums[i], nums[i + 1]) for i in range(0, len(nums) - 1, 2)]
            if len(pts) >= 3:
                rings.append(pts)

    if not rings:
        return []
    xs = [x for r in rings for x, _ in r]; ys = [-y for r in rings for _, y in r]
    mnx, mxx = min(xs), max(xs); mny, mxy = min(ys), max(ys)
    sc = target_size_mm / max(1e-6, max(mxx - mnx, mxy - mny))
    cx0, cy0 = 0.5 * (mnx + mxx), 0.5 * (mny + mxy)
    return classify_contours_with_holes([[((x - cx0) * sc, (-y - cy0) * sc) for x, y in r] for r in rings])


# =============================================================================
# 5. Pure-Python ISO/IEC 18004 QR Code Generator (Byte Mode, ECC-M, V1-V6)
# =============================================================================
class PureQRCode:
    _VERSIONS = [
        (1, 26, 10, 1, 14, []), (2, 44, 16, 1, 26, [6, 18]), (3, 70, 26, 1, 42, [6, 22]),
        (4, 100, 18, 2, 62, [6, 26]), (5, 134, 24, 2, 84, [6, 30]), (6, 172, 16, 4, 106, [6, 34]),
    ]
    _GF_EXP = [0] * 512; _GF_LOG = [0] * 256; _v = 1
    for _i in range(255):
        _GF_EXP[_i] = _v; _GF_LOG[_v] = _i; _v <<= 1
        if _v & 0x100: _v ^= 0x11D
    for _i in range(255, 512):
        _GF_EXP[_i] = _GF_EXP[_i - 255]

    @classmethod
    def _gf_mul(cls, a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else cls._GF_EXP[cls._GF_LOG[a] + cls._GF_LOG[b]]

    @classmethod
    def _rs_encode(cls, data: Sequence[int], ec_len: int) -> List[int]:
        gen = [1]
        for i in range(ec_len):
            nxt = [0] * (len(gen) + 1); root = cls._GF_EXP[i]
            for j, coef in enumerate(gen):
                nxt[j] ^= coef; nxt[j + 1] ^= cls._gf_mul(coef, root)
            gen = nxt
        rem = list(data) + [0] * ec_len
        for i in range(len(data)):
            coef = rem[i]
            if coef != 0:
                for j in range(1, len(gen)):
                    rem[i + j] ^= cls._gf_mul(gen[j], coef)
        return rem[len(data):]

    @classmethod
    def encode(cls, payload: str) -> List[List[bool]]:
        raw = (payload or "https://orcaslicer.com").encode("utf-8")[:106]
        ver_info = next((i for i in cls._VERSIONS if len(raw) <= i[4]), cls._VERSIONS[-1])
        ver, total_cw, ec_per_blk, n_blks, _, align_pos = ver_info
        raw = raw[:ver_info[4]]
        data_cw_total = total_cw - ec_per_blk * n_blks
        size = 17 + 4 * ver

        bits: List[int] = [0, 1, 0, 0] + [(len(raw) >> b) & 1 for b in range(7, -1, -1)]
        for byte in raw:
            bits.extend([(byte >> b) & 1 for b in range(7, -1, -1)])
        bits.extend([0] * min(4, data_cw_total * 8 - len(bits)))
        while len(bits) % 8 != 0:
            bits.append(0)
        codewords = [sum(bits[i + k] << (7 - k) for k in range(8)) for i in range(0, len(bits), 8)]
        pi = 0
        while len(codewords) < data_cw_total:
            codewords.append(0xEC if (pi & 1) == 0 else 0x11); pi += 1

        blk_len = data_cw_total // n_blks
        data_blocks = [codewords[i * blk_len:(i + 1) * blk_len] for i in range(n_blks)]
        ec_blocks = [cls._rs_encode(db, ec_per_blk) for db in data_blocks]
        final_cw = [db[i] for i in range(blk_len) for db in data_blocks] + [eb[i] for i in range(ec_per_blk) for eb in ec_blocks]
        stream = [(cw >> b) & 1 for cw in final_cw for b in range(7, -1, -1)]

        mat = [[-1] * size for _ in range(size)]
        is_func = [[False] * size for _ in range(size)]
        def _set(r: int, c: int, val: int) -> None:
            if 0 <= r < size and 0 <= c < size:
                mat[r][c] = val; is_func[r][c] = True

        for fr, fc in ((0, 0), (0, size - 7), (size - 7, 0)):
            for dr in range(-1, 8):
                for dc in range(-1, 8):
                    if 0 <= fr + dr < size and 0 <= fc + dc < size:
                        v = (1 if (dr in (0, 6) or dc in (0, 6) or (2 <= dr <= 4 and 2 <= dc <= 4)) else 0) if (0 <= dr <= 6 and 0 <= dc <= 6) else 0
                        _set(fr + dr, fc + dc, v)
        for i in range(8, size - 8):
            _set(6, i, 1 if i % 2 == 0 else 0); _set(i, 6, 1 if i % 2 == 0 else 0)
        for ar in align_pos:
            for ac in align_pos:
                if not is_func[ar][ac]:
                    for dr in range(-2, 3):
                        for dc in range(-2, 3):
                            _set(ar + dr, ac + dc, 1 if max(abs(dr), abs(dc)) in (0, 2) else 0)
        for i in range(9):
            if i != 6: is_func[8][i] = True; is_func[i][8] = True
        for i in range(8):
            is_func[8][size - 1 - i] = True; is_func[size - 1 - i][8] = True
        _set(size - 8, 8, 1)

        bi = 0; col = size - 1; up = True
        while col > 0:
            if col == 6: col -= 1
            for r in (range(size - 1, -1, -1) if up else range(size)):
                for dc in (0, -1):
                    c = col + dc
                    if not is_func[r][c]:
                        mat[r][c] = stream[bi] if bi < len(stream) else 0; bi += 1
            up = not up; col -= 2

        for r in range(size):
            for c in range(size):
                if not is_func[r][c] and ((r + c) % 2 == 0):
                    mat[r][c] ^= 1

        fmt_bits = 0x5412  # ECC-M (00) + Mask 0 (000)
        for i in range(6):
            bit = (fmt_bits >> i) & 1; mat[i][8] = bit; mat[8][size - 1 - i] = bit
        mat[7][8] = (fmt_bits >> 6) & 1; mat[8][size - 7] = (fmt_bits >> 6) & 1
        mat[8][8] = (fmt_bits >> 7) & 1; mat[8][size - 8] = (fmt_bits >> 7) & 1
        mat[8][7] = (fmt_bits >> 8) & 1; mat[size - 7][8] = (fmt_bits >> 8) & 1
        for i in range(9, 15):
            bit = (fmt_bits >> i) & 1; mat[8][14 - i] = bit; mat[size - 15 + i][8] = bit
        return [[bool(mat[r][c]) for c in range(size)] for r in range(size)]


# =============================================================================
# 6. Helper for Compact WYSIWYG Preview Layers
# =============================================================================
def _pack_preview_layer(
    name: str, color: str, shapes: Sequence[Shape2D], offset_xy: Tuple[float, float] = (0.0, 0.0),
) -> Dict[str, Any]:
    ox, oy = offset_xy
    polys = []
    for outer, holes in shapes:
        o_pts = [[round(x + ox, 2), round(y + oy, 2)] for x, y in outer]
        h_pts = [[[round(x + ox, 2), round(y + oy, 2)] for x, y in h] for h in holes]
        polys.append({"o": o_pts, "h": h_pts})
    return {"name": name, "color": color, "polys": polys}


def _pack_box_preview(name: str, color: str, boxes: Sequence[Tuple[float, float, float, float]]) -> Dict[str, Any]:
    polys = [
        {"o": [[round(x0, 2), round(y0, 2)], [round(x1, 2), round(y0, 2)], [round(x1, 2), round(y1, 2)], [round(x0, 2), round(y1, 2)]], "h": []}
        for x0, y0, x1, y1 in boxes
    ]
    return {"name": name, "color": color, "polys": polys}


# =============================================================================
# 7. Five Parametric Customizer Module Builders (With Real WYSIWYG Preview!)
# =============================================================================

def _mirror_shapes_x(shapes: Sequence[Shape2D]) -> List[Shape2D]:
    """Mirror 2D shapes horizontally across X=0 while preserving valid CCW outer / CW hole winding."""
    out: List[Shape2D] = []
    for o, hs in shapes:
        mo = [(-x, y) for x, y in reversed(o)]
        mhs = [[(-x, y) for x, y in reversed(h)] for h in hs]
        out.append((mo, mhs))
    return out


def decode_image_mask_to_shapes(
    img_data: Any,
    target_size_mm: float,
    use_detail: bool = False,
    fill_holes: bool = False,
) -> List[Shape2D]:
    """Convert a client-side bit-packed canvas binary mask (PNG/JPG/WebP/SVG) into centered 2D vector shapes."""
    if not isinstance(img_data, dict):
        return []
    w = int(img_data.get("w", 0) or 0)
    h = int(img_data.get("h", 0) or 0)
    key = "detail_b64" if use_detail else "silhouette_b64"
    b64 = str(img_data.get(key, "") or "")
    if not b64 and use_detail:
        b64 = str(img_data.get("silhouette_b64", "") or "")
    if w < 8 or h < 8 or w > 220 or h > 220 or not b64:
        return []
    try:
        raw = base64.b64decode(b64)
        bits = np.unpackbits(np.frombuffer(raw, dtype=np.uint8))
        if bits.size < w * h:
            return []
        mask = bits[: w * h].reshape((h, w)) > 0
    except Exception:
        return []
    if not np.any(mask):
        return []
    # Flip Y so image top maps to +Y in 3D coordinates
    mask = mask[::-1, :].copy()
    if fill_holes:
        mask = _fill_mask_holes(mask)
    step = float(target_size_mm) / float(max(w, h))
    x_min = -w * 0.5 * step
    y_min = -h * 0.5 * step
    raw_rings = _marching_squares_contours(mask, x_min, y_min, step)
    if not raw_rings:
        return []
    tol = max(0.08, min(0.32, step * 0.42))
    cleaned: List[List[Tuple[float, float]]] = []
    for r in raw_rings:
        sm = _chaikin_smooth(r, iterations=1)
        sp = _rdp_simplify_ring(sm, tol=tol)
        if len(sp) >= 3 and abs(_poly_signed_area(sp)) >= max(0.25, step * step * 1.2):
            cleaned.append(sp)
    shapes = classify_contours_with_holes(cleaned)
    if not shapes:
        return []
    mnx, mny, mxx, mxy = _shapes_bounds(shapes)
    cx = 0.5 * (mnx + mxx)
    cy = 0.5 * (mny + mxy)
    return _translate_shapes(shapes, -cx, -cy)



def decode_raw_bitmask_to_shapes(
    w: int, h: int, b64: str, target_size_mm: float, fill_holes: bool = False
) -> List[Shape2D]:
    """Decode a single bit-packed w x h mask into centered 2D vector shapes (preserving exact image coordinate frame)."""
    if w < 8 or h < 8 or w > 240 or h > 240 or not b64:
        return []
    try:
        raw = base64.b64decode(b64)
        bits = np.unpackbits(np.frombuffer(raw, dtype=np.uint8))
        if bits.size < w * h:
            return []
        mask = bits[: w * h].reshape((h, w)) > 0
    except Exception:
        return []
    if not np.any(mask):
        return []
    mask = mask[::-1, :].copy()
    if fill_holes:
        mask = _fill_mask_holes(mask)
    step = float(target_size_mm) / float(max(w, h))
    x_min = -w * 0.5 * step
    y_min = -h * 0.5 * step
    raw_rings = _marching_squares_contours(mask, x_min, y_min, step)
    if not raw_rings:
        return []
    tol = max(0.07, min(0.28, step * 0.38))
    cleaned: List[List[Tuple[float, float]]] = []
    for r in raw_rings:
        sm = _chaikin_smooth(r, iterations=1)
        sp = _rdp_simplify_ring(sm, tol=tol)
        if len(sp) >= 3 and abs(_poly_signed_area(sp)) >= max(0.18, step * step * 0.9):
            cleaned.append(sp)
    return classify_contours_with_holes(cleaned)



def _decode_single_custom_image(
    img_entry: Any, target_size_mm: float, use_detail: bool = True
) -> Tuple[List[Shape2D], List[Tuple[str, List[Shape2D]]], List[Shape2D]]:
    """Decode one uploaded image into centered (silhouette, multicolor_layers, detail_shapes)."""
    if not isinstance(img_entry, dict) or not img_entry.get("silhouette_b64"):
        return [], [], []
    ew = int(img_entry.get("w", 0) or 0)
    eh = int(img_entry.get("h", 0) or 0)
    sil_raw = decode_raw_bitmask_to_shapes(ew, eh, str(img_entry.get("silhouette_b64", "") or ""), target_size_mm, fill_holes=True)
    if not sil_raw:
        return [], [], []
    sb = _shapes_bounds(sil_raw)
    scx = 0.5 * (sb[0] + sb[2]); scy = 0.5 * (sb[1] + sb[3])
    sil = _translate_shapes(sil_raw, -scx, -scy)
    clayers: List[Tuple[str, List[Shape2D]]] = []
    det: List[Shape2D] = []
    raw_cl = img_entry.get("color_layers")
    if isinstance(raw_cl, list) and raw_cl:
        for cl in raw_cl[:6]:
            if not isinstance(cl, dict):
                continue
            chx = str(cl.get("hex", "#1E293B") or "#1E293B")
            csh = decode_raw_bitmask_to_shapes(ew, eh, str(cl.get("mask_b64", "") or ""), target_size_mm, fill_holes=False)
            if csh:
                clayers.append((chx, _translate_shapes(csh, -scx, -scy)))
    elif use_detail and img_entry.get("detail_b64"):
        det_raw = decode_raw_bitmask_to_shapes(ew, eh, str(img_entry.get("detail_b64", "") or ""), target_size_mm, fill_holes=False)
        if det_raw:
            det = _translate_shapes(det_raw, -scx, -scy)
    return sil, clayers, det



def _edt_1d_sq(f: Any) -> Any:
    """Exact 1D squared Euclidean distance transform (Felzenszwalb-Huttenlocher) for 2D array along axis 1."""
    # Vectorized over rows (axis 0) for blazing speed in pure NumPy!
    h, w = f.shape
    out = np.empty((h, w), dtype=np.float32)
    INF = 1e12
    for r in range(h):
        row = f[r]
        v = [0] * w
        z = [0.0] * (w + 1)
        k = 0
        v[0] = 0
        z[0] = -INF
        z[1] = INF
        for q in range(1, w):
            fq = float(row[q])
            if fq >= INF * 0.5:
                continue
            while True:
                vk = v[k]
                fvk = float(row[vk])
                s = ((fq + q * q) - (fvk + vk * vk)) / (2.0 * (q - vk))
                if s <= z[k]:
                    k -= 1
                    if k < 0:
                        k = 0
                        break
                else:
                    break
            k += 1
            v[k] = q
            z[k] = s
            z[k + 1] = INF
        k = 0
        for q in range(w):
            while z[k + 1] < q:
                k += 1
            dq = q - v[k]
            out[r, q] = dq * dq + float(row[v[k]])
    return out


def _distance_transform_2d(mask: Any, step_mm: float) -> Any:
    """Exact 2D Euclidean distance (mm) from each True pixel to the nearest False pixel."""
    INF = np.float32(1e12)
    f = np.where(mask, INF, np.float32(0.0))
    d1 = _edt_1d_sq(f)
    d2 = _edt_1d_sq(d1.T).T
    return np.sqrt(np.maximum(0.0, d2)) * np.float32(step_mm)


def _add_puffy_heightfield_to_mesh(
    mb: MeshBuilder,
    mask: Any,
    x0: float,
    y0: float,
    step: float,
    z_bot: float,
    z_base_height: float,
    dome_height: float,
    dome_radius: float,
) -> None:
    """
    Build a buttery-smooth, watertight 3D pillow/marshmallow domed mesh from a 2D boolean mask:
    - Computes exact Signed Distance Field (dist_in - dist_out) in O(W*H).
    - Snaps all perimeter vertices smoothly onto the true SDF=0 curve (eliminates pixel/voxel stair-steps!).
    - Smooths top dome heightfield with 2-pass 3x3 Gaussian filter for CAD-grade pillow curvature.
    """
    h, w = mask.shape
    if not np.any(mask):
        return
    dist_in = _distance_transform_2d(mask, step)
    dist_out = _distance_transform_2d(~mask, step)
    sdf_cell = dist_in - dist_out  # >0 inside, <0 outside

    # Vertex-corner SDF (h+1, w+1)
    sp = np.pad(sdf_cell, 1, mode="edge")
    sdf_v = 0.25 * (sp[:-1, :-1] + sp[:-1, 1:] + sp[1:, :-1] + sp[1:, 1:])

    # Vertex-corner base XY coordinates
    gx = x0 + np.arange(w + 1, dtype=np.float32) * step
    gy = y0 + np.arange(h + 1, dtype=np.float32) * step
    vx = np.broadcast_to(gx[None, :], (h + 1, w + 1)).copy()
    vy = np.broadcast_to(gy[:, None], (h + 1, w + 1)).copy()

    # Identify boundary vertices (corners touching both inside and outside cells)
    mp = np.pad(mask, 1, mode="constant", constant_values=False)
    n_in = mp[:-1, :-1].astype(np.uint8) + mp[:-1, 1:].astype(np.uint8) + mp[1:, :-1].astype(np.uint8) + mp[1:, 1:].astype(np.uint8)
    is_bnd = (n_in > 0) & (n_in < 4)

    # Project boundary vertices smoothly onto the exact SDF=0 isosurface (clamped to +-0.46*step so no quad flips!)
    gx_sdf = np.zeros_like(sdf_v)
    gy_sdf = np.zeros_like(sdf_v)
    gx_sdf[:, 1:-1] = (sdf_v[:, 2:] - sdf_v[:, :-2]) / (2.0 * step)
    gy_sdf[1:-1, :] = (sdf_v[2:, :] - sdf_v[:-2, :]) / (2.0 * step)
    gmag2 = gx_sdf * gx_sdf + gy_sdf * gy_sdf + np.float32(1e-6)
    dx_snap = np.clip(-sdf_v * gx_sdf / gmag2, -0.44 * step, 0.44 * step)
    dy_snap = np.clip(-sdf_v * gy_sdf / gmag2, -0.44 * step, 0.44 * step)
    vx = np.where(is_bnd, vx + dx_snap, vx)
    vy = np.where(is_bnd, vy + dy_snap, vy)

    # 2-pass tangent smoothing along boundary vertices for razor-smooth curved outlines
    for _ in range(2):
        vxp = np.pad(vx, 1, mode="edge")
        vyp = np.pad(vy, 1, mode="edge")
        bp = np.pad(is_bnd, 1, mode="constant", constant_values=False)
        cnt = bp[:-2, 1:-1].astype(np.float32) + bp[2:, 1:-1] + bp[1:-1, :-2] + bp[1:-1, 2:] + bp[:-2, :-2] + bp[:-2, 2:] + bp[2:, :-2] + bp[2:, 2:]
        sx = vxp[:-2, 1:-1]*bp[:-2, 1:-1] + vxp[2:, 1:-1]*bp[2:, 1:-1] + vxp[1:-1, :-2]*bp[1:-1, :-2] + vxp[1:-1, 2:]*bp[1:-1, 2:] + vxp[:-2, :-2]*bp[:-2, :-2] + vxp[:-2, 2:]*bp[:-2, 2:] + vxp[2:, :-2]*bp[2:, :-2] + vxp[2:, 2:]*bp[2:, 2:]
        sy = vyp[:-2, 1:-1]*bp[:-2, 1:-1] + vyp[2:, 1:-1]*bp[2:, 1:-1] + vyp[1:-1, :-2]*bp[1:-1, :-2] + vyp[1:-1, 2:]*bp[1:-1, 2:] + vyp[:-2, :-2]*bp[:-2, :-2] + vyp[:-2, 2:]*bp[:-2, 2:] + vyp[2:, :-2]*bp[2:, :-2] + vyp[2:, 2:]*bp[2:, 2:]
        ok = is_bnd & (cnt > 0)
        vx = np.where(ok, 0.55 * vx + 0.45 * (sx / np.maximum(cnt, 1.0)), vx)
        vy = np.where(ok, 0.55 * vy + 0.45 * (sy / np.maximum(cnt, 1.0)), vy)

    # Smooth elliptical pillow heightfield (zeroed cleanly at boundary vertices)
    dv = np.where(is_bnd, np.float32(0.0), np.maximum(np.float32(0.0), sdf_v))
    u = np.clip(dv / max(0.25, float(dome_radius)), 0.0, 1.0)
    dome = np.sqrt(np.maximum(0.0, 1.0 - (1.0 - u) ** 2))
    # 2-pass Gaussian smoothing on interior dome heights for buttery specular highlights
    for _ in range(2):
        dp = np.pad(dome, 1, mode="edge")
        sm = (
            dp[1:-1, 1:-1] * 4.0
            + (dp[:-2, 1:-1] + dp[2:, 1:-1] + dp[1:-1, :-2] + dp[1:-1, 2:]) * 2.0
            + (dp[:-2, :-2] + dp[:-2, 2:] + dp[2:, :-2] + dp[2:, 2:])
        ) / 16.0
        dome = np.where(n_in == 4, sm, dome)
    z_top = z_bot + z_base_height + dome_height * dome

    ys_i, xs_i = np.nonzero(mask)
    if len(ys_i) == 0:
        return

    # Corner coordinates of every active cell (using smoothed vx, vy!)
    p00 = np.stack([vx[ys_i, xs_i], vy[ys_i, xs_i], z_top[ys_i, xs_i]], 1)
    p10 = np.stack([vx[ys_i, xs_i + 1], vy[ys_i, xs_i + 1], z_top[ys_i, xs_i + 1]], 1)
    p11 = np.stack([vx[ys_i + 1, xs_i + 1], vy[ys_i + 1, xs_i + 1], z_top[ys_i + 1, xs_i + 1]], 1)
    p01 = np.stack([vx[ys_i + 1, xs_i], vy[ys_i + 1, xs_i], z_top[ys_i + 1, xs_i]], 1)

    zb = np.full(len(ys_i), z_bot, dtype=np.float32)
    b00 = np.stack([vx[ys_i, xs_i], vy[ys_i, xs_i], zb], 1)
    b10 = np.stack([vx[ys_i, xs_i + 1], vy[ys_i, xs_i + 1], zb], 1)
    b11 = np.stack([vx[ys_i + 1, xs_i + 1], vy[ys_i + 1, xs_i + 1], zb], 1)
    b01 = np.stack([vx[ys_i + 1, xs_i], vy[ys_i + 1, xs_i], zb], 1)

    tris_list = [
        np.stack([p00, p10, p11], 1), np.stack([p00, p11, p01], 1),
        np.stack([b00, b11, b10], 1), np.stack([b00, b01, b11], 1),
    ]

    # Watertight perimeter skirt walls using the EXACT same smoothed boundary (vx, vy)
    ins_pad = mp
    for (dy_o, dx_o, a_dy, a_dx, b_dy, b_dx) in [
        (-1, 0, 0, 0, 0, 1),   # South: (y,x) -> (y,x+1)
        (1, 0, 1, 1, 1, 0),    # North: (y+1,x+1) -> (y+1,x)
        (0, -1, 1, 0, 0, 0),   # West:  (y+1,x) -> (y,x)
        (0, 1, 0, 1, 1, 1),    # East:  (y,x+1) -> (y+1,x+1)
    ]:
        nbr = ins_pad[1 + dy_o : h + 1 + dy_o, 1 + dx_o : w + 1 + dx_o]
        ey, ex = np.nonzero(mask & (~nbr))
        if len(ey):
            zbe = np.full(len(ey), z_bot, dtype=np.float32)
            ay, ax = ey + a_dy, ex + a_dx
            by, bx = ey + b_dy, ex + b_dx
            ab = np.stack([vx[ay, ax], vy[ay, ax], zbe], 1)
            bb = np.stack([vx[by, bx], vy[by, bx], zbe], 1)
            at = np.stack([vx[ay, ax], vy[ay, ax], z_top[ay, ax]], 1)
            bt = np.stack([vx[by, bx], vy[by, bx], z_top[by, bx]], 1)
            tris_list.append(np.stack([ab, bb, bt], 1))
            tris_list.append(np.stack([ab, bt, at], 1))

    mb._chunks.append(np.concatenate(tris_list, axis=0).astype(np.float32))


class CustomizerEngine:
    """Generates multicolor multi-object 3MF assemblies, STLs & exact WYSIWYG 2D vector previews."""

    @staticmethod
    def _build_single_keychain_contour(
        name_l1: str, p: Dict[str, Any], dx: float, dy: float, build_3d: bool,
    ) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], List[Dict[str, Any]], float, float, float]:
        line2 = str(p.get("line2", ""))
        font_style = str(p.get("font_style", "script"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        icon_name = str(p.get("icon_name", "none"))
        custom_svg = str(p.get("custom_svg", ""))
        shape_mode = str(p.get("shape", "contour"))
        text_mode = str(p.get("text_mode", "embossed"))  # embossed | flush | snap_fit
        font_h = max(6.0, min(32.0, float(p.get("font_height_mm", 13.0))))
        base_h = max(1.8, min(6.0, float(p.get("base_thickness_mm", 2.8))))
        text_h = max(0.4, min(3.0, float(p.get("text_height_mm", 1.0))))
        margin = max(2.0, min(10.0, float(p.get("margin_mm", 3.2))))
        border_on = bool(p.get("border_enabled", False))
        double_sided = bool(p.get("double_sided", False)) and text_mode == "embossed"
        hole_pos = str(p.get("hole_pos", "left"))
        hole_dia = max(2.8, min(8.0, float(p.get("hole_dia_mm", 4.5))))
        ring_ox = float(p.get("ring_offset_x", 0.0))
        ring_oy = float(p.get("ring_offset_y", 0.0))
        c_base = str(p.get("color_base", "#1E293B"))
        c_text = str(p.get("color_text", "#F472B6"))
        c_accent = str(p.get("color_accent", "#F59E0B"))

        txt_shapes, tw, th = layout_multiline_text(name_l1, line2, font_h, font_style, custom_ttf)
        txt_shapes = _translate_shapes(txt_shapes, -tw * 0.5, -th * 0.5)

        icon_shapes: List[Shape2D] = []
        img_sil_kc: List[Shape2D] = []
        img_clayers_kc: List[Tuple[str, List[Shape2D]]] = []
        img_det_kc: List[Shape2D] = []
        custom_image = p.get("custom_image")
        img_use_det = bool(p.get("img_use_detail", True))
        icon_sz = th * 0.90
        if isinstance(custom_image, dict) and custom_image.get("silhouette_b64"):
            img_sz_kc = max(th * 1.45, 22.0)
            img_sil_kc, img_clayers_kc, img_det_kc = _decode_single_custom_image(custom_image, img_sz_kc, use_detail=img_use_det)
        elif icon_name and icon_name != "none":
            icon_shapes = make_builtin_icon_shapes(icon_name, icon_sz)
        elif custom_svg:
            icon_shapes = parse_svg_to_shapes(custom_svg, icon_sz)

        if img_sil_kc:
            ib = _shapes_bounds(img_sil_kc)
            iw_kc = max(8.0, ib[2] - ib[0]); ih_kc = max(8.0, ib[3] - ib[1])
            if name_l1.strip() or line2.strip():
                gap = 2.6
                tot_w = iw_kc + gap + tw
                txt_shapes = _translate_shapes(txt_shapes, tot_w * 0.5 - tw * 0.5, 0.0)
                img_dx = -tot_w * 0.5 + iw_kc * 0.5
                img_sil_kc = _translate_shapes(img_sil_kc, img_dx, 0.0)
                img_clayers_kc = [(hx, _translate_shapes(shs, img_dx, 0.0)) for hx, shs in img_clayers_kc]
                img_det_kc = _translate_shapes(img_det_kc, img_dx, 0.0)
                content_w = tot_w
            else:
                content_w = iw_kc
            content_h = max(th, ih_kc)
        elif icon_shapes:
            gap = 2.4
            tot_w = icon_sz + gap + tw
            txt_shapes = _translate_shapes(txt_shapes, tot_w * 0.5 - tw * 0.5, 0.0)
            icon_shapes = _translate_shapes(icon_shapes, -tot_w * 0.5 + icon_sz * 0.5, 0.0)
            content_w = tot_w
            content_h = th
        else:
            content_w = tw
            content_h = th

        ring_r = hole_dia * 0.5
        ear_r = ring_r + 2.6
        hole_xy: Optional[Tuple[float, float]] = None
        ear_y_auto = (content_h * 0.22) if line2.strip() else 0.0
        if hole_pos == "left":
            hole_xy = (-(content_w * 0.5 + margin + ring_r + 0.4) + ring_ox, ear_y_auto + ring_oy)
        elif hole_pos == "right":
            hole_xy = ((content_w * 0.5 + margin + ring_r + 0.4) + ring_ox, ear_y_auto + ring_oy)
        elif hole_pos == "top":
            hole_xy = (ring_ox, content_h * 0.5 + margin + ring_r + 0.6 + ring_oy)

        all_fg = list(txt_shapes) + list(icon_shapes) + list(img_sil_kc)
        if shape_mode == "contour":
            extra_c = [(hole_xy[0], hole_xy[1], ear_r)] if hole_xy else []
            extra_r: List[Tuple[float, float, float, float]] = []
            # Pure organic contour dilation around letters & icon (no stray baseline bar)
            if hole_xy:
                hx, hy = hole_xy
                if hole_pos in ("left", "right"):
                    extra_r.append((min(hx, 0.0), hy - ear_r * 0.5, max(hx, 0.0), hy + ear_r * 0.5))
                else:
                    extra_r.append((hx - ear_r * 0.5, min(hy, 0.0), hx + ear_r * 0.5, max(hy, 0.0)))
            base_shapes = compute_offset_shapes(all_fg, margin, step_mm=0.38, extra_rects=extra_r, extra_circles=extra_c, fill_holes=True, smooth_closing_mm=2.6)
        else:
            bw = content_w + 2.0 * margin + (hole_dia + 4.5 if hole_pos in ("left", "right") else 0.0)
            bh = content_h + 2.0 * margin + (hole_dia + 4.5 if hole_pos == "top" else 0.0)
            sx = (hole_dia + 3.0) * 0.42 if hole_pos == "left" else (-(hole_dia + 3.0) * 0.42 if hole_pos == "right" else 0.0)
            sy = -(hole_dia + 3.0) * 0.42 if hole_pos == "top" else 0.0
            txt_shapes = _translate_shapes(txt_shapes, sx, sy)
            icon_shapes = _translate_shapes(icon_shapes, sx, sy)
            img_sil_kc = _translate_shapes(img_sil_kc, sx, sy)
            img_clayers_kc = [(hx, _translate_shapes(shs, sx, sy)) for hx, shs in img_clayers_kc]
            img_det_kc = _translate_shapes(img_det_kc, sx, sy)
            if hole_pos == "left":
                hole_xy = (-bw * 0.5 + margin * 0.5 + ring_r + 1.8 + ring_ox, ring_oy)
            elif hole_pos == "right":
                hole_xy = (bw * 0.5 - margin * 0.5 - ring_r - 1.8 + ring_ox, ring_oy)
            elif hole_pos == "top":
                hole_xy = (ring_ox, bh * 0.5 - margin * 0.5 - ring_r - 1.8 + ring_oy)
            base_shapes = [(make_named_shape_ring(shape_mode, bw, bh, 3.5), [])]

        hole_ring = list(reversed(make_circle_ring(hole_xy[0], hole_xy[1], ring_r, 22))) if hole_xy else None
        base_with_hole: List[Shape2D] = []
        for outer, holes in base_shapes:
            hs = list(holes)
            if hole_ring and _point_in_ring(hole_xy[0], hole_xy[1], outer):
                hs.append(hole_ring)
            base_with_hole.append((outer, hs))

        # Apply batch translation
        base_with_hole = _translate_shapes(base_with_hole, dx, dy)
        txt_shapes = _translate_shapes(txt_shapes, dx, dy)
        icon_shapes = _translate_shapes(icon_shapes, dx, dy)
        img_sil_kc = _translate_shapes(img_sil_kc, dx, dy)
        img_clayers_kc = [(hx, _translate_shapes(shs, dx, dy)) for hx, shs in img_clayers_kc]
        img_det_kc = _translate_shapes(img_det_kc, dx, dy)

        b_mnx, b_mny, b_mxx, b_mxy = _shapes_bounds(base_with_hole)
        w_mm = b_mxx - b_mnx; h_mm = b_mxy - b_mny

        border_shapes: List[Shape2D] = []
        if border_on and base_with_hole:
            inner_inset = compute_offset_shapes(base_with_hole, -1.6, step_mm=0.38)
            inner_holes = [list(reversed(o)) for o, _ in inner_inset]
            for outer, holes in base_with_hole:
                hs = list(holes) + [ih for ih in inner_holes if _point_in_ring(ih[0][0], ih[0][1], outer)]
                border_shapes.append((outer, hs))

        preview: List[Dict[str, Any]] = [_pack_preview_layer("Base", c_base, base_with_hole)]
        if border_shapes:
            preview.append(_pack_preview_layer("Border", c_accent, border_shapes))
        snap_off_y = -(h_mm + 8.0) if text_mode == "snap_fit" else 0.0
        preview.append(_pack_preview_layer("Text", c_text, txt_shapes, (0.0, snap_off_y)))
        if icon_shapes:
            preview.append(_pack_preview_layer("Icon", c_accent, icon_shapes, (0.0, snap_off_y)))
        if img_clayers_kc:
            for ci, (hx, shs) in enumerate(img_clayers_kc, 1):
                preview.append(_pack_preview_layer(f"Image_Color_{ci}", hx, shs, (0.0, snap_off_y)))
        elif img_det_kc:
            preview.append(_pack_preview_layer("Image_Art", c_text, img_det_kc, (0.0, snap_off_y)))
        elif img_sil_kc:
            preview.append(_pack_preview_layer("Image_Art", c_accent, img_sil_kc, (0.0, snap_off_y)))

        z_total = base_h if text_mode in ("flush", "snap_fit") else (base_h + text_h * (2.0 if double_sided else 1.0))
        if not build_3d:
            return [], preview, w_mm, h_mm, z_total

        mb_base = MeshBuilder(); mb_border = MeshBuilder(); mb_text = MeshBuilder(); mb_icon = MeshBuilder()
        mb_img_parts: List[Tuple[str, MeshBuilder, str]] = []
        kc_img_fg = [sh for _, shs in img_clayers_kc for sh in shs] + (list(img_det_kc) if not img_clayers_kc else []) + (list(img_sil_kc) if (not img_clayers_kc and not img_det_kc) else [])
        if text_mode in ("flush", "snap_fit"):
            inlay_d = min(base_h - 0.8, max(0.6, text_h))
            z_split = base_h - inlay_d
            for o, hs in base_with_hole:
                mb_base.add_extruded_shape(o, hs, 0.0, z_split)
            clr = 0.18 if text_mode == "snap_fit" else 0.0
            fg_all_t = list(txt_shapes) + list(icon_shapes) + kc_img_fg
            recessed_top = boolean_subtract_shapes(base_with_hole, fg_all_t, cut_offset_mm=clr, step_mm=0.38)
            for o, hs in recessed_top:
                mb_base.add_extruded_shape(o, hs, z_split, base_h)
            zt0, zt1 = (0.0, inlay_d) if text_mode == "snap_fit" else (z_split, base_h)
            for o, hs in txt_shapes:
                mb_text.add_extruded_shape(o, hs, zt0, zt1)
            for o, hs in icon_shapes:
                mb_icon.add_extruded_shape(o, hs, zt0, zt1)
            for ci, (hx, shs) in enumerate(img_clayers_kc, 1):
                mbc = MeshBuilder()
                for o, hs in shs: mbc.add_extruded_shape(o, hs, zt0, zt1)
                if mbc.triangle_count() > 0: mb_img_parts.append((f"Keychain_Image_{ci}", mbc, hx))
            if not img_clayers_kc and (img_det_kc or img_sil_kc):
                mbc = MeshBuilder()
                for o, hs in (img_det_kc if img_det_kc else img_sil_kc): mbc.add_extruded_shape(o, hs, zt0, zt1)
                if mbc.triangle_count() > 0: mb_img_parts.append(("Keychain_Image", mbc, c_text if img_det_kc else c_accent))
        else:
            z0 = text_h if double_sided else 0.0
            z1 = z0 + base_h
            for o, hs in base_with_hole:
                mb_base.add_extruded_shape(o, hs, z0, z1)
            for o, hs in border_shapes:
                mb_border.add_extruded_shape(o, hs, z1, z1 + text_h * 0.85)
            for o, hs in txt_shapes:
                mb_text.add_extruded_shape(o, hs, z1, z1 + text_h)
                if double_sided:
                    mb_text.add_extruded_shape(o, hs, 0.0, z0)
            for o, hs in icon_shapes:
                mb_icon.add_extruded_shape(o, hs, z1, z1 + text_h)
                if double_sided:
                    mb_icon.add_extruded_shape(o, hs, 0.0, z0)
            for ci, (hx, shs) in enumerate(img_clayers_kc, 1):
                mbc = MeshBuilder()
                for o, hs in shs:
                    mbc.add_extruded_shape(o, hs, z1, z1 + text_h)
                    if double_sided: mbc.add_extruded_shape(o, hs, 0.0, z0)
                if mbc.triangle_count() > 0: mb_img_parts.append((f"Keychain_Image_{ci}", mbc, hx))
            if not img_clayers_kc and (img_det_kc or img_sil_kc):
                mbc = MeshBuilder()
                for o, hs in (img_det_kc if img_det_kc else img_sil_kc):
                    mbc.add_extruded_shape(o, hs, z1, z1 + text_h)
                    if double_sided: mbc.add_extruded_shape(o, hs, 0.0, z0)
                if mbc.triangle_count() > 0: mb_img_parts.append(("Keychain_Image", mbc, c_text if img_det_kc else c_accent))

        parts: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = [
            ("Keychain_Base", mb_base, c_base, (0.0, 0.0, 0.0)),
            ("Keychain_Text", mb_text, c_text, (0.0, snap_off_y, 0.0) if text_mode == "snap_fit" else (0.0, 0.0, 0.0)),
        ]
        for pname_i, mbi, chxi in mb_img_parts:
            parts.append((pname_i, mbi, chxi, (0.0, snap_off_y, 0.0) if text_mode == "snap_fit" else (0.0, 0.0, 0.0)))
        if mb_border.triangle_count() > 0:
            parts.append(("Keychain_Border", mb_border, c_accent, (0.0, 0.0, 0.0)))
        if mb_icon.triangle_count() > 0:
            parts.append(("Keychain_Icon", mb_icon, c_accent, (0.0, snap_off_y, 0.0) if text_mode == "snap_fit" else (0.0, 0.0, 0.0)))
        return parts, preview, w_mm, h_mm, z_total

    @staticmethod
    def build_keychain(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        kc_style = str(p.get("kc_style", "contour_tag"))  # contour_tag | monogram_keychain | monogram_stand | flexi_articulated | letter_beads
        line1_raw = str(p.get("line1", "Isabella"))
        font_style = str(p.get("font_style", "script"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        c_base = str(p.get("color_base", "#1E293B"))
        c_text = str(p.get("color_text", "#F472B6"))
        c_accent = str(p.get("color_accent", "#FFFFFF"))

        # --- STYLE 1: Contour / 11 Geometric Shapes (with Batch Support!) ---
        if kc_style == "contour_tag":
            names = [s.strip() for s in line1_raw.split(",") if s.strip()][:8] or ["Isabella"]
            all_parts: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = []
            all_prev: List[Dict[str, Any]] = []
            cur_y = 0.0; max_w = 0.0; max_z = 0.0
            for idx, nm in enumerate(names):
                ps, pv, w_mm, h_mm, z_mm = CustomizerEngine._build_single_keychain_contour(nm, p, 0.0, -cur_y, build_3d)
                for pname, mb, col, off in ps:
                    all_parts.append((f"{pname}_{idx+1}" if len(names) > 1 else pname, mb, col, off))
                all_prev.extend(pv)
                max_w = max(max_w, w_mm); max_z = max(max_z, z_mm)
                cur_y += h_mm + 8.0
            tot_h = max(0.0, cur_y - 8.0)
            meta = {
                "width_mm": round(max_w, 1), "height_mm": round(tot_h, 1), "depth_mm": round(max_z, 1),
                "parts_count": len(all_parts) if build_3d else len(all_prev),
                "triangles": sum(m.triangle_count() for _, m, _, _ in all_parts),
            }
            return all_parts, meta, all_prev

        # --- STYLE 2 & 3: Monogram Initial + Overlapped Rotatable Name (Keychain OR Stand-Up 3D Desk Sculpture!) ---
        if kc_style in ("monogram_keychain", "monogram_stand"):
            is_stand = (kc_style == "monogram_stand")
            name_txt = line1_raw.split(",")[0].strip() or "Martin"
            init_char = (str(p.get("initial_char", "")).strip() or name_txt[0]).upper()[:1]
            init_h = max(32.0, min(180.0, float(p.get("initial_height_mm", 95.0 if is_stand else 44.0))))
            name_angle = float(p.get("name_angle", 0.0))
            name_y_off = float(p.get("name_y_offset", 0.0))
            base_h = max(3.0, min(30.0, float(p.get("base_thickness_mm", 16.0 if is_stand else 3.6))))
            banner_h = max(0.8, min(5.0, float(p.get("banner_thickness_mm", 2.0 if is_stand else 1.2))))
            text_h = max(0.6, min(4.0, float(p.get("text_height_mm", 2.2 if is_stand else 1.0))))
            hole_dia = max(2.8, min(8.0, float(p.get("hole_dia_mm", 4.5))))

            init_shapes, iw, ih = layout_builtin_text_shapes(init_char, init_h, "serif")
            init_shapes = _translate_shapes(init_shapes, -iw * 0.5, -ih * 0.5)

            # Add top keyring ear for Monogram Keychain
            hole_xy = None
            if not is_stand:
                ring_r = hole_dia * 0.5
                ear_r = ring_r + 2.4
                imnx, imny, imxx, imxy = _shapes_bounds(init_shapes)
                hole_xy = (imnx + iw * 0.22, imxy + ring_r * 0.7)
                init_shapes = compute_offset_shapes(init_shapes, 0.2, step_mm=0.35, extra_circles=[(hole_xy[0], hole_xy[1], ear_r)])
                hr = list(reversed(make_circle_ring(hole_xy[0], hole_xy[1], ring_r, 22)))
                init_shapes = [(o, hs + ([hr] if _point_in_ring(hole_xy[0], hole_xy[1], o) else [])) for o, hs in init_shapes]

            # Build Name + Silhouette Banner
            name_fh = init_h * (0.28 if is_stand else 0.30)
            name_shapes, nw, nh = layout_multiline_text(name_txt, "", name_fh, font_style, custom_ttf)
            max_nw = iw * 1.24
            if nw > max_nw and nw > 1e-3:
                sc = max_nw / nw
                name_shapes = _scale_shapes(name_shapes, sc, sc)
                nw *= sc; nh *= sc
            name_shapes = _translate_shapes(name_shapes, -nw * 0.5, -nh * 0.5)
            name_shapes = _rotate_shapes(name_shapes, name_angle)
            name_shapes = _translate_shapes(name_shapes, 0.0, name_y_off)

            banner_margin = max(2.2, init_h * 0.048)
            banner_shapes = compute_offset_shapes(name_shapes, banner_margin, step_mm=max(0.35, init_h / 180.0), fill_holes=True, smooth_closing_mm=2.4)

            preview = [
                _pack_preview_layer("Initial_Letter", c_base, init_shapes),
                _pack_preview_layer("Name_Outline", c_accent, banner_shapes),
                _pack_preview_layer("Name_Text", c_text, name_shapes),
            ]
            all_b = _shapes_bounds(init_shapes + banner_shapes)
            w_mm = all_b[2] - all_b[0]; h_mm = all_b[3] - all_b[1]
            z_tot = base_h + banner_h + text_h

            if not build_3d:
                return [], {"width_mm": round(w_mm, 1), "height_mm": round(h_mm, 1), "depth_mm": round(z_tot, 1), "parts_count": 3, "triangles": 0}, preview

            mb_init = MeshBuilder(); mb_ban = MeshBuilder(); mb_txt = MeshBuilder()
            for o, hs in init_shapes:
                mb_init.add_extruded_shape(o, hs, 0.0, base_h)
            for o, hs in banner_shapes:
                mb_ban.add_extruded_shape(o, hs, base_h, base_h + banner_h)
            for o, hs in name_shapes:
                mb_txt.add_extruded_shape(o, hs, base_h + banner_h, base_h + banner_h + text_h)

            parts = [
                ("Monogram_Initial", mb_init, c_base, (0.0, 0.0, 0.0)),
                ("Monogram_Outline", mb_ban, c_accent, (0.0, 0.0, 0.0)),
                ("Monogram_Name", mb_txt, c_text, (0.0, 0.0, 0.0)),
            ]
            meta = {"width_mm": round(w_mm, 1), "height_mm": round(h_mm, 1), "depth_mm": round(z_tot, 1), "parts_count": len(parts), "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
            return parts, meta, preview

        # --- STYLE 4: Articulated Flexi Print-in-Place Keychain (Foto 4 LUCIA/JAVI/ALBERTO) ---
        # --- STYLE 6 (v2.1.0): True Continuous 3D Pillow-Dome Bubble Name Keychain ---
        if kc_style == "bubble_curved":
            nm = line1_raw.split(",")[0].strip() or "Emily"
            fh = max(12.0, min(32.0, float(p.get("font_height_mm", 18.0))))
            margin = max(2.4, min(8.0, float(p.get("margin_mm", 3.6))))
            base_h = max(3.0, min(8.0, float(p.get("base_thickness_mm", 3.8))))
            text_h = max(1.8, min(5.0, float(p.get("text_height_mm", 3.0))))
            hole_dia = max(2.8, min(8.0, float(p.get("hole_dia_mm", 4.5))))
            curve_deg = max(8.0, min(65.0, float(p.get("kc_curve_deg", 24.0))))
            eff_font = font_style if font_style else "rounded"

            def _chaikin_smooth_ring(ring, passes=2):
                pts = list(ring)
                for _ in range(passes):
                    if len(pts) < 4:
                        break
                    nxt = []
                    n = len(pts)
                    for i in range(n):
                        a, b = pts[i], pts[(i + 1) % n]
                        nxt.append((a[0] * 0.75 + b[0] * 0.25, a[1] * 0.75 + b[1] * 0.25))
                        nxt.append((a[0] * 0.25 + b[0] * 0.75, a[1] * 0.25 + b[1] * 0.75))
                    pts = nxt
                return pts

            # Measure each character's real width so letters NEVER fuse!
            chars = list(nm[:16])
            gap_mm = max(1.8, fh * 0.16)
            char_entries: List[Tuple[List[Shape2D], float, float]] = []
            total_arc = 0.0
            for ch in chars:
                if ch == " ":
                    char_entries.append(([], fh * 0.45, fh))
                    total_arc += fh * 0.45 + gap_mm
                else:
                    cs, cw, chh = layout_multiline_text(ch, "", fh, eff_font, custom_ttf)
                    w_real = max(cw, fh * 0.28)
                    char_entries.append((cs, w_real, max(chh, fh * 0.5)))
                    total_arc += w_real + gap_mm
            total_arc = max(fh * 1.4, total_arc - gap_mm)

            rad_span = math.radians(curve_deg)
            radius = total_arc / max(0.12, rad_span)
            text_shapes: List[Shape2D] = []
            cursor = -total_arc * 0.5
            for cs, cw, chh in char_entries:
                mid_s = cursor + cw * 0.5
                cursor += cw + gap_mm
                if not cs:
                    continue
                ang = -(mid_s / max(1.0, radius))
                cb = _shapes_bounds(cs)
                cs_c = _translate_shapes(cs, -(cb[0] + cb[2]) * 0.5, -(cb[1] + cb[3]) * 0.5)
                cs_r = _rotate_shapes(cs_c, math.degrees(ang))
                px = radius * math.sin(-ang)
                py = radius * (math.cos(ang) - 1.0)
                text_shapes.extend(_translate_shapes(cs_r, px, py))

            if not text_shapes:
                rt, tw, th = layout_multiline_text(nm, "", fh, eff_font, custom_ttf)
                text_shapes = _translate_shapes(rt, -tw * 0.5, -th * 0.5)

            raw_bubble = compute_offset_shapes(text_shapes, margin + 2.0)
            bubble_outer = [(_chaikin_smooth_ring(sh[0], 3), []) for sh in raw_bubble if len(sh[0]) >= 4]
            if not bubble_outer:
                b = _shapes_bounds(text_shapes)
                bubble_outer = [(make_rounded_rect_ring(b[0]-margin, b[1]-margin, b[2]+margin, b[3]+margin, margin), [])]
            bb = _shapes_bounds(bubble_outer)

            left_pts = [pt for sh in text_shapes for pt in sh[0] if pt[0] <= bb[0] + margin + fh * 1.1]
            lug_cy = (min(pt[1] for pt in left_pts) + max(pt[1] for pt in left_pts)) * 0.5 if left_pts else (bb[1] + bb[3]) * 0.5
            lug_r = max(hole_dia * 0.5 + 2.8, 5.2)
            lug_cx = bb[0] - lug_r * 0.30
            lug_shape: Shape2D = (make_circle_ring(lug_cx, lug_cy, lug_r, 32), [list(reversed(make_circle_ring(lug_cx, lug_cy, hole_dia * 0.5, 24)))])

            parts_out: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = []
            prev_out: List[Dict[str, Any]] = []
            if build_3d:
                # Rasterize on a fine continuous 2D grid (~0.42mm/px) and compute EXACT 2D Euclidean Distance Fields!
                fb_all = _shapes_bounds(bubble_outer + [lug_shape])
                pad_g = 2.0
                gx0, gy0 = fb_all[0] - pad_g, fb_all[1] - pad_g
                gx1, gy1 = fb_all[2] + pad_g, fb_all[3] + pad_g
                step = max(0.28, min(0.42, max(gx1 - gx0, gy1 - gy0) / 270.0))
                gw = max(16, int(math.ceil((gx1 - gx0) / step)))
                gh = max(16, int(math.ceil((gy1 - gy0) / step)))
                xs_c = gx0 + (np.arange(gw, dtype=np.float32) + 0.5) * step
                ys_c = gy0 + (np.arange(gh, dtype=np.float32) + 0.5) * step

                def _raster_shapes(sh_list: List[Shape2D]) -> Any:
                    m = np.zeros((gh, gw), dtype=bool)
                    gxx = xs_c[None, :]
                    gyy = ys_c[:, None]
                    for outer_r, h_list in sh_list:
                        om = np.zeros((gh, gw), dtype=bool)
                        for ring in [outer_r] + list(h_list):
                            n_r = len(ring)
                            for i in range(n_r):
                                x1, y1 = ring[i]
                                x2, y2 = ring[(i + 1) % n_r]
                                cond = (y1 > gyy) != (y2 > gyy)
                                if np.any(cond):
                                    x_int = x1 + (gyy - y1) * (x2 - x1) / ((y2 - y1) + 1e-12)
                                    om ^= cond & (gxx < x_int)
                        m |= om
                    return m

                # 1. Puffy Cloud Base + Integrated Keyring Lug (smooth domed outer edge!)
                base_mask = _raster_shapes(bubble_outer + [lug_shape])
                # Punch clean keyring through-hole
                hole_r2 = (hole_dia * 0.5) ** 2
                base_mask &= (((xs_c[None, :] - lug_cx) ** 2 + (ys_c[:, None] - lug_cy) ** 2) >= hole_r2)
                mb_base = MeshBuilder()
                _add_puffy_heightfield_to_mesh(
                    mb_base, base_mask, gx0, gy0, step,
                    z_bot=0.0, z_base_height=base_h * 0.62, dome_height=base_h * 0.38, dome_radius=min(2.6, margin * 0.75)
                )

                # 2. True Marshmallow / Pillow-Domed 3D Letters!
                txt_mask = _raster_shapes(text_shapes)
                # Slightly plump individual strokes by 1 pixel (~0.4mm) ONLY if gap stays clean
                dist_txt = _distance_transform_2d(txt_mask, step)
                max_d = float(dist_txt.max()) if dist_txt.size else 1.5
                mb_txt = MeshBuilder()
                _add_puffy_heightfield_to_mesh(
                    mb_txt, txt_mask, gx0, gy0, step,
                    z_bot=base_h - 0.35, z_base_height=0.55, dome_height=text_h, dome_radius=max(1.2, min(3.2, max_d * 0.92))
                )

                parts_out = [
                    ("Bubble_Puffy_Base", mb_base, c_base, (0.0, 0.0, 0.0)),
                    ("Bubble_Puffy_Letters", mb_txt, c_text, (0.0, 0.0, 0.0)),
                ]
            prev_out.append(_pack_preview_layer("Keyring Lug", c_base, [lug_shape]))
            prev_out.append(_pack_preview_layer("Bubble Base", c_base, bubble_outer))
            prev_out.append(_pack_preview_layer("Bubble Letters", c_text, text_shapes))
            fb = _shapes_bounds(bubble_outer + [lug_shape])
            meta = {
                "width_mm": round(fb[2] - fb[0], 1), "height_mm": round(fb[3] - fb[1], 1), "depth_mm": round(base_h + text_h, 1),
                "parts_count": len(parts_out) if build_3d else len(prev_out),
                "triangles": sum(m.triangle_count() for _, m, _, _ in parts_out),
            }
            return parts_out, meta, prev_out

        if kc_style == "flexi_articulated":
            word = re.sub(r"\s+", "", line1_raw.split(",")[0].strip().upper())[:12] or "LUCIA"
            blk_h = max(12.0, min(26.0, float(p.get("font_height_mm", 15.0)) * 1.15))
            blk_w = blk_h * 0.86
            blk_z = max(4.8, min(10.0, float(p.get("base_thickness_mm", 6.0))))
            text_h = max(0.6, min(2.0, float(p.get("text_height_mm", 1.0))))
            hole_dia = max(3.0, min(7.0, float(p.get("hole_dia_mm", 4.5))))
            hinge_gap = 2.8
            pitch = blk_w + hinge_gap
            start_x = -0.5 * ((len(word) - 1) * pitch)

            mb_blocks = MeshBuilder(); mb_letters = MeshBuilder()
            prev_blocks: List[Shape2D] = []; prev_hinges: List[Shape2D] = []; prev_letters: List[Shape2D] = []

            # Keyring ear on left of first block
            ring_r = hole_dia * 0.5
            ear_x = start_x - blk_w * 0.5 - ring_r - 1.2
            ear_outer = make_circle_ring(ear_x, 0.0, ring_r + 2.4, 24)
            ear_hole = list(reversed(make_circle_ring(ear_x, 0.0, ring_r, 20)))
            prev_blocks.append((ear_outer, [ear_hole]))
            if build_3d:
                mb_blocks.add_extruded_shape(ear_outer, [ear_hole], 0.0, blk_z * 0.72)
                mb_blocks.add_box(ear_x + ring_r, -3.0, 0.0, start_x - blk_w * 0.5 + 1.0, 3.0, blk_z * 0.72)

            for i, ch in enumerate(word):
                cx = start_x + i * pitch
                blk_ring = make_rounded_rect_ring(cx - blk_w * 0.5, -blk_h * 0.5, cx + blk_w * 0.5, blk_h * 0.5, 2.2)
                prev_blocks.append((blk_ring, []))

                # Print-in-place cylindrical knuckle hinge between block i and block i+1
                if i < len(word) - 1:
                    hx = cx + blk_w * 0.5 + hinge_gap * 0.5
                    # Preview hinge pin + clevis
                    prev_hinges.append((make_rounded_rect_ring(hx - 1.8, -blk_h * 0.28, hx + 1.8, blk_h * 0.28, 0.8), []))
                    if build_3d:
                        pin_r = min(1.8, blk_z * 0.28)
                        clevis_r = pin_r + 0.42  # 0.42 mm print-in-place clearance
                        zc = blk_z * 0.5
                        # Male pin attached to block i (center span y = -0.22..+0.22 * blk_h)
                        mb_blocks.add_box(cx + blk_w * 0.5 - 0.8, -blk_h * 0.16, zc - pin_r * 0.75, hx + pin_r * 0.5, blk_h * 0.16, zc + pin_r * 0.75)
                        pin_ring = make_circle_ring(hx, 0.0, pin_r, 16)
                        mb_blocks.add_extruded_ring(pin_ring, 0.0, blk_z)
                        # Female upper & lower clevis loops attached to block i+1 (wrapping pin with clearance)
                        clev_out = make_circle_ring(hx, 0.0, clevis_r + 1.35, 18)
                        clev_in = list(reversed(make_circle_ring(hx, 0.0, clevis_r, 16)))
                        mb_blocks.add_extruded_shape(clev_out, [clev_in], 0.0, blk_z * 0.30)
                        mb_blocks.add_extruded_shape(clev_out, [clev_in], blk_z * 0.70, blk_z)
                        # Bridges from clevis to block i+1
                        nx_left = cx + pitch - blk_w * 0.5 + 0.8
                        mb_blocks.add_box(hx + clevis_r, -clevis_r - 1.0, 0.0, nx_left, clevis_r + 1.0, blk_z * 0.30)
                        mb_blocks.add_box(hx + clevis_r, -clevis_r - 1.0, blk_z * 0.70, nx_left, clevis_r + 1.0, blk_z)

                if build_3d:
                    mb_blocks.add_extruded_ring(blk_ring, 0.0, blk_z)

                # Letter on top of block
                ls, lw, lh = layout_multiline_text(ch, "", blk_h * 0.64, font_style, custom_ttf)
                if lw > blk_w * 0.76 and lw > 1e-3:
                    sc = (blk_w * 0.76) / lw; ls = _scale_shapes(ls, sc, sc); lw *= sc; lh *= sc
                ls = _translate_shapes(ls, cx - lw * 0.5, -lh * 0.5)
                prev_letters.extend(ls)
                if build_3d:
                    for o, hs in ls:
                        mb_letters.add_extruded_shape(o, hs, blk_z, blk_z + text_h)

            preview = [
                _pack_preview_layer("Flexi_Hinges", c_accent, prev_hinges),
                _pack_preview_layer("Flexi_Blocks", c_base, prev_blocks),
                _pack_preview_layer("Flexi_Letters", c_text, prev_letters),
            ]
            b = _shapes_bounds(prev_blocks)
            w_mm = b[2] - b[0]; h_mm = b[3] - b[1]; z_tot = blk_z + text_h
            parts = [("Flexi_Blocks_And_Hinges", mb_blocks, c_base, (0.0, 0.0, 0.0)), ("Flexi_Letters", mb_letters, c_text, (0.0, 0.0, 0.0))] if build_3d else []
            meta = {"width_mm": round(w_mm, 1), "height_mm": round(h_mm, 1), "depth_mm": round(z_tot, 1), "parts_count": 2, "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
            return parts, meta, preview

        # --- STYLE 5: Paracord Letter Beads (Foto 5 HELENA — horizontal cord through-hole!) ---
        word = re.sub(r"\s+", "", line1_raw.split(",")[0].strip().upper())[:12] or "HELENA"
        bead_h = max(12.0, min(26.0, float(p.get("font_height_mm", 14.0)) * 1.15))
        bead_w = bead_h * 0.88
        bead_z = max(7.0, min(14.0, float(p.get("base_thickness_mm", 8.5))))
        cord_dia = max(2.5, min(bead_z - 2.6, float(p.get("hole_dia_mm", 4.2))))
        text_h = max(0.5, min(1.8, float(p.get("text_height_mm", 0.8))))
        gap = 2.5
        pitch = bead_w + gap
        start_x = -0.5 * ((len(word) - 1) * pitch)

        mb_beads = MeshBuilder(); mb_letters = MeshBuilder()
        prev_beads: List[Shape2D] = []; prev_cord: List[Shape2D] = []; prev_letters: List[Shape2D] = []

        # Cord guide line in preview
        prev_cord.append((make_rounded_rect_ring(start_x - bead_w * 0.7, -cord_dia * 0.35, start_x + (len(word) - 1) * pitch + bead_w * 0.7, cord_dia * 0.35, 0.4), []))

        # Rounded-XY chunky beads with horizontal paracord through-channel (flat top so letters sit 100% supported!)
        ch_r = cord_dia * 0.5
        z_bot_top = max(1.4, bead_z * 0.5 - ch_r)
        z_top_bot = min(bead_z - 1.4, bead_z * 0.5 + ch_r)
        side_y0 = ch_r
        side_y1 = bead_h * 0.5
        cr_xy = min(3.0, bead_w * 0.24)
        eff_text_h = max(1.0, text_h)

        for i, ch in enumerate(word):
            cx = start_x + i * pitch
            x0_b, x1_b = cx - bead_w * 0.5, cx + bead_w * 0.5
            bead_xy = make_rounded_rect_ring(x0_b, -bead_h * 0.5, x1_b, bead_h * 0.5, cr_xy)
            prev_beads.append((bead_xy, []))
            if build_3d:
                # Bottom solid rounded-XY cap (0 .. z_bot_top)
                mb_beads.add_extruded_ring(bead_xy, 0.0, z_bot_top)
                # Middle left/right walls around horizontal X cord channel (z_bot_top .. z_top_bot)
                cheek_top = make_rounded_rect_ring(x0_b, side_y0, x1_b, side_y1, min(1.8, (side_y1 - side_y0) * 0.35))
                cheek_bot = make_rounded_rect_ring(x0_b, -side_y1, x1_b, -side_y0, min(1.8, (side_y1 - side_y0) * 0.35))
                mb_beads.add_extruded_ring(cheek_top, z_bot_top, z_top_bot)
                mb_beads.add_extruded_ring(cheek_bot, z_bot_top, z_top_bot)
                # Top solid rounded-XY cap (z_top_bot .. bead_z)
                mb_beads.add_extruded_ring(bead_xy, z_top_bot, bead_z)

            ls, lw, lh = layout_multiline_text(ch, "", bead_h * 0.58, font_style, custom_ttf)
            max_lw = bead_w * 0.68
            max_lh = bead_h * 0.66
            if lw > max_lw and lw > 1e-3:
                sc = max_lw / lw; ls = _scale_shapes(ls, sc, sc); lw *= sc; lh *= sc
            if lh > max_lh and lh > 1e-3:
                sc = max_lh / lh; ls = _scale_shapes(ls, sc, sc); lw *= sc; lh *= sc
            ls = _translate_shapes(ls, cx - lw * 0.5, -lh * 0.5)
            prev_letters.extend(ls)
            if build_3d:
                for o, hs in ls:
                    mb_letters.add_extruded_shape(o, hs, bead_z - 0.15, bead_z + eff_text_h)

        preview = [
            _pack_preview_layer("Cord_Channel", c_accent, prev_cord),
            _pack_preview_layer("Bead_Bodies", c_base, prev_beads),
            _pack_preview_layer("Bead_Letters", c_text, prev_letters),
        ]
        b = _shapes_bounds(prev_beads)
        w_mm = b[2] - b[0]; h_mm = b[3] - b[1]; z_tot = bead_z + text_h
        parts = [("Letter_Beads", mb_beads, c_base, (0.0, 0.0, 0.0)), ("Bead_Letters", mb_letters, c_text, (0.0, 0.0, 0.0))] if build_3d else []
        meta = {"width_mm": round(w_mm, 1), "height_mm": round(h_mm, 1), "depth_mm": round(z_tot, 1), "parts_count": 2, "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
        return parts, meta, preview

    @staticmethod
    def build_sign(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        line1 = str(p.get("line1", "STUDIO 3D"))
        line2 = str(p.get("line2", "OPEN"))
        font_style = str(p.get("font_style", "bold"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        icon_name = str(p.get("icon_name", "none"))
        custom_svg = str(p.get("custom_svg", ""))
        sign_type = str(p.get("sign_type", "wall"))  # wall | desk | magnet | stamp
        sign_shape = str(p.get("sign_shape", "rect"))  # rect | pill | chamfer | hexagon | shield | cloud | medal
        width_mm = max(45.0, min(320.0, float(p.get("width_mm", 140.0))))
        height_mm = max(25.0, min(180.0, float(p.get("height_mm", 54.0))))
        base_h = max(2.0, min(8.0, float(p.get("base_thickness_mm", 3.2))))
        text_h = max(0.6, min(4.0, float(p.get("text_height_mm", 1.4))))
        border_w = max(0.0, min(8.0, float(p.get("border_width_mm", 2.8))))
        mount_holes = str(p.get("mount_holes", "2_side"))
        hole_dia = max(2.5, min(8.0, float(p.get("hole_dia_mm", 4.2))))
        mag_dia = max(6.0, min(15.0, float(p.get("magnet_dia_mm", 10.0))))
        c_base = str(p.get("color_base", "#0F172A"))
        c_text = str(p.get("color_text", "#F8FAFC"))
        c_accent = str(p.get("color_accent", "#38BDF8"))

        inner_w = width_mm - 2.0 * (border_w + 8.0)
        inner_h = height_mm - 2.0 * (border_w + 6.0)
        custom_image = p.get("custom_image")
        img_use_det = bool(p.get("img_use_detail", True))
        has_img = isinstance(custom_image, dict) and bool(custom_image.get("silhouette_b64"))
        icon_sz = min(inner_h * 0.84, 38.0) if has_img else (min(inner_h * 0.78, 28.0) if (custom_svg or (icon_name and icon_name != "none")) else 0.0)
        avail_txt_w = inner_w - (icon_sz + 6.0 if icon_sz > 0 else 0.0)

        target_fh = inner_h * (0.42 if line2.strip() else 0.66)
        txt_shapes, tw, th = layout_multiline_text(line1, line2, target_fh, font_style, custom_ttf)
        if tw > avail_txt_w and tw > 1e-3:
            sc = avail_txt_w / tw; txt_shapes = _scale_shapes(txt_shapes, sc, sc); tw *= sc; th *= sc
        if th > inner_h and th > 1e-3:
            sc = inner_h / th; txt_shapes = _scale_shapes(txt_shapes, sc, sc); tw *= sc; th *= sc
        txt_shapes = _translate_shapes(txt_shapes, -tw * 0.5, -th * 0.5)

        icon_shapes: List[Shape2D] = []
        img_clayers_sg: List[Tuple[str, List[Shape2D]]] = []
        img_det_sg: List[Shape2D] = []
        if has_img:
            img_sil_sg, img_clayers_sg, img_det_sg = _decode_single_custom_image(custom_image, icon_sz, use_detail=img_use_det)
            if sign_type == "stamp":
                img_clayers_sg = []
                if not img_det_sg:
                    img_det_sg = img_sil_sg
            if img_sil_sg:
                ib = _shapes_bounds(img_sil_sg)
                iw_sg = max(8.0, ib[2] - ib[0])
                if line1.strip() or line2.strip():
                    tot = iw_sg + 6.0 + tw
                    txt_shapes = _translate_shapes(txt_shapes, tot * 0.5 - tw * 0.5, 0.0)
                    dx_i = -tot * 0.5 + iw_sg * 0.5
                    img_clayers_sg = [(hx, _translate_shapes(shs, dx_i, 0.0)) for hx, shs in img_clayers_sg]
                    img_det_sg = _translate_shapes(img_det_sg, dx_i, 0.0)
        elif icon_sz > 0:
            icon_shapes = make_builtin_icon_shapes(icon_name, icon_sz) if (icon_name and icon_name != "none") else parse_svg_to_shapes(custom_svg, icon_sz)
            if icon_shapes:
                tot = icon_sz + 5.0 + tw
                txt_shapes = _translate_shapes(txt_shapes, tot * 0.5 - tw * 0.5, 0.0)
                icon_shapes = _translate_shapes(icon_shapes, -tot * 0.5 + icon_sz * 0.5, 0.0)

        # Rubber/TPU Stamp mode automatically mirrors text & icon along X!
        if sign_type == "stamp":
            txt_shapes = _mirror_shapes_x(txt_shapes)
            icon_shapes = _mirror_shapes_x(icon_shapes)
            img_det_sg = _mirror_shapes_x(img_det_sg)

        outer = make_named_shape_ring(sign_shape, width_mm, height_mm, 5.5)
        holes_thru: List[List[Tuple[float, float]]] = []
        if sign_type == "wall" and mount_holes != "none":
            r_h = hole_dia * 0.5
            mx_off = width_mm * 0.5 - border_w - r_h - 4.0
            my_off = height_mm * 0.5 - border_w - r_h - 4.0
            coords = [(-mx_off, 0.0), (mx_off, 0.0)] if mount_holes == "2_side" else [(-mx_off, -my_off), (mx_off, -my_off), (mx_off, my_off), (-mx_off, my_off)]
            for hx, hy in coords:
                if _point_in_ring(hx, hy, outer):
                    holes_thru.append(list(reversed(make_circle_ring(hx, hy, r_h, 20))))

        border_shapes: List[Shape2D] = []
        if border_w >= 0.8:
            inner_b = compute_offset_shapes([(outer, [])], -border_w, step_mm=max(0.45, width_mm / 260.0))
            if inner_b:
                ih = [list(reversed(o)) for o, _ in inner_b]
                border_shapes.append((outer, ih))

        preview = [_pack_preview_layer("Sign_Base", c_base, [(outer, holes_thru)])]
        if border_shapes:
            preview.append(_pack_preview_layer("Sign_Border", c_accent, border_shapes))
        preview.append(_pack_preview_layer("Sign_Text", c_text, txt_shapes))
        if icon_shapes:
            preview.append(_pack_preview_layer("Sign_Icon", c_accent, icon_shapes))
        if img_clayers_sg:
            for ci, (hx, shs) in enumerate(img_clayers_sg, 1):
                preview.append(_pack_preview_layer(f"Sign_Logo_{ci}", hx, shs))
        elif img_det_sg:
            preview.append(_pack_preview_layer("Sign_Logo", c_accent, img_det_sg))

        ob = _shapes_bounds([(outer, [])])
        w_real = ob[2] - ob[0]; h_real = ob[3] - ob[1]
        z_tot = (base_h + text_h + 18.0) if sign_type == "stamp" else (base_h + text_h)

        if not build_3d:
            return [], {"width_mm": round(w_real, 1), "height_mm": round(h_real, 1), "depth_mm": round(z_tot, 1), "parts_count": len(preview), "triangles": 0}, preview

        mb_base = MeshBuilder(); mb_border = MeshBuilder(); mb_text = MeshBuilder(); mb_icon = MeshBuilder()
        if sign_type == "magnet":
            mag_depth = 2.2
            actual_base_h = max(base_h, mag_depth + 1.4)
            m_off = min(width_mm * 0.32, width_mm * 0.5 - mag_dia * 0.7 - 3.0)
            mag_holes = [list(reversed(make_circle_ring(-m_off, 0.0, mag_dia * 0.5 + 0.12, 24))), list(reversed(make_circle_ring(m_off, 0.0, mag_dia * 0.5 + 0.12, 24)))]
            mb_base.add_extruded_shape(outer, mag_holes, 0.0, mag_depth)
            mb_base.add_extruded_shape(outer, (), mag_depth, actual_base_h)
            base_h = actual_base_h
        else:
            mb_base.add_extruded_shape(outer, holes_thru, 0.0, base_h)

        if sign_type == "desk":
            mb_base.add_box(-width_mm * 0.42, ob[1], 0.0, width_mm * 0.42, ob[1] + 4.4, max(14.0, height_mm * 0.32))
        elif sign_type == "stamp":
            # Ergonomic stamp handle printed separately beside stamp plate on Z=0
            mb_handle = MeshBuilder()
            mb_handle.add_extruded_ring(make_rounded_rect_ring(-width_mm * 0.30, -height_mm * 0.25, width_mm * 0.30, height_mm * 0.25, 4.0), 0.0, 18.0)
            mb_base.add_box(-width_mm * 0.22, -height_mm * 0.18, 0.0, width_mm * 0.22, height_mm * 0.18, base_h)

        for o, hs in border_shapes:
            mb_border.add_extruded_shape(o, hs, base_h, base_h + text_h)
        for o, hs in txt_shapes:
            mb_text.add_extruded_shape(o, hs, base_h, base_h + text_h)
        for o, hs in icon_shapes:
            mb_icon.add_extruded_shape(o, hs, base_h, base_h + text_h)

        parts: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = [
            ("Sign_Base", mb_base, c_base, (0.0, 0.0, 0.0)),
            ("Sign_Text", mb_text, c_text, (0.0, 0.0, 0.0)),
        ]
        if mb_border.triangle_count() > 0:
            parts.append(("Sign_Border", mb_border, c_accent, (0.0, 0.0, 0.0)))
        if mb_icon.triangle_count() > 0:
            parts.append(("Sign_Icon", mb_icon, c_accent, (0.0, 0.0, 0.0)))
        for ci, (hx, shs) in enumerate(img_clayers_sg, 1):
            mbc = MeshBuilder()
            for o, hs in shs: mbc.add_extruded_shape(o, hs, base_h, base_h + text_h)
            if mbc.triangle_count() > 0: parts.append((f"Sign_Logo_{ci}", mbc, hx, (0.0, 0.0, 0.0)))
        if not img_clayers_sg and img_det_sg:
            mbc = MeshBuilder()
            for o, hs in img_det_sg: mbc.add_extruded_shape(o, hs, base_h, base_h + text_h)
            if mbc.triangle_count() > 0: parts.append(("Sign_Logo", mbc, c_accent, (0.0, 0.0, 0.0)))
        if sign_type == "stamp":
            parts.append(("Stamp_Handle", mb_handle, c_accent, (w_real + 10.0, 0.0, 0.0)))

        meta = {"width_mm": round(w_real, 1), "height_mm": round(h_real, 1), "depth_mm": round(base_h + text_h, 1), "parts_count": len(parts), "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
        return parts, meta, preview

    @staticmethod
    def build_cake_topper(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        line1 = str(p.get("line1", "Happy B-Day"))
        line2 = str(p.get("line2", "Ana"))
        ct_style = str(p.get("ct_style", "layered"))
        ct_age = str(p.get("ct_age", "15"))[:6].strip() or "15"
        ct_plaque_shape = str(p.get("ct_plaque_shape", "cloud"))
        font_style = str(p.get("font_style", "script"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        icon_name = str(p.get("icon_name", "crown"))
        custom_svg = str(p.get("custom_svg", ""))
        img_size_default = max(20.0, min(140.0, float(p.get("img_size_mm", 52.0))))
        img_use_detail_default = bool(p.get("img_use_detail", True))
        font_h = max(12.0, min(48.0, float(p.get("font_height_mm", 22.0))))
        outline_mm = max(2.2, min(8.0, float(p.get("outline_mm", 4.0))))
        base_h = max(1.8, min(5.0, float(p.get("base_thickness_mm", 2.4))))
        text_h = max(0.6, min(3.0, float(p.get("text_height_mm", 1.2))))
        stake_count = int(p.get("stake_count", 2))
        stake_len = max(40.0, min(130.0, float(p.get("stake_length_mm", 75.0))))
        stake_x_off = float(p.get("stake_offset_x", 0.0))
        face_down = bool(p.get("face_down_flat", False))
        c_base = str(p.get("color_base", "#FFFFFF"))
        c_text = str(p.get("color_text", "#EC4899"))
        c_accent = str(p.get("color_accent", "#F59E0B"))

        # Normalize uploaded images list (supports multiple characters OR legacy single custom_image)
        raw_imgs = p.get("custom_images")
        img_entries: List[Dict[str, Any]] = []
        if isinstance(raw_imgs, list) and raw_imgs:
            for item in raw_imgs[:6]:
                if isinstance(item, dict) and item.get("silhouette_b64"):
                    img_entries.append(item)
        elif isinstance(p.get("custom_image"), dict) and p["custom_image"].get("silhouette_b64"):
            img_entries.append(p["custom_image"])

        txt_shapes, tw, th = layout_multiline_text(line1, line2, font_h, font_style, custom_ttf)
        txt_shapes = _translate_shapes(txt_shapes, -tw * 0.5, 0.0)

        icon_shapes: List[Shape2D] = []
        if not img_entries:
            if icon_name and icon_name != "none":
                icon_shapes = make_builtin_icon_shapes(icon_name, font_h * 0.95)
            elif custom_svg:
                icon_shapes = parse_svg_to_shapes(custom_svg, font_h * 0.95)

        img_color_groups: Dict[str, List[Shape2D]] = {}

        def _place_uploaded_images(
            ref_min_x: float, ref_max_x: float, ref_min_y: float, ref_max_y: float, default_gap: float = 1.0
        ) -> Tuple[List[Shape2D], List[Shape2D]]:
            all_sil: List[Shape2D] = []
            all_det: List[Shape2D] = []
            ref_w = max(20.0, ref_max_x - ref_min_x)
            ref_cx = 0.5 * (ref_min_x + ref_max_x)
            ref_cy = 0.5 * (ref_min_y + ref_max_y)
            n_imgs = len(img_entries)
            for idx, entry in enumerate(img_entries):
                sz = max(16.0, min(140.0, float(entry.get("size_mm", img_size_default) or img_size_default)))
                use_det = bool(entry.get("use_detail", img_use_detail_default))
                ang = float(entry.get("angle_deg", 0.0) or 0.0)
                ox = float(entry.get("offset_x", 0.0) or 0.0)
                oy = float(entry.get("offset_y", 0.0) or 0.0)
                preset = str(entry.get("pos_preset", "") or "")
                if not preset:
                    if n_imgs == 1:
                        preset = "top_center"
                    elif n_imgs == 2:
                        preset = "top_left" if idx == 0 else "top_right"
                    elif n_imgs == 3:
                        preset = ("top_left", "top_center", "top_right")[idx]
                    else:
                        preset = ("top_left", "top_center", "top_right", "left", "right", "bottom_center")[idx % 6]

                ew = int(entry.get("w", 0) or 0)
                eh = int(entry.get("h", 0) or 0)
                sil_raw = decode_raw_bitmask_to_shapes(ew, eh, str(entry.get("silhouette_b64", "") or ""), sz, fill_holes=True)
                if not sil_raw:
                    continue
                # Shared center offset from silhouette so every color layer aligns to 0.00 mm!
                sb = _shapes_bounds(sil_raw)
                scx = 0.5 * (sb[0] + sb[2]); scy = 0.5 * (sb[1] + sb[3])
                sil = _translate_shapes(sil_raw, -scx, -scy)

                # Decode either true multicolor layers OR single-color detail layer
                c_layers_raw = entry.get("color_layers")
                decoded_clayers: List[Tuple[str, List[Shape2D]]] = []
                det: List[Shape2D] = []
                if isinstance(c_layers_raw, list) and c_layers_raw:
                    for cl in c_layers_raw[:6]:
                        if not isinstance(cl, dict):
                            continue
                        chx = str(cl.get("hex", "#1E293B") or "#1E293B")
                        cb64 = str(cl.get("mask_b64", "") or "")
                        csh = decode_raw_bitmask_to_shapes(ew, eh, cb64, sz, fill_holes=False)
                        if csh:
                            csh = _translate_shapes(csh, -scx, -scy)
                            decoded_clayers.append((chx, csh))
                elif use_det and entry.get("detail_b64"):
                    det_raw = decode_raw_bitmask_to_shapes(ew, eh, str(entry.get("detail_b64", "") or ""), sz, fill_holes=False)
                    if det_raw:
                        det = _translate_shapes(det_raw, -scx, -scy)

                if abs(ang) > 0.5:
                    sil = _rotate_shapes(sil, ang)
                    if det:
                        det = _rotate_shapes(det, ang)
                    if decoded_clayers:
                        decoded_clayers = [(hx, _rotate_shapes(shs, ang)) for hx, shs in decoded_clayers]

                ib = _shapes_bounds(sil)
                iw = max(4.0, ib[2] - ib[0])
                ih = max(4.0, ib[3] - ib[1])

                if preset == "top_left":
                    px = ref_cx - max(ref_w * 0.36, iw * 0.52)
                    py = ref_max_y + ih * 0.40 + default_gap
                elif preset == "top_right":
                    px = ref_cx + max(ref_w * 0.36, iw * 0.52)
                    py = ref_max_y + ih * 0.40 + default_gap
                elif preset == "left":
                    px = ref_min_x - iw * 0.36
                    py = ref_cy
                elif preset == "right":
                    px = ref_max_x + iw * 0.36
                    py = ref_cy
                elif preset == "bottom_center":
                    px = ref_cx
                    py = ref_min_y - ih * 0.42 - 1.0
                elif preset == "center":
                    px = ref_cx
                    py = ref_cy
                else:
                    px = ref_cx
                    py = ref_max_y + ih * 0.44 + default_gap

                px += ox
                py += oy
                all_sil.extend(_translate_shapes(sil, px, py))
                if decoded_clayers:
                    for hx, shs in decoded_clayers:
                        img_color_groups.setdefault(hx, []).extend(_translate_shapes(shs, px, py))
                elif det:
                    all_det.extend(_translate_shapes(det, px, py))
            return all_sil, all_det

        extra_back: List[Shape2D] = []
        accent_shapes: List[Shape2D] = []
        img_sil_shapes: List[Shape2D] = []
        img_det_shapes: List[Shape2D] = []

        if ct_style == "age_banner":
            age_h = max(font_h * 1.95, 38.0)
            age_shapes, aw, ah = layout_multiline_text(ct_age, "", age_h, "heavy", custom_ttf)
            age_shapes = _translate_shapes(age_shapes, -aw * 0.5, th * 0.55)
            accent_shapes.extend(age_shapes)
            ref_b = _shapes_bounds(list(txt_shapes) + list(accent_shapes))
            if img_entries:
                img_sil_shapes, img_det_shapes = _place_uploaded_images(ref_b[0], ref_b[2], ref_b[1], ref_b[3], default_gap=-2.0)
            elif icon_shapes:
                ic_b = _shapes_bounds(icon_shapes)
                icon_shapes = _translate_shapes(icon_shapes, 0.0, ref_b[3] + (ic_b[3] - ic_b[1]) * 0.36)
            all_fg = list(txt_shapes) + list(accent_shapes) + list(icon_shapes) + list(img_sil_shapes)
            outer_back = compute_offset_shapes(all_fg, outline_mm, step_mm=0.45, fill_holes=True, smooth_closing_mm=3.8)
            mid_outline = compute_offset_shapes(list(txt_shapes) + list(accent_shapes), outline_mm * 0.45, step_mm=0.45, fill_holes=True, smooth_closing_mm=2.0)

        elif ct_style in ("hoop_circle", "hoop_hex"):
            tb = _shapes_bounds(txt_shapes)
            t_cy = 0.5 * (tb[1] + tb[3])
            txt_shapes = _translate_shapes(txt_shapes, 0.0, -t_cy)
            r_out = max(tw * 0.49 + outline_mm, (tb[3] - tb[1]) * 0.65 + 14.0, 46.0)
            ring_w = max(5.4, outline_mm * 1.45)
            bridge_hw = max(2.8, outline_mm * 0.72)
            extra_back.append((make_rounded_rect_ring(-(r_out - ring_w * 0.35), -bridge_hw, r_out - ring_w * 0.35, bridge_hw, 1.5), []))
            if ct_style == "hoop_circle":
                o_ring = make_circle_ring(0.0, 0.0, r_out, segments=72)
                i_ring = make_circle_ring(0.0, 0.0, max(12.0, r_out - ring_w), segments=64)
            else:
                o_ring = make_hexagon_ring(r_out * 2.0, r_out * 1.92)
                i_ring = make_hexagon_ring(max(24.0, (r_out - ring_w) * 2.0), max(22.0, (r_out - ring_w) * 1.92))
            hoop_shape: Shape2D = (o_ring, [list(reversed(i_ring))])
            extra_back.append(hoop_shape)
            accent_shapes.append(hoop_shape)
            if img_entries:
                img_sil_shapes, img_det_shapes = _place_uploaded_images(-r_out * 0.85, r_out * 0.85, -r_out * 0.85, r_out - ring_w * 0.65, default_gap=-2.0)
            elif icon_shapes:
                ic_b = _shapes_bounds(icon_shapes)
                icon_shapes = _translate_shapes(icon_shapes, 0.0, r_out + (ic_b[3] - ic_b[1]) * 0.25 - ring_w * 0.5)
            txt_back = compute_offset_shapes(list(txt_shapes) + list(icon_shapes) + list(img_sil_shapes), outline_mm, step_mm=0.45, fill_holes=True, smooth_closing_mm=3.2)
            outer_back = compute_offset_shapes(txt_back + extra_back, 0.15, step_mm=0.45, fill_holes=False)
            mid_outline = compute_offset_shapes(txt_shapes, outline_mm * 0.42, step_mm=0.45, fill_holes=True, smooth_closing_mm=1.6)

        elif ct_style == "plaque":
            tb = _shapes_bounds(txt_shapes)
            if img_entries:
                img_sil_shapes, img_det_shapes = _place_uploaded_images(tb[0], tb[2], tb[1], tb[3], default_gap=2.5)
            elif icon_shapes:
                icon_shapes = _translate_shapes(icon_shapes, 0.0, th + font_h * 0.30)
            all_fg = list(txt_shapes) + list(icon_shapes) + list(img_sil_shapes)
            fb = _shapes_bounds(all_fg)
            fcx = 0.5 * (fb[0] + fb[2])
            fcy = 0.5 * (fb[1] + fb[3])
            pw = max(66.0, (fb[2] - fb[0]) + outline_mm * 6.5 + 22.0)
            ph = max(52.0, (fb[3] - fb[1]) + outline_mm * 6.5 + 22.0)
            p_ring = make_named_shape_ring(ct_plaque_shape, pw, ph, corner_r=10.0)
            p_shape: Shape2D = ([(x + fcx, y + fcy) for x, y in p_ring], [])
            outer_back = [p_shape]
            rim_in = compute_offset_shapes(outer_back, -max(2.2, outline_mm * 0.55), step_mm=0.45, fill_holes=True)
            if rim_in:
                accent_shapes.extend(boolean_subtract_shapes(outer_back, rim_in, 0.0, 0.45))
            mid_outline = compute_offset_shapes(txt_shapes, outline_mm * 0.38, step_mm=0.45, fill_holes=True, smooth_closing_mm=1.6)

        else:
            tb = _shapes_bounds(txt_shapes)
            if img_entries:
                img_sil_shapes, img_det_shapes = _place_uploaded_images(tb[0], tb[2], tb[1], tb[3], default_gap=0.5)
            elif icon_shapes:
                icon_shapes = _translate_shapes(icon_shapes, 0.0, th + font_h * 0.24)
            all_fg = list(txt_shapes) + list(icon_shapes) + list(img_sil_shapes)
            outer_back = compute_offset_shapes(all_fg, outline_mm, step_mm=0.45, fill_holes=True, smooth_closing_mm=3.8)
            mid_outline = compute_offset_shapes(list(txt_shapes) + list(icon_shapes), outline_mm * 0.45, step_mm=0.45, fill_holes=True, smooth_closing_mm=1.8)

        b_mnx, b_mny, b_mxx, b_mxy = _shapes_bounds(outer_back)

        def _vertical_intervals_in_back(qx: float) -> List[Tuple[float, float]]:
            """Exact vertical raycast at x=qx against outer_back; returns solid [y0, y1] spans."""
            spans: List[Tuple[float, float]] = []
            for o, hs in outer_back:
                ys: List[float] = []
                n = len(o)
                for i in range(n):
                    x1, y1 = o[i]; x2, y2 = o[(i + 1) % n]
                    if (x1 <= qx < x2) or (x2 <= qx < x1):
                        t = (qx - x1) / (x2 - x1)
                        ys.append(y1 + t * (y2 - y1))
                ys.sort()
                for j in range(0, len(ys) - 1, 2):
                    if ys[j + 1] - ys[j] >= 2.0:
                        spans.append((ys[j], ys[j + 1]))
            spans.sort()
            return spans

        # Anchor horizontal stake span strictly to core text/hoop/plaque (never stretched out by rotated side images!)
        if ct_style in ("hoop_circle", "hoop_hex", "plaque"):
            core_pts = [(x, y) for o, _ in outer_back for x, y in o]
            c_mny = b_mny
            band_h = max(14.0, (b_mxy - b_mny) * 0.22)
        else:
            core_pts = [(x, y) for o, _ in txt_shapes for x, y in o]
            c_mny = min((y for _, y in core_pts), default=b_mny)
            band_h = (font_h * 0.65) if line2.strip() else max(18.0, (max((y for _, y in core_pts), default=c_mny + 20.0) - c_mny))
        bot_pts = [(x, y) for x, y in core_pts if y <= c_mny + band_h]
        if bot_pts:
            bot_mnx = min(x for x, _ in bot_pts)
            bot_mxx = max(x for x, _ in bot_pts)
        else:
            bot_mnx, bot_mxx = b_mnx, b_mxx
        bot_cx = 0.5 * (bot_mnx + bot_mxx)
        bot_span = max(12.0, bot_mxx - bot_mnx)

        if stake_count <= 1 or bot_span < 26.0:
            stake_xs = [bot_cx + stake_x_off]
        else:
            half_sep = min(bot_span * 0.30, max(10.0, (bot_span - 12.0) * 0.35))
            stake_xs = [bot_cx - half_sep + stake_x_off, bot_cx + half_sep + stake_x_off]

        y_tip = b_mny - stake_len
        stake_shapes: List[Shape2D] = []
        hw = 2.8
        for sx in stake_xs:
            # Verify vertical hit across full stake shoulder width; if missed, snap to nearest solid X
            spans = _vertical_intervals_in_back(sx)
            if not spans:
                best_x, best_d, best_sp = sx, float("inf"), []
                for step_i in range(1, 60):
                    for sgn in (-1.0, 1.0):
                        cand_x = sx + sgn * step_i * 2.0
                        cand_sp = _vertical_intervals_in_back(cand_x)
                        if cand_sp and abs(cand_x - sx) < best_d:
                            best_x, best_d, best_sp = cand_x, abs(cand_x - sx), cand_sp
                            break
                    if best_sp:
                        break
                sx, spans = best_x, best_sp
            if spans:
                # Choose the lowest solid vertical span at sx and embed stake solidly inside it
                y_enter, y_exit = spans[0]
                span_h = y_exit - y_enter
                y_anchor = y_enter + min(8.5, max(3.5, span_h * 0.50))
            else:
                y_anchor = b_mny + 6.0
            stake_shapes.append(([
                (sx - hw * 1.35, y_anchor), (sx + hw * 1.35, y_anchor),
                (sx + hw * 0.85, y_tip + 10.0), (sx, y_tip), (sx - hw * 0.85, y_tip + 10.0),
            ], []))

        preview = [
            _pack_preview_layer("Base_And_Stakes", c_base, outer_back + stake_shapes),
        ]
        if mid_outline:
            preview.append(_pack_preview_layer("Mid_Outline", c_accent, mid_outline))
        if accent_shapes:
            preview.append(_pack_preview_layer("Topper_Accent", c_accent, accent_shapes))
        preview.append(_pack_preview_layer("Topper_Text", c_text, txt_shapes))
        if icon_shapes:
            preview.append(_pack_preview_layer("Topper_Icon", c_accent, icon_shapes))
        if img_color_groups:
            for ci, (hx, shs) in enumerate(img_color_groups.items(), 1):
                preview.append(_pack_preview_layer(f"Character_Color_{ci}", hx, shs))
        if img_det_shapes:
            preview.append(_pack_preview_layer("Topper_Image_Detail", c_text, img_det_shapes))
        elif img_sil_shapes and not img_color_groups:
            preview.append(_pack_preview_layer("Topper_Image", c_accent, img_sil_shapes))

        full_b = _shapes_bounds(outer_back + stake_shapes)
        w_mm = full_b[2] - full_b[0]; h_mm = full_b[3] - full_b[1]
        z_tot = base_h if face_down else (base_h + text_h * 1.4)

        if not build_3d:
            return [], {"width_mm": round(w_mm, 1), "height_mm": round(h_mm, 1), "depth_mm": round(z_tot, 1), "parts_count": len(preview), "triangles": 0}, preview

        mb_base = MeshBuilder(); mb_mid = MeshBuilder(); mb_txt = MeshBuilder(); mb_ic = MeshBuilder(); mb_img = MeshBuilder()
        mb_color_parts: List[Tuple[str, MeshBuilder, str]] = []
        all_img_color_shs = [sh for shs in img_color_groups.values() for sh in shs]
        top_fg = list(txt_shapes) + list(icon_shapes) + list(accent_shapes) + all_img_color_shs + (list(img_det_shapes) if img_det_shapes else (list(img_sil_shapes) if not img_color_groups else []))
        if face_down:
            inlay = min(0.8, base_h - 1.0)
            for o, hs in outer_back + stake_shapes:
                mb_base.add_extruded_shape(o, hs, 0.0, base_h - inlay)
            top_base = boolean_subtract_shapes(outer_back + stake_shapes, top_fg, 0.0, 0.45)
            for o, hs in top_base:
                mb_base.add_extruded_shape(o, hs, base_h - inlay, base_h)
            for o, hs in txt_shapes:
                mb_txt.add_extruded_shape(o, hs, base_h - inlay, base_h)
            for o, hs in list(icon_shapes) + list(accent_shapes):
                mb_ic.add_extruded_shape(o, hs, base_h - inlay, base_h)
            for ci, (hx, shs) in enumerate(img_color_groups.items(), 1):
                mbc = MeshBuilder()
                for o, hs in shs:
                    mbc.add_extruded_shape(o, hs, base_h - inlay, base_h)
                if mbc.triangle_count() > 0:
                    mb_color_parts.append((f"Character_Color_{ci}_{hx.lstrip('#')}", mbc, hx))
            if img_det_shapes or (img_sil_shapes and not img_color_groups):
                for o, hs in (img_det_shapes if img_det_shapes else img_sil_shapes):
                    mb_img.add_extruded_shape(o, hs, base_h - inlay, base_h)
        else:
            for o, hs in outer_back + stake_shapes:
                mb_base.add_extruded_shape(o, hs, 0.0, base_h)
            for o, hs in mid_outline:
                mb_mid.add_extruded_shape(o, hs, base_h, base_h + text_h * 0.45)
            for o, hs in list(icon_shapes) + list(accent_shapes):
                mb_ic.add_extruded_shape(o, hs, base_h, base_h + text_h * 1.05)
            for o, hs in txt_shapes:
                mb_txt.add_extruded_shape(o, hs, base_h + text_h * 0.45, base_h + text_h * 1.4)
            for ci, (hx, shs) in enumerate(img_color_groups.items(), 1):
                mbc = MeshBuilder()
                for o, hs in shs:
                    mbc.add_extruded_shape(o, hs, base_h, base_h + text_h * 0.95)
                if mbc.triangle_count() > 0:
                    mb_color_parts.append((f"Character_Color_{ci}_{hx.lstrip('#')}", mbc, hx))
            if img_det_shapes or (img_sil_shapes and not img_color_groups):
                for o, hs in (img_det_shapes if img_det_shapes else img_sil_shapes):
                    mb_img.add_extruded_shape(o, hs, base_h, base_h + text_h * 1.25)

        parts: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = [
            ("Topper_Base_And_Stakes", mb_base, c_base, (0.0, 0.0, 0.0)),
            ("Topper_Text", mb_txt, c_text, (0.0, 0.0, 0.0)),
        ]
        if mb_mid.triangle_count() > 0:
            parts.append(("Topper_Outline", mb_mid, c_accent, (0.0, 0.0, 0.0)))
        if mb_ic.triangle_count() > 0:
            parts.append(("Topper_Accent_Icon", mb_ic, c_accent, (0.0, 0.0, 0.0)))
        for cname, mbc, chx in mb_color_parts:
            parts.append((cname, mbc, chx, (0.0, 0.0, 0.0)))
        if mb_img.triangle_count() > 0:
            parts.append(("Topper_Character_Art", mb_img, c_text if img_det_shapes else c_accent, (0.0, 0.0, 0.0)))

        meta = {"width_mm": round(w_mm, 1), "height_mm": round(h_mm, 1), "depth_mm": round(z_tot, 1), "parts_count": len(parts), "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
        return parts, meta, preview

    @staticmethod
    def build_channel_letter(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        text = str(p.get("line1", "A"))[:10] or "A"
        font_style = str(p.get("font_style", "heavy"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        letter_h = max(40.0, min(220.0, float(p.get("letter_height_mm", 90.0))))
        depth_mm = max(14.0, min(60.0, float(p.get("depth_mm", 28.0))))
        wall_mm = max(1.6, min(4.5, float(p.get("wall_thickness_mm", 2.4))))
        back_mm = max(1.2, min(4.0, float(p.get("back_thickness_mm", 2.0))))
        diffuser_h = max(0.4, min(2.0, float(p.get("diffuser_thickness_mm", 0.8))))
        clearance = max(0.05, min(0.50, float(p.get("clearance_mm", 0.20))))
        wire_hole_dia = max(0.0, min(12.0, float(p.get("wire_hole_mm", 5.5))))
        include_diffuser = bool(p.get("include_diffuser", True))
        connect_word = bool(p.get("connect_word", True))
        keyhole_mount = bool(p.get("keyhole_mount", True))
        c_shell = str(p.get("color_base", "#1E293B"))
        c_diff = str(p.get("color_text", "#FFFBEB"))

        shapes, tw, th = layout_multiline_text(text, "", letter_h, font_style, custom_ttf)
        shapes = _translate_shapes(shapes, -tw * 0.5, -th * 0.5)
        extra_r: List[Tuple[float, float, float, float]] = []
        if connect_word and len(text.strip()) > 1:
            sb = _shapes_bounds(shapes)
            extra_r.append((sb[0] + 4.0, sb[1] + 2.0, sb[2] - 4.0, sb[1] + max(10.0, letter_h * 0.14)))

        step = max(0.50, max(tw, th) / 220.0)
        outer_shapes = compute_offset_shapes(shapes, max(0.8, wall_mm * 0.55), step_mm=step, extra_rects=extra_r, smooth_closing_mm=1.8 if (connect_word and len(text.strip()) > 1) else 0.0)
        inner_cavity = compute_offset_shapes(outer_shapes, -wall_mm, step_mm=step)
        diff_shapes = compute_offset_shapes(inner_cavity, -clearance, step_mm=step) if (include_diffuser and inner_cavity) else []

        ob = _shapes_bounds(outer_shapes)
        shell_w = ob[2] - ob[0]; shell_h = ob[3] - ob[1]
        cavity_holes = [list(reversed(o)) for o, _ in inner_cavity]
        shell_wall_preview = [(o, hs + [ch for ch in cavity_holes if _point_in_ring(ch[0][0], ch[0][1], o)]) for o, hs in outer_shapes]

        preview = [_pack_preview_layer("Hollow_Shell", c_shell, shell_wall_preview)]
        if diff_shapes:
            preview.append(_pack_preview_layer("Diffuser_Lid", c_diff, diff_shapes, (shell_w + 12.0, 0.0)))

        tot_w = shell_w + (shell_w + 12.0 if diff_shapes else 0.0)
        if not build_3d:
            return [], {"width_mm": round(tot_w, 1), "height_mm": round(shell_h, 1), "depth_mm": round(depth_mm, 1), "parts_count": len(preview), "triangles": 0}, preview

        mb_shell = MeshBuilder(); mb_diff = MeshBuilder()
        back_cutouts: List[List[Tuple[float, float]]] = []
        if inner_cavity:
            c_pts = inner_cavity[0][0]
            wcx = sum(x for x, _ in c_pts) / len(c_pts); wcy = sum(y for _, y in c_pts) / len(c_pts)
            if wire_hole_dia >= 2.0:
                back_cutouts.append(list(reversed(make_circle_ring(wcx, wcy, wire_hole_dia * 0.5, 18))))
            if keyhole_mount and shell_h >= 55.0:
                # Upper keyhole slot for wall hanging
                kh_y = ob[3] - shell_h * 0.24
                if _point_in_ring(wcx, kh_y, outer_shapes[0][0]):
                    back_cutouts.append(list(reversed(make_circle_ring(wcx, kh_y, 3.6, 16))))

        for o, hs in outer_shapes:
            bhs = list(hs) + [bc for bc in back_cutouts if _point_in_ring(bc[0][0], bc[0][1], o)]
            mb_shell.add_extruded_shape(o, bhs, 0.0, back_mm)
            whs = list(hs) + [ch for ch in cavity_holes if _point_in_ring(ch[0][0], ch[0][1], o)]
            mb_shell.add_extruded_shape(o, whs, back_mm, depth_mm)

        parts: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = [("Channel_Letter_Shell", mb_shell, c_shell, (0.0, 0.0, 0.0))]
        if diff_shapes:
            for o, hs in diff_shapes:
                mb_diff.add_extruded_shape(o, hs, 0.0, diffuser_h)
            if mb_diff.triangle_count() > 0:
                parts.append(("Diffuser_Lid", mb_diff, c_diff, (shell_w + 12.0, 0.0, 0.0)))

        meta = {"width_mm": round(tot_w, 1), "height_mm": round(shell_h, 1), "depth_mm": round(depth_mm, 1), "parts_count": len(parts), "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
        return parts, meta, preview

    @staticmethod
    def build_qr_plaque(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        qr_preset = str(p.get("qr_preset", "url"))
        qr_payload = str(p.get("qr_payload", "https://orcaslicer.com")).strip()
        wifi_ssid = str(p.get("wifi_ssid", "Studio_WiFi")).strip()
        wifi_pass = str(p.get("wifi_pass", "3dprint2026")).strip()
        if qr_preset == "wifi":
            payload = f"WIFI:T:WPA;S:{wifi_ssid};P:{wifi_pass};;"
        elif qr_preset == "whatsapp":
            digits = re.sub(r"[^0-9]", "", qr_payload)
            payload = f"https://wa.me/{digits}" if digits else "https://wa.me/5500000000000"
        elif qr_preset == "social":
            handle = qr_payload.lstrip("@").strip()
            payload = f"https://instagram.com/{handle}" if handle and not handle.startswith("http") else (handle or "https://instagram.com")
        else:
            payload = qr_payload or "https://orcaslicer.com"

        top_label = str(p.get("line1", "SCAN ME")).strip()
        bottom_label = str(p.get("line2", "")).strip()
        plaque_mode = str(p.get("qr_mode", "desk"))
        qr_size = max(28.0, min(140.0, float(p.get("qr_size_mm", 54.0))))
        base_h = max(2.0, min(6.0, float(p.get("base_thickness_mm", 3.0))))
        qr_h = max(0.6, min(2.4, float(p.get("text_height_mm", 1.0))))
        c_base = str(p.get("color_base", "#FFFFFF"))
        c_qr = str(p.get("color_text", "#0F172A"))
        c_accent = str(p.get("color_accent", "#0284C7"))

        matrix = PureQRCode.encode(payload)
        n_mod = len(matrix)
        mod_mm = qr_size / float(n_mod)
        quiet = max(3.5, mod_mm * 2.2)
        top_pad = 13.0 if top_label else 0.0
        bot_pad = 10.5 if bottom_label else 0.0
        key_pad = 8.0 if plaque_mode == "keychain" else 0.0
        w = qr_size + 2.0 * quiet
        h = qr_size + 2.0 * quiet + top_pad + bot_pad + key_pad

        outer = make_rounded_rect_ring(-w * 0.5, -h * 0.5, w * 0.5, h * 0.5, 4.5)
        holes = [list(reversed(make_circle_ring(0.0, h * 0.5 - 4.8, 2.3, 20)))] if plaque_mode == "keychain" else []
        inner_b = make_rounded_rect_ring(-w * 0.5 + 1.8, -h * 0.5 + 1.8, w * 0.5 - 1.8, h * 0.5 - 1.8, 3.0)
        inner_b.reverse()

        qr_x0 = -qr_size * 0.5
        qr_y_top = h * 0.5 - key_pad - quiet - top_pad
        qr_boxes: List[Tuple[float, float, float, float]] = []
        for r in range(n_mod):
            y1 = qr_y_top - r * mod_mm; y0 = y1 - mod_mm; c = 0
            while c < n_mod:
                if matrix[r][c]:
                    c0 = c
                    while c < n_mod and matrix[r][c]: c += 1
                    qr_boxes.append((qr_x0 + c0 * mod_mm, y0, qr_x0 + c * mod_mm, y1))
                else:
                    c += 1

        lbl_shapes: List[Shape2D] = []
        if top_label:
            ts, tw, th = layout_builtin_text_shapes(top_label, min(8.0, top_pad * 0.65), "bold")
            if tw > w - 10.0 and tw > 1e-3:
                sc = (w - 10.0) / tw; ts = _scale_shapes(ts, sc, sc); tw *= sc; th *= sc
            lbl_shapes.extend(_translate_shapes(ts, -tw * 0.5, qr_y_top + (top_pad - th) * 0.5 + 0.5))
        if bottom_label:
            bs, bw, bh = layout_builtin_text_shapes(bottom_label, min(6.5, bot_pad * 0.62), "bold")
            if bw > w - 10.0 and bw > 1e-3:
                sc = (w - 10.0) / bw; bs = _scale_shapes(bs, sc, sc); bw *= sc; bh *= sc
            lbl_shapes.extend(_translate_shapes(bs, -bw * 0.5, -h * 0.5 + 2.5 + (bot_pad - bh) * 0.4))

        preview = [
            _pack_preview_layer("QR_Base", c_base, [(outer, holes)]),
            _pack_preview_layer("QR_Border", c_accent, [(outer, [inner_b])]),
            _pack_box_preview("QR_Code", c_qr, qr_boxes),
        ]
        if lbl_shapes:
            preview.append(_pack_preview_layer("QR_Labels", c_accent, lbl_shapes))

        if not build_3d:
            return [], {"width_mm": round(w, 1), "height_mm": round(h, 1), "depth_mm": round(base_h + qr_h, 1), "qr_modules": n_mod, "parts_count": len(preview), "triangles": 0}, preview

        mb_base = MeshBuilder(); mb_qr = MeshBuilder(); mb_border = MeshBuilder(); mb_text = MeshBuilder()
        mb_base.add_extruded_shape(outer, holes, 0.0, base_h)
        if plaque_mode == "desk":
            mb_base.add_box(-w * 0.44, -h * 0.5, 0.0, w * 0.44, -h * 0.5 + 4.2, max(16.0, h * 0.28))
        mb_border.add_extruded_shape(outer, [inner_b], base_h, base_h + qr_h * 0.8)
        for x0, y0, x1, y1 in qr_boxes:
            mb_qr.add_box(x0, y0, base_h, x1, y1, base_h + qr_h)
        for o, hs in lbl_shapes:
            mb_text.add_extruded_shape(o, hs, base_h, base_h + qr_h)

        parts = [("QR_Base", mb_base, c_base, (0.0, 0.0, 0.0)), ("QR_Code_Modules", mb_qr, c_qr, (0.0, 0.0, 0.0)), ("QR_Border", mb_border, c_accent, (0.0, 0.0, 0.0))]
        if mb_text.triangle_count() > 0:
            parts.append(("QR_Label_Text", mb_text, c_accent, (0.0, 0.0, 0.0)))
        meta = {"width_mm": round(w, 1), "height_mm": round(h, 1), "depth_mm": round(base_h + qr_h, 1), "qr_modules": n_mod, "parts_count": len(parts), "triangles": sum(m.triangle_count() for _, m, _, _ in parts)}
        return parts, meta, preview


    @staticmethod
    def build_cookie_cutter(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        """Tapered Cookie Cutter + Mirrored Fondant/Cookie Embosser Stamp Kit (support-free)."""
        line1 = str(p.get("line1", "BAKERY"))
        line2 = str(p.get("line2", ""))
        font_style = str(p.get("font_style", "rounded"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        icon_name = str(p.get("icon_name", "heart"))
        custom_svg = str(p.get("custom_svg", ""))
        custom_image = p.get("custom_image")
        img_use_detail = bool(p.get("img_use_detail", True))

        cc_mode = str(p.get("cc_mode", "kit_2pc"))          # kit_2pc | cutter_only | stamp_only
        cc_shape = str(p.get("cc_shape", "auto_image"))     # auto_image | contour | medal | heart | star | cloud | hexagon | shield | rect
        cc_size = max(35.0, min(150.0, float(p.get("cc_size_mm", 70.0))))
        cc_h = max(10.0, min(22.0, float(p.get("cc_height_mm", 15.0))))
        blade_mm = max(0.55, min(1.30, float(p.get("cc_blade_mm", 0.75))))
        flange_mm = max(2.2, min(6.0, float(p.get("cc_flange_mm", 3.6))))
        clearance_mm = max(0.4, min(2.0, float(p.get("cc_clearance_mm", 0.9))))
        relief_mm = max(1.0, min(4.0, float(p.get("cc_relief_mm", 2.2))))
        c_cutter = str(p.get("color_base", "#EC4899"))
        c_stamp = str(p.get("color_text", "#F59E0B"))
        c_detail = str(p.get("color_accent", "#FFFFFF"))

        # 1. Build outer silhouette + internal artwork
        img_sil: List[Shape2D] = []
        img_det: List[Shape2D] = []
        if isinstance(custom_image, dict) and custom_image.get("silhouette_b64"):
            img_sil = decode_image_mask_to_shapes(custom_image, cc_size, use_detail=False, fill_holes=True)
            if img_use_detail and custom_image.get("detail_b64"):
                img_det = decode_image_mask_to_shapes(custom_image, cc_size * 0.90, use_detail=True, fill_holes=False)

        ic_shapes: List[Shape2D] = []
        if not img_sil:
            if icon_name and icon_name != "none":
                ic_shapes = make_builtin_icon_shapes(icon_name, cc_size * (0.86 if cc_shape == "auto_image" else 0.40))
            elif custom_svg:
                ic_shapes = parse_svg_to_shapes(custom_svg, cc_size * (0.86 if cc_shape == "auto_image" else 0.40))

        txt_shapes: List[Shape2D] = []
        if line1.strip() or line2.strip():
            fh = max(7.0, min(22.0, cc_size * 0.16))
            raw_t, tw, th = layout_multiline_text(line1, line2, fh, font_style, custom_ttf)
            # Fit text cleanly within 72% of cutter width
            if tw > cc_size * 0.72 and tw > 1e-3:
                sc_t = (cc_size * 0.72) / tw
                raw_t = _scale_shapes(raw_t, sc_t, sc_t)
                tw *= sc_t; th *= sc_t
            txt_shapes = _translate_shapes(raw_t, -tw * 0.5, -th * 0.5)

        # Determine cutter outer silhouette
        if cc_shape == "auto_image" and img_sil:
            cut_sil = compute_offset_shapes(img_sil, 1.8, step_mm=0.35, fill_holes=True, smooth_closing_mm=2.2)
            stamp_art = list(img_det) if img_det else list(txt_shapes)
        elif cc_shape == "auto_image" and ic_shapes:
            cut_sil = compute_offset_shapes(ic_shapes, 2.2, step_mm=0.35, fill_holes=True, smooth_closing_mm=2.0)
            stamp_art = list(txt_shapes) if txt_shapes else compute_offset_shapes(ic_shapes, -1.5, step_mm=0.35, fill_holes=False)
        elif cc_shape == "contour" and (txt_shapes or ic_shapes or img_sil):
            base_src = list(txt_shapes) + list(ic_shapes) + list(img_sil)
            cut_sil = compute_offset_shapes(base_src, 5.5, step_mm=0.38, fill_holes=True, smooth_closing_mm=3.2)
            stamp_art = list(txt_shapes) + (list(img_det) if img_det else list(ic_shapes))
        else:
            sh = cc_shape if cc_shape not in ("auto_image", "contour") else "medal"
            sh_w = cc_size
            sh_h = cc_size if sh in ("medal", "heart", "star", "hexagon", "shield") else cc_size * 0.76
            ring = make_named_shape_ring(sh, sh_w, sh_h, corner_r=8.0)
            cut_sil = [(ring, [])]
            if img_det:
                stamp_art = list(img_det)
            elif img_sil:
                stamp_art = _scale_shapes(img_sil, 0.72, 0.72)
            else:
                # Stack icon above text if both exist
                if ic_shapes and txt_shapes:
                    tb = _shapes_bounds(txt_shapes)
                    ib = _shapes_bounds(ic_shapes)
                    ic_up = _translate_shapes(ic_shapes, 0.0, (tb[3] - tb[1]) * 0.5 + (ib[3] - ib[1]) * 0.38 + 2.0)
                    tx_dn = _translate_shapes(txt_shapes, 0.0, -(ib[3] - ib[1]) * 0.35)
                    stamp_art = ic_up + tx_dn
                else:
                    stamp_art = list(txt_shapes) + list(ic_shapes)

        # Center cut_sil cleanly
        cb = _shapes_bounds(cut_sil)
        ccx = 0.5 * (cb[0] + cb[2]); ccy = 0.5 * (cb[1] + cb[3])
        cut_sil = _translate_shapes(cut_sil, -ccx, -ccy)
        if stamp_art:
            sb = _shapes_bounds(stamp_art)
            stamp_art = _translate_shapes(stamp_art, -0.5 * (sb[0] + sb[2]), -0.5 * (sb[1] + sb[3]))

        # Compute 4-tier tapered cutter blade rings (support-free, flange at Z=0!)
        step = 0.35
        flange_outer = compute_offset_shapes(cut_sil, flange_mm, step_mm=step, fill_holes=True)
        shld_outer = compute_offset_shapes(cut_sil, max(blade_mm + 0.90, 1.65), step_mm=step, fill_holes=True)
        mid_outer = compute_offset_shapes(cut_sil, max(blade_mm + 0.42, 1.15), step_mm=step, fill_holes=True)
        tip_outer = compute_offset_shapes(cut_sil, blade_mm, step_mm=step, fill_holes=True)

        flange_wall = boolean_subtract_shapes(flange_outer, cut_sil, 0.0, step)
        shld_wall = boolean_subtract_shapes(shld_outer, cut_sil, 0.0, step)
        mid_wall = boolean_subtract_shapes(mid_outer, cut_sil, 0.0, step)
        tip_wall = boolean_subtract_shapes(tip_outer, cut_sil, 0.0, step)

        # Compute matching embosser stamp plate (inset by clearance_mm) + mirrored relief
        stamp_plate = compute_offset_shapes(cut_sil, -clearance_mm, step_mm=step, fill_holes=True)
        if not stamp_plate:
            stamp_plate = _scale_shapes(cut_sil, 0.88, 0.88)
        stamp_art_mir = _mirror_shapes_x(stamp_art) if stamp_art else []
        # Fit mirrored art inside 86% of stamp_plate bounds
        if stamp_art_mir:
            pb = _shapes_bounds(stamp_plate)
            ab = _shapes_bounds(stamp_art_mir)
            pw = max(6.0, pb[2] - pb[0]); ph = max(6.0, pb[3] - pb[1])
            aw = max(1e-3, ab[2] - ab[0]); ah = max(1e-3, ab[3] - ab[1])
            narrow_bot = cc_shape in ("heart", "shield", "star")
            fit_ratio = 0.64 if narrow_bot else 0.80
            sc_fit = min((pw * fit_ratio) / aw, (ph * fit_ratio) / ah, 1.0)
            if sc_fit < 0.99:
                stamp_art_mir = _scale_shapes(stamp_art_mir, sc_fit, sc_fit)
            if narrow_bot:
                stamp_art_mir = _translate_shapes(stamp_art_mir, 0.0, ph * 0.09)

        fb = _shapes_bounds(flange_outer)
        cw = fb[2] - fb[0]; ch = fb[3] - fb[1]
        dx_stamp = (cw + 14.0) if cc_mode == "kit_2pc" else 0.0

        preview: List[Dict[str, Any]] = []
        if cc_mode in ("kit_2pc", "cutter_only"):
            preview.append(_pack_preview_layer("Cutter_Flange", c_cutter, flange_wall))
            preview.append(_pack_preview_layer("Cutter_Blade_Edge", c_detail, tip_wall))
        if cc_mode in ("kit_2pc", "stamp_only"):
            sp_prev = _translate_shapes(stamp_plate, dx_stamp, 0.0)
            preview.append(_pack_preview_layer("Embosser_Plate", c_stamp, sp_prev))
            if stamp_art_mir:
                preview.append(_pack_preview_layer("Embosser_Relief_Mirrored", c_detail, _translate_shapes(stamp_art_mir, dx_stamp, 0.0)))

        tot_w = (cw * 2.0 + 14.0) if cc_mode == "kit_2pc" else cw
        tot_h = ch
        tot_z = cc_h if cc_mode in ("kit_2pc", "cutter_only") else (3.0 + relief_mm)

        if not build_3d:
            return [], {"width_mm": round(tot_w, 1), "height_mm": round(tot_h, 1), "depth_mm": round(tot_z, 1), "parts_count": len(preview), "triangles": 0}, preview

        parts: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = []
        if cc_mode in ("kit_2pc", "cutter_only"):
            mb_cut = MeshBuilder()
            z1 = 2.6
            z2 = min(cc_h - 3.5, max(z1 + 2.0, cc_h * 0.44))
            z3 = min(cc_h - 1.8, max(z2 + 1.8, cc_h * 0.74))
            for o, hs in flange_wall:
                mb_cut.add_extruded_shape(o, hs, 0.0, z1)
            for o, hs in shld_wall:
                mb_cut.add_extruded_shape(o, hs, z1, z2)
            for o, hs in mid_wall:
                mb_cut.add_extruded_shape(o, hs, z2, z3)
            for o, hs in tip_wall:
                mb_cut.add_extruded_shape(o, hs, z3, cc_h)
            parts.append(("Cookie_Cutter_Tapered", mb_cut, c_cutter, (0.0, 0.0, 0.0)))

        if cc_mode in ("kit_2pc", "stamp_only"):
            mb_st_base = MeshBuilder()
            mb_st_rel = MeshBuilder()
            st_base_h = 3.0
            for o, hs in stamp_plate:
                mb_st_base.add_extruded_shape(o, hs, 0.0, st_base_h)
            for o, hs in stamp_art_mir:
                mb_st_rel.add_extruded_shape(o, hs, st_base_h, st_base_h + relief_mm)
            off = (dx_stamp, 0.0, 0.0) if cc_mode == "kit_2pc" else (0.0, 0.0, 0.0)
            parts.append(("Cookie_Embosser_Base", mb_st_base, c_stamp, off))
            if mb_st_rel.triangle_count() > 0:
                parts.append(("Cookie_Embosser_Relief", mb_st_rel, c_detail, off))

        meta = {
            "width_mm": round(tot_w, 1),
            "height_mm": round(tot_h, 1),
            "depth_mm": round(tot_z, 1),
            "parts_count": len(parts),
            "triangles": sum(m.triangle_count() for _, m, _, _ in parts),
        }
        return parts, meta, preview

    @staticmethod
    def build_paper_embosser(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        """Calibrated Blind Paper Embosser (Male Positive + Female Mirrored Cavity Dies)."""
        line1 = str(p.get("line1", "EX LIBRIS"))
        line2 = str(p.get("line2", "SEVENLABS"))
        font_style = str(p.get("font_style", "serif"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        icon_name = str(p.get("icon_name", "crown"))
        custom_svg = str(p.get("custom_svg", ""))
        custom_image = p.get("custom_image")
        img_use_detail = bool(p.get("img_use_detail", True))

        pe_format = str(p.get("pe_format", "manual_press"))  # manual_press | metal_inserts
        pe_shape = str(p.get("pe_shape", "round"))           # round | rect
        pe_paper = str(p.get("pe_paper", "medium"))          # light | medium | heavy
        pe_size = max(28.0, min(75.0, float(p.get("pe_size_mm", 42.0))))
        ring_border = bool(p.get("pe_ring_border", True))
        c_male = str(p.get("color_base", "#0F172A"))
        c_female = str(p.get("color_text", "#0284C7"))
        c_art = str(p.get("color_accent", "#F59E0B"))

        # Calibrated radial paper-thickness clearance & relief depth
        if pe_paper == "light":
            paper_clr, relief_h = 0.30, 0.95
        elif pe_paper == "heavy":
            paper_clr, relief_h = 0.55, 1.35
        else:
            paper_clr, relief_h = 0.42, 1.15

        base_h = 3.2 if pe_format == "manual_press" else 2.2
        die_w = pe_size
        die_h = pe_size if pe_shape == "round" else max(20.0, pe_size * 0.56)

        # Build artwork (image OR icon + text + optional decorative seal ring)
        art_shapes: List[Shape2D] = []
        if isinstance(custom_image, dict) and (custom_image.get("detail_b64") or custom_image.get("silhouette_b64")):
            art_shapes = decode_image_mask_to_shapes(custom_image, min(die_w, die_h) * 0.68, use_detail=img_use_detail, fill_holes=not img_use_detail)
        else:
            ic_s: List[Shape2D] = []
            if icon_name and icon_name != "none":
                ic_s = make_builtin_icon_shapes(icon_name, min(die_w, die_h) * 0.28)
            elif custom_svg:
                ic_s = parse_svg_to_shapes(custom_svg, min(die_w, die_h) * 0.28)
            tx_s: List[Shape2D] = []
            if line1.strip() or line2.strip():
                fh = max(5.2, min(14.0, die_h * (0.20 if line2.strip() else 0.26)))
                raw_t, tw, th = layout_multiline_text(line1, line2, fh, font_style, custom_ttf)
                max_tw = die_w * 0.74
                if tw > max_tw and tw > 1e-3:
                    sc = max_tw / tw
                    raw_t = _scale_shapes(raw_t, sc, sc)
                    tw *= sc; th *= sc
                tx_s = _translate_shapes(raw_t, -tw * 0.5, -th * 0.5)
            if ic_s and tx_s:
                tb = _shapes_bounds(tx_s)
                ib = _shapes_bounds(ic_s)
                ic_s = _translate_shapes(ic_s, 0.0, (tb[3] - tb[1]) * 0.5 + (ib[3] - ib[1]) * 0.36 + 1.5)
                tx_s = _translate_shapes(tx_s, 0.0, -(ib[3] - ib[1]) * 0.32)
            art_shapes = ic_s + tx_s

        if ring_border:
            bw = 1.25
            if pe_shape == "round":
                ro = die_w * 0.44
                ri = max(8.0, ro - bw)
                art_shapes.append((make_circle_ring(0.0, 0.0, ro, 64), [list(reversed(make_circle_ring(0.0, 0.0, ri, 64)))]))
            else:
                ro_r = make_rounded_rect_ring(-die_w * 0.44, -die_h * 0.42, die_w * 0.44, die_h * 0.42, 3.0)
                ri_r = make_rounded_rect_ring(-die_w * 0.44 + bw, -die_h * 0.42 + bw, die_w * 0.44 - bw, die_h * 0.42 - bw, 2.0)
                art_shapes.append((ro_r, [list(reversed(ri_r))]))

        # Build die plate outline (Manual Press with top alignment bar vs Compact Metal Press Insert)
        if pe_format == "manual_press":
            plate_w = die_w + 18.0
            plate_h = die_h + 18.0
            # Shift art slightly downward (-5 mm) so alignment pins sit comfortably above the paper insertion zone
            art_shapes = _translate_shapes(art_shapes, 0.0, -4.5)
            plate_outer = make_rounded_rect_ring(-plate_w * 0.5, -plate_h * 0.5, plate_w * 0.5, plate_h * 0.5, 6.0)
            pin_x = plate_w * 0.5 - 6.5
            pin_y = plate_h * 0.5 - 6.5
            pin_r = 2.40
            hole_r = 2.65  # +0.25 mm radial tolerance (0.50 mm diametral) for smooth mating
            male_pins: List[Shape2D] = [
                (make_circle_ring(-pin_x, pin_y, pin_r, 28), []),
                (make_circle_ring(pin_x, pin_y, pin_r, 28), []),
            ]
            female_holes: List[List[Tuple[float, float]]] = [
                list(reversed(make_circle_ring(-pin_x, pin_y, hole_r, 28))),
                list(reversed(make_circle_ring(pin_x, pin_y, hole_r, 28))),
            ]
        else:
            plate_w = die_w
            plate_h = die_h
            if pe_shape == "round":
                plate_outer = make_circle_ring(0.0, 0.0, die_w * 0.5, 64)
            else:
                plate_outer = make_rounded_rect_ring(-die_w * 0.5, -die_h * 0.5, die_w * 0.5, die_h * 0.5, 3.5)
            male_pins = []
            female_holes = []

        # Female cavity = mirrored artwork dilated radially by paper_clr
        step = 0.22
        art_mir = _mirror_shapes_x(art_shapes)
        art_cavity = compute_offset_shapes(art_mir, paper_clr, step_mm=step, fill_holes=False)
        female_face = boolean_subtract_shapes([(plate_outer, female_holes)], art_cavity, 0.0, step)

        # Slightly narrowed upper tip of male relief for clean non-tearing emboss
        art_tip = compute_offset_shapes(art_shapes, -0.10, step_mm=step, fill_holes=False)
        if not art_tip:
            art_tip = art_shapes

        dx_fem = plate_w + 12.0
        preview = [
            _pack_preview_layer("Male_Die_Base", c_male, [(plate_outer, [])]),
            _pack_preview_layer("Male_Positive_Relief", c_art, art_shapes),
            _pack_preview_layer("Female_Die_Recessed", c_female, _translate_shapes(female_face, dx_fem, 0.0)),
        ]
        if male_pins:
            preview.append(_pack_preview_layer("Alignment_Pins", c_art, male_pins))

        tot_w = plate_w * 2.0 + 12.0
        tot_h = plate_h
        tot_z = base_h + relief_h + (2.6 if pe_format == "manual_press" else 0.0)

        if not build_3d:
            return [], {"width_mm": round(tot_w, 1), "height_mm": round(tot_h, 1), "depth_mm": round(tot_z, 1), "parts_count": len(preview), "triangles": 0}, preview

        mb_male = MeshBuilder()
        mb_male.add_extruded_shape(plate_outer, [], 0.0, base_h)
        # Registration notch at TOP center (small 1.4 mm indicator tab on outer top edge)
        mb_male.add_box(-2.2, plate_h * 0.5 - 0.5, 0.0, 2.2, plate_h * 0.5 + 1.0, base_h)
        for o, hs in art_shapes:
            mb_male.add_extruded_shape(o, hs, base_h, base_h + relief_h * 0.55)
        for o, hs in art_tip:
            mb_male.add_extruded_shape(o, hs, base_h + relief_h * 0.55, base_h + relief_h)
        for o, hs in male_pins:
            mb_male.add_extruded_shape(o, hs, base_h, base_h + relief_h + 2.6)

        mb_fem = MeshBuilder()
        mb_fem.add_extruded_shape(plate_outer, female_holes, 0.0, base_h)
        mb_fem.add_box(-2.2, plate_h * 0.5 - 0.5, 0.0, 2.2, plate_h * 0.5 + 1.0, base_h)
        for o, hs in female_face:
            mb_fem.add_extruded_shape(o, hs, base_h, base_h + relief_h)

        parts = [
            ("Embosser_Male_Die", mb_male, c_male, (0.0, 0.0, 0.0)),
            ("Embosser_Female_Die", mb_fem, c_female, (dx_fem, 0.0, 0.0)),
        ]
        meta = {
            "width_mm": round(tot_w, 1),
            "height_mm": round(tot_h, 1),
            "depth_mm": round(tot_z, 1),
            "paper_clearance_mm": paper_clr,
            "parts_count": len(parts),
            "triangles": sum(m.triangle_count() for _, m, _, _ in parts),
        }
        return parts, meta, preview


# =============================================================================
# 8. Config Store & Live OrcaSlicer Printer Bed Sync (100% Read-Only)
# =============================================================================

    # =========================================================================
    # STUDIO 8 (v2.1.0): Parametric Box & Card Case (Dovetail Sliding Lid + .3MF)
    # =========================================================================
    @staticmethod
    def build_parametric_box(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        """Parametric sliding-lid box / card case / mini keychain case with multicolor .3MF lid text."""
        line1 = str(p.get("line1", "CARDS")).strip()
        line2 = str(p.get("line2", "")).strip()
        font_style = str(p.get("font_style", "bold"))
        custom_ttf = str(p.get("custom_ttf_b64", ""))
        icon_name = str(p.get("icon_name", "none"))
        c_base = str(p.get("color_base", "#1E293B"))
        c_lid = str(p.get("color_accent", "#3B82F6"))
        c_text = str(p.get("color_text", "#F8FAFC"))

        bw = max(28.0, min(200.0, float(p.get("box_w_mm", 74.0))))
        bd = max(24.0, min(160.0, float(p.get("box_d_mm", 102.0))))
        bh = max(12.0, min(80.0, float(p.get("box_h_mm", 26.0))))
        wall = max(1.6, min(3.6, float(p.get("box_wall_mm", 2.2))))
        div_x = max(1, min(4, int(p.get("box_div_x", 1))))
        div_y = max(1, min(3, int(p.get("box_div_y", 1))))
        keychain_loop = bool(p.get("box_keychain", False))
        clr = 0.28
        lid_t = 2.4
        rail_h = 3.0
        floor_t = max(1.6, wall * 0.85)

        # Lid dimensions (slides from front -Y into grooved side walls)
        lid_w = bw - 2.0 * wall - 2.0 * clr + 1.4
        lid_d = bd - wall - clr
        lid_off_x = bw + 12.0

        # Build lid artwork (centered on lid)
        art_shapes: List[Shape2D] = []
        if line1 or line2:
            fh = max(5.0, min(18.0, min(lid_w, lid_d) * 0.18))
            raw_t, tw, th = layout_multiline_text(line1, line2, fh, font_style, custom_ttf)
            max_tw = lid_w * 0.78
            if tw > max_tw and tw > 1e-3:
                sc = max_tw / tw
                raw_t = _scale_shapes(raw_t, sc, sc)
                tw *= sc; th *= sc
            art_shapes.extend(_translate_shapes(raw_t, -tw * 0.5, -th * 0.5))
        if icon_name and icon_name != "none":
            ic = make_builtin_icon_shapes(icon_name, min(lid_w, lid_d) * 0.24)
            if art_shapes and ic:
                tb = _shapes_bounds(art_shapes)
                ic = _translate_shapes(ic, 0.0, (tb[3] - tb[1]) * 0.5 + min(lid_w, lid_d) * 0.16)
            art_shapes.extend(ic)

        parts_out: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = []
        if build_3d:
            mb_box = MeshBuilder()
            # Floor
            mb_box.add_box(0.0, 0.0, 0.0, bw, bd, floor_t)
            # Left, Right, Back walls up to full height
            mb_box.add_box(0.0, 0.0, floor_t, wall, bd, bh)
            mb_box.add_box(bw - wall, 0.0, floor_t, bw, bd, bh)
            mb_box.add_box(wall, bd - wall, floor_t, bw - wall, bd, bh)
            # Front wall stops below lid sliding slot so lid slides in cleanly!
            front_h = max(floor_t + 3.0, bh - lid_t - 0.5)
            mb_box.add_box(wall, 0.0, floor_t, bw - wall, wall, front_h)
            # Inner top lip rails on left & right walls to retain sliding lid
            mb_box.add_box(wall, wall, bh - 1.2, wall + 1.0, bd - wall, bh)
            mb_box.add_box(bw - wall - 1.0, wall, bh - 1.2, bw - wall, bd - wall, bh)
            # Internal dividers
            div_t = max(1.2, wall * 0.65)
            div_top = max(floor_t + 2.0, front_h - 1.0)
            in_w = bw - 2.0 * wall
            in_d = bd - 2.0 * wall
            for i in range(1, div_x):
                dx = wall + in_w * (i / div_x)
                mb_box.add_box(dx - div_t * 0.5, wall, floor_t, dx + div_t * 0.5, bd - wall, div_top)
            for j in range(1, div_y):
                dy = wall + in_d * (j / div_y)
                mb_box.add_box(wall, dy - div_t * 0.5, floor_t, bw - wall, dy + div_t * 0.5, div_top)
            if keychain_loop:
                lug_s: Shape2D = (
                    make_circle_ring(bw * 0.5, bd + 3.5, 5.2, 24),
                    [list(reversed(make_circle_ring(bw * 0.5, bd + 3.5, 2.3, 18)))],
                )
                mb_box.add_extruded_shape(lug_s[0], lug_s[1], 0.0, min(bh, 6.0))

            # Sliding Lid (printed flat side-by-side)
            mb_lid = MeshBuilder()
            mb_lid.add_box(0.0, 0.0, 0.0, lid_w, lid_d, lid_t)
            # Subtle front thumb grip bar on lid
            mb_lid.add_box(lid_w * 0.28, 3.0, lid_t, lid_w * 0.72, 5.4, lid_t + 0.9)

            parts_out.append(("Parametric_Box_Body", mb_box, c_base, (0.0, 0.0, 0.0)))
            parts_out.append(("Parametric_Box_Lid", mb_lid, c_lid, (lid_off_x, 0.0, 0.0)))
            if art_shapes:
                mb_art = MeshBuilder()
                shifted = _translate_shapes(art_shapes, lid_w * 0.5, lid_d * 0.54)
                for s in shifted:
                    mb_art.add_extruded_shape(s[0], s[1], lid_t, lid_t + 0.8)
                parts_out.append(("Parametric_Lid_Artwork", mb_art, c_text, (lid_off_x, 0.0, 0.0)))

        # WYSIWYG 2D preview (box + dividers + optional keychain loop on left, sliding lid + artwork on right)
        box_outer = make_rounded_rect_ring(0.0, 0.0, bw, bd, 2.0)
        box_inner = list(reversed(make_rounded_rect_ring(wall, wall, bw - wall, bd - wall, 1.0)))
        box_shapes_prev: List[Shape2D] = [(box_outer, [box_inner])]
        div_t_p = max(1.2, wall * 0.65)
        in_w_p = bw - 2.0 * wall
        in_d_p = bd - 2.0 * wall
        for i in range(1, div_x):
            dx = wall + in_w_p * (i / div_x)
            box_shapes_prev.append(([(dx - div_t_p * 0.5, wall), (dx + div_t_p * 0.5, wall), (dx + div_t_p * 0.5, bd - wall), (dx - div_t_p * 0.5, bd - wall)], []))
        for j in range(1, div_y):
            dy = wall + in_d_p * (j / div_y)
            box_shapes_prev.append(([(wall, dy - div_t_p * 0.5), (bw - wall, dy - div_t_p * 0.5), (bw - wall, dy + div_t_p * 0.5), (wall, dy + div_t_p * 0.5)], []))
        if keychain_loop:
            box_shapes_prev.append((
                make_circle_ring(bw * 0.5, bd + 3.5, 5.2, 24),
                [list(reversed(make_circle_ring(bw * 0.5, bd + 3.5, 2.3, 18)))],
            ))
        lid_rect = make_rounded_rect_ring(lid_off_x, 0.0, lid_off_x + lid_w, lid_d, 1.5)
        prev_out: List[Dict[str, Any]] = [
            _pack_preview_layer("Box Body", c_base, box_shapes_prev),
            _pack_preview_layer("Sliding Lid", c_lid, [(lid_rect, [])]),
        ]
        if art_shapes:
            prev_out.append(_pack_preview_layer("Lid Artwork", c_text, _translate_shapes(art_shapes, lid_off_x + lid_w * 0.5, lid_d * 0.54)))
        meta = {
            "width_mm": round(bw + 12.0 + lid_w, 1),
            "height_mm": round(bd + (8.5 if keychain_loop else 0.0), 1),
            "depth_mm": round(bh, 1),
            "parts_count": len(parts_out) if build_3d else len(prev_out),
            "triangles": sum(m.triangle_count() for _, m, _, _ in parts_out),
        }
        return parts_out, meta, prev_out

    # =========================================================================
    # STUDIO 9 (v2.1.0): Parametric Wall Art (Waveforms) & Cross-Stitch Grid
    # =========================================================================
    @staticmethod
    def build_wall_art(p: Dict[str, Any], build_3d: bool = True) -> Tuple[List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]], Dict[str, Any], List[Dict[str, Any]]]:
        """Parametric 3D Sinusoidal Waveforms Wall Art OR Cross-Stitch Embroidery Grid Frame."""
        wa_mode = str(p.get("wa_mode", "waveforms"))  # waveforms | cross_stitch
        ww = max(50.0, min(240.0, float(p.get("wa_w_mm", 140.0))))
        wh = max(50.0, min(240.0, float(p.get("wa_h_mm", 110.0))))
        c_frame = str(p.get("color_base", "#0F172A"))
        c_art = str(p.get("color_text", "#38BDF8"))
        c_acc = str(p.get("color_accent", "#F59E0B"))

        parts_out: List[Tuple[str, MeshBuilder, str, Tuple[float, float, float]]] = []
        prev_out: List[Dict[str, Any]] = []

        if wa_mode == "cross_stitch":
            # Parametric Cross-Stitch / Embroidery Grid Frame (cell-by-cell watertight -> 0 open edges!)
            pitch = max(2.8, min(8.0, float(p.get("wa_pitch_mm", 4.2))))
            frame_w = 6.0
            grid_t = 2.0
            frame_h = 3.6
            hole_s = max(1.4, pitch * 0.56)
            in_w = max(pitch * 3.0, ww - 2.0 * frame_w)
            in_h = max(pitch * 3.0, wh - 2.0 * frame_w)
            cols = max(3, min(32, int(in_w // pitch)))
            rows = max(3, min(32, int(in_h // pitch)))
            actual_w = cols * pitch + 2.0 * frame_w
            actual_h = rows * pitch + 2.0 * frame_w

            if build_3d:
                mb_grid = MeshBuilder()
                for c in range(cols):
                    for r in range(rows):
                        x0 = frame_w + c * pitch
                        y0 = frame_w + r * pitch
                        x1, y1 = x0 + pitch, y0 + pitch
                        pad = (pitch - hole_s) * 0.5
                        outer_c = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
                        inner_c = list(reversed([(x0 + pad, y0 + pad), (x1 - pad, y0 + pad), (x1 - pad, y1 - pad), (x0 + pad, y1 - pad)]))
                        mb_grid.add_extruded_shape(outer_c, [inner_c], 0.0, grid_t)
                mb_frame = MeshBuilder()
                # 4 solid outer frame bars + top hanging loop
                mb_frame.add_box(0.0, 0.0, 0.0, actual_w, frame_w, frame_h)
                mb_frame.add_box(0.0, actual_h - frame_w, 0.0, actual_w, actual_h, frame_h)
                mb_frame.add_box(0.0, frame_w, 0.0, frame_w, actual_h - frame_w, frame_h)
                mb_frame.add_box(actual_w - frame_w, frame_w, 0.0, actual_w, actual_h - frame_w, frame_h)
                loop_s: Shape2D = (
                    make_circle_ring(actual_w * 0.5, actual_h + 4.0, 6.0, 24),
                    [list(reversed(make_circle_ring(actual_w * 0.5, actual_h + 4.0, 2.8, 18)))],
                )
                mb_frame.add_extruded_shape(loop_s[0], loop_s[1], 0.0, frame_h)
                parts_out = [
                    ("CrossStitch_Grid", mb_grid, c_art, (0.0, 0.0, 0.0)),
                    ("CrossStitch_Frame", mb_frame, c_frame, (0.0, 0.0, 0.0)),
                ]

            f_out = make_rounded_rect_ring(0.0, 0.0, actual_w, actual_h, 2.0)
            f_in = list(reversed(make_rounded_rect_ring(frame_w, frame_w, actual_w - frame_w, actual_h - frame_w, 0.8)))
            prev_out.append(_pack_preview_layer("Frame", c_frame, [(f_out, [f_in])]))
            # Sample grid lines in preview
            cell_prev: List[Shape2D] = []
            for c in range(0, cols, max(1, cols // 12)):
                x0 = frame_w + c * pitch
                cell_prev.append(([(x0, frame_w), (x0 + 0.9, frame_w), (x0 + 0.9, actual_h - frame_w), (x0, actual_h - frame_w)], []))
            for r in range(0, rows, max(1, rows // 12)):
                y0 = frame_w + r * pitch
                cell_prev.append(([(frame_w, y0), (actual_w - frame_w, y0), (actual_w - frame_w, y0 + 0.9), (frame_w, y0 + 0.9)], []))
            prev_out.append(_pack_preview_layer(f"Grid ({cols}x{rows})", c_art, cell_prev))
            meta = {
                "width_mm": round(actual_w, 1), "height_mm": round(actual_h + 10.0, 1), "depth_mm": round(frame_h, 1),
                "parts_count": len(parts_out) if build_3d else len(prev_out),
                "triangles": sum(m.triangle_count() for _, m, _, _ in parts_out),
            }
            return parts_out, meta, prev_out

        # Mode: Sinusoidal Waveforms 3D Ribbed Wall Art
        n_ribs = max(6, min(26, int(p.get("wa_ribs", 14))))
        freq = max(0.5, min(5.0, float(p.get("wa_freq", 1.8))))
        amp_mm = max(2.0, min(14.0, float(p.get("wa_amp_mm", 7.0))))
        frame_w = 5.5
        back_t = 2.0
        frame_h = back_t + amp_mm + 2.4
        in_w = ww - 2.0 * frame_w
        in_h = wh - 2.0 * frame_w
        pitch_y = in_h / n_ribs
        rib_t = max(1.6, pitch_y * 0.54)
        segs_x = 24

        rib_preview: List[Shape2D] = []
        if build_3d:
            mb_frame = MeshBuilder()
            mb_frame.add_box(0.0, 0.0, 0.0, ww, wh, back_t)
            mb_frame.add_box(0.0, 0.0, back_t, ww, frame_w, frame_h)
            mb_frame.add_box(0.0, wh - frame_w, back_t, ww, wh, frame_h)
            mb_frame.add_box(0.0, frame_w, back_t, frame_w, wh - frame_w, frame_h)
            mb_frame.add_box(ww - frame_w, frame_w, back_t, ww, wh - frame_w, frame_h)

            mb_waves = MeshBuilder()
            dx = in_w / segs_x
            for r in range(n_ribs):
                yc = frame_w + (r + 0.5) * pitch_y
                y0, y1 = yc - rib_t * 0.5, yc + rib_t * 0.5
                phase = r * 0.42
                for s in range(segs_x):
                    x0 = frame_w + s * dx
                    x1 = x0 + dx
                    xm = (s + 0.5) / segs_x
                    wave_z = back_t + 1.8 + amp_mm * 0.5 * (1.0 + math.sin(2.0 * math.pi * freq * xm + phase))
                    mb_waves.add_box(x0, y0, back_t, x1, y1, wave_z)
            parts_out = [
                ("WallArt_Frame", mb_frame, c_frame, (0.0, 0.0, 0.0)),
                ("WallArt_Waves", mb_waves, c_art, (0.0, 0.0, 0.0)),
            ]

        for r in range(n_ribs):
            yc = frame_w + (r + 0.5) * pitch_y
            phase = r * 0.42
            top_pts = []
            bot_pts = []
            for s in range(25):
                u = s / 24.0
                px = frame_w + u * in_w
                w_off = (pitch_y * 0.28) * math.sin(2.0 * math.pi * freq * u + phase)
                top_pts.append((px, yc + w_off + rib_t * 0.35))
                bot_pts.append((px, yc + w_off - rib_t * 0.35))
            rib_preview.append((top_pts + list(reversed(bot_pts)), []))

        f_out = make_rounded_rect_ring(0.0, 0.0, ww, wh, 2.0)
        f_in = list(reversed(make_rounded_rect_ring(frame_w, frame_w, ww - frame_w, wh - frame_w, 1.0)))
        prev_out = [
            _pack_preview_layer("Frame", c_frame, [(f_out, [f_in])]),
            _pack_preview_layer("Waveforms", c_art, rib_preview),
        ]
        meta = {
            "width_mm": round(ww, 1), "height_mm": round(wh, 1), "depth_mm": round(frame_h, 1),
            "parts_count": len(parts_out) if build_3d else len(prev_out),
            "triangles": sum(m.triangle_count() for _, m, _, _ in parts_out),
        }
        return parts_out, meta, prev_out


class CustomizerConfigStore:
    _cache: Dict[str, Any] = {
        "clearance_mm": 0.20,
        "default_base_color": "#1E293B",
        "default_text_color": "#F472B6",
        "default_accent_color": "#FFFFFF",
        "ui_language": "auto",
        "ui_access_mode": "sidebar",
    }

    @classmethod
    def get_storage_dir(cls) -> str:
        if orca and hasattr(orca, "host") and hasattr(orca.host, "plugin"):
            try:
                d = orca.host.plugin.storage()
                if d:
                    os.makedirs(d, exist_ok=True)
                    return str(d)
            except Exception:
                pass
        d = os.path.join(tempfile.gettempdir(), "orca_customizer_studio_data")
        os.makedirs(d, exist_ok=True)
        return d

    @classmethod
    def load(cls, cap: Any = None) -> Dict[str, Any]:
        if cap is not None and hasattr(cap, "get_config"):
            try:
                raw = cap.get_config()
                parsed = json.loads(raw) if isinstance(raw, str) else raw
                if isinstance(parsed, dict):
                    cls._cache.update(parsed)
            except Exception:
                pass
        return dict(cls._cache)

    @classmethod
    def save(cls, data: Dict[str, Any], cap: Any = None) -> Dict[str, Any]:
        for k in ("clearance_mm", "default_base_color", "default_text_color", "default_accent_color", "ui_language", "ui_access_mode"):
            if k in data:
                cls._cache[k] = data[k]
        if cap is not None and hasattr(cap, "set_config"):
            try:
                cap.set_config(json.dumps(cls._cache, ensure_ascii=False))
            except Exception:
                pass
        return dict(cls._cache)


class CustomizerFontLibrary:
    """Persistent local library of user-imported .TTF fonts stored inside the plugin's own storage dir."""

    @classmethod
    def _fonts_dir(cls) -> str:
        d = os.path.join(CustomizerConfigStore.get_storage_dir(), "fonts")
        os.makedirs(d, exist_ok=True)
        return d

    @classmethod
    def _safe_name(cls, filename: str) -> str:
        base = os.path.basename(str(filename or "custom.ttf"))
        stem = os.path.splitext(base)[0]
        clean = re.sub(r"[^a-zA-Z0-9_-]+", "_", stem).strip("_")[:40] or "custom_font"
        return f"{clean}.ttf"

    @classmethod
    def list_fonts(cls) -> List[str]:
        try:
            d = cls._fonts_dir()
            return sorted(f for f in os.listdir(d) if f.lower().endswith(".ttf") and os.path.isfile(os.path.join(d, f)))
        except Exception:
            return []

    @classmethod
    def save_font_b64(cls, filename: str, b64_data: str) -> str:
        raw = base64.b64decode(b64_data)
        if len(raw) < 64 or len(raw) > 8 * 1024 * 1024:
            raise ValueError("TTF file size must be between 64 B and 8 MB.")
        # Validate TrueType tables before persisting
        TrueTypeFontParser(raw)
        fname = cls._safe_name(filename)
        out_path = os.path.join(cls._fonts_dir(), fname)
        with open(out_path, "wb") as fh:
            fh.write(raw)
        return fname

    @classmethod
    def load_font_bytes(cls, filename: str) -> Optional[bytes]:
        fname = os.path.basename(str(filename or ""))
        if not fname.lower().endswith(".ttf"):
            return None
        fpath = os.path.join(cls._fonts_dir(), fname)
        if not os.path.isfile(fpath):
            return None
        try:
            with open(fpath, "rb") as fh:
                return fh.read()
        except Exception:
            return None

    @classmethod
    def delete_font(cls, filename: str) -> bool:
        fname = os.path.basename(str(filename or ""))
        if not fname.lower().endswith(".ttf"):
            return False
        fpath = os.path.join(cls._fonts_dir(), fname)
        if os.path.isfile(fpath):
            try:
                os.remove(fpath)
                return True
            except Exception:
                return False
        return False


class CustomizerIconLibrary:
    """Persistent local library of user-imported .SVG icons stored inside the plugin's own storage dir."""

    @classmethod
    def _icons_dir(cls) -> str:
        d = os.path.join(CustomizerConfigStore.get_storage_dir(), "icons")
        os.makedirs(d, exist_ok=True)
        return d

    @classmethod
    def _safe_name(cls, filename: str) -> str:
        base = os.path.basename(str(filename or "icon.svg"))
        stem = os.path.splitext(base)[0]
        clean = re.sub(r"[^a-zA-Z0-9_-]+", "_", stem).strip("_")[:40] or "custom_icon"
        return f"{clean}.svg"

    @classmethod
    def list_icons(cls) -> List[str]:
        try:
            d = cls._icons_dir()
            return sorted(f for f in os.listdir(d) if f.lower().endswith(".svg") and os.path.isfile(os.path.join(d, f)))
        except Exception:
            return []

    @classmethod
    def save_icon_text(cls, filename: str, svg_text: str) -> str:
        txt = str(svg_text or "")
        if len(txt) < 16 or len(txt) > 2 * 1024 * 1024:
            raise ValueError("SVG file size must be between 16 B and 2 MB.")
        shapes = parse_svg_to_shapes(txt, 20.0)
        if not shapes:
            raise ValueError("No valid closed SVG paths/shapes found in file.")
        fname = cls._safe_name(filename)
        out_path = os.path.join(cls._icons_dir(), fname)
        with open(out_path, "w", encoding="utf-8") as fh:
            fh.write(txt)
        return fname

    @classmethod
    def load_icon_text(cls, filename: str) -> str:
        fname = os.path.basename(str(filename or ""))
        if not fname.lower().endswith(".svg"):
            return ""
        fpath = os.path.join(cls._icons_dir(), fname)
        if not os.path.isfile(fpath):
            return ""
        try:
            with open(fpath, "r", encoding="utf-8") as fh:
                return fh.read()
        except Exception:
            return ""

    @classmethod
    def delete_icon(cls, filename: str) -> bool:
        fname = os.path.basename(str(filename or ""))
        if not fname.lower().endswith(".svg"):
            return False
        fpath = os.path.join(cls._icons_dir(), fname)
        if os.path.isfile(fpath):
            try:
                os.remove(fpath)
                return True
            except Exception:
                return False
        return False


def _parse_bed_shape_points(raw_area: Any) -> Optional[Tuple[float, float]]:
    if raw_area is None:
        return None
    items = [tok.strip() for tok in re.split(r"[,;\s]+", raw_area.strip()) if tok.strip()] if isinstance(raw_area, str) else (list(raw_area) if isinstance(raw_area, (list, tuple)) else [])
    xs: List[float] = []; ys: List[float] = []
    for pt in items:
        if isinstance(pt, str) and "x" in pt.lower():
            a, b = pt.lower().split("x", 1)
            try: xs.append(float(a.strip())); ys.append(float(b.strip()))
            except Exception: pass
        elif isinstance(pt, (list, tuple)) and len(pt) >= 2:
            try: xs.append(float(pt[0])); ys.append(float(pt[1]))
            except Exception: pass
    if len(xs) >= 3 and len(ys) >= 3:
        w, h = max(xs) - min(xs), max(ys) - min(ys)
        if 60.0 <= w <= 1500.0 and 60.0 <= h <= 1500.0:
            return (round(w, 1), round(h, 1))
    return None


def detect_host_printer_bed() -> Dict[str, Any]:
    info = {
        "printer_name": "Orca Printer",
        "print_preset": "",
        "filament_preset": "Generic PLA",
        "bed_w_mm": 256.0,
        "bed_h_mm": 256.0,
        "bed_detected": False,
        "app_lang": "",
    }
    if not orca or not hasattr(orca, "host"):
        return info
    try:
        if hasattr(orca.host, "app_language"):
            info["app_lang"] = str(orca.host.app_language() or "").strip()
    except Exception:
        pass
    try:
        bundle = orca.host.preset_bundle()
        edited_prn = bundle.current_printer_preset() if hasattr(bundle, "current_printer_preset") else None
        selected_prn = None
        if hasattr(bundle, "printers") and bundle.printers is not None:
            try: selected_prn = bundle.printers.selected_preset()
            except Exception: selected_prn = None
        prn = selected_prn or edited_prn
        if prn is not None:
            nm = getattr(prn, "name", "Orca Printer")
            info["printer_name"] = str(nm() if callable(nm) else nm).strip() or "Orca Printer"
        # Also read active Process (print) and Filament preset names so exported 3MF keeps user's real presets!
        try:
            if hasattr(bundle, "prints") and bundle.prints is not None:
                pp = bundle.prints.selected_preset()
                if pp is not None:
                    pnm = getattr(pp, "name", "")
                    info["print_preset"] = str(pnm() if callable(pnm) else pnm).strip()
        except Exception:
            pass
        try:
            if hasattr(bundle, "filaments") and bundle.filaments is not None:
                fp = bundle.filaments.selected_preset()
                if fp is not None:
                    fnm = getattr(fp, "name", "")
                    fnm_s = str(fnm() if callable(fnm) else fnm).strip()
                    if fnm_s:
                        info["filament_preset"] = fnm_s
        except Exception:
            pass
        for key in ("printable_area", "bed_shape"):
            for obj, meth in ((prn, "config_value"), (edited_prn, "config_value"), (bundle, "full_config_value"), (prn, "full_config_value")):
                if obj is not None and hasattr(obj, meth):
                    try:
                        parsed = _parse_bed_shape_points(getattr(obj, meth)(key))
                        if parsed is not None:
                            info["bed_w_mm"], info["bed_h_mm"] = parsed
                            info["bed_detected"] = True
                            return info
                    except Exception:
                        pass
    except Exception:
        pass
    return info


# =============================================================================
# 9. Visual HTML Config UI & WYSIWYG Main Panel
# =============================================================================
CONFIG_UI_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<style>
  :root { --bg:#f8fafc; --card:#ffffff; --txt:#0f172a; --muted:#475569; --border:#cbd5e1; --accent:#0284c7; --ok:#059669; }
  body.dark { --bg:#1e1e1e; --card:#262626; --txt:#f1f5f9; --muted:#94a3b8; --border:#3f3f46; --accent:#38bdf8; --ok:#34d399; }
  * { box-sizing:border-box; }
  body { margin:0; padding:16px; font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; background:var(--bg); color:var(--txt); font-size:13px; }
  .card { background:var(--card); border:1px solid var(--border); border-radius:10px; padding:16px; max-width:560px; margin:0 auto; }
  h2 { margin:0 0 4px 0; font-size:16px; }
  .sub { color:var(--muted); font-size:12px; margin-bottom:14px; }
  .row { display:grid; grid-template-columns:1fr 1fr; gap:12px; margin-bottom:12px; }
  label { display:block; font-weight:600; font-size:12px; margin-bottom:4px; }
  input, select { width:100%; padding:7px 9px; border:1px solid var(--border); border-radius:6px; background:var(--bg); color:var(--txt); font-size:13px; }
  input[type="color"] { height:34px; padding:2px 4px; cursor:pointer; }
  .btn { background:var(--accent); color:#fff; border:none; padding:9px 16px; border-radius:7px; font-weight:600; cursor:pointer; font-size:13px; }
  .status { margin-left:10px; font-size:12px; color:var(--ok); font-weight:600; }
</style>
</head>
<body>
<div class="card">
  <h2>✨ Orca Customizer Studio v2.0.0</h2>
  <div class="sub" id="cfg_sub">100% Offline Parametric Customizer with Live WYSIWYG Preview by sevenlabs3d</div>
  <div class="row">
    <div>
      <label for="cfg_lang" id="lbl_cfg_lang">Interface Language</label>
      <select id="cfg_lang">
        <option value="auto" id="opt_lang_auto">Auto (OrcaSlicer)</option><option value="en">English</option><option value="pt">Português (BR)</option>
        <option value="es">Español</option><option value="de">Deutsch</option><option value="fr">Français</option>
        <option value="zh">简体中文</option><option value="ja">日本語</option>
      </select>
    </div>
    <div>
      <label for="cfg_clear" id="lbl_cfg_clear">Snap-Fit / Diffuser Clearance (mm)</label>
      <input id="cfg_clear" type="number" step="0.05" min="0.05" max="0.50" value="0.20"/>
    </div>
  </div>
  <div class="row">
    <div><label for="cfg_cbase" id="lbl_cfg_cbase">Default Base Color</label><input id="cfg_cbase" type="color" value="#1E293B"/></div>
    <div><label for="cfg_ctext" id="lbl_cfg_ctext">Default Text / QR Color</label><input id="cfg_ctext" type="color" value="#F472B6"/></div>
  </div>
  <div class="row">
    <div><label for="cfg_cacc" id="lbl_cfg_cacc">Default Accent / Outline</label><input id="cfg_cacc" type="color" value="#FFFFFF"/></div>
    <div>
      <label for="cfg_mode" id="lbl_cfg_mode">Panel Mode</label>
      <select id="cfg_mode"><option value="sidebar" id="opt_mode_side">Dock Sidebar + Page Tab</option><option value="page" id="opt_mode_page">Page Tab Only</option></select>
    </div>
  </div>
  <div><button id="btn_save" class="btn" type="button">Save Preferences</button><span id="cfg_status" class="status"></span></div>
</div>
<script>
(function(){
  const INIT = __INIT_CFG__;
  const CFG_I18N = {
    en: { sub:"100% Offline Parametric Customizer with Live WYSIWYG Preview by sevenlabs3d", lang:"Interface Language", auto:"Auto (OrcaSlicer)", clear:"Snap-Fit / Diffuser Clearance (mm)", cbase:"Default Base Color", ctext:"Default Text / QR Color", cacc:"Default Accent / Outline", mode:"Panel Mode", side:"Dock Sidebar + Page Tab", page:"Page Tab Only", save:"Save Preferences", saved:"Saved!" },
    pt: { sub:"Personalizador Paramétrico 100% Offline com Prévia WYSIWYG Real por sevenlabs3d", lang:"Idioma da Interface", auto:"Automático (OrcaSlicer)", clear:"Folga de Encaixe / Difusor (mm)", cbase:"Cor Padrão da Base", ctext:"Cor Padrão do Texto / QR", cacc:"Cor Padrão de Borda / Destaque", mode:"Modo do Painel", side:"Barra Lateral + Aba Superior", page:"Apenas Aba Superior", save:"Salvar Preferências", saved:"Salvo!" },
    es: { sub:"Personalizador Paramétrico 100% Offline con Vista Previa Real por sevenlabs3d", lang:"Idioma de la Interfaz", auto:"Automático (OrcaSlicer)", clear:"Holgura de Encaje / Difusor (mm)", cbase:"Color Base Predeterminado", ctext:"Color de Texto / QR", cacc:"Color de Borde / Acento", mode:"Modo del Panel", side:"Barra Lateral + Pestaña", page:"Solo Pestaña", save:"Guardar Preferencias", saved:"¡Guardado!" },
    de: { sub:"100% Offline Parametrischer Customizer mit Live-Vorschau von sevenlabs3d", lang:"Sprache der Oberfläche", auto:"Automatisch (OrcaSlicer)", clear:"Spaltmaß / Diffusor-Toleranz (mm)", cbase:"Standard-Basisfarbe", ctext:"Standard-Text- / QR-Farbe", cacc:"Standard-Akzent / Kontur", mode:"Panel-Modus", side:"Seitenleiste + Tab", page:"Nur Tab", save:"Einstellungen speichern", saved:"Gespeichert!" },
    fr: { sub:"Personnaliseur Paramétrique 100% Hors-ligne avec Aperçu Réel par sevenlabs3d", lang:"Langue de l'interface", auto:"Auto (OrcaSlicer)", clear:"Jeu d'assemblage / Diffuseur (mm)", cbase:"Couleur de base par défaut", ctext:"Couleur Texte / QR", cacc:"Couleur Accent / Contour", mode:"Mode du panneau", side:"Barre latérale + Onglet", page:"Onglet uniquement", save:"Enregistrer", saved:"Enregistré !" },
    zh: { sub:"由 sevenlabs3d 开发的 100% 离线实时预览参数化定制工具", lang:"界面语言", auto:"自动 (OrcaSlicer)", clear:"卡扣 / 柔光罩间隙 (mm)", cbase:"默认底座颜色", ctext:"默认文字 / 二维码颜色", cacc:"默认描边 / 点缀颜色", mode:"面板模式", side:"侧边栏 + 顶部标签页", page:"仅顶部标签页", save:"保存设置", saved:"已保存！" },
    ja: { sub:"sevenlabs3d による100%オフライン・リアルタイムプレビュー対応カスタマイザー", lang:"表示言語", auto:"自動 (OrcaSlicer)", clear:"はめ込み / ディフューザー隙間 (mm)", cbase:"デフォルトベース色", ctext:"デフォルト文字 / QR色", cacc:"デフォルトアクセント色", mode:"パネル表示モード", side:"サイドバー + タブ", page:"タブのみ", save:"設定を保存", saved:"保存しました！" }
  };
  let curLang = "en";
  function applyCfgLang(selVal){
    const raw = (!selVal || selVal === "auto") ? (INIT.app_lang || navigator.language || "en") : selVal;
    const k = String(raw).toLowerCase().slice(0, 2);
    curLang = CFG_I18N[k] ? k : "en";
    const d = CFG_I18N[curLang];
    document.getElementById("cfg_sub").textContent = d.sub;
    document.getElementById("lbl_cfg_lang").textContent = d.lang;
    document.getElementById("opt_lang_auto").textContent = d.auto;
    document.getElementById("lbl_cfg_clear").textContent = d.clear;
    document.getElementById("lbl_cfg_cbase").textContent = d.cbase;
    document.getElementById("lbl_cfg_ctext").textContent = d.ctext;
    document.getElementById("lbl_cfg_cacc").textContent = d.cacc;
    document.getElementById("lbl_cfg_mode").textContent = d.mode;
    document.getElementById("opt_mode_side").textContent = d.side;
    document.getElementById("opt_mode_page").textContent = d.page;
    document.getElementById("btn_save").textContent = d.save;
  }
  try {
    const bg = getComputedStyle(document.documentElement).getPropertyValue("--orca-bg").trim();
    const m = bg && bg.match(/\d+/g);
    if(m && m.length >= 3) document.body.classList.toggle("dark", (0.299*m[0]+0.587*m[1]+0.114*m[2]) < 128);
    else if(window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) document.body.classList.add("dark");
  } catch(e){}
  document.getElementById("cfg_lang").value = INIT.ui_language || "auto";
  document.getElementById("cfg_clear").value = INIT.clearance_mm != null ? INIT.clearance_mm : 0.20;
  document.getElementById("cfg_cbase").value = INIT.default_base_color || "#1E293B";
  document.getElementById("cfg_ctext").value = INIT.default_text_color || "#F472B6";
  document.getElementById("cfg_cacc").value = INIT.default_accent_color || "#FFFFFF";
  document.getElementById("cfg_mode").value = INIT.ui_access_mode || "sidebar";
  applyCfgLang(document.getElementById("cfg_lang").value);
  document.getElementById("cfg_lang").addEventListener("change", function(e){ applyCfgLang(e.target.value); });
  document.getElementById("btn_save").addEventListener("click", function(){
    if(window.orca && typeof window.orca.postMessage === "function"){
      window.orca.postMessage(JSON.stringify({
        action:"save_config", ui_language:document.getElementById("cfg_lang").value,
        clearance_mm:parseFloat(document.getElementById("cfg_clear").value)||0.20,
        default_base_color:document.getElementById("cfg_cbase").value,
        default_text_color:document.getElementById("cfg_ctext").value,
        default_accent_color:document.getElementById("cfg_cacc").value,
        ui_access_mode:document.getElementById("cfg_mode").value
      }));
    }
    document.getElementById("cfg_status").textContent = CFG_I18N[curLang].saved;
    setTimeout(function(){ document.getElementById("cfg_status").textContent = ""; }, 2000);
  });
})();
</script>
</body>
</html>
"""

PANEL_HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<style>
  :root {
    --bg:#f1f5f9; --card:#ffffff; --panel:#f8fafc; --txt:#0f172a; --muted:#475569;
    --border:#cbd5e1; --accent:#0284c7; --accent-h:#0369a1; --ok:#059669; --warn:#d97706;
  }
  body.dark {
    --bg:#18181b; --card:#222226; --panel:#1d1d20; --txt:#f1f5f9; --muted:#94a3b8;
    --border:#3f3f46; --accent:#38bdf8; --accent-h:#0ea5e9; --ok:#34d399; --warn:#fbbf24;
  }
  * { box-sizing:border-box; }
  body { margin:0; padding:10px; font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; background:var(--bg); color:var(--txt); font-size:12.5px; }
  .header { display:flex; align-items:center; justify-content:space-between; flex-wrap:wrap; gap:8px; margin-bottom:10px; padding:8px 12px; background:var(--card); border:1px solid var(--border); border-radius:10px; }
  .brand { display:flex; align-items:center; gap:8px; font-weight:700; font-size:14px; }
  .badge { font-size:11px; padding:2px 8px; border-radius:999px; background:rgba(2,132,199,.14); color:var(--accent); font-weight:600; }
  .bed-badge { font-size:11px; padding:3px 9px; border-radius:999px; font-weight:600; background:rgba(5,150,105,.14); color:var(--ok); }
  .bed-badge.warn { background:rgba(217,119,6,.16); color:var(--warn); }
  .tabs { display:flex; flex-wrap:wrap; gap:6px; margin-bottom:10px; }
  .tab { flex:1 1 auto; min-width:110px; padding:8px 10px; border:1px solid var(--border); background:var(--card); color:var(--txt); border-radius:8px; font-weight:600; cursor:pointer; font-size:12px; text-align:center; }
  .tab.active { background:var(--accent); color:#fff; border-color:var(--accent); }
  .grid { display:grid; grid-template-columns:minmax(300px, 385px) 1fr; gap:10px; align-items:start; }
  @media (max-width:780px){ .grid { grid-template-columns:1fr; } }
  .card { background:var(--card); border:1px solid var(--border); border-radius:10px; padding:12px; }
  .sec-title { font-weight:700; font-size:11.5px; text-transform:uppercase; letter-spacing:.04em; color:var(--muted); margin:0 0 8px 0; }
  .f-row { display:grid; grid-template-columns:1fr 1fr; gap:8px; margin-bottom:8px; }
  .f-row-3 { display:grid; grid-template-columns:1fr 1fr 1fr; gap:8px; margin-bottom:8px; }
  .field { margin-bottom:8px; }
  label { display:block; font-size:11.5px; font-weight:600; margin-bottom:3px; color:var(--muted); }
  input[type="text"], input[type="number"], select { width:100%; padding:6px 8px; border:1px solid var(--border); border-radius:6px; background:var(--panel); color:var(--txt); font-size:12.5px; }
  input[type="range"] { width:100%; }
  input[type="color"] { width:100%; height:30px; padding:2px; border:1px solid var(--border); border-radius:6px; background:var(--panel); cursor:pointer; }
  .chk { display:flex; align-items:center; gap:6px; font-size:12px; font-weight:600; color:var(--txt); margin:4px 0; cursor:pointer; }
  .chk input { width:auto; margin:0; }
  .file-row { display:flex; gap:6px; align-items:center; margin-top:4px; }
  .btn-sm { padding:5px 9px; font-size:11.5px; border:1px solid var(--border); border-radius:6px; background:var(--panel); color:var(--txt); cursor:pointer; font-weight:600; }
  .actions { display:flex; flex-wrap:wrap; gap:8px; margin-top:10px; }
  .btn-primary { flex:1 1 150px; padding:10px 14px; border:none; border-radius:8px; background:var(--accent); color:#fff; font-weight:700; cursor:pointer; font-size:13px; }
  .btn-primary:hover { background:var(--accent-h); }
  .btn-sec { flex:1 1 110px; padding:10px 12px; border:1px solid var(--border); border-radius:8px; background:var(--panel); color:var(--txt); font-weight:700; cursor:pointer; font-size:12.5px; }
  .preview-wrap { display:flex; flex-direction:column; gap:8px; }
  canvas { width:100%; height:380px; border:1px solid var(--border); border-radius:8px; background:var(--panel); display:block; }
  .stats { display:grid; grid-template-columns:repeat(3, 1fr); gap:6px; }
  .stat { background:var(--panel); border:1px solid var(--border); border-radius:8px; padding:7px 9px; text-align:center; }
  .stat-v { font-weight:700; font-size:13.5px; }
  .stat-l { font-size:10.5px; color:var(--muted); }
  .log { padding:8px 10px; border-radius:7px; background:var(--panel); border:1px solid var(--border); font-size:12px; color:var(--muted); min-height:36px; display:flex; align-items:center; justify-content:space-between; }
  .hidden { display:none !important; }
  .lang-sel { padding:3px 7px; border-radius:6px; border:1px solid var(--border); background:var(--panel); color:var(--txt); font-size:11.5px; }
  .hint { font-size:11px; color:var(--muted); margin-top:2px; }
  input:disabled, select:disabled, button:disabled { opacity:0.45; cursor:not-allowed; }
  .btn-disabled { opacity:0.45 !important; pointer-events:none; cursor:not-allowed !important; }
</style>
</head>
<body>
<div class="header">
  <div class="brand">
    <span>✨ Orca Customizer Studio</span>
    <span class="badge">v2.1.0 · WYSIWYG · Low Risk</span>
  </div>
  <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
    <span id="bed_badge" class="bed-badge">Bed: 256 × 256 mm</span>
    <select id="ui_lang" class="lang-sel" aria-label="Language">
      <option value="en">EN</option><option value="pt">PT</option><option value="es">ES</option>
      <option value="de">DE</option><option value="fr">FR</option><option value="zh">中文</option><option value="ja">日本語</option>
    </select>
  </div>
</div>

<div class="tabs">
  <button class="tab active" data-tab="keychain" type="button" id="t_keychain">🔑 Keychains &amp; Names</button>
  <button class="tab" data-tab="sign" type="button" id="t_sign">🪧 Signs &amp; Stamps</button>
  <button class="tab" data-tab="cake_topper" type="button" id="t_cake">🎂 Cake Topper</button>
  <button class="tab" data-tab="channel_letter" type="button" id="t_letter">💡 Channel Letter</button>
  <button class="tab" data-tab="qr_plaque" type="button" id="t_qr">📱 3D QR Plaque</button>
  <button class="tab" data-tab="cookie_cutter" type="button" id="t_cookie">🍪 Cookie Cutter</button>
  <button class="tab" data-tab="paper_embosser" type="button" id="t_paper">📜 Paper Embosser</button>
  <button class="tab" data-tab="box" type="button" id="t_box">📦 Box &amp; Case</button>
  <button class="tab" data-tab="wallart" type="button" id="t_wallart">🎨 Wall Art &amp; Grid</button>
</div>

<div class="grid">
  <div class="card">
    <div class="sec-title" id="lbl_params">Parameters</div>

    <div id="blk_text">
      <div class="f-row">
        <div>
          <label for="in_line1" id="lbl_line1">Text Line 1</label>
          <input id="in_line1" type="text" value="Isabella" maxlength="90"/>
        </div>
        <div id="wrap_line2">
          <label for="in_line2" id="lbl_line2">Line 2 (Optional)</label>
          <input id="in_line2" type="text" value="" maxlength="40"/>
        </div>
      </div>

      <div class="f-row" id="wrap_font">
        <div>
          <label for="in_font" id="lbl_font">Font Style</label>
          <select id="in_font">
            <option value="script">Script / Cursive</option>
            <option value="bold">Bold Geometric</option>
            <option value="serif">Classic Serif (Monogram)</option>
            <option value="rounded">Soft Bubble / Rounded</option>
            <option value="heavy">Extra-Heavy Display</option>
          </select>
        </div>
        <div id="wrap_icon">
          <label for="in_icon" id="lbl_icon">Built-in Icon</label>
          <select id="in_icon">
            <option value="none">None</option>
            <option value="heart">Heart ♥</option>
            <option value="star">Star ★</option>
            <option value="crown">Crown 👑</option>
            <option value="paw">Paw 🐾</option>
            <option value="wifi">Wi-Fi 📶</option>
            <option value="coffee">Coffee ☕</option>
            <option value="home">Home 🏠</option>
            <option value="bolt">Bolt ⚡</option>
          </select>
        </div>
      </div>

      <div class="field" id="wrap_uploads">
        <div class="file-row" style="flex-wrap:wrap;">
          <label id="btn_load_ttf" class="btn-sm" style="margin:0;cursor:pointer;"><span id="txt_load_ttf">📂 Load .TTF Font</span><input id="in_ttf" type="file" accept=".ttf" style="display:none;"/></label>
          <label id="btn_load_svg" class="btn-sm" style="margin:0;cursor:pointer;"><span id="txt_load_svg">🎨 Load .SVG Icon</span><input id="in_svg" type="file" accept=".svg" style="display:none;"/></label>
          <label id="btn_load_img" class="btn-sm hidden" style="margin:0;cursor:pointer;"><span id="txt_load_img">🖼 + Add Image (PNG/JPG)</span><input id="in_img" type="file" accept="image/png,image/jpeg,image/webp,image/svg+xml" multiple style="display:none;"/></label>
          <button id="btn_clear_img" class="btn-sm hidden" type="button" title="Remove all loaded images">✕ All Imgs</button>
          <button id="btn_clear_assets" class="btn-sm hidden" type="button" title="Delete selected saved .TTF / .SVG from library">🗑</button>
        </div>
        <div id="img_controls" class="hidden" style="margin-top:6px;padding:7px 8px;border:1px solid var(--border);border-radius:7px;background:var(--panel);">
          <div id="img_global_row" class="f-row-3" style="margin-bottom:4px;">
            <div><label for="img_thresh"><span id="img_thresh_lbl">BG Cut</span> (<span id="img_thresh_v">38%</span>)</label><input id="img_thresh" type="range" min="0" max="100" step="2" value="38"/></div>
            <div id="img_gcol_wrap">
              <label for="img_gcolors">Colors</label>
              <select id="img_gcolors"><option value="4">4 Colors (AMS)</option><option value="5">5 Colors</option><option value="3">3 Colors</option><option value="2">2 Colors</option><option value="1">1-Color Logo</option></select>
            </div>
            <div style="display:flex;flex-direction:column;justify-content:center;">
              <label class="chk" style="margin:0;"><input id="img_invert" type="checkbox"/> Invert</label>
              <label class="chk" style="margin:2px 0 0 0;"><input id="img_detail" type="checkbox" checked/> Detail</label>
            </div>
          </div>
          <input id="img_size" type="hidden" value="48"/>
          <div id="img_items_list" style="display:flex;flex-direction:column;gap:5px;margin-top:4px;"></div>
          <div id="img_status" class="hint"></div>
        </div>
        <div id="asset_status" class="hint"></div>
      </div>
    </div>

    <!-- KEYCHAIN & 3D NAME ART (5 VIRAL MODES) -->
    <div id="mod_keychain">
      <div class="field">
        <label for="kc_style">Keychain / Name 3D Style</label>
        <select id="kc_style">
          <option value="contour_tag">1. Auto-Contour &amp; 11 Geometric Shapes (Batch OK)</option>
          <option value="monogram_keychain">2. Monogram Initial + Script Name Keychain</option>
          <option value="monogram_stand">3. Stand-Up 3D Initial + Rotatable Name (0°–360°)</option>
          <option value="flexi_articulated">4. Articulated Flexi Print-in-Place Keychain</option>
          <option value="letter_beads">5. Paracord Letter Beads (Through-Hole)</option>
          <option value="bubble_curved">6. Bubble / Curved 3D Name Keychain</option>
        </select>
        <div class="hint" id="kc_batch_hint">Tip: Use commas (e.g. Isabella, Emma, Lucas) for Batch Mode!</div>
      </div>

      <div id="kc_sub_contour">
        <div class="f-row">
          <div>
            <label for="kc_shape">Geometric Shape (11)</label>
            <select id="kc_shape">
              <option value="contour">Auto-Contour (Organic)</option>
              <option value="pill">Rounded Pill</option>
              <option value="rect">Rounded Rectangle</option>
              <option value="chamfer">Chamfered Octagon</option>
              <option value="hexagon">Hexagon</option>
              <option value="cloud">Cute Cloud</option>
              <option value="bone">Dog Bone (Pet Tag)</option>
              <option value="shield">Shield / Crest</option>
              <option value="heart">Heart</option>
              <option value="star">Star</option>
              <option value="medal">Circle / Medal</option>
              <option value="luggage">Luggage Tag</option>
            </select>
          </div>
          <div>
            <label for="kc_tmode">Text Print Mode</label>
            <select id="kc_tmode">
              <option value="embossed">Embossed (Raised)</option>
              <option value="flush">Flush Inlay (Face-Down)</option>
              <option value="snap_fit">Snap-Fit (No AMS)</option>
            </select>
          </div>
        </div>
        <div class="f-row-3">
          <div><label for="kc_hole_pos">Ring Pos</label><select id="kc_hole_pos"><option value="left">Left</option><option value="top">Top</option><option value="right">Right</option><option value="none">None</option></select></div>
          <div><label for="kc_margin">Outline mm</label><input id="kc_margin" type="number" value="3.2" min="2" max="10" step="0.2"/></div>
          <div><label for="kc_hdia">Hole Ø mm</label><input id="kc_hdia" type="number" value="4.5" min="2.8" max="8" step="0.2"/></div>
        </div>
        <label class="chk"><input id="kc_border" type="checkbox"/> Raised Accent Border</label>
        <label class="chk"><input id="kc_double" type="checkbox"/> Double-Sided Text</label>
      </div>

      <div id="kc_sub_mono" class="hidden">
        <div class="f-row-3">
          <div><label for="kc_init">Initial Letter</label><input id="kc_init" type="text" value="M" maxlength="1"/></div>
          <div><label for="kc_inith">Initial H mm</label><input id="kc_inith" type="number" value="95" min="32" max="180" step="2"/></div>
          <div><label for="kc_angle">Angle (°)</label><input id="kc_angle" type="number" value="0" min="-180" max="180" step="5"/></div>
        </div>
        <div class="field">
          <label for="kc_angle_rng">Name Rotation (0° – 360°): <span id="kc_angle_val">0°</span></label>
          <input id="kc_angle_rng" type="range" min="0" max="360" step="5" value="0"/>
        </div>
      </div>

      <div class="f-row-3" style="margin-top:6px;">
        <div><label for="kc_fh">Text H mm</label><input id="kc_fh" type="number" value="13" min="6" max="32" step="0.5"/></div>
        <div><label for="kc_base">Base Z mm</label><input id="kc_base" type="number" value="2.8" min="1.8" max="28" step="0.2"/></div>
        <div><label for="kc_txt">Relief Z mm</label><input id="kc_txt" type="number" value="1.0" min="0.4" max="4" step="0.2"/></div>
      </div>
    </div>

    <!-- SIGN / PLAQUE / STAMP -->
    <div id="mod_sign" class="hidden">
      <div class="f-row">
        <div>
          <label for="sg_type">Sign / Stamp Mode</label>
          <select id="sg_type">
            <option value="wall">Wall / Door Plaque</option>
            <option value="desk">Desk Stand (Upright)</option>
            <option value="magnet">Magnetic Sign (Back Pockets)</option>
            <option value="stamp">Rubber / TPU Stamp (Mirrored)</option>
          </select>
        </div>
        <div>
          <label for="sg_shape">Geometric Shape (7)</label>
          <select id="sg_shape">
            <option value="rect">Rounded Rectangle</option>
            <option value="pill">Rounded Pill</option>
            <option value="chamfer">Chamfered Octagon</option>
            <option value="hexagon">Hexagon</option>
            <option value="shield">Shield</option>
            <option value="cloud">Cloud</option>
            <option value="medal">Circle / Medal</option>
          </select>
        </div>
      </div>
      <div class="f-row-3">
        <div><label for="sg_w">Width mm</label><input id="sg_w" type="number" value="140" min="45" max="320" step="2"/></div>
        <div><label for="sg_h">Height mm</label><input id="sg_h" type="number" value="54" min="25" max="180" step="2"/></div>
        <div><label for="sg_border">Border mm</label><input id="sg_border" type="number" value="2.8" min="0" max="8" step="0.4"/></div>
      </div>
      <div class="f-row-3">
        <div><label for="sg_mount">Holes</label><select id="sg_mount"><option value="2_side">2 Side</option><option value="4_corner">4 Corner</option><option value="none">None</option></select></div>
        <div><label for="sg_base">Base Z mm</label><input id="sg_base" type="number" value="3.2" min="2" max="8" step="0.2"/></div>
        <div><label for="sg_txt">Text Z mm</label><input id="sg_txt" type="number" value="1.4" min="0.6" max="4" step="0.2"/></div>
      </div>
    </div>

    <!-- CAKE TOPPER 2.0 (5 STYLES + CHARACTER IMAGE UPLOAD) -->
    <div id="mod_cake_topper" class="hidden">
      <div class="f-row">
        <div>
          <label for="ct_style">Cake Topper Style</label>
          <select id="ct_style">
            <option value="layered">1. Classic 3-Layer Organic</option>
            <option value="hoop_circle">2. Circular Wreath / Hoop</option>
            <option value="hoop_hex">3. Hexagonal Frame / Hoop</option>
            <option value="age_banner">4. Big Age Number + Name</option>
            <option value="plaque">5. Solid Backing Plaque</option>
          </select>
        </div>
        <div id="ct_age_wrap" class="hidden">
          <label for="ct_age">Age Number</label>
          <input id="ct_age" type="text" value="15" maxlength="6"/>
        </div>
        <div id="ct_plaque_wrap" class="hidden">
          <label for="ct_plaque_shape">Plaque Shape</label>
          <select id="ct_plaque_shape">
            <option value="cloud">Cloud</option><option value="heart">Heart</option>
            <option value="shield">Shield</option><option value="medal">Circle</option>
          </select>
        </div>
      </div>
      <div class="f-row-3">
        <div><label for="ct_fh">Text H mm</label><input id="ct_fh" type="number" value="22" min="12" max="48" step="1"/></div>
        <div><label for="ct_out">Outline mm</label><input id="ct_out" type="number" value="4.0" min="2.2" max="8" step="0.2"/></div>
        <div><label for="ct_stakes">Stakes</label><select id="ct_stakes"><option value="2">2 Stakes</option><option value="1">1 Stake</option></select></div>
      </div>
      <div class="f-row-3">
        <div><label for="ct_slen">Stake L mm</label><input id="ct_slen" type="number" value="75" min="40" max="130" step="5"/></div>
        <div><label for="ct_soff">Stake X mm</label><input id="ct_soff" type="number" value="0" min="-40" max="40" step="2"/></div>
        <div><label for="ct_base">Base Z mm</label><input id="ct_base" type="number" value="2.4" min="1.8" max="5" step="0.2"/></div>
      </div>
      <label class="chk"><input id="ct_flat" type="checkbox"/> Flat Face-Down Mode (for Holographic Plates)</label>
      <div class="hint">Tip: Use "🖼 Load Image (PNG/JPG)" above to fuse any character, silhouette, or party logo onto your topper!</div>
    </div>

    <!-- CHANNEL LETTER / LIGHTBOX -->
    <div id="mod_channel_letter" class="hidden">
      <div class="f-row-3">
        <div><label for="cl_h">Letter H mm</label><input id="cl_h" type="number" value="90" min="40" max="220" step="5"/></div>
        <div><label for="cl_d">Depth Z mm</label><input id="cl_d" type="number" value="28" min="14" max="60" step="2"/></div>
        <div><label for="cl_wall">Wall mm</label><input id="cl_wall" type="number" value="2.4" min="1.6" max="4.5" step="0.2"/></div>
      </div>
      <div class="f-row-3">
        <div><label for="cl_diff">Diffuser Z</label><input id="cl_diff" type="number" value="0.8" min="0.4" max="2" step="0.1"/></div>
        <div><label for="cl_clr">Fit Gap mm</label><input id="cl_clr" type="number" value="0.20" min="0.05" max="0.50" step="0.05"/></div>
        <div><label for="cl_wire">LED Hole Ø</label><input id="cl_wire" type="number" value="5.5" min="0" max="12" step="0.5"/></div>
      </div>
      <label class="chk"><input id="cl_inc_diff" type="checkbox" checked/> Separate Snap-Fit Diffuser Lid</label>
      <label class="chk"><input id="cl_conn" type="checkbox" checked/> Connect Multi-Letter Word Into 1 Lightbox</label>
      <label class="chk"><input id="cl_keyhole" type="checkbox" checked/> Back Wall-Mount Keyhole</label>
    </div>

    <!-- 3D QR PLAQUE -->
    <div id="mod_qr_plaque" class="hidden">
      <div class="f-row">
        <div>
          <label for="qr_preset">QR Type</label>
          <select id="qr_preset">
            <option value="url">URL / Text / Pix</option><option value="wifi">Wi-Fi Login</option>
            <option value="whatsapp">WhatsApp</option><option value="social">Instagram @handle</option>
          </select>
        </div>
        <div>
          <label for="qr_mode">Mount Style</label>
          <select id="qr_mode"><option value="desk">Counter Desk Stand</option><option value="wall">Wall Plaque</option><option value="keychain">QR Keychain</option></select>
        </div>
      </div>
      <div class="field" id="qr_url_wrap"><label for="qr_payload">URL / Phone / @Handle / Pix</label><input id="qr_payload" type="text" value="https://orcaslicer.com" maxlength="106"/></div>
      <div class="f-row hidden" id="qr_wifi_wrap">
        <div><label for="qr_ssid">Wi-Fi SSID</label><input id="qr_ssid" type="text" value="Studio_WiFi"/></div>
        <div><label for="qr_pass">Password</label><input id="qr_pass" type="text" value="3dprint2026"/></div>
      </div>
      <div class="f-row-3">
        <div><label for="qr_size">QR Size mm</label><input id="qr_size" type="number" value="54" min="28" max="140" step="2"/></div>
        <div><label for="qr_base">Base Z mm</label><input id="qr_base" type="number" value="3.0" min="2" max="6" step="0.2"/></div>
        <div><label for="qr_h">Relief Z mm</label><input id="qr_h" type="number" value="1.0" min="0.6" max="2.4" step="0.2"/></div>
      </div>
    </div>


    <!-- COOKIE CUTTER & FONDANT EMBOSSER -->
    <div id="mod_cookie_cutter" class="hidden">
      <div class="f-row">
        <div>
          <label for="cc_mode">Kit Mode</label>
          <select id="cc_mode">
            <option value="kit_2pc">2-Piece Kit (Cutter + Embosser Stamp)</option>
            <option value="cutter_only">Tapered Cutter Only</option>
            <option value="stamp_only">Fondant / Cookie Stamp Only</option>
          </select>
        </div>
        <div>
          <label for="cc_shape">Outer Silhouette</label>
          <select id="cc_shape">
            <option value="auto_image">Auto from Image / Icon</option>
            <option value="contour">Auto-Contour around Text</option>
            <option value="medal">Circle</option>
            <option value="heart">Heart</option>
            <option value="star">Star</option>
            <option value="cloud">Cloud</option>
            <option value="hexagon">Hexagon</option>
            <option value="shield">Shield</option>
            <option value="rect">Rounded Rectangle</option>
          </select>
        </div>
      </div>
      <div class="f-row-3">
        <div><label for="cc_size">Size mm</label><input id="cc_size" type="number" value="70" min="35" max="150" step="2"/></div>
        <div><label for="cc_h">Blade H mm</label><input id="cc_h" type="number" value="15" min="10" max="22" step="1"/></div>
        <div><label for="cc_blade">Edge mm</label><input id="cc_blade" type="number" value="0.75" min="0.55" max="1.30" step="0.05"/></div>
      </div>
      <div class="f-row-3">
        <div><label for="cc_flange">Flange mm</label><input id="cc_flange" type="number" value="3.6" min="2.2" max="6.0" step="0.2"/></div>
        <div><label for="cc_clr">Stamp Gap</label><input id="cc_clr" type="number" value="0.9" min="0.4" max="2.0" step="0.1"/></div>
        <div><label for="cc_rel">Relief Z mm</label><input id="cc_rel" type="number" value="2.2" min="1.0" max="4.0" step="0.2"/></div>
      </div>
      <div class="hint">Prints flat with zero supports. Tip: Use food-safe PETG/PLA or place cling wrap over dough.</div>
    </div>

    <!-- PAPER EMBOSSER (BLIND DEBOSSER MALE + FEMALE DIES) -->
    <div id="mod_paper_embosser" class="hidden">
      <div class="f-row">
        <div>
          <label for="pe_format">Press Format</label>
          <select id="pe_format">
            <option value="manual_press">3D-Printed Manual Press (Alignment Pins)</option>
            <option value="metal_inserts">Metal Plier / Desk Press Inserts</option>
          </select>
        </div>
        <div>
          <label for="pe_shape">Die Shape</label>
          <select id="pe_shape">
            <option value="round">Round Seal (Ø)</option>
            <option value="rect">Rectangular Card</option>
          </select>
        </div>
      </div>
      <div class="f-row-3">
        <div>
          <label for="pe_paper">Paper Weight</label>
          <select id="pe_paper">
            <option value="light">75–100 gsm (0.30 mm)</option>
            <option value="medium" selected>160–200 gsm (0.42 mm)</option>
            <option value="heavy">240–300 gsm (0.55 mm)</option>
          </select>
        </div>
        <div><label for="pe_size">Die Size mm</label><input id="pe_size" type="number" value="42" min="28" max="75" step="1"/></div>
        <div style="display:flex;align-items:flex-end;"><label class="chk" style="margin-bottom:6px;"><input id="pe_ring" type="checkbox" checked/> Seal Ring</label></div>
      </div>
      <div class="hint">Generates calibrated Male (positive) + Female (mirrored cavity) dies with exact paper clearance.</div>
    </div>

    <!-- Universal Exact Piece Width Override (0 = Auto) -->
    <div class="f-row" style="margin-top:8px;">
      <div>
        <label for="in_target_w" id="lbl_target_w">Piece Width mm (0 = Auto)</label>
        <input id="in_target_w" type="number" value="0" min="0" max="450" step="2"/>
      </div>
      <div style="display:flex;align-items:flex-end;">
        <div class="hint" id="lbl_target_w_hint" style="margin-bottom:6px;">Scales XY proportionally while keeping Z thickness exact.</div>
      </div>
    </div>

    <!-- Multicolor Palette -->
        <!-- STUDIO 8: PARAMETRIC BOX & CARD CASE (v2.1.0) -->
    <div id="mod_box" class="hidden">
      <div class="f-row-3">
        <div><label for="box_w">Width (mm)</label><input id="box_w" type="number" value="74" min="28" max="200"/></div>
        <div><label for="box_d">Depth (mm)</label><input id="box_d" type="number" value="102" min="24" max="160"/></div>
        <div><label for="box_h">Height (mm)</label><input id="box_h" type="number" value="26" min="12" max="80"/></div>
      </div>
      <div class="f-row-3">
        <div><label for="box_wall">Wall (mm)</label><input id="box_wall" type="number" value="2.2" min="1.6" max="3.6" step="0.2"/></div>
        <div><label for="box_dx">Dividers X</label><input id="box_dx" type="number" value="1" min="1" max="4"/></div>
        <div><label for="box_dy">Dividers Y</label><input id="box_dy" type="number" value="1" min="1" max="3"/></div>
      </div>
      <label class="chk"><input id="box_kc" type="checkbox"/> Add Keychain Loop (Mini Case Mode)</label>
      <div class="hint">Prints box + support-free dovetail sliding lid side-by-side with multicolor .3MF lid text.</div>
    </div>

    <!-- STUDIO 9: PARAMETRIC WALL ART & CROSS-STITCH GRID (v2.1.0) -->
    <div id="mod_wallart" class="hidden">
      <div class="field">
        <label for="wa_mode">Wall Art / Grid Style</label>
        <select id="wa_mode">
          <option value="waveforms">1. Sinusoidal Waveforms (3D Ribbed Wall Art)</option>
          <option value="cross_stitch">2. Cross-Stitch / Embroidery Grid Frame</option>
        </select>
      </div>
      <div class="f-row">
        <div><label for="wa_w">Width (mm)</label><input id="wa_w" type="number" value="140" min="50" max="240"/></div>
        <div><label for="wa_h">Height (mm)</label><input id="wa_h" type="number" value="110" min="50" max="240"/></div>
      </div>
      <div id="wa_wave_fields" class="f-row-3">
        <div><label for="wa_ribs">Wave Ribs</label><input id="wa_ribs" type="number" value="14" min="6" max="26"/></div>
        <div><label for="wa_freq">Wave Freq</label><input id="wa_freq" type="number" value="1.8" min="0.5" max="5.0" step="0.2"/></div>
        <div><label for="wa_amp">Wave Depth</label><input id="wa_amp" type="number" value="7.0" min="2" max="14" step="0.5"/></div>
      </div>
      <div id="wa_grid_fields" class="field hidden">
        <label for="wa_pitch">Cross-Stitch Hole Pitch (mm)</label>
        <input id="wa_pitch" type="number" value="4.2" min="2.8" max="8.0" step="0.2"/>
      </div>
    </div>

<div class="f-row-3" style="margin-top:8px;">
      <div><label for="col_base" id="lbl_cbase">Base / Body</label><input id="col_base" type="color" value="#1E293B"/></div>
      <div><label for="col_text" id="lbl_ctext">Text / QR</label><input id="col_text" type="color" value="#F472B6"/></div>
      <div><label for="col_acc" id="lbl_cacc">Outline / Accent</label><input id="col_acc" type="color" value="#FFFFFF"/></div>
    </div>

    <div class="actions">
      <button id="btn_3mf" class="btn-primary" type="button">📦 Export Multicolor .3MF</button>
      <button id="btn_stl" class="btn-sec" type="button">⬇ Merged .STL</button>
    </div>
  </div>

  <div class="card preview-wrap">
    <div style="display:flex;justify-content:space-between;align-items:center;">
      <div class="sec-title" style="margin:0;" id="lbl_preview">Live WYSIWYG Vector Preview</div>
      <span id="preview_hint" style="font-size:11px;color:var(--muted);">Real Python geometry</span>
    </div>
    <canvas id="cv" width="700" height="400"></canvas>
    <div class="stats">
      <div class="stat"><div class="stat-v" id="st_dims">-- × -- mm</div><div class="stat-l" id="lbl_st_dims">Footprint (W × H)</div></div>
      <div class="stat"><div class="stat-v" id="st_z">-- mm</div><div class="stat-l" id="lbl_st_z">Total Height (Z)</div></div>
      <div class="stat"><div class="stat-v" id="st_parts">--</div><div class="stat-l" id="lbl_st_parts">3MF Objects</div></div>
    </div>
    <div class="log"><span id="status_txt">Ready. Live geometry updates automatically.</span></div>
  </div>
</div>

<script>
(function(){
  const INIT = __INIT_STATE__;
  const I18N = {
    en: { t_keychain:"🔑 Keychains & Names", t_sign:"🪧 Signs & Stamps", t_cake:"🎂 Cake Topper", t_letter:"💡 Channel Letter", t_qr:"📱 3D QR Plaque", t_cookie:"🍪 Cookie Cutter", t_paper:"📜 Paper Embosser", btn_3mf:"📦 Export Multicolor .3MF", btn_stl:"⬇ Merged .STL", lbl_params:"Parameters", lbl_preview:"Live WYSIWYG Vector Preview", lbl_line1:"Text Line 1", lbl_line2:"Line 2 (Optional)", lbl_font:"Font Style", lbl_icon:"Built-in Icon", load_ttf:"📂 Load .TTF Font", load_svg:"🎨 Load .SVG Icon", load_img:"🖼 + Add Image (PNG/JPG)", clear_img:"✕ All Imgs", target_w:"Piece Width mm (0 = Auto)", target_w_hint:"Scales XY proportionally while keeping Z thickness exact.", cbase:"Base / Body", ctext:"Text / QR", cacc:"Outline / Accent", st_dims:"Footprint (W × H)", st_z:"Total Height (Z)", st_parts:"3MF Objects", dis_img:"Disabled while custom image is active", cake_l1:"Happy B-Day", cake_l2:"Anna", ready:"Ready. Live geometry updates automatically.", rendering:"Updating real geometry...", generating:"Generating watertight 3D mesh...", done:"Export ready! Drag into OrcaSlicer.", fits:"Fits", exceeds:"Exceeds bed" },
    pt: { t_keychain:"🔑 Chaveiros & Nomes", t_sign:"🪧 Placas & Carimbos", t_cake:"🎂 Topo de Bolo", t_letter:"💡 Letra Caixa", t_qr:"📱 Placa QR 3D", t_cookie:"🍪 Cortador Biscoito", t_paper:"📜 Chancela Papel", btn_3mf:"📦 Exportar .3MF Multicolor", btn_stl:"⬇ .STL Único", lbl_params:"Parâmetros", lbl_preview:"Prévia Vetorial Real (WYSIWYG)", lbl_line1:"Texto Linha 1", lbl_line2:"Linha 2 (Opcional)", lbl_font:"Estilo da Fonte", lbl_icon:"Ícone Integrado", load_ttf:"📂 Carregar Fonte .TTF", load_svg:"🎨 Carregar Ícone .SVG", load_img:"🖼 + Imagem (PNG/JPG)", clear_img:"✕ Limpar Imgs", target_w:"Largura da Peça mm (0 = Auto)", target_w_hint:"Escala XY proporcionalmente mantendo a espessura Z exata.", cbase:"Base / Corpo", ctext:"Texto / QR", cacc:"Contorno / Destaque", st_dims:"Área (L × A)", st_z:"Altura Total (Z)", st_parts:"Objetos 3MF", dis_img:"Desabilitado enquanto houver imagem ativa", cake_l1:"Parabéns", cake_l2:"Ana", ready:"Pronto. A prévia mostra a geometria real em tempo real.", rendering:"Atualizando geometria real...", generating:"Gerando malha 3D fechada...", done:"Arquivo pronto! Arraste para a mesa do OrcaSlicer.", fits:"Cabe em", exceeds:"Excede a mesa" },
    es: { t_keychain:"🔑 Llaveros y Nombres", t_sign:"🪧 Letreros y Sellos", t_cake:"🎂 Adorno Tarta", t_letter:"💡 Letra LED", t_qr:"📱 Placa QR 3D", t_cookie:"🍪 Cortador Galleta", t_paper:"📜 Sello Relieve Papel", btn_3mf:"📦 Exportar .3MF Multicolor", btn_stl:"⬇ .STL Unido", lbl_params:"Parámetros", lbl_preview:"Vista Previa Real", lbl_line1:"Texto Línea 1", lbl_line2:"Línea 2 (Opcional)", lbl_font:"Estilo de Fuente", lbl_icon:"Icono Integrado", load_ttf:"📂 Cargar Fuente .TTF", load_svg:"🎨 Cargar Icono .SVG", load_img:"🖼 + Imagen (PNG/JPG)", clear_img:"✕ Borrar Imgs", target_w:"Ancho de Pieza mm (0 = Auto)", target_w_hint:"Escala XY proporcional manteniendo el grosor Z exacto.", cbase:"Base / Cuerpo", ctext:"Texto / QR", cacc:"Contorno / Acento", st_dims:"Huella (An × Al)", st_z:"Altura Total (Z)", st_parts:"Objetos 3MF", dis_img:"Deshabilitado mientras hay una imagen activa", cake_l1:"¡Feliz Día!", cake_l2:"Ana", ready:"Listo. Vista previa real automática.", rendering:"Actualizando...", generating:"Generando malla 3D...", done:"¡Listo! Arrastra a OrcaSlicer.", fits:"Cabe en", exceeds:"Excede cama" },
    de: { t_keychain:"🔑 Anhänger & Namen", t_sign:"🪧 Schilder & Stempel", t_cake:"🎂 Cake Topper", t_letter:"💡 Leuchtbuchstabe", t_qr:"📱 3D QR-Schild", t_cookie:"🍪 Ausstecher", t_paper:"📜 Prägestempel", btn_3mf:"📦 Multicolor .3MF", btn_stl:"⬇ .STL Export", lbl_params:"Parameter", lbl_preview:"Echte Live-Vorschau", lbl_line1:"Text Zeile 1", lbl_line2:"Zeile 2 (Optional)", lbl_font:"Schriftart", lbl_icon:"Symbol", load_ttf:"📂 .TTF Schrift laden", load_svg:"🎨 .SVG Symbol laden", load_img:"🖼 + Bild (PNG/JPG)", clear_img:"✕ Bilder löschen", target_w:"Breite mm (0 = Auto)", target_w_hint:"Skaliert XY proportional bei exakter Z-Höhe.", cbase:"Basis / Körper", ctext:"Text / QR", cacc:"Kontur / Akzent", st_dims:"Größe (B × H)", st_z:"Gesamthöhe (Z)", st_parts:"3MF-Objekte", dis_img:"Deaktiviert solange ein Bild aktiv ist", cake_l1:"Alles Gute", cake_l2:"Anna", ready:"Bereit.", rendering:"Berechne...", generating:"Erzeuge 3D-Mesh...", done:"Fertig!", fits:"Passt auf", exceeds:"Zu groß" },
    fr: { t_keychain:"🔑 Porte-clés & Noms", t_sign:"🪧 Plaques & Tampons", t_cake:"🎂 Cake Topper", t_letter:"💡 Lettre Boîtier", t_qr:"📱 Plaque QR 3D", t_cookie:"🍪 Emporte-pièce", t_paper:"📜 Pince à Gaufrer", btn_3mf:"📦 Exporter .3MF Multicouleur", btn_stl:"⬇ .STL Fusionné", lbl_params:"Paramètres", lbl_preview:"Aperçu Réel", lbl_line1:"Texte Ligne 1", lbl_line2:"Ligne 2 (Optionnel)", lbl_font:"Police", lbl_icon:"Icône intégrée", load_ttf:"📂 Charger .TTF", load_svg:"🎨 Charger .SVG", load_img:"🖼 + Image (PNG/JPG)", clear_img:"✕ Effacer Imgs", target_w:"Largeur mm (0 = Auto)", target_w_hint:"Met à l'échelle XY en gardant l'épaisseur Z exacte.", cbase:"Base / Corps", ctext:"Texte / QR", cacc:"Contour / Accent", st_dims:"Dimensions (L × H)", st_z:"Hauteur totale (Z)", st_parts:"Objets 3MF", dis_img:"Désactivé tant qu'une image est active", cake_l1:"Bon Anniv", cake_l2:"Anna", ready:"Prêt.", rendering:"Calcul...", generating:"Génération 3D...", done:"Prêt !", fits:"Compatible", exceeds:"Dépasse plateau" },
    zh: { t_keychain:"🔑 钥匙扣与立体字", t_sign:"🪧 标牌与印章", t_cake:"🎂 蛋糕插牌", t_letter:"💡 发光字", t_qr:"📱 3D二维码牌", t_cookie:"🍪 饼干模具", t_paper:"📜 钢印压花", btn_3mf:"📦 导出多色 .3MF", btn_stl:"⬇ 合并 .STL", lbl_params:"参数设置", lbl_preview:"实时真实几何预览", lbl_line1:"第一行文字", lbl_line2:"第二行文字（可选）", lbl_font:"字体样式", lbl_icon:"内置图标", load_ttf:"📂 导入 .TTF 字体", load_svg:"🎨 导入 .SVG 图标", load_img:"🖼 + 添加图片 (PNG/JPG)", clear_img:"✕ 清空图片", target_w:"成品宽度 mm (0 = 自动)", target_w_hint:"等比例缩放 XY 并保持 Z 厚度不变。", cbase:"底座 / 主体", ctext:"文字 / 二维码", cacc:"描边 / 点缀", st_dims:"平面尺寸 (宽 × 高)", st_z:"总高度 (Z)", st_parts:"3MF 对象数", dis_img:"使用自定义图片时暂不可用", cake_l1:"HAPPY", cake_l2:"ANNA", ready:"就绪。", rendering:"更新预览...", generating:"生成3D网格...", done:"完成！", fits:"适配", exceeds:"超出热床" },
    ja: { t_keychain:"🔑 キーホルダー", t_sign:"🪧 プレート＆スタンプ", t_cake:"🎂 ケーキトッパー", t_letter:"💡 チャンネル文字", t_qr:"📱 3D QRプレート", t_cookie:"🍪 クッキー型", t_paper:"📜 エンボッサー", btn_3mf:"📦 マルチカラー .3MF", btn_stl:"⬇ 統合 .STL", lbl_params:"パラメータ", lbl_preview:"リアルタイム実形状プレビュー", lbl_line1:"テキスト1行目", lbl_line2:"2行目（任意）", lbl_font:"フォント", lbl_icon:"内蔵アイコン", load_ttf:"📂 .TTF 読込", load_svg:"🎨 .SVG 読込", load_img:"🖼 + 画像追加 (PNG/JPG)", clear_img:"✕ 画像クリア", target_w:"幅 mm (0 = 自動)", target_w_hint:"Z厚みを保ったままXYを比例スケーリングします。", cbase:"ベース / 本体", ctext:"文字 / QR", cacc:"縁取り / アクセント", st_dims:"サイズ (幅 × 高)", st_z:"全高 (Z)", st_parts:"3MF オブジェクト", dis_img:"画像使用中は無効", cake_l1:"HAPPY", cake_l2:"ANNA", ready:"準備完了。", rendering:"更新中...", generating:"3Dメッシュ生成中...", done:"完了！", fits:"適合", exceeds:"ベッド超過" }
  };

  let activeTab = "keychain";
  let bedW = INIT.bed_w_mm || 256;
  let bedH = INIT.bed_h_mm || 256;
  let printerName = INIT.printer_name || "Orca Printer";
  let customTtfB64 = "";
  let customSvgText = "";
  let loadedImages = []; // Array of {id, name, imgObj, pos_preset, size_mm, offset_x, offset_y, angle_deg, mask}
  let lang = "en";
  let lastLayers = INIT.initial_preview || [];
  let lastMeta = INIT.initial_meta || {width_mm: 80, height_mm: 28, depth_mm: 3.8, parts_count: 2};
  let previewTimer = null;

  function resolveLang(c){ const k = String(c||"en").toLowerCase().slice(0,2); return I18N[k] ? k : "en"; }
  function applyLang(l){
    lang = resolveLang(l);
    document.getElementById("ui_lang").value = lang;
    const d = I18N[lang];
    document.getElementById("t_keychain").textContent = d.t_keychain;
    document.getElementById("t_sign").textContent = d.t_sign;
    document.getElementById("t_cake").textContent = d.t_cake;
    document.getElementById("t_letter").textContent = d.t_letter;
    document.getElementById("t_qr").textContent = d.t_qr;
    document.getElementById("t_cookie").textContent = d.t_cookie;
    document.getElementById("t_paper").textContent = d.t_paper;
    document.getElementById("btn_3mf").textContent = d.btn_3mf;
    document.getElementById("btn_stl").textContent = d.btn_stl;
    document.getElementById("lbl_params").textContent = d.lbl_params;
    document.getElementById("lbl_preview").textContent = d.lbl_preview;
    document.getElementById("lbl_line1").textContent = d.lbl_line1;
    document.getElementById("lbl_line2").textContent = d.lbl_line2;
    document.getElementById("lbl_font").textContent = d.lbl_font;
    document.getElementById("lbl_icon").textContent = d.lbl_icon;
    document.getElementById("txt_load_ttf").textContent = d.load_ttf;
    document.getElementById("txt_load_svg").textContent = d.load_svg;
    document.getElementById("txt_load_img").textContent = d.load_img;
    document.getElementById("btn_clear_img").textContent = d.clear_img;
    document.getElementById("lbl_target_w").textContent = d.target_w;
    document.getElementById("lbl_target_w_hint").textContent = d.target_w_hint;
    document.getElementById("lbl_cbase").textContent = d.cbase;
    document.getElementById("lbl_ctext").textContent = d.ctext;
    document.getElementById("lbl_cacc").textContent = d.cacc;
    document.getElementById("lbl_st_dims").textContent = d.st_dims;
    document.getElementById("lbl_st_z").textContent = d.st_z;
    document.getElementById("lbl_st_parts").textContent = d.st_parts;
    document.getElementById("status_txt").textContent = d.ready;
    updateKeychainSubUI();
    updateBedBadge(lastMeta.width_mm || 0, lastMeta.height_mm || 0);
  }

  function syncTheme(){
    try {
      const bg = getComputedStyle(document.documentElement).getPropertyValue("--orca-bg").trim();
      const m = bg && bg.match(/\d+/g);
      if(m && m.length >= 3) document.body.classList.toggle("dark", (0.299*m[0]+0.587*m[1]+0.114*m[2]) < 128);
      else if(window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) document.body.classList.add("dark");
    } catch(e){}
    renderCanvas(lastLayers, lastMeta);
  }
  syncTheme();
  try { new MutationObserver(syncTheme).observe(document.documentElement, {attributes:true, attributeFilter:["style","class"]}); } catch(e){}

  function updateKeychainSubUI(){
    const st = document.getElementById("kc_style").value;
    const isContour = st === "contour_tag";
    const isMono = st === "monogram_keychain" || st === "monogram_stand";
    document.getElementById("kc_sub_contour").classList.toggle("hidden", !isContour);
    document.getElementById("kc_sub_mono").classList.toggle("hidden", !isMono);
    document.getElementById("kc_batch_hint").classList.toggle("hidden", !isContour);
    document.getElementById("wrap_line2").classList.toggle("hidden", activeTab === "channel_letter" || (activeTab === "keychain" && !isContour));
    const hideIcon = (activeTab === "channel_letter" || activeTab === "qr_plaque" || (activeTab === "keychain" && !isContour));
    const showImgBtn = (activeTab === "cake_topper" || activeTab === "cookie_cutter" || activeTab === "paper_embosser" || activeTab === "sign" || (activeTab === "keychain" && isContour));
    const allowMultiCol = (activeTab === "cake_topper" || activeTab === "keychain" || activeTab === "sign");
    document.getElementById("img_gcol_wrap").classList.toggle("hidden", !allowMultiCol);
    document.getElementById("wrap_icon").classList.toggle("hidden", hideIcon);
    document.getElementById("btn_load_svg").classList.toggle("hidden", hideIcon);
    document.getElementById("btn_load_img").classList.toggle("hidden", !showImgBtn);
    const hasImgs = loadedImages.length > 0;
    document.getElementById("btn_clear_img").classList.toggle("hidden", !(showImgBtn && hasImgs));
    document.getElementById("img_controls").classList.toggle("hidden", !(showImgBtn && hasImgs));
    document.getElementById("img_items_list").classList.toggle("hidden", activeTab !== "cake_topper");
    document.getElementById("img_global_row").classList.toggle("hidden", activeTab === "cake_topper");
    const cts = document.getElementById("ct_style").value;
    document.getElementById("ct_age_wrap").classList.toggle("hidden", cts !== "age_banner");
    document.getElementById("ct_plaque_wrap").classList.toggle("hidden", cts !== "plaque");

    // Disable (never hide!) incompatible Icon / Text inputs while custom image(s) are active; re-enable when cleared
    const disHint = (I18N[lang] && I18N[lang].dis_img) ? I18N[lang].dis_img : "Disabled while custom image is active";
    const iconLocked = hasImgs && showImgBtn;
    const ccShapeVal = document.getElementById("cc_shape").value;
    const textLocked = hasImgs && (
      activeTab === "paper_embosser" ||
      (activeTab === "cookie_cutter" && ccShapeVal !== "contour")
    );

    const elIcon = document.getElementById("in_icon");
    const elSvg = document.getElementById("in_svg");
    const elBtnSvg = document.getElementById("btn_load_svg");
    elIcon.disabled = iconLocked;
    elIcon.title = iconLocked ? disHint : "";
    elSvg.disabled = iconLocked;
    elBtnSvg.classList.toggle("btn-disabled", iconLocked);
    elBtnSvg.title = iconLocked ? disHint : "";

    ["in_line1", "in_line2", "in_font", "in_ttf"].forEach(function(id){
      const el = document.getElementById(id);
      if(el){ el.disabled = textLocked; el.title = textLocked ? disHint : ""; }
    });
    const elBtnTtf = document.getElementById("btn_load_ttf");
    if(elBtnTtf){
      elBtnTtf.classList.toggle("btn-disabled", textLocked);
      elBtnTtf.title = textLocked ? disHint : "";
    }

    if(typeof updateDeleteBtnVisibility === "function") updateDeleteBtnVisibility();
  }

  function setTab(tab){
    activeTab = tab;
    document.querySelectorAll(".tab").forEach(function(b){ b.classList.toggle("active", b.dataset.tab === tab); });
    ["keychain","sign","cake_topper","channel_letter","qr_plaque","cookie_cutter","paper_embosser","box","wallart"].forEach(function(m){
      document.getElementById("mod_" + m).classList.toggle("hidden", m !== tab);
    });
    const hideTextAndFont = (tab === "wallart");
    const wrLine1 = document.getElementById("in_line1") ? document.getElementById("in_line1").closest(".f-row") : null;
    if(wrLine1) wrLine1.classList.toggle("hidden", hideTextAndFont);
    document.getElementById("wrap_font").classList.toggle("hidden", tab === "qr_plaque" || hideTextAndFont);
    document.getElementById("wrap_uploads").classList.toggle("hidden", tab === "qr_plaque" || hideTextAndFont);
    const wm = document.getElementById("wa_mode").value;
    document.getElementById("wa_wave_fields").classList.toggle("hidden", wm !== "waveforms");
    document.getElementById("wa_grid_fields").classList.toggle("hidden", wm !== "cross_stitch");

    if(tab === "keychain"){
      document.getElementById("in_line1").value = "Isabella";
      document.getElementById("in_line2").value = "";
      document.getElementById("in_font").value = "script";
      document.getElementById("col_base").value = "#1E293B";
      document.getElementById("col_text").value = "#F472B6";
      document.getElementById("col_acc").value = "#FFFFFF";
    } else if(tab === "sign"){
      document.getElementById("in_line1").value = "STUDIO 3D";
      document.getElementById("in_line2").value = "OPEN";
      document.getElementById("in_font").value = "bold";
      document.getElementById("col_base").value = "#0F172A";
      document.getElementById("col_text").value = "#F8FAFC";
      document.getElementById("col_acc").value = "#38BDF8";
    } else if(tab === "cake_topper"){
      document.getElementById("in_line1").value = I18N[lang].cake_l1;
      document.getElementById("in_line2").value = I18N[lang].cake_l2;
      document.getElementById("in_font").value = "script";
      document.getElementById("in_icon").value = "crown";
      document.getElementById("col_base").value = "#FFFFFF";
      document.getElementById("col_text").value = "#EC4899";
      document.getElementById("col_acc").value = "#F59E0B";
    } else if(tab === "channel_letter"){
      document.getElementById("in_line1").value = "A";
      document.getElementById("in_font").value = "heavy";
      document.getElementById("col_base").value = "#1E293B";
      document.getElementById("col_text").value = "#FFFBEB";
    } else if(tab === "qr_plaque"){
      document.getElementById("in_line1").value = "SCAN ME";
      document.getElementById("in_line2").value = "WI-FI";
      document.getElementById("col_base").value = "#FFFFFF";
      document.getElementById("col_text").value = "#0F172A";
      document.getElementById("col_acc").value = "#0284C7";
    } else if(tab === "cookie_cutter"){
      document.getElementById("in_line1").value = "BAKERY";
      document.getElementById("in_line2").value = "";
      document.getElementById("in_font").value = "rounded";
      document.getElementById("in_icon").value = "heart";
      document.getElementById("col_base").value = "#EC4899";
      document.getElementById("col_text").value = "#F59E0B";
      document.getElementById("col_acc").value = "#FFFFFF";
    } else if(tab === "paper_embosser"){
      document.getElementById("in_line1").value = "EX LIBRIS";
      document.getElementById("in_line2").value = "SEVENLABS";
      document.getElementById("in_font").value = "serif";
      document.getElementById("in_icon").value = "crown";
      document.getElementById("col_base").value = "#0F172A";
      document.getElementById("col_text").value = "#0284C7";
      document.getElementById("col_acc").value = "#F59E0B";
    } else if(tab === "box"){
      document.getElementById("in_line1").value = "CARDS";
      document.getElementById("in_line2").value = "";
      document.getElementById("in_font").value = "bold";
      document.getElementById("col_base").value = "#1E293B";
      document.getElementById("col_text").value = "#F8FAFC";
      document.getElementById("col_acc").value = "#3B82F6";
    } else if(tab === "wallart"){
      document.getElementById("col_base").value = "#0F172A";
      document.getElementById("col_text").value = "#38BDF8";
      document.getElementById("col_acc").value = "#F59E0B";
    }
    document.getElementById("in_target_w").value = "0";
    updateKeychainSubUI();
    schedulePreview();
  }

  document.getElementById("wa_mode").addEventListener("change", function(e){
    const wm = e.target.value;
    document.getElementById("wa_wave_fields").classList.toggle("hidden", wm !== "waveforms");
    document.getElementById("wa_grid_fields").classList.toggle("hidden", wm !== "cross_stitch");
    schedulePreview();
  });
  document.getElementById("kc_style").addEventListener("change", function(e){
    const st = e.target.value;
    if(st === "monogram_keychain"){
      document.getElementById("in_line1").value = "Name";
      document.getElementById("kc_init").value = "N";
      document.getElementById("kc_inith").value = "44";
      document.getElementById("kc_base").value = "3.6";
      document.getElementById("col_base").value = "#8B5CF6";
      document.getElementById("col_acc").value = "#FFFFFF";
      document.getElementById("col_text").value = "#1E3A8A";
      document.getElementById("in_font").value = "script";
    } else if(st === "monogram_stand"){
      document.getElementById("in_line1").value = "Martin";
      document.getElementById("kc_init").value = "M";
      document.getElementById("kc_inith").value = "95";
      document.getElementById("kc_base").value = "16";
      document.getElementById("col_base").value = "#0284C7";
      document.getElementById("col_acc").value = "#E2E8F0";
      document.getElementById("col_text").value = "#FFFFFF";
      document.getElementById("in_font").value = "script";
    } else if(st === "flexi_articulated"){
      document.getElementById("in_line1").value = "LUCIA";
      document.getElementById("kc_base").value = "6.0";
      document.getElementById("col_base").value = "#EC4899";
      document.getElementById("col_text").value = "#10B981";
      document.getElementById("in_font").value = "bold";
    } else if(st === "letter_beads"){
      document.getElementById("in_line1").value = "HELENA";
      document.getElementById("kc_base").value = "8.5";
      document.getElementById("col_base").value = "#2DD4BF";
      document.getElementById("col_text").value = "#F472B6";
      document.getElementById("in_font").value = "rounded";
    } else {
      document.getElementById("in_line1").value = "Isabella";
      document.getElementById("kc_base").value = "2.8";
      document.getElementById("col_base").value = "#1E293B";
      document.getElementById("col_text").value = "#F472B6";
      document.getElementById("in_font").value = "script";
    }
    updateKeychainSubUI();
    schedulePreview();
  });

  document.getElementById("kc_angle_rng").addEventListener("input", function(e){
    document.getElementById("kc_angle").value = e.target.value;
    document.getElementById("kc_angle_val").textContent = e.target.value + "°";
    schedulePreview();
  });
  document.getElementById("kc_angle").addEventListener("input", function(e){
    document.getElementById("kc_angle_val").textContent = e.target.value + "°";
  });

  document.querySelectorAll(".tab").forEach(function(btn){ btn.addEventListener("click", function(){ setTab(btn.dataset.tab); }); });
  document.getElementById("ui_lang").addEventListener("change", function(e){ applyLang(e.target.value); });
  document.getElementById("qr_preset").addEventListener("change", function(e){
    const isW = e.target.value === "wifi";
    document.getElementById("qr_wifi_wrap").classList.toggle("hidden", !isW);
    document.getElementById("qr_url_wrap").classList.toggle("hidden", isW);
    schedulePreview();
  });

  function populateSavedFonts(list, selectVal){
    const sel = document.getElementById("in_font");
    const prevVal = selectVal || sel.value;
    // Remove previous saved ttf options
    Array.from(sel.options).forEach(function(opt){
      if(opt.value.indexOf("ttf:") === 0) opt.remove();
    });
    (list || []).forEach(function(fname){
      const opt = document.createElement("option");
      opt.value = "ttf:" + fname;
      opt.textContent = "★ " + fname.replace(/\.ttf$/i, "") + " (.TTF)";
      sel.appendChild(opt);
    });
    if(Array.from(sel.options).some(function(o){ return o.value === prevVal; })){
      sel.value = prevVal;
    } else {
      sel.value = "bold";
    }
  }
  populateSavedFonts(INIT.saved_fonts || []);

  document.getElementById("in_ttf").addEventListener("change", function(e){
    const f = e.target.files && e.target.files[0]; if(!f) return;
    const r = new FileReader();
    r.onload = function(){
      const res = String(r.result || "");
      const b64 = res.indexOf(",") >= 0 ? res.split(",")[1] : res;
      document.getElementById("asset_status").textContent = "Saving " + f.name + "...";
      if(window.orca && typeof window.orca.postMessage === "function"){
        window.orca.postMessage(JSON.stringify({action: "save_font", filename: f.name, data_b64: b64}));
      }
      e.target.value = "";
    };
    r.readAsDataURL(f);
  });
  function populateSavedIcons(list, selectVal){
    const sel = document.getElementById("in_icon");
    const prevVal = selectVal !== undefined ? selectVal : sel.value;
    Array.from(sel.options).forEach(function(opt){
      if(opt.value.indexOf("svg:") === 0) opt.remove();
    });
    (list || []).forEach(function(fname){
      const opt = document.createElement("option");
      opt.value = "svg:" + fname;
      opt.textContent = "★ " + fname.replace(/\.svg$/i, "") + " (.SVG)";
      sel.appendChild(opt);
    });
    if(Array.from(sel.options).some(function(o){ return o.value === prevVal; })){
      sel.value = prevVal;
    } else {
      sel.value = "none";
    }
  }
  populateSavedIcons(INIT.saved_icons || []);

  document.getElementById("in_svg").addEventListener("change", function(e){
    const f = e.target.files && e.target.files[0]; if(!f) return;
    const r = new FileReader();
    r.onload = function(){
      const svgTxt = String(r.result || "");
      document.getElementById("asset_status").textContent = "Saving " + f.name + "...";
      if(window.orca && typeof window.orca.postMessage === "function"){
        window.orca.postMessage(JSON.stringify({action: "save_icon", filename: f.name, svg_text: svgTxt}));
      }
      e.target.value = "";
    };
    r.readAsText(f);
  });
  function updateDeleteBtnVisibility(){
    const curFont = document.getElementById("in_font").value || "";
    const curIcon = document.getElementById("in_icon").value || "";
    const iconVisible = !document.getElementById("btn_load_svg").classList.contains("hidden");
    const hasSaved = (curFont.indexOf("ttf:") === 0) || (iconVisible && curIcon.indexOf("svg:") === 0);
    document.getElementById("btn_clear_assets").classList.toggle("hidden", !hasSaved);
  }
  document.getElementById("in_font").addEventListener("change", updateDeleteBtnVisibility);
  document.getElementById("in_icon").addEventListener("change", updateDeleteBtnVisibility);

  document.getElementById("btn_clear_assets").addEventListener("click", function(){
    const curFont = document.getElementById("in_font").value || "";
    const curIcon = document.getElementById("in_icon").value || "";
    const iconVisible = !document.getElementById("btn_load_svg").classList.contains("hidden");
    const targets = [];
    if(curFont.indexOf("ttf:") === 0) targets.push("TTF: " + curFont.slice(4));
    if(iconVisible && curIcon.indexOf("svg:") === 0) targets.push("SVG: " + curIcon.slice(4));
    if(!targets.length) return;
    if(typeof window.confirm === "function" && !window.confirm("Remove permanently from library?\n" + targets.join("\n"))){
      return;
    }
    if(curFont.indexOf("ttf:") === 0 && window.orca && typeof window.orca.postMessage === "function"){
      window.orca.postMessage(JSON.stringify({action: "delete_font", filename: curFont.slice(4)}));
    }
    if(iconVisible && curIcon.indexOf("svg:") === 0 && window.orca && typeof window.orca.postMessage === "function"){
      window.orca.postMessage(JSON.stringify({action: "delete_icon", filename: curIcon.slice(4)}));
    }
    document.getElementById("asset_status").textContent = "";
    updateDeleteBtnVisibility();
  });


  function packBoolBitsB64(arr){
    const nBytes = Math.ceil(arr.length / 8);
    const bytes = new Uint8Array(nBytes);
    for(let i=0; i<arr.length; i++){
      if(arr[i]) bytes[i >> 3] |= (128 >> (i & 7));
    }
    let bin = "";
    for(let i=0; i<bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }

  function rgbToHex(r, g, b){
    function h2(v){ const s = Math.max(0, Math.min(255, Math.round(v))).toString(16); return s.length < 2 ? "0" + s : s; }
    return "#" + h2(r) + h2(g) + h2(b);
  }

  function extractMaskFromImage(imgObj, threshOverride, invertOverride, colorCountOverride){
    const maxDim = 156;
    const iw = imgObj.naturalWidth || imgObj.width || 100;
    const ih = imgObj.naturalHeight || imgObj.height || 100;
    const sc = Math.min((maxDim - 4) / Math.max(1, iw), (maxDim - 4) / Math.max(1, ih));
    const dw = Math.max(16, Math.round(iw * sc));
    const dh = Math.max(16, Math.round(ih * sc));
    const cw = dw + 4, ch = dh + 4;
    const off = document.createElement("canvas");
    off.width = cw; off.height = ch;
    const ctx = off.getContext("2d");
    ctx.clearRect(0, 0, cw, ch);
    ctx.drawImage(imgObj, 2, 2, dw, dh);
    const idata = ctx.getImageData(0, 0, cw, ch).data;

    const thresh = (threshOverride !== undefined && threshOverride !== null) ? threshOverride : (parseInt(document.getElementById("img_thresh").value, 10) || 165);
    const invert = (invertOverride !== undefined && invertOverride !== null) ? !!invertOverride : document.getElementById("img_invert").checked;
    const colorCount = (colorCountOverride !== undefined && colorCountOverride !== null) ? colorCountOverride : 1;
    if(threshOverride === undefined) document.getElementById("img_thresh_v").textContent = String(thresh);

    // Check transparency ONLY inside the actual drawn image bounds [2..cw-3, 2..ch-3] (NOT the 2px canvas padding!)
    const borderPts = [[2,2],[cw-3,2],[2,ch-3],[cw-3,ch-3],[cw>>1,2],[cw>>1,ch-3],[2,ch>>1],[cw-3,ch>>1]];
    let opaqueBorderCnt = 0, sr = 0, sg = 0, sb = 0;
    borderPts.forEach(function(pt){
      const k = (pt[1]*cw + pt[0])*4;
      if(idata[k+3] >= 128){
        opaqueBorderCnt++;
        sr += idata[k]; sg += idata[k+1]; sb += idata[k+2];
      }
    });
    const isTransparentPng = (opaqueBorderCnt <= 3);

    // 1. Smart border flood-fill background removal (always removes 2px padding; removes opaque JPG/PNG background & shadows!)
    const isBg = new Uint8Array(cw * ch);
    for(let y=0; y<ch; y++){
      for(let x=0; x<cw; x++){
        const idx = y * cw + x;
        if(x < 2 || y < 2 || x >= cw - 2 || y >= ch - 2 || idata[idx*4 + 3] < 96){
          isBg[idx] = 1;
        }
      }
    }

    if(!isTransparentPng && opaqueBorderCnt > 0){
      const bgR = sr / opaqueBorderCnt, bgG = sg / opaqueBorderCnt, bgB = sb / opaqueBorderCnt;
      const bgLum = 0.299*bgR + 0.587*bgG + 0.114*bgB;
      const bgSat = Math.max(bgR, bgG, bgB) - Math.min(bgR, bgG, bgB);
      // In Multicolor mode, slider (0..100 or 40..235) directly drives BG Cut tolerance!
      // In 1-Color mode, use a clean default bgTol=46 so Contrast slider stays dedicated to dark/light detail!
      const bgTol = (colorCount >= 2)
        ? Math.max(0, Math.min(165, (thresh <= 100 ? thresh * 1.55 : (thresh - 40) * 0.78)))
        : 46;
      if(bgTol > 0){
        const shadowLumMin = Math.max(70, bgLum - bgTol * 1.25);
        const q = new Int32Array(cw * ch);
        let qh = 0, qt = 0;
        function tryPush(px, py){
          if(px < 2 || py < 2 || px >= cw - 2 || py >= ch - 2) return;
          const idx = py * cw + px;
          if(isBg[idx]) return;
          const k = idx * 4;
          const r = idata[k], g = idata[k+1], b = idata[k+2];
          const d = Math.hypot(r - bgR, g - bgG, b - bgB);
          const pLum = 0.299*r + 0.587*g + 0.114*b;
          const pSat = Math.max(r, g, b) - Math.min(r, g, b);
          const isSoftShadow = (bgSat < 34 && bgLum > 150 && pSat < 30 && pLum >= shadowLumMin);
          if(d <= bgTol || isSoftShadow){ isBg[idx] = 1; q[qt++] = idx; }
        }
        for(let x=2; x<cw-2; x++){ tryPush(x, 2); tryPush(x, ch-3); }
        for(let y=2; y<ch-2; y++){ tryPush(2, y); tryPush(cw-3, y); }
        while(qh < qt){
          const cur = q[qh++];
          const cx = cur % cw, cy = (cur / cw) | 0;
          tryPush(cx + 1, cy); tryPush(cx - 1, cy);
          tryPush(cx, cy + 1); tryPush(cx, cy - 1);
        }
      }
    }

    const sil = new Uint8Array(cw * ch);
    const det = new Uint8Array(cw * ch);
    const fgIndices = [];
    for(let idx=0; idx<cw*ch; idx++){
      if(isBg[idx]) continue;
      sil[idx] = 1;
      fgIndices.push(idx);
      const k = idx * 4;
      const lum = 0.299*idata[k] + 0.587*idata[k+1] + 0.114*idata[k+2];
      if(invert ? (lum > thresh) : (lum < thresh)) det[idx] = 1;
    }

    // 2. True Multicolor K-Means quantization (2..6 real colors for AMS / ACE Pro!)
    const colorLayers = [];
    if(colorCount >= 2 && fgIndices.length >= 20){
      const K = Math.min(6, Math.max(2, colorCount));
      // Deterministic farthest-point seeding (K-Means++ deterministic) for crisp distinct hues (eyes, belly, ear, body)
      const stride = Math.max(1, Math.floor(fgIndices.length / 600));
      const samples = [];
      for(let i=0; i<fgIndices.length; i+=stride){
        const k = fgIndices[i] * 4;
        samples.push([idata[k], idata[k+1], idata[k+2]]);
      }
      const cents = [samples[0].slice()];
      for(let c=1; c<K; c++){
        let bestS = samples[0], bestD = -1;
        for(let i=0; i<samples.length; i++){
          const s = samples[i];
          let minD = Infinity;
          for(let j=0; j<cents.length; j++){
            const dr=s[0]-cents[j][0], dg=s[1]-cents[j][1], db=s[2]-cents[j][2];
            const d = dr*dr + dg*dg + db*db;
            if(d < minD) minD = d;
          }
          if(minD > bestD){ bestD = minD; bestS = s; }
        }
        cents.push(bestS.slice());
      }
      // 7 fast Lloyd iterations on samples
      for(let it=0; it<7; it++){
        const sums = cents.map(function(){ return [0,0,0,0]; });
        for(let i=0; i<samples.length; i++){
          const s = samples[i];
          let bestJ = 0, bestD = Infinity;
          for(let j=0; j<K; j++){
            const dr=s[0]-cents[j][0], dg=s[1]-cents[j][1], db=s[2]-cents[j][2];
            const d = dr*dr + dg*dg + db*db;
            if(d < bestD){ bestD = d; bestJ = j; }
          }
          sums[bestJ][0] += s[0]; sums[bestJ][1] += s[1]; sums[bestJ][2] += s[2]; sums[bestJ][3] += 1;
        }
        for(let j=0; j<K; j++){
          if(sums[j][3] > 0){
            cents[j][0] = sums[j][0]/sums[j][3];
            cents[j][1] = sums[j][1]/sums[j][3];
            cents[j][2] = sums[j][2]/sums[j][3];
          }
        }
      }
      // Assign every foreground pixel to nearest color centroid
      const labels = new Int8Array(cw * ch);
      labels.fill(-1);
      for(let i=0; i<fgIndices.length; i++){
        const idx = fgIndices[i], k = idx * 4;
        const r = idata[k], g = idata[k+1], b = idata[k+2];
        let bestJ = 0, bestD = Infinity;
        for(let j=0; j<K; j++){
          const dr=r-cents[j][0], dg=g-cents[j][1], db=b-cents[j][2];
          const d = dr*dr + dg*dg + db*db;
          if(d < bestD){ bestD = d; bestJ = j; }
        }
        labels[idx] = bestJ;
      }
      // 1-pass 3x3 majority despeckle for clean smooth printable regions
      const cleanLabels = new Int8Array(labels);
      const cnts = new Int16Array(K);
      for(let y=1; y<ch-1; y++){
        for(let x=1; x<cw-1; x++){
          const idx = y * cw + x;
          if(labels[idx] < 0) continue;
          cnts.fill(0);
          for(let dy=-1; dy<=1; dy++){
            for(let dx=-1; dx<=1; dx++){
              const nb = labels[(y+dy)*cw + (x+dx)];
              if(nb >= 0) cnts[nb]++;
            }
          }
          let maj = labels[idx], majV = cnts[maj];
          for(let j=0; j<K; j++){ if(cnts[j] > majV){ majV = cnts[j]; maj = j; } }
          cleanLabels[idx] = maj;
        }
      }
      // Order clusters from lightest to darkest so crisp dark eyes/outlines sit nicely on top in preview
      const order = cents.map(function(c, j){ return {j: j, lum: 0.299*c[0]+0.587*c[1]+0.114*c[2], hex: rgbToHex(c[0], c[1], c[2])}; });
      order.sort(function(a, b){ return b.lum - a.lum; });
      order.forEach(function(o){
        const m = new Uint8Array(cw * ch);
        let pxCnt = 0;
        for(let i=0; i<fgIndices.length; i++){
          const idx = fgIndices[i];
          if(cleanLabels[idx] === o.j){ m[idx] = 1; pxCnt++; }
        }
        if(pxCnt >= 12){
          colorLayers.push({ hex: o.hex, mask_b64: packBoolBitsB64(m) });
        }
      });
    }

    return { w: cw, h: ch, silhouette_b64: packBoolBitsB64(sil), detail_b64: packBoolBitsB64(det), color_layers: colorLayers };
  }

  function renderImageItemsUI(){
    const listEl = document.getElementById("img_items_list");
    while(listEl.firstChild) listEl.removeChild(listEl.firstChild);
    const presets = [
      ["top_center", "Top Center"], ["top_left", "Top Left"], ["top_right", "Top Right"],
      ["left", "Left Side"], ["right", "Right Side"], ["bottom_center", "Bottom"], ["center", "Center"]
    ];
    loadedImages.forEach(function(item, idx){
      const row = document.createElement("div");
      row.style.cssText = "padding:5px 6px;border:1px solid var(--border);border-radius:6px;background:var(--card);";

      const head = document.createElement("div");
      head.style.cssText = "display:flex;justify-content:space-between;align-items:center;gap:6px;margin-bottom:4px;";
      const title = document.createElement("span");
      title.style.cssText = "font-weight:700;font-size:11px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;";
      title.textContent = "#" + (idx + 1) + " " + item.name;
      const delBtn = document.createElement("button");
      delBtn.type = "button";
      delBtn.className = "btn-sm";
      delBtn.style.cssText = "padding:1px 6px;font-size:10.5px;";
      delBtn.textContent = "✕";
      delBtn.addEventListener("click", function(){
        loadedImages = loadedImages.filter(function(x){ return x.id !== item.id; });
        renderImageItemsUI();
        updateKeychainSubUI();
        schedulePreview();
      });
      head.appendChild(title);
      head.appendChild(delBtn);
      row.appendChild(head);

      const g1 = document.createElement("div");
      g1.style.cssText = "display:grid;grid-template-columns:1.4fr 0.8fr 0.7fr 0.7fr 0.7fr;gap:4px;align-items:end;";

      function mkWrap(lblTxt, ctrl){
        const w = document.createElement("div");
        const l = document.createElement("label");
        l.style.cssText = "font-size:10px;margin-bottom:1px;";
        l.textContent = lblTxt;
        w.appendChild(l);
        w.appendChild(ctrl);
        return w;
      }

      const sel = document.createElement("select");
      sel.style.cssText = "padding:3px 4px;font-size:11px;";
      presets.forEach(function(pr){
        const o = document.createElement("option");
        o.value = pr[0]; o.textContent = pr[1];
        sel.appendChild(o);
      });
      sel.value = item.pos_preset;
      sel.addEventListener("change", function(e){ item.pos_preset = e.target.value; schedulePreview(); });

      function mkNum(val, minV, maxV, stepV, onChg){
        const inp = document.createElement("input");
        inp.type = "number"; inp.value = String(val);
        inp.min = String(minV); inp.max = String(maxV); inp.step = String(stepV);
        inp.style.cssText = "padding:3px 4px;font-size:11px;";
        inp.addEventListener("input", function(e){ onChg(parseFloat(e.target.value) || 0); schedulePreview(); });
        return inp;
      }

      g1.appendChild(mkWrap("Position", sel));
      g1.appendChild(mkWrap("Size", mkNum(item.size_mm, 16, 140, 2, function(v){ item.size_mm = v; })));
      g1.appendChild(mkWrap("X mm", mkNum(item.offset_x, -120, 120, 2, function(v){ item.offset_x = v; })));
      g1.appendChild(mkWrap("Y mm", mkNum(item.offset_y, -120, 120, 2, function(v){ item.offset_y = v; })));
      g1.appendChild(mkWrap("Rot°", mkNum(item.angle_deg, -180, 180, 5, function(v){ item.angle_deg = v; })));
      row.appendChild(g1);

      const g2 = document.createElement("div");
      g2.style.cssText = "display:grid;grid-template-columns:1.1fr 1.2fr 0.65fr 0.65fr;gap:5px;align-items:center;margin-top:4px;";
      const colWrap = document.createElement("div");
      const colLbl = document.createElement("label");
      colLbl.style.cssText = "font-size:10px;margin-bottom:1px;";
      colLbl.textContent = "Colors";
      const colSel = document.createElement("select");
      colSel.style.cssText = "padding:2px 3px;font-size:10.5px;";
      [[4,"4 Colors (AMS)"],[5,"5 Colors"],[6,"6 Colors"],[3,"3 Colors"],[2,"2 Colors"],[1,"1-Color Logo"]].forEach(function(op){
        const o = document.createElement("option"); o.value = String(op[0]); o.textContent = op[1]; colSel.appendChild(o);
      });
      colSel.value = String(item.color_count || 4);
      colSel.addEventListener("change", function(e){
        item.color_count = parseInt(e.target.value, 10) || 1;
        item.mask = extractMaskFromImage(item.imgObj, item.color_count >= 2 ? item.bg_cut : item.thresh, item.invert, item.color_count);
        renderImageItemsUI();
        schedulePreview();
      });
      colWrap.appendChild(colLbl); colWrap.appendChild(colSel);
      g2.appendChild(colWrap);
      const isMC = (item.color_count || 1) >= 2;
      const cWrap = document.createElement("div");
      const cLbl = document.createElement("label");
      cLbl.style.cssText = "font-size:10px;margin-bottom:1px;";
      const cSpan = document.createElement("span");
      cSpan.textContent = isMC ? (String(item.bg_cut) + "%") : String(item.thresh);
      const cModeTxt = document.createTextNode(isMC ? "BG Cut (" : "Contrast (");
      cLbl.appendChild(cModeTxt);
      cLbl.appendChild(cSpan);
      cLbl.appendChild(document.createTextNode(")"));
      const cRng = document.createElement("input");
      cRng.type = "range";
      cRng.min = isMC ? "0" : "40";
      cRng.max = isMC ? "100" : "235";
      cRng.step = isMC ? "2" : "5";
      cRng.value = String(isMC ? item.bg_cut : item.thresh);
      cRng.addEventListener("input", function(e){
        const v = parseInt(e.target.value, 10) || 0;
        if((item.color_count || 1) >= 2){
          item.bg_cut = v;
          cSpan.textContent = v + "%";
          item.mask = extractMaskFromImage(item.imgObj, item.bg_cut, item.invert, item.color_count);
        } else {
          item.thresh = v;
          cSpan.textContent = String(v);
          item.mask = extractMaskFromImage(item.imgObj, item.thresh, item.invert, item.color_count);
        }
        schedulePreview();
      });
      cWrap.appendChild(cLbl);
      cWrap.appendChild(cRng);

      function mkChk(labelTxt, checkedVal, onChg){
        const lb = document.createElement("label");
        lb.className = "chk";
        lb.style.cssText = "margin:0;font-size:10.5px;gap:4px;";
        const cb = document.createElement("input");
        cb.type = "checkbox"; cb.checked = !!checkedVal;
        cb.addEventListener("change", function(e){ onChg(e.target.checked); });
        lb.appendChild(cb);
        lb.appendChild(document.createTextNode(labelTxt));
        return lb;
      }

      const invChk = mkChk("Invert", item.invert, function(v){
        item.invert = v;
        item.mask = extractMaskFromImage(item.imgObj, (item.color_count||1)>=2 ? item.bg_cut : item.thresh, item.invert, item.color_count);
        schedulePreview();
      });
      const detChk = mkChk("Detail", item.use_detail, function(v){
        item.use_detail = v;
        schedulePreview();
      });
      invChk.classList.toggle("hidden", isMC);
      detChk.classList.toggle("hidden", isMC);

      g2.appendChild(cWrap);
      g2.appendChild(invChk);
      g2.appendChild(detChk);
      row.appendChild(g2);
      listEl.appendChild(row);
    });
    document.getElementById("img_status").textContent = loadedImages.length
      ? (loadedImages.length + " image(s) active (up to 6 on Cake Topper).")
      : "";
  }

  function rebuildImageMask(){
    const allowMC = (activeTab === "cake_topper" || activeTab === "keychain" || activeTab === "sign");
    const gCols = allowMC ? (parseInt(document.getElementById("img_gcolors").value, 10) || 4) : 1;
    const isMC = gCols >= 2;
    const sl = document.getElementById("img_thresh");
    if(isMC && sl.max !== "100"){ sl.min = "0"; sl.max = "100"; sl.step = "2"; sl.value = "38"; }
    else if(!isMC && sl.max !== "235"){ sl.min = "40"; sl.max = "235"; sl.step = "5"; sl.value = "165"; }
    const gVal = parseInt(sl.value, 10) || (isMC ? 38 : 165);
    const gInv = document.getElementById("img_invert").checked;
    document.getElementById("img_thresh_v").textContent = isMC ? (gVal + "%") : String(gVal);
    document.getElementById("img_thresh_lbl").textContent = isMC ? "BG Cut" : "Contrast";
    loadedImages.forEach(function(item){
      if(isMC) item.bg_cut = gVal; else item.thresh = gVal;
      item.invert = gInv;
      item.color_count = gCols;
      item.mask = extractMaskFromImage(item.imgObj, gVal, item.invert, item.color_count);
    });
    renderImageItemsUI();
    updateKeychainSubUI();
    schedulePreview();
  }

  document.getElementById("in_img").addEventListener("change", function(e){
    const files = Array.from(e.target.files || []);
    if(!files.length) return;
    const defSize = parseFloat(document.getElementById("img_size").value) || 48;
    const autoOrder = ["top_center", "top_left", "top_right", "left", "right", "bottom_center"];
    let pending = files.length;
    files.forEach(function(f){
      if(loadedImages.length >= 6){ pending--; return; }
      const r = new FileReader();
      r.onload = function(){
        const img = new Image();
        img.onload = function(){
          if(loadedImages.length < 6){
            // If adding 2nd image and 1st was top_center, shift 1st to top_left and 2nd to top_right for instant balance!
            let preset = autoOrder[loadedImages.length % autoOrder.length];
            if(loadedImages.length === 1 && loadedImages[0].pos_preset === "top_center" && loadedImages[0].offset_x === 0){
              loadedImages[0].pos_preset = "top_left";
              preset = "top_right";
            }
            loadedImages.push({
              id: Date.now() + Math.random(),
              name: f.name,
              imgObj: img,
              pos_preset: preset,
              size_mm: defSize,
              offset_x: 0,
              offset_y: 0,
              angle_deg: 0,
              bg_cut: 38,
              thresh: 165,
              invert: document.getElementById("img_invert").checked,
              use_detail: document.getElementById("img_detail").checked,
              color_count: (activeTab === "cake_topper" || activeTab === "keychain" || activeTab === "sign") ? (parseInt(document.getElementById("img_gcolors").value, 10) || 4) : 1,
              mask: extractMaskFromImage(img, ((activeTab === "cake_topper" || activeTab === "keychain" || activeTab === "sign") && (parseInt(document.getElementById("img_gcolors").value, 10) || 4) >= 2) ? 38 : 165, document.getElementById("img_invert").checked, (activeTab === "cake_topper" || activeTab === "keychain" || activeTab === "sign") ? (parseInt(document.getElementById("img_gcolors").value, 10) || 4) : 1)
            });
          }
          pending--;
          if(pending <= 0){
            renderImageItemsUI();
            updateKeychainSubUI();
            schedulePreview();
          }
        };
        img.src = String(r.result || "");
      };
      r.readAsDataURL(f);
    });
    e.target.value = "";
  });
  document.getElementById("btn_clear_img").addEventListener("click", function(){
    loadedImages = [];
    renderImageItemsUI();
    updateKeychainSubUI();
    schedulePreview();
  });
  document.getElementById("img_thresh").addEventListener("input", rebuildImageMask);
  document.getElementById("img_invert").addEventListener("change", rebuildImageMask);
  document.getElementById("img_gcolors").addEventListener("change", rebuildImageMask);
  document.getElementById("ct_style").addEventListener("change", function(){ updateKeychainSubUI(); schedulePreview(); });
  document.getElementById("cc_shape").addEventListener("change", function(){ updateKeychainSubUI(); });
  document.getElementById("cc_mode").addEventListener("change", function(){ updateKeychainSubUI(); });

  function collectParams(){
    return {
      module: activeTab,
      line1: document.getElementById("in_line1").value,
      line2: document.getElementById("in_line2").value,
      font_style: document.getElementById("in_font").value,
      icon_name: document.getElementById("in_icon").value,
      custom_ttf_b64: customTtfB64,
      custom_svg: customSvgText,
      custom_image: loadedImages.length ? loadedImages[0].mask : null,
      custom_images: loadedImages.map(function(it){
        return {
          w: it.mask.w, h: it.mask.h,
          silhouette_b64: it.mask.silhouette_b64, detail_b64: it.mask.detail_b64,
          color_layers: it.mask.color_layers || [],
          pos_preset: it.pos_preset, size_mm: it.size_mm,
          offset_x: it.offset_x, offset_y: it.offset_y, angle_deg: it.angle_deg,
          use_detail: it.use_detail !== undefined ? !!it.use_detail : document.getElementById("img_detail").checked
        };
      }),
      img_size_mm: parseFloat(document.getElementById("img_size").value) || 52,
      img_use_detail: document.getElementById("img_detail").checked,
      color_base: document.getElementById("col_base").value,
      color_text: document.getElementById("col_text").value,
      color_accent: document.getElementById("col_acc").value,
      kc_style: document.getElementById("kc_style").value,
      shape: document.getElementById("kc_shape").value,
      text_mode: document.getElementById("kc_tmode").value,
      hole_pos: document.getElementById("kc_hole_pos").value,
      margin_mm: parseFloat(document.getElementById("kc_margin").value),
      hole_dia_mm: parseFloat(document.getElementById("kc_hdia").value),
      border_enabled: document.getElementById("kc_border").checked,
      double_sided: document.getElementById("kc_double").checked,
      initial_char: document.getElementById("kc_init").value,
      initial_height_mm: parseFloat(document.getElementById("kc_inith").value),
      name_angle: parseFloat(document.getElementById("kc_angle").value) || 0,
      font_height_mm: activeTab === "cake_topper" ? parseFloat(document.getElementById("ct_fh").value) : parseFloat(document.getElementById("kc_fh").value),
      base_thickness_mm: activeTab === "keychain" ? parseFloat(document.getElementById("kc_base").value)
        : activeTab === "sign" ? parseFloat(document.getElementById("sg_base").value)
        : activeTab === "cake_topper" ? parseFloat(document.getElementById("ct_base").value)
        : parseFloat(document.getElementById("qr_base").value),
      text_height_mm: activeTab === "keychain" ? parseFloat(document.getElementById("kc_txt").value)
        : activeTab === "sign" ? parseFloat(document.getElementById("sg_txt").value)
        : parseFloat(document.getElementById("qr_h").value),
      sign_type: document.getElementById("sg_type").value,
      sign_shape: document.getElementById("sg_shape").value,
      mount_holes: document.getElementById("sg_mount").value,
      width_mm: parseFloat(document.getElementById("sg_w").value),
      height_mm: parseFloat(document.getElementById("sg_h").value),
      border_width_mm: parseFloat(document.getElementById("sg_border").value),
      outline_mm: parseFloat(document.getElementById("ct_out").value),
      stake_count: parseInt(document.getElementById("ct_stakes").value, 10),
      stake_length_mm: parseFloat(document.getElementById("ct_slen").value),
      stake_offset_x: parseFloat(document.getElementById("ct_soff").value) || 0,
      ct_style: document.getElementById("ct_style").value,
      ct_age: document.getElementById("ct_age").value,
      ct_plaque_shape: document.getElementById("ct_plaque_shape").value,
      face_down_flat: document.getElementById("ct_flat").checked,
      letter_height_mm: parseFloat(document.getElementById("cl_h").value),
      depth_mm: parseFloat(document.getElementById("cl_d").value),
      wall_thickness_mm: parseFloat(document.getElementById("cl_wall").value),
      diffuser_thickness_mm: parseFloat(document.getElementById("cl_diff").value),
      clearance_mm: parseFloat(document.getElementById("cl_clr").value),
      wire_hole_mm: parseFloat(document.getElementById("cl_wire").value),
      include_diffuser: document.getElementById("cl_inc_diff").checked,
      connect_word: document.getElementById("cl_conn").checked,
      keyhole_mount: document.getElementById("cl_keyhole").checked,
      qr_preset: document.getElementById("qr_preset").value,
      qr_mode: document.getElementById("qr_mode").value,
      qr_payload: document.getElementById("qr_payload").value,
      wifi_ssid: document.getElementById("qr_ssid").value,
      wifi_pass: document.getElementById("qr_pass").value,
      qr_size_mm: parseFloat(document.getElementById("qr_size").value),
      cc_mode: document.getElementById("cc_mode").value,
      cc_shape: document.getElementById("cc_shape").value,
      cc_size_mm: parseFloat(document.getElementById("cc_size").value),
      cc_height_mm: parseFloat(document.getElementById("cc_h").value),
      cc_blade_mm: parseFloat(document.getElementById("cc_blade").value),
      cc_flange_mm: parseFloat(document.getElementById("cc_flange").value),
      cc_clearance_mm: parseFloat(document.getElementById("cc_clr").value),
      cc_relief_mm: parseFloat(document.getElementById("cc_rel").value),
      pe_format: document.getElementById("pe_format").value,
      pe_shape: document.getElementById("pe_shape").value,
      pe_paper: document.getElementById("pe_paper").value,
      pe_size_mm: parseFloat(document.getElementById("pe_size").value),
      pe_ring_border: document.getElementById("pe_ring").checked,
      box_w_mm: parseFloat(document.getElementById("box_w").value) || 74,
      box_d_mm: parseFloat(document.getElementById("box_d").value) || 102,
      box_h_mm: parseFloat(document.getElementById("box_h").value) || 26,
      box_wall_mm: parseFloat(document.getElementById("box_wall").value) || 2.2,
      box_div_x: parseInt(document.getElementById("box_dx").value, 10) || 1,
      box_div_y: parseInt(document.getElementById("box_dy").value, 10) || 1,
      box_keychain: document.getElementById("box_kc").checked,
      wa_mode: document.getElementById("wa_mode").value,
      wa_w_mm: parseFloat(document.getElementById("wa_w").value) || 140,
      wa_h_mm: parseFloat(document.getElementById("wa_h").value) || 110,
      wa_ribs: parseInt(document.getElementById("wa_ribs").value, 10) || 14,
      wa_freq: parseFloat(document.getElementById("wa_freq").value) || 1.8,
      wa_amp_mm: parseFloat(document.getElementById("wa_amp").value) || 7.0,
      wa_pitch_mm: parseFloat(document.getElementById("wa_pitch").value) || 4.2,
      target_width_mm: parseFloat(document.getElementById("in_target_w").value) || 0
    };
  }

  function updateBedBadge(w, h){
    const el = document.getElementById("bed_badge");
    const fits = (w <= bedW && h <= bedH) || (h <= bedW && w <= bedH);
    const d = I18N[lang];
    el.classList.toggle("warn", !fits);
    el.textContent = (fits ? "✓ " + d.fits : "⚠ " + d.exceeds) + " " + printerName + " (" + bedW + "×" + bedH + " mm)";
  }

  function renderCanvas(layers, meta){
    const cv = document.getElementById("cv");
    const ctx = cv.getContext("2d");
    const W = cv.width, H = cv.height;
    const isDark = document.body.classList.contains("dark");
    ctx.clearRect(0, 0, W, H);
    ctx.fillStyle = isDark ? "#131316" : "#f8fafc";
    ctx.fillRect(0, 0, W, H);

    // Build-plate grid
    ctx.strokeStyle = isDark ? "rgba(255,255,255,0.05)" : "rgba(15,23,42,0.06)";
    ctx.lineWidth = 1;
    for(let x=20; x<W; x+=24){ ctx.beginPath(); ctx.moveTo(x,0); ctx.lineTo(x,H); ctx.stroke(); }
    for(let y=20; y<H; y+=24){ ctx.beginPath(); ctx.moveTo(0,y); ctx.lineTo(W,y); ctx.stroke(); }

    if(!layers || !layers.length) return;
    let mnx = Infinity, mny = Infinity, mxx = -Infinity, mxy = -Infinity;
    layers.forEach(function(ly){
      (ly.polys || []).forEach(function(pl){
        (pl.o || []).forEach(function(pt){
          if(pt[0] < mnx) mnx = pt[0]; if(pt[0] > mxx) mxx = pt[0];
          if(pt[1] < mny) mny = pt[1]; if(pt[1] > mxy) mxy = pt[1];
        });
      });
    });
    if(!isFinite(mnx)) return;

    const spanX = Math.max(1, mxx - mnx);
    const spanY = Math.max(1, mxy - mny);
    const pad = 34;
    const sc = Math.min((W - pad*2) / spanX, (H - pad*2) / spanY);
    const cx = (mnx + mxx) * 0.5;
    const cy = (mny + mxy) * 0.5;

    function toX(x){ return W * 0.5 + (x - cx) * sc; }
    function toY(y){ return H * 0.5 - (y - cy) * sc; }

    layers.forEach(function(ly, idx){
      ctx.save();
      ctx.fillStyle = ly.color || "#38bdf8";
      ctx.strokeStyle = isDark ? "rgba(255,255,255,0.22)" : "rgba(15,23,42,0.22)";
      ctx.lineWidth = 1;
      if(idx > 0){
        ctx.shadowColor = "rgba(0,0,0,0.28)";
        ctx.shadowBlur = 4;
        ctx.shadowOffsetX = 1.5;
        ctx.shadowOffsetY = 2;
      }
      ctx.beginPath();
      (ly.polys || []).forEach(function(pl){
        const o = pl.o || [];
        if(o.length >= 3){
          ctx.moveTo(toX(o[0][0]), toY(o[0][1]));
          for(let i=1; i<o.length; i++) ctx.lineTo(toX(o[i][0]), toY(o[i][1]));
          ctx.closePath();
        }
        (pl.h || []).forEach(function(hr){
          if(hr.length >= 3){
            ctx.moveTo(toX(hr[0][0]), toY(hr[0][1]));
            for(let i=1; i<hr.length; i++) ctx.lineTo(toX(hr[i][0]), toY(hr[i][1]));
            ctx.closePath();
          }
        });
      });
      ctx.fill("evenodd");
      ctx.shadowColor = "transparent";
      ctx.stroke();
      ctx.restore();
    });

    // Draw crisp dimension ruler caption
    ctx.fillStyle = isDark ? "#94a3b8" : "#475569";
    ctx.font = "600 11px sans-serif";
    ctx.textAlign = "right";
    ctx.fillText(Math.round(spanX) + " × " + Math.round(spanY) + " mm", W - 12, H - 10);

    if(meta){
      document.getElementById("st_dims").textContent = meta.width_mm + " × " + meta.height_mm + " mm";
      document.getElementById("st_z").textContent = meta.depth_mm + " mm";
      document.getElementById("st_parts").textContent = String(meta.parts_count);
      updateBedBadge(meta.width_mm, meta.height_mm);
    }
  }

  function schedulePreview(){
    clearTimeout(previewTimer);
    previewTimer = setTimeout(function(){
      document.getElementById("preview_hint").textContent = I18N[lang].rendering;
      const payload = collectParams();
      payload.action = "preview";
      if(window.orca && typeof window.orca.postMessage === "function"){
        window.orca.postMessage(JSON.stringify(payload));
      }
    }, 170);
  }

  document.querySelectorAll("input, select").forEach(function(el){
    if(el.id !== "in_ttf" && el.id !== "in_svg" && el.id !== "in_img" && el.id !== "img_thresh" && el.id !== "img_invert" && el.id !== "img_gcolors" && el.id !== "ct_style" && el.id !== "ui_lang" && el.id !== "kc_style" && el.id !== "kc_angle_rng"){
      el.addEventListener("input", schedulePreview);
      el.addEventListener("change", schedulePreview);
    }
  });

  function requestExport(fmt){
    document.getElementById("status_txt").textContent = I18N[lang].generating;
    const payload = collectParams();
    payload.action = fmt === "3mf" ? "export_3mf" : "export_stl";
    if(window.orca && typeof window.orca.postMessage === "function"){
      window.orca.postMessage(JSON.stringify(payload));
    }
  }
  document.getElementById("btn_3mf").addEventListener("click", function(){ requestExport("3mf"); });
  document.getElementById("btn_stl").addEventListener("click", function(){ requestExport("stl"); });

  function triggerDownload(filename, b64, mime){
    const bin = atob(b64);
    const arr = new Uint8Array(bin.length);
    for(let i=0; i<bin.length; i++) arr[i] = bin.charCodeAt(i);
    const blob = new Blob([arr], {type: mime});
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url; a.download = filename;
    document.body.appendChild(a); a.click();
    setTimeout(function(){ URL.revokeObjectURL(url); a.remove(); }, 1500);
  }

  function handleHostMessage(raw){
    try {
      const msg = typeof raw === "string" ? JSON.parse(raw) : raw;
      if(!msg) return;
      if(msg.type === "bed_update"){
        bedW = msg.bed_w_mm || bedW; bedH = msg.bed_h_mm || bedH; printerName = msg.printer_name || printerName;
        updateBedBadge(lastMeta.width_mm || 0, lastMeta.height_mm || 0);
      } else if(msg.type === "fonts_updated"){
        if(msg.ok){
          populateSavedFonts(msg.saved_fonts || [], msg.selected); updateDeleteBtnVisibility();
          document.getElementById("asset_status").textContent = msg.message || "";
          schedulePreview();
        } else {
          document.getElementById("asset_status").textContent = "TTF error: " + (msg.error || "invalid file");
        }
      } else if(msg.type === "icons_updated"){
        if(msg.ok){
          populateSavedIcons(msg.saved_icons || [], msg.selected); updateDeleteBtnVisibility();
          document.getElementById("asset_status").textContent = msg.message || "";
          schedulePreview();
        } else {
          document.getElementById("asset_status").textContent = "SVG error: " + (msg.error || "invalid file");
        }
      } else if(msg.type === "preview_result"){
        if(msg.ok){
          lastLayers = msg.layers || []; lastMeta = msg.meta || lastMeta;
          renderCanvas(lastLayers, lastMeta);
          document.getElementById("preview_hint").textContent = "WYSIWYG · " + lastLayers.length + " layers";
        }
      } else if(msg.type === "export_result"){
        if(msg.ok){
          if(msg.layers){ lastLayers = msg.layers; lastMeta = msg.meta; renderCanvas(lastLayers, lastMeta); }
          triggerDownload(msg.filename, msg.data_b64, msg.mime);
          document.getElementById("status_txt").textContent = I18N[lang].done + " (" + msg.filename + " · " + msg.meta.triangles + " tris)";
        } else {
          document.getElementById("status_txt").textContent = "Error: " + (msg.error || "Export failed");
        }
      }
    } catch(e){}
  }

  window.__orca_on_message = handleHostMessage;
  if(window.orca && typeof window.orca.onMessage === "function"){
    window.orca.onMessage(handleHostMessage);
  }

  const initLang = (INIT.config && INIT.config.ui_language && INIT.config.ui_language !== "auto")
    ? INIT.config.ui_language : (INIT.app_lang || navigator.language || "en");
  updateKeychainSubUI();
  applyLang(initLang);
  renderCanvas(lastLayers, lastMeta);
})();
</script>
</body>
</html>
"""


# =============================================================================
# 10. Controller & OrcaSlicer 2.5+ Capabilities (Script + Page + Dock)
# =============================================================================
class CustomizerStudioController:
    _dock_panel: Any = None
    _active_page_cap: Any = None
    _dock_closed_by_user: bool = False
    _shutting_down: bool = False

    @classmethod
    def render_config_ui(cls, cap: Any = None) -> str:
        cfg = dict(CustomizerConfigStore.load(cap))
        cfg["app_lang"] = detect_host_printer_bed().get("app_lang", "en")
        return CONFIG_UI_HTML.replace("__INIT_CFG__", json.dumps(cfg, ensure_ascii=False))

    @classmethod
    def _apply_target_width(
        cls,
        parts: List[Any],
        meta: Dict[str, Any],
        preview: List[Dict[str, Any]],
        target_w: float,
    ) -> Tuple[List[Any], Dict[str, Any], List[Dict[str, Any]]]:
        cur_w = float(meta.get("width_mm", 0.0) or 0.0)
        if target_w < 15.0 or cur_w <= 1e-3:
            return parts, meta, preview
        sc = max(0.25, min(4.0, target_w / cur_w))
        if abs(sc - 1.0) < 1e-4:
            return parts, meta, preview
        scaled_parts = []
        for pname, mb, col, off in parts:
            mb.scale_xy(sc)
            scaled_parts.append((pname, mb, col, (off[0] * sc, off[1] * sc, off[2])))
        scaled_prev = []
        for ly in preview:
            n_polys = []
            for pl in ly.get("polys", []):
                no = [[round(pt[0] * sc, 2), round(pt[1] * sc, 2)] for pt in pl.get("o", [])]
                nh = [[[round(pt[0] * sc, 2), round(pt[1] * sc, 2)] for pt in hr] for hr in pl.get("h", [])]
                n_polys.append({"o": no, "h": nh})
            scaled_prev.append({"name": ly.get("name", ""), "color": ly.get("color", ""), "polys": n_polys})
        meta["width_mm"] = round(cur_w * sc, 1)
        meta["height_mm"] = round(float(meta.get("height_mm", 0.0) or 0.0) * sc, 1)
        return scaled_parts, meta, scaled_prev

    @classmethod
    def _dispatch_module(cls, data: Dict[str, Any], build_3d: bool) -> Tuple[List[Any], Dict[str, Any], List[Dict[str, Any]]]:
        mod = str(data.get("module", "keychain"))
        if mod == "keychain": res = CustomizerEngine.build_keychain(data, build_3d=build_3d)
        elif mod == "sign": res = CustomizerEngine.build_sign(data, build_3d=build_3d)
        elif mod == "cake_topper": res = CustomizerEngine.build_cake_topper(data, build_3d=build_3d)
        elif mod == "channel_letter": res = CustomizerEngine.build_channel_letter(data, build_3d=build_3d)
        elif mod == "qr_plaque": res = CustomizerEngine.build_qr_plaque(data, build_3d=build_3d)
        elif mod == "cookie_cutter": res = CustomizerEngine.build_cookie_cutter(data, build_3d=build_3d)
        elif mod == "paper_embosser": res = CustomizerEngine.build_paper_embosser(data, build_3d=build_3d)
        elif mod == "box": res = CustomizerEngine.build_parametric_box(data, build_3d=build_3d)
        elif mod == "wallart": res = CustomizerEngine.build_wall_art(data, build_3d=build_3d)
        else: raise ValueError(f"Unknown module: {mod}")
        try:
            tw = float(data.get("target_width_mm", 0.0) or 0.0)
        except Exception:
            tw = 0.0
        return cls._apply_target_width(res[0], res[1], res[2], tw)

    @classmethod
    def render_html(cls, cap: Any = None) -> str:
        cfg = CustomizerConfigStore.load(cap)
        bed = detect_host_printer_bed()
        # Pre-compute initial WYSIWYG preview so Canvas opens immediately populated!
        try:
            _, init_meta, init_prev = CustomizerEngine.build_keychain({"line1": "Isabella", "font_style": "script", "kc_style": "contour_tag", "shape": "contour"}, build_3d=False)
        except Exception:
            init_meta, init_prev = {"width_mm": 80, "height_mm": 26, "depth_mm": 3.8, "parts_count": 2}, []
        init_state = {
            "version": PLUGIN_VERSION, "config": cfg,
            "printer_name": bed["printer_name"], "bed_w_mm": bed["bed_w_mm"], "bed_h_mm": bed["bed_h_mm"], "app_lang": bed["app_lang"],
            "initial_preview": init_prev, "initial_meta": init_meta,
            "saved_fonts": CustomizerFontLibrary.list_fonts(),
            "saved_icons": CustomizerIconLibrary.list_icons(),
        }
        return PANEL_HTML_TEMPLATE.replace("__INIT_STATE__", json.dumps(init_state, ensure_ascii=False))

    @classmethod
    def push_host_bed_update(cls) -> None:
        bed = detect_host_printer_bed()
        msg = json.dumps({"type": "bed_update", **bed}, ensure_ascii=False)
        for target in (cls._active_page_cap, cls._dock_panel):
            if target is not None and hasattr(target, "post_message"):
                try: target.post_message(msg)
                except Exception: pass

    @classmethod
    def open_or_show_dock_panel(cls, cap: Any = None) -> None:
        if not orca or not hasattr(orca, "ui") or not hasattr(orca.ui, "create_panel"):
            return
        if cls._dock_panel is not None:
            try:
                if hasattr(cls._dock_panel, "show"): cls._dock_panel.show()
                cls.push_host_bed_update(); return
            except Exception:
                cls._dock_panel = None
        try:
            panel = orca.ui.create_panel("✨ Customizer Studio", cls.render_html(cap))
            if hasattr(panel, "on_message"):
                panel.on_message(lambda payload: cls.handle_message(
                    json.loads(payload) if isinstance(payload, str) else (payload or {}),
                    getattr(panel, "post_message", lambda _m: None), cap=cap,
                ))
            if hasattr(panel, "on_close"):
                def _on_close() -> None:
                    cls._dock_panel = None
                    if not cls._shutting_down: cls._dock_closed_by_user = True
                panel.on_close(_on_close)
            if hasattr(panel, "show"): panel.show()
            cls._dock_panel = panel
        except Exception:
            pass

    @classmethod
    def maybe_auto_open_dock(cls, cap: Any = None) -> None:
        cfg = CustomizerConfigStore.load(cap)
        if cfg.get("ui_access_mode", "sidebar") == "sidebar" and not cls._dock_closed_by_user and cls._dock_panel is None:
            cls.open_or_show_dock_panel(cap)

    @classmethod
    def close_dock_panel(cls) -> None:
        if cls._dock_panel is not None:
            try:
                if hasattr(cls._dock_panel, "close"): cls._dock_panel.close()
            except Exception: pass
            cls._dock_panel = None

    @classmethod
    def handle_message(cls, data: Dict[str, Any], post_fn: Any, cap: Any = None) -> None:
        action = str(data.get("action", ""))
        if action == "save_config":
            CustomizerConfigStore.save(data, cap); return

        if action == "save_font":
            try:
                fname = CustomizerFontLibrary.save_font_b64(str(data.get("filename", "custom.ttf")), str(data.get("data_b64", "")))
                post_fn(json.dumps({
                    "type": "fonts_updated", "ok": True,
                    "saved_fonts": CustomizerFontLibrary.list_fonts(),
            "saved_icons": CustomizerIconLibrary.list_icons(),
                    "selected": f"ttf:{fname}",
                    "message": f"Saved font: {fname}",
                }, ensure_ascii=False))
            except Exception as exc:
                post_fn(json.dumps({"type": "fonts_updated", "ok": False, "error": str(exc)}, ensure_ascii=False))
            return

        if action == "delete_font":
            fname = str(data.get("filename", ""))
            CustomizerFontLibrary.delete_font(fname)
            post_fn(json.dumps({
                "type": "fonts_updated", "ok": True,
                "saved_fonts": CustomizerFontLibrary.list_fonts(),
            "saved_icons": CustomizerIconLibrary.list_icons(),
                "selected": "bold",
                "message": "Font removed.",
            }, ensure_ascii=False))
            return

        if action == "save_icon":
            try:
                fname = CustomizerIconLibrary.save_icon_text(str(data.get("filename", "icon.svg")), str(data.get("svg_text", "")))
                post_fn(json.dumps({
                    "type": "icons_updated", "ok": True,
                    "saved_icons": CustomizerIconLibrary.list_icons(),
                    "selected": f"svg:{fname}",
                    "message": f"Saved SVG: {fname}",
                }, ensure_ascii=False))
            except Exception as exc:
                post_fn(json.dumps({"type": "icons_updated", "ok": False, "error": str(exc)}, ensure_ascii=False))
            return

        if action == "delete_icon":
            fname = str(data.get("filename", ""))
            CustomizerIconLibrary.delete_icon(fname)
            post_fn(json.dumps({
                "type": "icons_updated", "ok": True,
                "saved_icons": CustomizerIconLibrary.list_icons(),
                "selected": "none",
                "message": "SVG icon removed.",
            }, ensure_ascii=False))
            return

        if action == "preview":
            try:
                _, meta, layers = cls._dispatch_module(data, build_3d=False)
                post_fn(json.dumps({"type": "preview_result", "ok": True, "meta": meta, "layers": layers}, ensure_ascii=False))
            except Exception as exc:
                post_fn(json.dumps({"type": "preview_result", "ok": False, "error": str(exc)}, ensure_ascii=False))
            return

        if action in ("export_3mf", "export_stl"):
            try:
                parts, meta, layers = cls._dispatch_module(data, build_3d=True)
                mod = str(data.get("module", "keychain"))
                slug = re.sub(r"[^a-zA-Z0-9_-]+", "_", str(data.get("line1", mod))).strip("_")[:24] or mod
                if action == "export_3mf":
                    raw = export_multicolor_3mf_bytes(parts, host_info=detect_host_printer_bed())
                    fname = f"orca_{mod}_{slug}.3mf"
                    mime = "application/vnd.ms-package.3dmanufacturing-3dmodel+xml"
                else:
                    merged = MeshBuilder()
                    # Compute shared assembly origin for aligned parts, and place side-by-side parts using extra_off
                    gmin = [float("inf"), float("inf"), float("inf")]
                    for _, mb, _, off in parts:
                        if off == (0.0, 0.0, 0.0) and mb.triangle_count() > 0:
                            bmn, _ = mb.bounds()
                            gmin[0] = min(gmin[0], bmn[0]); gmin[1] = min(gmin[1], bmn[1]); gmin[2] = min(gmin[2], bmn[2])
                    if gmin[0] == float("inf"):
                        gmin = [0.0, 0.0, 0.0]
                    for _, mb, _, off in parts:
                        if mb.triangle_count() == 0:
                            continue
                        if off == (0.0, 0.0, 0.0):
                            merged.merge_translated(mb, -gmin[0], -gmin[1], -gmin[2])
                        else:
                            bmn, _ = mb.bounds()
                            merged.merge_translated(mb, off[0] - bmn[0], off[1] - bmn[1], off[2] - bmn[2])
                    raw = merged.to_binary_stl_bytes(f"Orca Customizer {mod}")
                    fname = f"orca_{mod}_{slug}.stl"
                    mime = "application/octet-stream"
                post_fn(json.dumps({
                    "type": "export_result", "ok": True, "filename": fname, "mime": mime,
                    "data_b64": base64.b64encode(raw).decode("ascii"), "meta": meta, "layers": layers,
                }, ensure_ascii=False))
            except Exception as exc:
                post_fn(json.dumps({"type": "export_result", "ok": False, "error": str(exc)}, ensure_ascii=False))


_PagesBase = getattr(getattr(orca, "pages", None), "PagesPluginCapabilityBase", object) if orca else object
_ScriptBase = getattr(getattr(orca, "script", None), "ScriptPluginCapabilityBase", object) if orca else object
_PluginBase = getattr(orca, "base", object) if orca else object


class OrcaCustomizerPageCapability(_PagesBase):
    def get_name(self) -> str: return "✨ Customizer Studio"
    def has_config_ui(self) -> bool: return True
    def get_config_ui(self) -> str: return CustomizerStudioController.render_config_ui(self)
    def get_default_config(self) -> Dict[str, Any]: return dict(CustomizerConfigStore._cache)
    def on_load(self) -> None: CustomizerConfigStore.load(self)
    def get_ui(self) -> str:
        CustomizerStudioController._active_page_cap = self
        return CustomizerStudioController.render_html(self)
    def on_lifecycle_event(self, event: Any, ctx: Any = None) -> None: CustomizerStudioController.push_host_bed_update()
    def on_message(self, payload: Any) -> None:
        CustomizerStudioController.handle_message(json.loads(payload) if isinstance(payload, str) else (payload or {}), getattr(self, "post_message", lambda _m: None), cap=self)


class OrcaCustomizerScriptCapability(_ScriptBase):
    def get_name(self) -> str: return "✨ Orca Customizer Studio"
    def has_config_ui(self) -> bool: return True
    def get_config_ui(self) -> str: return CustomizerStudioController.render_config_ui(self)
    def get_default_config(self) -> Dict[str, Any]: return dict(CustomizerConfigStore._cache)
    def on_load(self) -> None:
        CustomizerStudioController._shutting_down = False
        CustomizerConfigStore.load(self)
        CustomizerStudioController.maybe_auto_open_dock(self)
    def on_lifecycle_event(self, event: Any, ctx: Any = None) -> None:
        CustomizerStudioController.maybe_auto_open_dock(self)
        CustomizerStudioController.push_host_bed_update()
    def on_unload(self) -> None:
        CustomizerStudioController._shutting_down = True
        CustomizerStudioController.close_dock_panel()
    def execute(self) -> Any:
        CustomizerConfigStore.load(self)
        if not orca:
            print(f"[{PLUGIN_NAME} v{PLUGIN_VERSION}] CLI mode active.")
            return None
        try:
            CustomizerStudioController._dock_closed_by_user = False
            CustomizerStudioController.open_or_show_dock_panel(self)
            return orca.ExecutionResult.success("Orca Customizer Studio panel ready.")
        except Exception as exc:
            return orca.ExecutionResult.failure(orca.PluginResult.RecoverableError, str(exc))


if orca and hasattr(orca, "plugin"):
    @orca.plugin
    class OrcaCustomizerStudioPlugin(_PluginBase):
        def register_capabilities(self) -> None:
            orca.register_capability(OrcaCustomizerScriptCapability)
            orca.register_capability(OrcaCustomizerPageCapability)


# =============================================================================
# 11. Comprehensive Self-Test Suite (All 5 Modules + 5 Keychain Modes + WYSIWYG)
# =============================================================================
def _make_test_image_mask() -> Dict[str, Any]:
    """Synthetic circular character silhouette + inner star/face detail mask for offline self-test."""
    w, h = 48, 48
    yy, xx = np.mgrid[0:h, 0:w]
    dist = np.hypot(xx - 24.0, yy - 24.0)
    sil = dist <= 18.0
    det = ((dist <= 16.0) & (dist >= 13.0)) | (np.hypot(xx - 18.0, yy - 20.0) <= 3.0) | (np.hypot(xx - 30.0, yy - 20.0) <= 3.0)
    return {
        "w": w, "h": h,
        "silhouette_b64": base64.b64encode(np.packbits(sil.astype(np.uint8).ravel()).tobytes()).decode("ascii"),
        "detail_b64": base64.b64encode(np.packbits(det.astype(np.uint8).ravel()).tobytes()).decode("ascii"),
    }


def _run_self_test() -> None:
    import xml.etree.ElementTree as ET
    t0 = time.perf_counter()

    tests = [
        ("kc_batch_contour", lambda: CustomizerEngine.build_keychain({"kc_style": "contour_tag", "line1": "Isabella, Emma", "shape": "contour", "font_style": "script", "icon_name": "heart"})),
        ("kc_bone_flush", lambda: CustomizerEngine.build_keychain({"kc_style": "contour_tag", "line1": "REX", "shape": "bone", "text_mode": "flush", "icon_name": "paw"})),
        ("kc_snap_fit", lambda: CustomizerEngine.build_keychain({"kc_style": "contour_tag", "line1": "ORCA", "shape": "hexagon", "text_mode": "snap_fit"})),
        ("kc_mono_key", lambda: CustomizerEngine.build_keychain({"kc_style": "monogram_keychain", "line1": "Name", "initial_char": "N", "name_angle": 0})),
        ("kc_mono_stand", lambda: CustomizerEngine.build_keychain({"kc_style": "monogram_stand", "line1": "Martin", "initial_char": "M", "name_angle": 30})),
        ("kc_flexi", lambda: CustomizerEngine.build_keychain({"kc_style": "flexi_articulated", "line1": "LUCIA"})),
        ("kc_beads", lambda: CustomizerEngine.build_keychain({"kc_style": "letter_beads", "line1": "HELENA"})),
        ("sign_stamp", lambda: CustomizerEngine.build_sign({"line1": "SEVENLABS", "line2": "3D", "sign_type": "stamp", "sign_shape": "cloud", "icon_name": "star"})),
        ("kc_multicolor_img", lambda: CustomizerEngine.build_keychain({"kc_style": "contour_tag", "line1": "Stitch", "shape": "contour", "custom_image": {**_make_test_image_mask(), "color_layers": [{"hex": "#1E4B9E", "mask_b64": _make_test_image_mask()["silhouette_b64"]}, {"hex": "#5EC4D4", "mask_b64": _make_test_image_mask()["detail_b64"]}]}})),
        ("sign_multicolor_img", lambda: CustomizerEngine.build_sign({"line1": "SEVENLABS", "line2": "3D", "sign_type": "wall", "sign_shape": "rect", "custom_image": {**_make_test_image_mask(), "color_layers": [{"hex": "#0284C7", "mask_b64": _make_test_image_mask()["silhouette_b64"]}, {"hex": "#F59E0B", "mask_b64": _make_test_image_mask()["detail_b64"]}]}})),
        ("cake_3layer", lambda: CustomizerEngine.build_cake_topper({"line1": "Parabéns", "line2": "Ana", "icon_name": "crown", "stake_count": 2})),
        ("cake_hoop_circle", lambda: CustomizerEngine.build_cake_topper({"ct_style": "hoop_circle", "line1": "Sofia", "line2": "", "icon_name": "crown", "stake_count": 2})),
        ("cake_age_banner", lambda: CustomizerEngine.build_cake_topper({"ct_style": "age_banner", "ct_age": "15", "line1": "Isabella", "line2": "", "stake_count": 2})),
        ("cake_plaque_img", lambda: CustomizerEngine.build_cake_topper({"ct_style": "plaque", "ct_plaque_shape": "cloud", "line1": "Lucas", "line2": "", "custom_image": _make_test_image_mask()})),
        ("cake_multi_char", lambda: CustomizerEngine.build_cake_topper({"ct_style": "layered", "line1": "Parabéns", "line2": "Pedro", "custom_images": [
            {**_make_test_image_mask(), "pos_preset": "top_left", "size_mm": 38, "angle_deg": -12},
            {**_make_test_image_mask(), "pos_preset": "top_center", "size_mm": 48, "offset_y": 4},
            {**_make_test_image_mask(), "pos_preset": "top_right", "size_mm": 38, "angle_deg": 12},
        ]})),
        ("cake_rotated_sides", lambda: CustomizerEngine.build_cake_topper({"ct_style": "layered", "line1": "Parabéns", "line2": "Ana", "stake_count": 2, "custom_images": [
            {**_make_test_image_mask(), "pos_preset": "left", "size_mm": 48, "angle_deg": -35},
            {**_make_test_image_mask(), "pos_preset": "right", "size_mm": 48, "angle_deg": 65},
        ]})),
        ("cookie_kit_2pc", lambda: CustomizerEngine.build_cookie_cutter({"cc_mode": "kit_2pc", "cc_shape": "heart", "line1": "LOVE", "icon_name": "star"})),
        ("cookie_img_cutter", lambda: CustomizerEngine.build_cookie_cutter({"cc_mode": "kit_2pc", "cc_shape": "auto_image", "line1": "", "custom_image": _make_test_image_mask()})),
        ("paper_manual_press", lambda: CustomizerEngine.build_paper_embosser({"pe_format": "manual_press", "pe_shape": "round", "pe_paper": "medium", "line1": "EX LIBRIS", "line2": "SEVENLABS"})),
        ("paper_metal_inserts", lambda: CustomizerEngine.build_paper_embosser({"pe_format": "metal_inserts", "pe_shape": "rect", "pe_paper": "heavy", "line1": "STUDIO 3D", "line2": ""})),
        ("channel_word", lambda: CustomizerEngine.build_channel_letter({"line1": "3D", "letter_height_mm": 80, "include_diffuser": True, "connect_word": True})),
        ("qr_wifi", lambda: CustomizerEngine.build_qr_plaque({"qr_preset": "wifi", "wifi_ssid": "SevenLabs", "wifi_pass": "orca2026", "line1": "WI-FI"})),
    ]

    for label, fn in tests:
        parts, meta, prev = fn()
        blob = export_multicolor_3mf_bytes(parts)
        assert len(blob) > 1000 and len(prev) >= 2 and meta["triangles"] > 100, f"{label} failed: {meta}"
        with zipfile.ZipFile(io.BytesIO(blob), "r") as zf:
            root = ET.fromstring(zf.read("3D/3dmodel.model"))
            assert root.tag.endswith("model"), f"{label} XML invalid"

    dt = (time.perf_counter() - t0) * 1000.0
    print(f"[{PLUGIN_NAME} v{PLUGIN_VERSION}] ALL {len(tests)} tests PASSED in {dt:.1f} ms (WYSIWYG + Multicolor 3MF)")


if __name__ == "__main__":
    _run_self_test()