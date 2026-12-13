# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy", "manifold3d", "edt", "shapely", "contourpy", "segno", "fonttools", "rectpack"]
# [tool.orcaslicer.plugin]
# name = "Orca Customizer Studio"
# description = "100% offline Canva-style drag-and-drop 3D Customizer powered by manifold3d, edt, shapely, contourpy, segno & fonttools: 1-click recipes, 21 templates, Puffy 3D, multicolor .3MF, V1-V40 QR codes, NFC/magnet pockets, keychains, cake toppers, signs & lightboxes."
# author = "sevenlabs3d"
# version = "3.5.0"
# ///
"""
Orca Customizer Studio — v3.5.0 (by sevenlabs3d)

100% Offline Visual Drag-and-Drop 3D Studio (Canva 3D / Make My Sign inside OrcaSlicer 2.5+)
powered by manifold3d + edt + shapely + contourpy + segno + fonttools + NumPy.
Zero open edges, zero coordinate collisions, strictly Low risk.
"""
from __future__ import annotations

import base64
import collections
import io
import json
import math
import re
import struct
import time
import unicodedata
import zipfile
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    import orca  # type: ignore
except ImportError:
    orca = None  # type: ignore

import numpy as np

try:
    import manifold3d as m3d  # type: ignore
except ImportError:
    m3d = None  # type: ignore

try:
    import edt as _edt_lib  # type: ignore
except ImportError:
    _edt_lib = None  # type: ignore

try:
    import contourpy as _contourpy  # type: ignore
except ImportError:
    _contourpy = None  # type: ignore

try:
    import shapely.geometry as _shp_geom  # type: ignore
    from shapely.validation import make_valid as _shp_make_valid  # type: ignore
    from shapely.algorithms.polylabel import polylabel as _shp_polylabel  # type: ignore
except ImportError:
    _shp_geom = None  # type: ignore
    _shp_make_valid = None  # type: ignore
    _shp_polylabel = None  # type: ignore

try:
    import segno as _segno  # type: ignore
except ImportError:
    _segno = None  # type: ignore

try:
    from fontTools.ttLib import TTFont as _TTFont  # type: ignore
    from fontTools.pens.recordingPen import RecordingPen as _RecordingPen  # type: ignore
except ImportError:
    _TTFont = None  # type: ignore
    _RecordingPen = None  # type: ignore

try:
    from rectpack import newPacker as _rp_new_packer  # type: ignore
except ImportError:
    _rp_new_packer = None  # type: ignore

PLUGIN_VERSION = "3.5.0"
PLUGIN_NAME = "Orca Customizer Studio"
PLUGIN_AUTHOR = "sevenlabs3d"

Pt2 = Tuple[float, float]


# =============================================================================
# 1. Smooth Marching-Squares Vectorizer + 2D Base Shape Library
# =============================================================================
class SmoothVectorizer:
    """Converts binary masks into silky-smooth closed 2D vector polygons (zero stair-steps!)."""

    @staticmethod
    def _clean_with_shapely(poly: List[Pt2], simplify_mm: float) -> List[List[Pt2]]:
        if _shp_geom is None or len(poly) < 3:
            return [poly]
        want_ccw = SmoothVectorizer._signed_area(poly) > 0.0
        try:
            g = _shp_geom.Polygon(poly)
            if not g.is_valid and _shp_make_valid is not None:
                g = _shp_make_valid(g)
            if simplify_mm > 0:
                g = g.simplify(float(simplify_mm), preserve_topology=True)
            out_rings: List[List[Pt2]] = []
            geoms = list(g.geoms) if hasattr(g, "geoms") else [g]
            for sub in geoms:
                if getattr(sub, "geom_type", "") == "Polygon" and not sub.is_empty:
                    ext = [(float(x), float(y)) for x, y in list(sub.exterior.coords)[:-1]]
                    if len(ext) >= 3:
                        if (SmoothVectorizer._signed_area(ext) > 0.0) != want_ccw:
                            ext.reverse()
                        out_rings.append(ext)
                    for hole in sub.interiors:
                        hr = [(float(x), float(y)) for x, y in list(hole.coords)[:-1]]
                        if len(hr) >= 3:
                            if (SmoothVectorizer._signed_area(hr) > 0.0) == want_ccw:
                                hr.reverse()
                            out_rings.append(hr)
            return out_rings if out_rings else [poly]
        except Exception:
            return [poly]

    @staticmethod
    def find_safe_center(mask_bool: Any, px_mm: float) -> Pt2:
        """Returns visual safe center (x_mm, y_mm) via GEOS Polylabel with EDT fallback."""
        m = np.asarray(mask_bool, dtype=bool)
        h, w = m.shape
        if not np.any(m):
            return (0.0, 0.0)
        if _shp_geom is not None and _shp_polylabel is not None:
            try:
                polys = SmoothVectorizer.extract_polygons(m, px_mm, smooth_iters=1, simplify_mm=max(0.08, px_mm * 0.4))
                if polys:
                    best = max(polys, key=lambda r: abs(SmoothVectorizer._signed_area(r)))
                    g = _shp_geom.Polygon(best)
                    if not g.is_valid and _shp_make_valid is not None:
                        g = _shp_make_valid(g)
                    if hasattr(g, "geoms"):
                        sub = [s for s in g.geoms if getattr(s, "geom_type", "") == "Polygon"]
                        g = max(sub, key=lambda s: s.area) if sub else g
                    if getattr(g, "geom_type", "") == "Polygon" and not g.is_empty:
                        pt = _shp_polylabel(g, tolerance=max(0.15, px_mm * 0.5))
                        return (float(pt.x) - 0.5 * w * px_mm, float(pt.y) - 0.5 * h * px_mm)
            except Exception:
                pass
        dt = _distance_transform_2d(m, px_mm)
        ry, rx = np.unravel_index(int(np.argmax(dt)), dt.shape)
        return ((float(rx) + 0.5 - 0.5 * w) * px_mm, (0.5 * h - (float(ry) + 0.5)) * px_mm)

    @staticmethod
    def extract_polygons(mask_bool: Any, px_mm: float, smooth_iters: int = 2, simplify_mm: float = 0.06) -> List[List[Pt2]]:
        m = np.asarray(mask_bool, dtype=bool)
        h, w = m.shape
        if not np.any(m):
            return []
        min_area = float(px_mm) * float(px_mm) * 0.2
        if _contourpy is not None:
            try:
                pad = np.pad(m.astype(np.float32), 1, mode="constant", constant_values=0.0)
                cg = _contourpy.contour_generator(z=pad)
                raw_lines = cg.lines(0.5)
                loops_cp: List[List[Pt2]] = []
                h_f = float(h)
                s_mm = float(px_mm)
                for arr in raw_lines:
                    if len(arr) < 4:
                        continue
                    pts_mm = [((float(p[0]) - 0.5) * s_mm, (h_f - (float(p[1]) - 0.5)) * s_mm) for p in arr]
                    if len(pts_mm) > 2 and abs(pts_mm[0][0] - pts_mm[-1][0]) < 1e-5 and abs(pts_mm[0][1] - pts_mm[-1][1]) < 1e-5:
                        pts_mm = pts_mm[:-1]
                    if len(pts_mm) < 3:
                        continue
                    pts_mm.reverse()  # Restore CCW outer / CW hole winding after Y-flip!
                    pts_mm = SmoothVectorizer._chaikin_closed(pts_mm, smooth_iters)
                    cleaned = SmoothVectorizer._clean_with_shapely(pts_mm, simplify_mm) if _shp_geom is not None else [
                        SmoothVectorizer._simplify_closed(pts_mm, simplify_mm) if simplify_mm > 0 else pts_mm
                    ]
                    for ring in cleaned:
                        if len(ring) >= 3 and abs(SmoothVectorizer._signed_area(ring)) > min_area:
                            loops_cp.append(ring)
                if loops_cp:
                    return loops_cp
            except Exception:
                pass
        g = np.pad(m, 1, mode="constant", constant_values=False)
        tl = g[:-1, :-1].astype(np.uint8)
        tr = g[:-1, 1:].astype(np.uint8)
        br = g[1:, 1:].astype(np.uint8)
        bl = g[1:, :-1].astype(np.uint8)
        code = (tl << 3) | (tr << 2) | (br << 1) | bl
        rs, cs = np.nonzero((code > 0) & (code < 15))
        if len(rs) == 0:
            return []
        MS_LUT = {
            1: [(2, 3)], 2: [(1, 2)], 3: [(1, 3)], 4: [(0, 1)],
            5: [(0, 3), (2, 1)], 6: [(0, 2)], 7: [(0, 3)], 8: [(3, 0)],
            9: [(2, 0)], 10: [(3, 2), (1, 0)], 11: [(1, 0)], 12: [(3, 1)],
            13: [(2, 1)], 14: [(3, 2)],
        }
        adj: Dict[Tuple[int, int], List[Tuple[int, int]]] = collections.defaultdict(list)
        for r, c in zip(rs.tolist(), cs.tolist()):
            k = int(code[r, c])
            pts = ((2 * c + 1, 2 * r), (2 * c + 2, 2 * r + 1), (2 * c + 1, 2 * r + 2), (2 * c, 2 * r + 1))
            for e0, e1 in MS_LUT[k]:
                adj[pts[e0]].append(pts[e1])
        loops: List[List[Pt2]] = []
        used_edges: set = set()
        h_f = float(h)
        s_half = 0.5 * float(px_mm)
        for start_pt, nbrs in list(adj.items()):
            for nxt in nbrs:
                if (start_pt, nxt) in used_edges:
                    continue
                chain = [start_pt]
                cur, prev = nxt, start_pt
                used_edges.add((prev, cur))
                guard = 0
                max_steps = len(rs) * 4 + 16
                while cur != start_pt and guard < max_steps:
                    chain.append(cur)
                    guard += 1
                    cands = adj.get(cur)
                    if not cands:
                        break
                    chosen = None
                    for cand in cands:
                        if (cur, cand) not in used_edges:
                            chosen = cand
                            break
                    if chosen is None:
                        break
                    used_edges.add((cur, chosen))
                    prev, cur = cur, chosen
                if cur == start_pt and len(chain) >= 3:
                    poly = [((px - 2.0) * s_half, (h_f - (py - 2.0) * 0.5) * float(px_mm)) for px, py in chain]
                    poly = SmoothVectorizer._chaikin_closed(poly, smooth_iters)
                    if simplify_mm > 0:
                        poly = SmoothVectorizer._simplify_closed(poly, simplify_mm)
                    if len(poly) >= 3 and abs(SmoothVectorizer._signed_area(poly)) > (px_mm * px_mm * 0.2):
                        loops.append(poly)
        return loops

    @staticmethod
    def _signed_area(poly: Sequence[Pt2]) -> float:
        n = len(poly)
        a = 0.0
        for i in range(n):
            x0, y0 = poly[i]
            x1, y1 = poly[(i + 1) % n]
            a += x0 * y1 - x1 * y0
        return 0.5 * a

    @staticmethod
    def _chaikin_closed(poly: List[Pt2], iters: int = 2) -> List[Pt2]:
        pts = poly
        for _ in range(max(0, int(iters))):
            n = len(pts)
            if n < 3 or n > 4000:
                break
            nxt: List[Pt2] = []
            for i in range(n):
                x0, y0 = pts[i]
                x1, y1 = pts[(i + 1) % n]
                nxt.append((0.75 * x0 + 0.25 * x1, 0.75 * y0 + 0.25 * y1))
                nxt.append((0.25 * x0 + 0.75 * x1, 0.25 * y0 + 0.75 * y1))
            pts = nxt
        return pts

    @staticmethod
    def _rdp_open(pts: List[Pt2], eps2: float) -> List[Pt2]:
        n = len(pts)
        if n <= 2:
            return pts
        keep = [False] * n
        keep[0] = True
        keep[-1] = True
        stack = [(0, n - 1)]
        while stack:
            i0, i1 = stack.pop()
            if i1 - i0 <= 1:
                continue
            x0, y0 = pts[i0]
            x1, y1 = pts[i1]
            dx, dy = x1 - x0, y1 - y0
            d2 = dx * dx + dy * dy
            max_d2 = -1.0
            max_i = -1
            if d2 < 1e-12:
                for i in range(i0 + 1, i1):
                    px, py = pts[i]
                    dd = (px - x0) * (px - x0) + (py - y0) * (py - y0)
                    if dd > max_d2:
                        max_d2 = dd
                        max_i = i
            else:
                inv_d2 = 1.0 / d2
                for i in range(i0 + 1, i1):
                    px, py = pts[i]
                    cross = (px - x0) * dy - (py - y0) * dx
                    dd = (cross * cross) * inv_d2
                    if dd > max_d2:
                        max_d2 = dd
                        max_i = i
            if max_d2 > eps2 and max_i > i0:
                keep[max_i] = True
                stack.append((i0, max_i))
                stack.append((max_i, i1))
        return [pts[i] for i in range(n) if keep[i]]

    @staticmethod
    def _simplify_closed(poly: List[Pt2], eps: float) -> List[Pt2]:
        n = len(poly)
        if n <= 6 or eps <= 0.0:
            return poly
        # Split closed loop at antipodal/farthest vertex from poly[0], run true RDP on both arcs
        x0, y0 = poly[0]
        far_i = 1
        max_d2 = -1.0
        for i in range(1, n):
            dx = poly[i][0] - x0
            dy = poly[i][1] - y0
            dd = dx * dx + dy * dy
            if dd > max_d2:
                max_d2 = dd
                far_i = i
        eps2 = eps * eps
        arc1 = SmoothVectorizer._rdp_open(poly[: far_i + 1], eps2)
        arc2 = SmoothVectorizer._rdp_open(poly[far_i:] + [poly[0]], eps2)
        out = arc1[:-1] + arc2[:-1]
        return out if len(out) >= 3 else poly

    @staticmethod
    def transform_polys(polys: List[List[Pt2]], dx: float = 0.0, dy: float = 0.0, rot_deg: float = 0.0) -> List[List[Pt2]]:
        rad = math.radians(float(rot_deg))
        ca, sa = math.cos(rad), math.sin(rad)
        out: List[List[Pt2]] = []
        for p in polys:
            if abs(rot_deg) > 1e-4:
                out.append([(x * ca - y * sa + dx, x * sa + y * ca + dy) for x, y in p])
            else:
                out.append([(x + dx, y + dy) for x, y in p])
        return out

    @staticmethod
    def mirror_x_polys(polys: List[List[Pt2]]) -> List[List[Pt2]]:
        return [[(-x, y) for x, y in reversed(p)] for p in polys]

    @staticmethod
    def circle_poly(cx: float, cy: float, rx: float, ry: Optional[float] = None, segs: int = 48) -> List[Pt2]:
        ry_v = rx if ry is None else ry
        return [(cx + rx * math.cos(2.0 * math.pi * i / segs), cy + ry_v * math.sin(2.0 * math.pi * i / segs)) for i in range(segs)]

    @staticmethod
    def rounded_rect_poly(w: float, h: float, r: float = 6.0, segs_corner: int = 8) -> List[Pt2]:
        x0, y0, x1, y1 = -w * 0.5, -h * 0.5, w * 0.5, h * 0.5
        r = max(0.2, min(float(r), w * 0.48, h * 0.48))
        corners = [
            (x1 - r, y0 + r, -math.pi * 0.5, 0.0),
            (x1 - r, y1 - r, 0.0, math.pi * 0.5),
            (x0 + r, y1 - r, math.pi * 0.5, math.pi),
            (x0 + r, y0 + r, math.pi, math.pi * 1.5),
        ]
        pts: List[Pt2] = []
        for ccx, ccy, a0, a1 in corners:
            for k in range(segs_corner):
                a = a0 + (a1 - a0) * (k / max(1, segs_corner - 1))
                pts.append((ccx + r * math.cos(a), ccy + r * math.sin(a)))
        return pts

    @staticmethod
    def hexagon_poly(w: float, h: float) -> List[Pt2]:
        rx, ry = w * 0.5, h * 0.5
        return [(rx * math.cos(math.pi / 3.0 * i), ry * math.sin(math.pi / 3.0 * i)) for i in range(6)]

    @staticmethod
    def arch_poly(w: float, h: float, segs: int = 28) -> List[Pt2]:
        hw, hh = w * 0.5, h * 0.5
        r = min(hw, h * 0.45)
        pts: List[Pt2] = [(-hw, -hh), (hw, -hh), (hw, hh - r)]
        for i in range(1, segs):
            a = math.pi * (i / float(segs))
            pts.append((hw * math.cos(a), (hh - r) + r * math.sin(a)))
        pts.append((-hw, hh - r))
        return pts

    @staticmethod
    def shield_poly(w: float, h: float) -> List[Pt2]:
        hw, hh = w * 0.5, h * 0.5
        return [
            (0.0, -hh), (hw * 0.65, -hh * 0.55), (hw, hh * 0.15),
            (hw * 0.92, hh * 0.85), (0.0, hh),
            (-hw * 0.92, hh * 0.85), (-hw, hh * 0.15), (-hw * 0.65, -hh * 0.55),
        ]

    @staticmethod
    def heart_poly(w: float, h: float, segs: int = 44) -> List[Pt2]:
        pts: List[Pt2] = []
        for i in range(segs):
            t = 2.0 * math.pi * i / segs
            x = 16.0 * (math.sin(t) ** 3)
            y = 13.0 * math.cos(t) - 5.0 * math.cos(2.0 * t) - 2.0 * math.cos(3.0 * t) - math.cos(4.0 * t)
            pts.append((x * (w / 34.0), (y + 2.0) * (h / 32.0)))
        return pts

    @staticmethod
    def star_poly(w: float, h: float, points: int = 5) -> List[Pt2]:
        rx, ry = w * 0.5, h * 0.5
        pts: List[Pt2] = []
        for i in range(points * 2):
            a = math.pi * 0.5 + math.pi * i / points
            sc = 1.0 if i % 2 == 0 else 0.44
            pts.append((rx * sc * math.cos(a), ry * sc * math.sin(a)))
        return pts

    @staticmethod
    def cloud_poly(w: float, h: float) -> List[Pt2]:
        hw, hh = w * 0.5, h * 0.5
        pts: List[Pt2] = []
        for i in range(48):
            a = 2.0 * math.pi * i / 48.0
            bump = 1.0 + 0.14 * math.sin(6.0 * a)
            pts.append((hw * 0.88 * bump * math.cos(a), hh * 0.84 * bump * math.sin(a)))
        return pts

    @classmethod
    def make_shape_poly(cls, shape: str, w: float, h: float, corner_r: float = 6.0) -> List[Pt2]:
        s = str(shape or "rounded_rect").lower()
        if s == "circle":
            return cls.circle_poly(0.0, 0.0, w * 0.5, h * 0.5, 48)
        if s == "pill":
            return cls.rounded_rect_poly(w, h, min(w, h) * 0.48, 10)
        if s == "hexagon":
            return cls.hexagon_poly(w, h)
        if s == "arch":
            return cls.arch_poly(w, h)
        if s == "shield":
            return cls.shield_poly(w, h)
        if s == "heart":
            return cls.heart_poly(w, h)
        if s == "star":
            return cls.star_poly(w, h)
        if s == "cloud":
            return cls.cloud_poly(w, h)
        if s == "wreath_circle":
            return cls.circle_poly(0.0, 0.0, w * 0.5, h * 0.5, 56)
        if s == "wreath_hex":
            return cls.hexagon_poly(w, h)
        if s == "octagon":
            hw, hh = w * 0.5, h * 0.5
            ch = min(hw, hh) * 0.42
            return [(-hw + ch, -hh), (hw - ch, -hh), (hw, -hh + ch), (hw, hh - ch),
                    (hw - ch, hh), (-hw + ch, hh), (-hw, hh - ch), (-hw, -hh + ch)]
        if s == "luggage_tag":
            hw, hh = w * 0.5, h * 0.5
            ch = min(hw * 0.35, hh * 0.65)
            return [(-hw, -hh), (hw - ch, -hh), (hw, -hh + ch), (hw, hh - ch), (hw - ch, hh), (-hw, hh)]
        if s == "dog_bone":
            pts = []
            hw, hh = w * 0.5, h * 0.5
            r = hh * 0.46
            bx, by = hw - r, hh - r
            for cx, cy, a0, a1 in [
                (bx, -by, -math.pi * 0.5, math.pi * 0.25),
                (bx, by, -math.pi * 0.25, math.pi * 0.5),
                (-bx, by, math.pi * 0.5, math.pi * 1.25),
                (-bx, -by, math.pi * 0.75, math.pi * 1.5),
            ]:
                for i in range(10):
                    a = a0 + (a1 - a0) * i / 9.0
                    pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
            return pts
        return cls.rounded_rect_poly(w, h, corner_r, 8)

    @staticmethod
    def cs_offset(cs: Any, delta_mm: float) -> Any:
        if cs is None or abs(delta_mm) < 1e-4:
            return cs
        join_round = getattr(getattr(m3d, "JoinType", None), "Round", None)
        if join_round is not None:
            try:
                return cs.offset(float(delta_mm), join_round, 2.0, 24)
            except Exception:
                try:
                    return cs.offset(float(delta_mm), join_round)
                except Exception:
                    pass
        return cs.offset(float(delta_mm))


# =============================================================================
# 2. Exact Watertight Mesh Helper + Pure-NumPy Fallback (0 Open Edges)
# =============================================================================
class MeshData:
    """Stores watertight (verts, tris) arrays with open-edge verification."""

    def __init__(self, verts: Optional[Any] = None, tris: Optional[Any] = None) -> None:
        self.verts = np.zeros((0, 3), dtype=np.float32) if verts is None else np.asarray(verts, dtype=np.float32)
        self.tris = np.zeros((0, 3), dtype=np.int32) if tris is None else np.asarray(tris, dtype=np.int32)

    def merge(self, other: "MeshData", dx: float = 0.0, dy: float = 0.0, dz: float = 0.0) -> None:
        if other is None or len(other.tris) == 0:
            return
        v = other.verts.copy()
        if dx or dy or dz:
            v[:, 0] += float(dx); v[:, 1] += float(dy); v[:, 2] += float(dz)
        if len(self.verts) == 0:
            self.verts = v.astype(np.float32)
            self.tris = other.tris.astype(np.int32).copy()
        else:
            off = int(len(self.verts))
            self.verts = np.concatenate([self.verts, v.astype(np.float32)], axis=0)
            self.tris = np.concatenate([self.tris, other.tris.astype(np.int32) + off], axis=0)

    def count_open_edges(self) -> int:
        if len(self.tris) == 0:
            return 0
        t = np.asarray(self.tris, dtype=np.int64)
        edges = np.concatenate([t[:, [0, 1]], t[:, [1, 2]], t[:, [2, 0]]], axis=0)
        lo = np.minimum(edges[:, 0], edges[:, 1])
        hi = np.maximum(edges[:, 0], edges[:, 1])
        keys = (lo << 32) | hi
        _, counts = np.unique(keys, return_counts=True)
        return int(np.sum(counts != 2))

    def bounds(self) -> Tuple[List[float], List[float]]:
        if len(self.verts) == 0:
            return [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]
        mn = self.verts.min(axis=0)
        mx = self.verts.max(axis=0)
        return [float(mn[0]), float(mn[1]), float(mn[2])], [float(mx[0]), float(mx[1]), float(mx[2])]

    def to_preview_bundle(self, max_tris: int = 1000) -> Dict[str, Any]:
        """Compact 3D mesh for interactive Canvas 3D preview (exact or solid voxel-decimated)."""
        if len(self.verts) == 0 or len(self.tris) == 0:
            return {"v": [], "f": [], "z_min": 0.0, "z_max": 0.0}
        v_src = self.verts
        t_src = self.tris
        mn, mx = self.bounds()
        if len(t_src) <= max_tris:
            v_out, f_out = v_src, t_src
        else:
            sx, sy, sz = float(mx[0] - mn[0]), float(mx[1] - mn[1]), float(mx[2] - mn[2])
            max_dim = max(sx, sy, sz, 1e-3)
            v_out, f_out = v_src, t_src
            for grid_res in (22, 16, 12):
                step = max_dim / float(grid_res)
                q = np.floor((v_src - mn) / step).astype(np.int64)
                keys = q[:, 0] * 1000000 + q[:, 1] * 1000 + q[:, 2]
                uniq_keys, inv = np.unique(keys, return_inverse=True)
                n_u = len(uniq_keys)
                ft = inv[t_src]
                valid = (ft[:, 0] != ft[:, 1]) & (ft[:, 1] != ft[:, 2]) & (ft[:, 2] != ft[:, 0])
                ft = ft[valid]
                if len(ft) == 0:
                    continue
                ft_sorted = np.sort(ft, axis=1)
                _, uniq_idx = np.unique(ft_sorted, axis=0, return_index=True)
                ft = ft[uniq_idx]
                if len(ft) <= max_tris * 1.4 or grid_res == 12:
                    counts = np.bincount(inv, minlength=n_u).astype(np.float64)
                    v_avg = np.zeros((n_u, 3), dtype=np.float64)
                    for ci in range(3):
                        v_avg[:, ci] = np.bincount(inv, weights=v_src[:, ci], minlength=n_u) / np.maximum(1.0, counts)
                    v_out, f_out = v_avg, ft
                    break
        return {
            "v": [[round(float(p[0]), 2), round(float(p[1]), 2), round(float(p[2]), 2)] for p in v_out],
            "f": [[int(t[0]), int(t[1]), int(t[2])] for t in f_out],
            "z_min": round(float(mn[2]), 2),
            "z_max": round(float(mx[2]), 2),
        }

    @staticmethod
    def from_manifold(mf: Any) -> "MeshData":
        mesh = mf.to_mesh()
        v = np.asarray(mesh.vert_properties, dtype=np.float32)[:, :3]
        t = np.asarray(mesh.tri_verts, dtype=np.int32)
        return MeshData(v, t)

    @staticmethod
    def extrude_box(x0: float, y0: float, z0: float, x1: float, y1: float, z1: float) -> "MeshData":
        verts = np.array([
            [x0, y0, z0], [x1, y0, z0], [x1, y1, z0], [x0, y1, z0],
            [x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1],
        ], dtype=np.float32)
        tris = np.array([
            [0, 2, 1], [0, 3, 2], [4, 5, 6], [4, 6, 7],
            [0, 1, 5], [0, 5, 4], [1, 2, 6], [1, 6, 5],
            [2, 3, 7], [2, 7, 6], [3, 0, 4], [3, 4, 7],
        ], dtype=np.int32)
        return MeshData(verts, tris)

    @staticmethod
    def extrude_poly_fan(poly: Sequence[Pt2], z0: float, z1: float) -> "MeshData":
        """Watertight fan extrusion for star-shaped / convex fallback polygons."""
        pts = list(poly)
        if SmoothVectorizer._signed_area(pts) < 0:
            pts.reverse()
        n = len(pts)
        if n < 3:
            return MeshData()
        cx = sum(p[0] for p in pts) / n
        cy = sum(p[1] for p in pts) / n
        verts = [[cx, cy, z0], [cx, cy, z1]]
        for x, y in pts:
            verts.append([x, y, z0])
        for x, y in pts:
            verts.append([x, y, z1])
        tris = []
        b0 = 2
        t0 = 2 + n
        for i in range(n):
            ni = (i + 1) % n
            tris.append([0, b0 + ni, b0 + i])
            tris.append([1, t0 + i, t0 + ni])
            tris.append([b0 + i, b0 + ni, t0 + ni])
            tris.append([b0 + i, t0 + ni, t0 + i])
        return MeshData(np.array(verts, dtype=np.float32), np.array(tris, dtype=np.int32))

    @staticmethod
    def extrude_mask(mask_bool: Any, z0: float, z1: float, px_mm: float, ox: float = 0.0, oy: float = 0.0) -> "MeshData":
        m = np.asarray(mask_bool, dtype=bool).copy()
        h, w = m.shape
        if h >= 2 and w >= 2:
            for _ in range(4):
                tl, tr, bl, br = m[:-1, :-1], m[:-1, 1:], m[1:, :-1], m[1:, 1:]
                c1 = tl & br & (~tr) & (~bl)
                c2 = tr & bl & (~tl) & (~br)
                if not (np.any(c1) or np.any(c2)):
                    break
                if np.any(c1):
                    rr, cc = np.nonzero(c1); m[rr, cc + 1] = True
                if np.any(c2):
                    rr, cc = np.nonzero(c2); m[rr, cc] = True
        if not np.any(m) or z1 <= z0 + 1e-6:
            return MeshData()
        n_grid = (h + 1) * (w + 1)
        rs, cs = np.nonzero(m)
        b00 = rs * (w + 1) + cs; b10 = b00 + 1; b01 = b00 + (w + 1); b11 = b01 + 1
        t00, t10, t01, t11 = b00 + n_grid, b10 + n_grid, b01 + n_grid, b11 + n_grid
        tris_list = [
            np.stack([t01, t11, t10], axis=1), np.stack([t01, t10, t00], axis=1),
            np.stack([b01, b10, b11], axis=1), np.stack([b01, b00, b10], axis=1),
        ]
        pad = np.pad(m, 1, mode="constant", constant_values=False)
        for cond, r_off, c_off, step, flip in (
            (m & (~pad[:-2, 1:-1]), 0, 0, 1, False),
            (m & (~pad[2:, 1:-1]), 1, 0, 1, True),
            (m & (~pad[1:-1, :-2]), 0, 0, w + 1, True),
            (m & (~pad[1:-1, 2:]), 0, 1, w + 1, False),
        ):
            if np.any(cond):
                rr, cc = np.nonzero(cond)
                a0 = (rr + r_off) * (w + 1) + (cc + c_off)
                a1 = a0 + step
                if flip:
                    tris_list.extend([np.stack([a0, a1, a1 + n_grid], axis=1), np.stack([a0, a1 + n_grid, a0 + n_grid], axis=1)])
                else:
                    tris_list.extend([np.stack([a0, a0 + n_grid, a1 + n_grid], axis=1), np.stack([a0, a1 + n_grid, a1], axis=1)])
        all_tris = np.concatenate(tris_list, axis=0)
        uniq, inv = np.unique(all_tris, return_inverse=True)
        compact_tris = inv.reshape(-1, 3).astype(np.int32)
        is_top = uniq >= n_grid
        base_idx = np.where(is_top, uniq - n_grid, uniq)
        gr = base_idx // (w + 1); gc = base_idx % (w + 1)
        vx = ox + gc.astype(np.float32) * float(px_mm)
        vy = oy + (h - gr).astype(np.float32) * float(px_mm)
        vz = np.where(is_top, float(z1), float(z0)).astype(np.float32)
        return MeshData(np.stack([vx, vy, vz], axis=1).astype(np.float32), compact_tris)


# =============================================================================
# 3. Pure-Python ISO/IEC 18004 Scannable QR Code Encoder (Versions 1-6, ECC-L)
# =============================================================================
class QREncoder:
    """100% offline ISO/IEC 18004 Byte-Mode QR Code generator (scannable by any phone!)."""

    # (version, total_codewords, data_codewords_L, ec_codewords_L, alignment_centers)
    SPECS = [
        (1, 26, 19, 7, []),
        (2, 44, 34, 10, [6, 18]),
        (3, 70, 55, 15, [6, 22]),
        (4, 100, 80, 20, [6, 26]),
        (5, 134, 108, 26, [6, 30]),
        (6, 172, 136, 36, [6, 34]),
    ]

    _GF_EXP = [0] * 512
    _GF_LOG = [0] * 256
    _v = 1
    for _i in range(255):
        _GF_EXP[_i] = _v
        _GF_LOG[_v] = _i
        _v <<= 1
        if _v & 0x100:
            _v ^= 0x11D
    for _i in range(255, 512):
        _GF_EXP[_i] = _GF_EXP[_i - 255]

    @classmethod
    def _gf_mul(cls, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return cls._GF_EXP[cls._GF_LOG[a] + cls._GF_LOG[b]]

    @classmethod
    def _rs_encode(cls, data: List[int], n_ec: int) -> List[int]:
        gen = [1]
        for i in range(n_ec):
            nxt = [0] * (len(gen) + 1)
            for j, g in enumerate(gen):
                nxt[j] ^= g
                nxt[j + 1] ^= cls._gf_mul(g, cls._GF_EXP[i])
            gen = nxt
        rem = list(data) + [0] * n_ec
        for i in range(len(data)):
            coef = rem[i]
            if coef != 0:
                for j in range(1, len(gen)):
                    rem[i + j] ^= cls._gf_mul(gen[j], coef)
        return rem[len(data):]

    @classmethod
    def encode(cls, text: str, ecc: str = "M") -> Any:
        payload = str(text or "https://orcaslicer.com").strip() or "https://orcaslicer.com"
        if _segno is not None:
            try:
                err_lvl = str(ecc or "M").upper()[:1]
                if err_lvl not in ("L", "M", "Q", "H"):
                    err_lvl = "M"
                qr = _segno.make(payload, error=err_lvl, micro=False)
                rows = [list(r) for r in qr.matrix]
                return np.asarray(rows, dtype=bool)
            except Exception:
                pass
        raw = payload.encode("utf-8")[:130]
        spec = cls.SPECS[-1]
        for sp in cls.SPECS:
            if len(raw) + 2 <= sp[2]:
                spec = sp
                break
        ver, _tot_cw, data_cw, ec_cw, align = spec
        size = 17 + 4 * ver

        # Byte mode (0100) + 8-bit length + payload + terminator + pad bytes
        bits: List[int] = [0, 1, 0, 0]
        for i in range(7, -1, -1):
            bits.append((len(raw) >> i) & 1)
        for b in raw:
            for i in range(7, -1, -1):
                bits.append((b >> i) & 1)
        max_bits = data_cw * 8
        for _ in range(min(4, max_bits - len(bits))):
            bits.append(0)
        while len(bits) % 8 != 0:
            bits.append(0)
        codewords = [0] * (len(bits) // 8)
        for i in range(len(codewords)):
            val = 0
            for j in range(8):
                val = (val << 1) | bits[i * 8 + j]
            codewords[i] = val
        pad_seq = (0xEC, 0x11)
        pi = 0
        while len(codewords) < data_cw:
            codewords.append(pad_seq[pi % 2]); pi += 1

        # Version 6 has 2 blocks (68+18 each); V1-V5 have 1 block
        if ver == 6:
            b1, b2 = codewords[:68], codewords[68:]
            e1, e2 = cls._rs_encode(b1, 18), cls._rs_encode(b2, 18)
            final_cw = []
            for i in range(68):
                final_cw.append(b1[i]); final_cw.append(b2[i])
            for i in range(18):
                final_cw.append(e1[i]); final_cw.append(e2[i])
        else:
            final_cw = codewords + cls._rs_encode(codewords, ec_cw)

        mat = np.zeros((size, size), dtype=bool)
        func = np.zeros((size, size), dtype=bool)

        def set_func(r: int, c: int, val: bool) -> None:
            if 0 <= r < size and 0 <= c < size:
                mat[r, c] = val; func[r, c] = True

        # Finder patterns + separators
        for fr, fc in ((0, 0), (0, size - 7), (size - 7, 0)):
            for dr in range(-1, 8):
                for dc in range(-1, 8):
                    r, c = fr + dr, fc + dc
                    if 0 <= r < size and 0 <= c < size:
                        on = (0 <= dr <= 6 and 0 <= dc <= 6) and (
                            dr in (0, 6) or dc in (0, 6) or (2 <= dr <= 4 and 2 <= dc <= 4)
                        )
                        set_func(r, c, on)

        # Timing patterns
        for i in range(8, size - 8):
            set_func(6, i, i % 2 == 0)
            set_func(i, 6, i % 2 == 0)

        # Alignment patterns
        for ar in align:
            for ac in align:
                if func[ar, ac]:
                    continue
                for dr in range(-2, 3):
                    for dc in range(-2, 3):
                        set_func(ar + dr, ac + dc, max(abs(dr), abs(dc)) != 1)

        # Reserve format info + dark module
        for i in range(9):
            if i != 6:
                func[8, i] = True; func[i, 8] = True
        for i in range(8):
            func[8, size - 1 - i] = True; func[size - 1 - i, 8] = True
        set_func(size - 8, 8, True)

        # Place data bits + apply mask 0 ((r + c) % 2 == 0)
        bit_stream = []
        for cw in final_cw:
            for i in range(7, -1, -1):
                bit_stream.append((cw >> i) & 1)
        bi = 0
        up = True
        col = size - 1
        while col > 0:
            if col == 6:
                col -= 1
            rows_iter = range(size - 1, -1, -1) if up else range(size)
            for r in rows_iter:
                for c in (col, col - 1):
                    if not func[r, c]:
                        bit = bit_stream[bi] if bi < len(bit_stream) else 0
                        bi += 1
                        if (r + c) % 2 == 0:
                            bit ^= 1
                        mat[r, c] = bool(bit)
            up = not up
            col -= 2

        # Write format info for ECC-L (01) + Mask 0 (000) -> 0b111011111000100 (0x77C4)
        fmt_bits = 0x77C4
        for i in range(6):
            b = bool((fmt_bits >> (14 - i)) & 1)
            mat[8, i] = b; mat[size - 1 - i, 8] = b
        mat[8, 7] = bool((fmt_bits >> 8) & 1); mat[size - 7, 8] = bool((fmt_bits >> 8) & 1)
        mat[8, 8] = bool((fmt_bits >> 7) & 1); mat[8, size - 8] = bool((fmt_bits >> 7) & 1)
        mat[7, 8] = bool((fmt_bits >> 6) & 1); mat[8, size - 7] = bool((fmt_bits >> 6) & 1)
        for i in range(6):
            b = bool((fmt_bits >> (5 - i)) & 1)
            mat[5 - i, 8] = b; mat[8, size - 6 + i] = b
        return mat


# =============================================================================
# 4. Chroma-Aware Image Quantizer + Built-In Icon & Fallback Font Library
# =============================================================================
BUILTIN_ICONS_9X9: Dict[str, List[str]] = {
    "heart":  ["011000110","111101111","111111111","111111111","011111110","001111100","000111000","000010000","000000000"],
    "star":   ["000010000","000111000","111111111","011111110","001111100","011101110","110000011","000000000","000000000"],
    "crown":  ["100010001","110111011","111111111","111111111","111111111","011111110","011111110","000000000","000000000"],
    "paw":    ["010010010","010010010","100000001","100111001","001111100","001111100","011111110","011000110","000000000"],
    "coffee": ["001010100","000000000","111111100","111111111","111111101","111111111","011111000","111111110","000000000"],
    "wifi":   ["001111100","011000110","110000011","000111000","001101100","000000000","000010000","000111000","000010000"],
    "camera": ["000111000","111111111","111000111","110111011","110101011","110111011","111000111","111111111","000000000"],
    "bolt":   ["000011100","000111000","001110000","011111110","000011100","000111000","001100000","010000000","000000000"],
    "music":  ["000111111","000100001","000100001","000100001","000100001","011100111","111101111","011000110","000000000"],
    "home":   ["000010000","000111000","001111100","011111110","111111111","011101110","011101110","011101110","000000000"],
    "phone":  ["011100000","111100000","111000000","111000000","011100000","001110110","000111111","000011110","000000000"],
    "mail":   ["111111111","110000011","101000101","100101001","100010001","100000001","111111111","000000000","000000000"],
    "flame":  ["000010000","000110000","001111000","011101100","111001110","111011110","011111100","001111000","000000000"],
    "skull":  ["001111100","011111110","111111111","110111011","111101111","011111110","001010100","001010100","000000000"],
    "smile":  ["001111100","010000010","101000101","100000001","101000101","100111001","010000010","001111100","000000000"],
    "check":  ["000000001","000000011","000000110","100001100","110011000","011110000","001100000","000000000","000000000"],
}

FALLBACK_FONT_5X7: Dict[str, List[str]] = {
    "A":["01110","10001","10001","11111","10001","10001","10001"],"B":["11110","10001","10001","11110","10001","10001","11110"],
    "C":["01110","10001","10000","10000","10000","10001","01110"],"D":["11100","10010","10001","10001","10001","10010","11100"],
    "E":["11111","10000","10000","11110","10000","10000","11111"],"F":["11111","10000","10000","11110","10000","10000","10000"],
    "G":["01110","10001","10000","10111","10001","10001","01110"],"H":["10001","10001","10001","11111","10001","10001","10001"],
    "I":["01110","00100","00100","00100","00100","00100","01110"],"J":["00111","00010","00010","00010","10010","10010","01100"],
    "K":["10001","10010","10100","11000","10100","10010","10001"],"L":["10000","10000","10000","10000","10000","10000","11111"],
    "M":["10001","11011","10101","10101","10001","10001","10001"],"N":["10001","11001","10101","10011","10001","10001","10001"],
    "O":["01110","10001","10001","10001","10001","10001","01110"],"P":["11110","10001","10001","11110","10000","10000","10000"],
    "Q":["01110","10001","10001","10001","10101","10010","01101"],"R":["11110","10001","10001","11110","10100","10010","10001"],
    "S":["01111","10000","10000","01110","00001","00001","11110"],"T":["11111","00100","00100","00100","00100","00100","00100"],
    "U":["10001","10001","10001","10001","10001","10001","01110"],"V":["10001","10001","10001","10001","10001","01010","00100"],
    "W":["10001","10001","10001","10101","10101","11011","10001"],"X":["10001","10001","01010","00100","01010","10001","10001"],
    "Y":["10001","10001","01010","00100","00100","00100","00100"],"Z":["11111","00001","00010","00100","01000","10000","11111"],
    "0":["01110","10001","10011","10101","11001","10001","01110"],"1":["00100","01100","00100","00100","00100","00100","01110"],
    "2":["01110","10001","00001","00110","01000","10000","11111"],"3":["11110","00001","00001","01110","00001","00001","11110"],
    "4":["00010","00110","01010","10010","11111","00010","00010"],"5":["11111","10000","11110","00001","00001","10001","01110"],
    "6":["01110","10000","11110","10001","10001","10001","01110"],"7":["11111","00001","00010","00100","01000","01000","01000"],
    "8":["01110","10001","10001","01110","10001","10001","01110"],"9":["01110","10001","10001","01111","00001","00001","01110"],
    "-":["00000","00000","00000","11111","00000","00000","00000"],"!":["00100","00100","00100","00100","00100","00000","00100"],
    "&":["01100","10010","10100","01000","10101","10010","01101"],".":["00000","00000","00000","00000","00000","01100","01100"],
    " ":["00000","00000","00000","00000","00000","00000","00000"],
}


def quantize_rgba_smooth(rgba: Any, n_colors: int = 4, remove_bg: bool = True, bg_tol: float = 16.0) -> Tuple[Any, List[str]]:
    """Chroma-aware, transparent-safe, zero-halo quantizer (2-20 colors)."""
    h, w, _ = rgba.shape
    k = max(2, min(20, int(n_colors)))
    alpha_fg = rgba[:, :, 3] >= 128
    had_alpha_bg = float(np.mean(~alpha_fg)) > 0.04
    if had_alpha_bg or not remove_bg:
        fg = alpha_fg
    else:
        rgb = rgba[:, :, :3].astype(np.float32)
        corners = np.array([rgb[0, 0], rgb[0, w - 1], rgb[h - 1, 0], rgb[h - 1, w - 1]], dtype=np.float32)
        bg_col = np.median(corners, axis=0)
        cand_bg = np.max(np.abs(rgb - bg_col), axis=2) <= float(bg_tol)
        visited = np.zeros((h, w), dtype=bool)
        q: collections.deque = collections.deque()
        for c in range(w):
            if cand_bg[0, c]: visited[0, c] = True; q.append((0, c))
            if cand_bg[h - 1, c] and not visited[h - 1, c]: visited[h - 1, c] = True; q.append((h - 1, c))
        for r in range(1, h - 1):
            if cand_bg[r, 0] and not visited[r, 0]: visited[r, 0] = True; q.append((r, 0))
            if cand_bg[r, w - 1] and not visited[r, w - 1]: visited[r, w - 1] = True; q.append((r, w - 1))
        while q:
            r, c = q.popleft()
            for nr, nc in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
                if 0 <= nr < h and 0 <= nc < w and cand_bg[nr, nc] and not visited[nr, nc]:
                    visited[nr, nc] = True; q.append((nr, nc))
        fg = alpha_fg & (~visited)
        if not np.any(fg):
            fg = alpha_fg

    ys, xs = np.nonzero(fg)
    if len(ys) == 0:
        return np.full((h, w), -1, dtype=np.int16), ["#E2E8F0"]

    rgb_fg = rgba[ys, xs, :3].astype(np.float32)
    weights = np.array([0.55, 0.77, 0.34], dtype=np.float32)
    pts = rgb_fg * weights
    step = max(1, len(pts) // 3500)
    sample = pts[::step]
    centers = np.zeros((k, 3), dtype=np.float32)
    centers[0] = sample[int(np.argmax(sample[:, 0] + sample[:, 1] + sample[:, 2]))]
    for ci in range(1, k):
        d2 = np.min(np.sum((sample[:, None, :] - centers[None, :ci, :]) ** 2, axis=2), axis=1)
        centers[ci] = sample[ci % len(sample)] if float(np.max(d2)) <= 1e-3 else sample[int(np.argmax(d2))]
    for _ in range(12):
        lbls = np.argmin(np.sum((sample[:, None, :] - centers[None, :, :]) ** 2, axis=2), axis=1)
        changed = False
        for ci in range(k):
            sel = sample[lbls == ci]
            if len(sel) > 0:
                nc = np.mean(sel, axis=0)
                if np.sum((nc - centers[ci]) ** 2) > 0.25:
                    changed = True
                centers[ci] = nc
        if not changed:
            break

    c_rgb = centers / weights[None, :]
    c_sat = np.max(c_rgb, axis=1) - np.min(c_rgb, axis=1)
    p_sat = np.max(rgb_fg, axis=1) - np.min(rgb_fg, axis=1)
    full_dists = np.sum((pts[:, None, :] - centers[None, :, :]) ** 2, axis=2) + 0.95 * (p_sat[:, None] - c_sat[None, :]) ** 2
    full_lbl = np.argmin(full_dists, axis=1).astype(np.int16)

    used_ids = [ci for ci in range(k) if np.any(full_lbl == ci)]
    raw_pal, remap = [], {}
    for new_i, old_i in enumerate(used_ids):
        mrgb = np.mean(rgb_fg[full_lbl == old_i], axis=0)
        raw_pal.append((int(round(mrgb[0])), int(round(mrgb[1])), int(round(mrgb[2]))))
        remap[old_i] = new_i
    order = sorted(range(len(raw_pal)), key=lambda i: -(0.299 * raw_pal[i][0] + 0.587 * raw_pal[i][1] + 0.114 * raw_pal[i][2]))
    inv_order = {old_new: fi for fi, old_new in enumerate(order)}
    pal_hex = [f"#{raw_pal[i][0]:02X}{raw_pal[i][1]:02X}{raw_pal[i][2]:02X}" for i in order]
    lmap = np.full((h, w), -1, dtype=np.int16)
    lmap[ys, xs] = np.array([inv_order[remap[int(v)]] for v in full_lbl], dtype=np.int16)
    return lmap, pal_hex


def fallback_text_mask(text: str) -> Any:
    lines = [ln.strip().upper()[:24] for ln in str(text or "TEXT").splitlines() if ln.strip()]
    if not lines:
        lines = ["TEXT"]
    max_len = max(len(ln) for ln in lines)
    w = max(5, max_len * 6 - 1)
    h = len(lines) * 9 - 2
    m = np.zeros((h, w), dtype=bool)
    for li, ln in enumerate(lines):
        r0 = li * 9
        line_w = len(ln) * 6 - 1
        c_start = (w - line_w) // 2
        for gi, ch in enumerate(ln):
            g = FALLBACK_FONT_5X7.get(ch)
            if g is None:
                base_ch = "".join(c for c in unicodedata.normalize("NFD", ch) if unicodedata.category(c) != "Mn")
                g = FALLBACK_FONT_5X7.get(base_ch[:1].upper(), FALLBACK_FONT_5X7[" "])
            c0 = c_start + gi * 6
            for r in range(7):
                for c in range(5):
                    if g[r][c] == "1":
                        m[r0 + r, c0 + c] = True
    return m


# =============================================================================
# 5. CustomizerV3Engine — True manifold3d CSG Scene Compiler
# =============================================================================

def _edt_1d_sq(f: Any) -> Any:
    """Felzenszwalb-Huttenlocher exact O(N) 1D squared Euclidean distance transform per row."""
    h, w = f.shape
    out = np.empty_like(f, dtype=np.float32)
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


class FontVectorHelper:
    """In-memory fontTools glyph & full-string outline extractor (zero filesystem scans, strictly Low-Risk)."""

    @staticmethod
    def available() -> bool:
        return _TTFont is not None and _RecordingPen is not None

    @staticmethod
    def _flatten_pen(pen_val: Any, scale: float, ox: float, oy: float) -> List[List[Pt2]]:
        polys: List[List[Pt2]] = []
        cur: List[Pt2] = []
        last: Pt2 = (0.0, 0.0)
        for op, pts in pen_val:
            if op == "moveTo" and pts:
                if len(cur) >= 3:
                    polys.append(cur)
                last = (pts[0][0] * scale + ox, pts[0][1] * scale + oy)
                cur = [last]
            elif op == "lineTo" and pts:
                last = (pts[0][0] * scale + ox, pts[0][1] * scale + oy)
                cur.append(last)
            elif op == "qCurveTo" and pts:
                p0 = last
                for idx_q in range(len(pts)):
                    if idx_q < len(pts) - 1:
                        p1 = (pts[idx_q][0] * scale + ox, pts[idx_q][1] * scale + oy)
                        if idx_q == len(pts) - 2:
                            p2 = (pts[idx_q + 1][0] * scale + ox, pts[idx_q + 1][1] * scale + oy)
                        else:
                            nxp = pts[idx_q + 1]
                            p2 = (0.5 * (p1[0] + nxp[0] * scale + ox), 0.5 * (p1[1] + nxp[1] * scale + oy))
                        for t in (0.33, 0.67, 1.0):
                            mt = 1.0 - t
                            cur.append((mt*mt*p0[0] + 2*mt*t*p1[0] + t*t*p2[0], mt*mt*p0[1] + 2*mt*t*p1[1] + t*t*p2[1]))
                        p0 = p2
                last = p0
            elif op == "curveTo" and len(pts) >= 3:
                p0 = last
                p1 = (pts[0][0] * scale + ox, pts[0][1] * scale + oy)
                p2 = (pts[1][0] * scale + ox, pts[1][1] * scale + oy)
                p3 = (pts[2][0] * scale + ox, pts[2][1] * scale + oy)
                for t in (0.25, 0.5, 0.75, 1.0):
                    mt = 1.0 - t
                    cur.append((
                        mt**3*p0[0] + 3*mt*mt*t*p1[0] + 3*mt*t*t*p2[0] + t**3*p3[0],
                        mt**3*p0[1] + 3*mt*mt*t*p1[1] + 3*mt*t*t*p2[1] + t**3*p3[1],
                    ))
                last = p3
            elif op in ("closePath", "endPath"):
                if len(cur) >= 3:
                    polys.append(cur)
                cur = []
        if len(cur) >= 3:
            polys.append(cur)
        return polys

    @classmethod
    def extract_text_polygons(cls, font_bytes: bytes, text: str, target_w: float, target_h: float) -> List[List[Pt2]]:
        if not cls.available() or not font_bytes or not str(text).strip():
            return []
        try:
            tt = _TTFont(io.BytesIO(font_bytes))
            cmap = tt.getBestCmap() or {}
            gset = tt.getGlyphSet()
            hmtx = tt["hmtx"].metrics if "hmtx" in tt else {}
            upm = float(tt["head"].unitsPerEm or 1000.0)
            lines = str(text).splitlines() or [str(text)]
            raw_polys: List[List[Pt2]] = []
            line_h = upm * 1.18
            for li, line in enumerate(lines):
                if not line:
                    continue
                adv_sum = 0.0
                line_polys: List[List[Pt2]] = []
                for ch in line:
                    gname = cmap.get(ord(ch))
                    adv = float(hmtx.get(gname, (upm * 0.5, 0))[0]) if gname else upm * 0.45
                    if gname and gname in gset:
                        pen = _RecordingPen()
                        gset[gname].draw(pen)
                        line_polys.extend(cls._flatten_pen(pen.value, 1.0, adv_sum, -li * line_h))
                    adv_sum += adv
                cx_off = -0.5 * adv_sum
                for pl in line_polys:
                    raw_polys.append([(px + cx_off, py) for px, py in pl])
            if not raw_polys:
                return []
            all_x = [p[0] for pl in raw_polys for p in pl]
            all_y = [p[1] for pl in raw_polys for p in pl]
            rw = max(1e-3, max(all_x) - min(all_x))
            rh = max(1e-3, max(all_y) - min(all_y))
            cx0, cy0 = 0.5 * (min(all_x) + max(all_x)), 0.5 * (min(all_y) + max(all_y))
            sc = min(target_w / rw, target_h / rh)
            return [[((px - cx0) * sc, (py - cy0) * sc) for px, py in pl] for pl in raw_polys]
        except Exception:
            return []

    @staticmethod
    def extract_glyph_polygons(font_bytes: bytes, char: str, size_mm: float = 12.0) -> List[List[Pt2]]:
        if not FontVectorHelper.available() or not font_bytes or not char:
            return []
        try:
            tt = _TTFont(io.BytesIO(font_bytes))
            cmap = tt.getBestCmap() or {}
            gname = cmap.get(ord(char[0]))
            if not gname:
                return []
            gset = tt.getGlyphSet()
            upm = float(tt["head"].unitsPerEm or 1000.0)
            scale = float(size_mm) / upm
            pen = _RecordingPen()
            gset[gname].draw(pen)
            polys: List[List[Pt2]] = []
            cur: List[Pt2] = []
            for op, pts in pen.value:
                if op == "moveTo":
                    if len(cur) >= 3:
                        polys.append(cur)
                    cur = [(pts[0][0] * scale, pts[0][1] * scale)]
                elif op in ("lineTo", "qCurveTo", "curveTo") and pts:
                    cur.append((pts[-1][0] * scale, pts[-1][1] * scale))
                elif op in ("closePath", "endPath"):
                    if len(cur) >= 3:
                        polys.append(cur)
                    cur = []
            if len(cur) >= 3:
                polys.append(cur)
            return polys
        except Exception:
            return []


def _distance_transform_2d(mask: Any, step_mm: float) -> Any:
    m_bool = np.asarray(mask, dtype=bool)
    if _edt_lib is not None:
        try:
            return np.asarray(
                _edt_lib.edt(
                    np.ascontiguousarray(m_bool, dtype=np.uint8),
                    anisotropy=(float(step_mm), float(step_mm)),
                    black_border=True,
                ),
                dtype=np.float32,
            )
        except Exception:
            pass
    INF = np.float32(1e12)
    f = np.where(m_bool, INF, np.float32(0.0))
    d1 = _edt_1d_sq(f)
    d2 = _edt_1d_sq(d1.T).T
    return np.sqrt(np.maximum(0.0, d2)) * np.float32(step_mm)


def _rasterize_polys_even_odd(polys: Sequence[Sequence[Pt2]], xs_c: Any, ys_c: Any) -> Any:
    gh, gw = len(ys_c), len(xs_c)
    m = np.zeros((gh, gw), dtype=bool)
    gxx = xs_c[None, :]
    gyy = ys_c[:, None]
    for ring in polys:
        n_r = len(ring)
        if n_r < 3:
            continue
        for i in range(n_r):
            x1, y1 = ring[i]
            x2, y2 = ring[(i + 1) % n_r]
            cond = (y1 > gyy) != (y2 > gyy)
            if np.any(cond):
                x_int = x1 + (gyy - y1) * (x2 - x1) / ((y2 - y1) + 1e-12)
                m ^= cond & (gxx < x_int)
    return m


def _fix_checkerboard_mask(mask: Any, drop_isolated: bool = False) -> Any:
    """Eliminate 2x2 diagonal non-manifold pinch vertices (and optional 1-px dust) so every puffy mesh has 0 open/non-manifold edges."""
    m = np.asarray(mask, dtype=bool).copy()
    h, w = m.shape
    if drop_isolated and h > 2 and w > 2:
        p = np.pad(m, 1, mode="constant", constant_values=False)
        nbrs = p[:-2, 1:-1].astype(np.uint8) + p[2:, 1:-1] + p[1:-1, :-2] + p[1:-1, 2:]
        m &= (nbrs > 0)
    if h < 2 or w < 2:
        return m
    for _ in range(8):
        a = m[:-1, :-1]; b = m[:-1, 1:]; c = m[1:, :-1]; d = m[1:, 1:]
        p1 = a & (~b) & (~c) & d
        p2 = (~a) & b & c & (~d)
        if not (np.any(p1) or np.any(p2)):
            break
        if np.any(p1):
            ys, xs = np.nonzero(p1)
            m[ys, xs + 1] = True
        if np.any(p2):
            ys, xs = np.nonzero(p2)
            m[ys, xs] = True
    return m


def _build_puffy_meshdata(
    mask: Any,
    x0: float,
    y0: float,
    step: float,
    z_bot: float,
    z_base_height: float,
    dome_height: float,
    dome_radius: float,
    drop_isolated: bool = False,
) -> MeshData:
    """True continuous SDF-snapped watertight 3D pillow/marshmallow dome mesh (zero stair-steps, guaranteed 0 open edges)."""
    mask = _fix_checkerboard_mask(mask, drop_isolated=drop_isolated)
    h, w = mask.shape
    if not np.any(mask):
        return MeshData(np.zeros((0, 3), dtype=np.float32), np.zeros((0, 3), dtype=np.int32))
    dist_in = _distance_transform_2d(mask, step)
    dist_out = _distance_transform_2d(~mask, step)
    sdf_cell = dist_in - dist_out

    sp = np.pad(sdf_cell, 1, mode="edge")
    sdf_v = 0.25 * (sp[:-1, :-1] + sp[:-1, 1:] + sp[1:, :-1] + sp[1:, 1:])

    gx = x0 + np.arange(w + 1, dtype=np.float32) * step
    gy = y0 + np.arange(h + 1, dtype=np.float32) * step
    vx = np.broadcast_to(gx[None, :], (h + 1, w + 1)).copy()
    vy = np.broadcast_to(gy[:, None], (h + 1, w + 1)).copy()

    mp = np.pad(mask, 1, mode="constant", constant_values=False)
    n_in = mp[:-1, :-1].astype(np.uint8) + mp[:-1, 1:].astype(np.uint8) + mp[1:, :-1].astype(np.uint8) + mp[1:, 1:].astype(np.uint8)
    is_bnd = (n_in > 0) & (n_in < 4)

    gx_sdf = np.zeros_like(sdf_v)
    gy_sdf = np.zeros_like(sdf_v)
    gx_sdf[:, 1:-1] = (sdf_v[:, 2:] - sdf_v[:, :-2]) / (2.0 * step)
    gy_sdf[1:-1, :] = (sdf_v[2:, :] - sdf_v[:-2, :]) / (2.0 * step)
    gmag2 = gx_sdf * gx_sdf + gy_sdf * gy_sdf + np.float32(1e-6)
    dx_snap = np.nan_to_num(np.clip(-sdf_v * gx_sdf / gmag2, -0.44 * step, 0.44 * step), nan=0.0, posinf=0.0, neginf=0.0)
    dy_snap = np.nan_to_num(np.clip(-sdf_v * gy_sdf / gmag2, -0.44 * step, 0.44 * step), nan=0.0, posinf=0.0, neginf=0.0)
    vx = np.clip(np.where(is_bnd, vx + dx_snap, vx), x0 - step, x0 + (w + 1) * step)
    vy = np.clip(np.where(is_bnd, vy + dy_snap, vy), y0 - step, y0 + (h + 1) * step)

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

    dv = np.where(is_bnd, np.float32(0.0), np.maximum(np.float32(0.0), sdf_v))
    u = np.clip(dv / max(0.25, float(dome_radius)), 0.0, 1.0)
    dome = np.sqrt(np.maximum(0.0, 1.0 - (1.0 - u) ** 2))
    for _ in range(2):
        dp = np.pad(dome, 1, mode="edge")
        sm = (
            dp[1:-1, 1:-1] * 4.0
            + (dp[:-2, 1:-1] + dp[2:, 1:-1] + dp[1:-1, :-2] + dp[1:-1, 2:]) * 2.0
            + (dp[:-2, :-2] + dp[:-2, 2:] + dp[2:, :-2] + dp[2:, 2:])
        ) / 16.0
        dome = np.where(n_in == 4, sm, dome)
    dome = np.nan_to_num(np.clip(dome, 0.0, 1.0), nan=0.0, posinf=1.0, neginf=0.0)
    z_top = np.clip(z_bot + z_base_height + dome_height * dome, z_bot + 0.05, z_bot + z_base_height + dome_height)

    ys_i, xs_i = np.nonzero(mask)
    if len(ys_i) == 0:
        return MeshData(np.zeros((0, 3), dtype=np.float32), np.zeros((0, 3), dtype=np.int32))

    # Build indexed vertex grid for watertight shared vertices (0 open edges!)
    nv_grid = (h + 1) * (w + 1)
    top_verts = np.stack([vx.ravel(), vy.ravel(), z_top.ravel()], axis=1).astype(np.float32)
    bot_verts = np.stack([vx.ravel(), vy.ravel(), np.full(nv_grid, z_bot, dtype=np.float32)], axis=1).astype(np.float32)
    all_verts = np.concatenate([top_verts, bot_verts], axis=0)

    W1 = w + 1
    i00 = ys_i * W1 + xs_i
    i10 = i00 + 1
    i01 = i00 + W1
    i11 = i01 + 1
    b00, b10, b01, b11 = i00 + nv_grid, i10 + nv_grid, i01 + nv_grid, i11 + nv_grid

    f_list = [
        np.stack([i00, i10, i11], 1), np.stack([i00, i11, i01], 1),
        np.stack([b00, b11, b10], 1), np.stack([b00, b01, b11], 1),
    ]
    for (dy_o, dx_o, a_dy, a_dx, b_dy, b_dx) in [
        (-1, 0, 0, 0, 0, 1),
        (1, 0, 1, 1, 1, 0),
        (0, -1, 1, 0, 0, 0),
        (0, 1, 0, 1, 1, 1),
    ]:
        nbr = mp[1 + dy_o : h + 1 + dy_o, 1 + dx_o : w + 1 + dx_o]
        ey, ex = np.nonzero(mask & (~nbr))
        if len(ey):
            ia = (ey + a_dy) * W1 + (ex + a_dx)
            ib = (ey + b_dy) * W1 + (ex + b_dx)
            f_list.append(np.stack([ia + nv_grid, ib + nv_grid, ib], 1))
            f_list.append(np.stack([ia + nv_grid, ib, ia], 1))

    faces = np.concatenate(f_list, axis=0).astype(np.int32)
    used, inv = np.unique(faces.ravel(), return_inverse=True)
    return MeshData(all_verts[used], inv.reshape((-1, 3)).astype(np.int32))

class CustomizerV3Engine:
    NFC_PRESETS: Dict[str, Dict[str, Any]] = {
        "nfc_25_recess": {"diam": 25.6, "depth": 0.8, "embedded": False, "cap": True},
        "nfc_30_recess": {"diam": 30.6, "depth": 0.8, "embedded": False, "cap": True},
        "nfc_25_embed":  {"diam": 25.8, "depth": 1.2, "embedded": True,  "cap": False},
        "mag_6x2":       {"diam": 6.3,  "depth": 2.2, "embedded": False, "cap": False},
        "mag_8x3":       {"diam": 8.3,  "depth": 3.2, "embedded": False, "cap": False},
        "mag_10x2":      {"diam": 10.3, "depth": 2.2, "embedded": False, "cap": False},
    }

    @staticmethod
    def _decode_mask_b64(b64: str, w: int, h: int) -> Optional[Any]:
        if not b64 or w <= 0 or h <= 0:
            return None
        raw = base64.b64decode(b64)
        arr = np.frombuffer(raw, dtype=np.uint8)
        if len(arr) == w * h:
            return (arr.reshape((h, w)) >= 128)
        if len(arr) == w * h * 4:
            return (arr.reshape((h, w, 4))[:, :, 3] >= 128)
        return None

    @staticmethod
    def _build_layer_cs(layer: Dict[str, Any], image_cache: Dict[str, Any], mono_relief: bool = False, font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Tuple[Any, str]], Optional[Any]]:
        """Return (list of (CrossSection, hex_color), optional_fallback_mask_info) centered at (0, 0)."""
        ltype = str(layer.get("type", "text"))
        lw = max(2.0, float(layer.get("w", 30.0)))
        lh = max(2.0, float(layer.get("h", 12.0)))
        col = str(layer.get("color", "#38BDF8"))
        out_cs: List[Tuple[Any, str]] = []

        if ltype == "shape":
            sh = str(layer.get("shape", "rounded_rect"))
            if sh == "frame":
                outer = SmoothVectorizer.rounded_rect_poly(lw, lh, min(lw, lh) * 0.12)
                inner = SmoothVectorizer.rounded_rect_poly(max(1.0, lw - 4.0), max(1.0, lh - 4.0), min(lw, lh) * 0.08)
                if m3d is not None:
                    out_cs.append((m3d.CrossSection([outer]) - m3d.CrossSection([inner]), col))
                return out_cs, ("poly", outer, col)
            poly = SmoothVectorizer.make_shape_poly(sh, lw, lh, min(lw, lh) * 0.15)
            if m3d is not None:
                out_cs.append((m3d.CrossSection([poly]), col))
            return out_cs, ("poly", poly, col)

        if ltype == "qr":
            mat = QREncoder.encode(str(layer.get("qr_text", "https://orcaslicer.com")))
            qh, qw = mat.shape
            px = min(lw / float(qw), lh / float(qh))
            if m3d is not None:
                polys = SmoothVectorizer.extract_polygons(mat, px, smooth_iters=0, simplify_mm=0.01)
                ox, oy = -qw * px * 0.5, -qh * px * 0.5
                polys = SmoothVectorizer.transform_polys(polys, ox, oy, 0.0)
                if polys:
                    out_cs.append((m3d.CrossSection(polys), col))
            return out_cs, ("mask", mat, px, col)

        if ltype == "icon":
            ic_key = str(layer.get("icon", "star"))
            mask = None
            if ic_key == "custom" and layer.get("mask_b64"):
                mask = CustomizerV3Engine._decode_mask_b64(layer["mask_b64"], int(layer.get("mask_w", 0)), int(layer.get("mask_h", 0)))
            if mask is None:
                grid = BUILTIN_ICONS_9X9.get(ic_key, BUILTIN_ICONS_9X9["star"])
                mask = np.array([[c == "1" for c in r] for r in grid], dtype=bool)
            mh, mw = mask.shape
            px = min(lw / float(mw), lh / float(mh))
            if m3d is not None:
                polys = SmoothVectorizer.extract_polygons(mask, px, smooth_iters=2, simplify_mm=0.04)
                polys = SmoothVectorizer.transform_polys(polys, -mw * px * 0.5, -mh * px * 0.5, 0.0)
                if polys:
                    out_cs.append((m3d.CrossSection(polys), col))
            return out_cs, ("mask", mask, px, col)

        if ltype == "text":
            fid = str(layer.get("font_id", "") or "")
            fbytes = font_cache.get(fid) if (font_cache and fid) else None
            if fbytes and m3d is not None and FontVectorHelper.available():
                fpolys = FontVectorHelper.extract_text_polygons(fbytes, str(layer.get("text", "ORCA")), lw, lh)
                if fpolys:
                    out_cs.append((m3d.CrossSection(fpolys), col))
                    return out_cs, ("poly", fpolys[0], col)
            mask = None
            if layer.get("mask_b64"):
                mask = CustomizerV3Engine._decode_mask_b64(layer["mask_b64"], int(layer.get("mask_w", 0)), int(layer.get("mask_h", 0)))
            if mask is None or not np.any(mask):
                mask = fallback_text_mask(str(layer.get("text", "ORCA")))
            mh, mw = mask.shape
            px = min(lw / float(mw), lh / float(mh))
            if m3d is not None:
                polys = SmoothVectorizer.extract_polygons(mask, px, smooth_iters=2, simplify_mm=0.05)
                polys = SmoothVectorizer.transform_polys(polys, -mw * px * 0.5, -mh * px * 0.5, 0.0)
                if polys:
                    out_cs.append((m3d.CrossSection(polys), col))
            return out_cs, ("mask", mask, px, col)

        if ltype == "image":
            img_id = str(layer.get("img_id", ""))
            rgba = image_cache.get(img_id)
            if rgba is None:
                return [], None
            lmap, pal = quantize_rgba_smooth(
                rgba,
                n_colors=int(layer.get("img_colors", 4)),
                remove_bg=bool(layer.get("img_rembg", True)),
                bg_tol=float(layer.get("img_bgtol", 16.0)),
            )
            mh, mw = lmap.shape
            px = min(lw / float(mw), lh / float(mh))
            ox, oy = -mw * px * 0.5, -mh * px * 0.5
            if mono_relief:
                # Smart chroma-aware 1-bit relief:
                # 'dark' (Auto Smart): keeps ALL dark & saturated/chromatic colors (e.g. bright colored 'Ó' + dark 'IA!' AND green WhatsApp) while punching out near-white neutral cutouts (luma > 215 & sat < 45).
                # 'silhouette': keeps 100% of foreground pixels (even white).
                # 'light': inverted — keeps white/bright cutouts.
                fg = lmap >= 0
                if np.any(fg) and pal:
                    rmode = str(layer.get("relief_mode", "light" if layer.get("invert_relief") else "dark")).lower()
                    if rmode == "silhouette":
                        cm = fg.copy()
                    else:
                        pal_lumas = []
                        pal_white_cutout = []
                        for hx in pal:
                            s = hx.lstrip("#")
                            r_c, g_c, b_c = int(s[0:2], 16), int(s[2:4], 16), int(s[4:6], 16)
                            lm = 0.299 * r_c + 0.587 * g_c + 0.114 * b_c
                            sat = max(r_c, g_c, b_c) - min(r_c, g_c, b_c)
                            pal_lumas.append(lm)
                            pal_white_cutout.append(lm > 215.0 and sat < 45.0)
                        if rmode == "light":
                            keep_ids = [ci for ci, is_wc in enumerate(pal_white_cutout) if is_wc]
                            if not keep_ids and (max(pal_lumas) - min(pal_lumas)) > 25.0:
                                tot_px = float(np.sum(fg))
                                thr = sum(pal_lumas[ci] * float(np.sum(lmap == ci)) for ci in range(len(pal_lumas))) / max(1.0, tot_px)
                                keep_ids = [ci for ci, lm in enumerate(pal_lumas) if lm >= thr]
                        else:
                            keep_ids = [ci for ci, is_wc in enumerate(pal_white_cutout) if not is_wc]
                        cm = np.isin(lmap, keep_ids) if keep_ids else fg.copy()
                        if not np.any(cm):
                            cm = fg.copy()
                    # 3x3 morphological opening (erode then dilate) removes 1-px jagged drop-shadow rings while preserving crisp shapes
                    if cm.shape[0] > 4 and cm.shape[1] > 4:
                        p = np.pad(cm, 1, mode="constant", constant_values=False)
                        eroded = (p[1:-1, 1:-1] & p[:-2, 1:-1] & p[2:, 1:-1] & p[1:-1, :-2] & p[1:-1, 2:])
                        if np.any(eroded):
                            pe = np.pad(eroded, 1, mode="constant", constant_values=False)
                            cm = (pe[1:-1, 1:-1] | pe[:-2, 1:-1] | pe[2:, 1:-1] | pe[1:-1, :-2] | pe[1:-1, 2:])
                    # Remove tiny unprintable dust specks (isolated islands < 0.25% of fg pixels and < 0.40 mm^2)
                    if m3d is not None:
                        polys = SmoothVectorizer.extract_polygons(cm, px, smooth_iters=2, simplify_mm=0.05)
                        if len(polys) > 1:
                            areas = [abs(SmoothVectorizer._signed_area(pl)) for pl in polys]
                            tot_a = sum(areas)
                            min_a = max(0.35, tot_a * 0.0025)
                            filt = [pl for pl, a in zip(polys, areas) if a >= min_a]
                            if filt:
                                polys = filt
                        polys = SmoothVectorizer.transform_polys(polys, ox, oy, 0.0)
                        if polys:
                            out_cs.append((m3d.CrossSection(polys), "#E2E8F0"))
                    return out_cs, ("mask", cm, px, "#E2E8F0")
            if m3d is not None:
                for ci, hx in enumerate(pal):
                    cm = lmap == ci
                    if not np.any(cm):
                        continue
                    polys = SmoothVectorizer.extract_polygons(cm, px, smooth_iters=2, simplify_mm=0.06)
                    polys = SmoothVectorizer.transform_polys(polys, ox, oy, 0.0)
                    if polys:
                        out_cs.append((m3d.CrossSection(polys), hx))
            return out_cs, ("lmap", lmap, pal, px)

        return [], None

    @classmethod
    def _union_cs(cls, cs_list: List[Any]) -> Any:
        valid = [c for c in cs_list if c is not None and not c.is_empty()]
        if not valid:
            return None
        acc = valid[0]
        for c in valid[1:]:
            acc = acc + c
        return acc

    @classmethod
    def _union_mf(cls, mf_list: List[Any]) -> Any:
        valid = [m for m in mf_list if m is not None]
        if not valid:
            return None
        if len(valid) == 1:
            return valid[0]
        if hasattr(m3d.Manifold, "batch_boolean"):
            return m3d.Manifold.batch_boolean(valid, m3d.OpType.Add)
        acc = valid[0]
        for m in valid[1:]:
            acc = acc + m
        return acc

    @classmethod
    def build_scene(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str]]:
        """Compile complete Canva-style 2D/3D scene into watertight multicolor parts (0 open edges!) across all 10 native product builders."""
        base = scene.get("base", {}) or {}
        layers = scene.get("layers", []) or []

        builder = str(base.get("builder", "plaque")).lower()
        b_shape = str(base.get("shape", "rounded_rect")).lower()
        bw = max(20.0, min(250.0, float(base.get("w", 80.0))))
        bh = max(20.0, min(250.0, float(base.get("h", 40.0))))
        bt = max(1.2, min(20.0, float(base.get("t", 3.2))))
        cr = float(base.get("corner_r", 6.0))
        rim_on = bool(base.get("border_rim", False))
        rim_h = max(0.4, min(4.0, float(base.get("rim_h", 1.2))))
        print_mode = str(base.get("print_mode", "raised")).lower()  # raised | face_down | recessed | snap_fit
        b_col = str(base.get("color", "#0F172A")).upper()
        accessory = str(base.get("accessory", "none")).lower()  # none | stand | card_cradle | cake_stake | bookmark_clip
        contour_margin = max(1.5, min(14.0, float(base.get("contour_margin", 4.0))))
        box_depth = max(10.0, min(80.0, float(base.get("box_depth", 26.0))))
        flexi_segs = max(3, min(8, int(base.get("flexi_segs", 4))))

        raw_ff = base.get("freeform_poly")
        if b_shape == "freeform" and isinstance(raw_ff, list) and len(raw_ff) >= 3:
            ff_pts = [(float(p[0]), float(p[1])) for p in raw_ff]
            if SmoothVectorizer._signed_area(ff_pts) < 0:
                ff_pts.reverse()
            base_poly = SmoothVectorizer._chaikin_closed(ff_pts, 2)
        else:
            base_poly = SmoothVectorizer.make_shape_poly(b_shape, bw, bh, cr)

        is_fd = (print_mode == "face_down")
        is_mirror = is_fd or (builder == "rubber_stamp")

        if m3d is not None:
            # Pre-collect transformed artwork cross-sections (used by auto_contour, wreath bridges, and all 10 builders)
            art_items: List[Tuple[Dict[str, Any], Any, str]] = []
            art_cs_all: List[Any] = []
            for lyr in layers:
                if lyr.get("hidden") or lyr.get("type") in ("loop", "nfc", "hole"):
                    continue
                lx, ly, rot = float(lyr.get("x", 0.0)), float(lyr.get("y", 0.0)), float(lyr.get("rot", 0.0))
                cs_list, _ = cls._build_layer_cs(lyr, image_cache, mono_relief=(builder in ("paper_embosser", "cookie_cutter", "rubber_stamp")), font_cache=font_cache)
                for cs_item, hx in cs_list:
                    if cs_item is None or cs_item.is_empty():
                        continue
                    polys = SmoothVectorizer.transform_polys(cs_item.to_polygons(), lx, ly, rot)
                    if is_mirror:
                        polys = SmoothVectorizer.mirror_x_polys(polys)
                    cs_t = m3d.CrossSection(polys)
                    if not cs_t.is_empty():
                        art_items.append((lyr, cs_t, hx.upper()))
                        if str(lyr.get("mode", "raise")) != "cut":
                            art_cs_all.append(cs_t)

            cs_art_union = cls._union_cs(art_cs_all)

            # Build base 2D CrossSection
            if b_shape == "auto_contour" and cs_art_union is not None:
                cs_base = SmoothVectorizer.cs_offset(cs_art_union, contour_margin)
                if cs_base is None or cs_base.is_empty():
                    cs_base = m3d.CrossSection([base_poly])
            elif b_shape in ("wreath_circle", "wreath_hex"):
                cs_outer = m3d.CrossSection([base_poly])
                ring_w = max(5.5, min(bw, bh) * 0.11)
                cs_in = SmoothVectorizer.cs_offset(cs_outer, -ring_w)
                cs_base = (cs_outer - cs_in) if (cs_in is not None and not cs_in.is_empty()) else cs_outer
                if cs_art_union is not None:
                    # Fuse organic backing + subtle horizontal crossbar so text inside hoop is 100% connected
                    cs_art_pad = SmoothVectorizer.cs_offset(cs_art_union, 2.2)
                    if cs_art_pad is not None and not cs_art_pad.is_empty():
                        cs_base = cs_base + cs_art_pad
                    cs_bar = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(bw * 0.94, 4.2, 1.5)])
                    cs_base = cs_base + cs_bar
            else:
                cs_base = m3d.CrossSection([base_poly])

            b_bnds = cs_base.bounds()
            min_x_b, min_y_b, max_x_b, max_y_b = float(b_bnds[0]), float(b_bnds[1]), float(b_bnds[2]), float(b_bnds[3])
            cx_b, cy_b = 0.5 * (min_x_b + max_x_b), 0.5 * (min_y_b + max_y_b)
            span_x = max(10.0, max_x_b - min_x_b)
            span_y = max(10.0, max_y_b - min_y_b)

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 1: Paracord Letter Beads (Through-Hole)
            # -----------------------------------------------------------------
            if builder == "paracord_beads":
                txt = "ORCA"
                txt_col = "#38BDF8"
                txt_lyr: Dict[str, Any] = {}
                for lyr in layers:
                    if not lyr.get("hidden") and lyr.get("type") == "text" and str(lyr.get("text", "")).strip():
                        txt = str(lyr.get("text")).strip()[:10]
                        txt_col = str(lyr.get("color", "#38BDF8")).upper()
                        txt_lyr = lyr
                        break
                chars = [c for c in txt if not c.isspace()] or ["A"]
                bead_w, bead_h, bead_t = 14.0, 14.0, 10.0
                gap = 3.5
                parts_out: List[Dict[str, Any]] = []
                pal_out = [b_col]
                cidx_t = 0 if txt_col == b_col else (pal_out.append(txt_col) or 1)
                bead_mfs = []
                letter_mfs = []
                hole_cyl = m3d.Manifold.cylinder(bead_w + 4.0, 2.25, 2.25, 28).rotate((0.0, 90.0, 0.0)).translate((-(bead_w + 4.0) * 0.5, 0.0, bead_t * 0.5))
                start_x = -0.5 * (len(chars) - 1) * (bead_w + gap)
                char_masks = txt_lyr.get("char_masks") or {}
                fid_b = str(txt_lyr.get("font_id", "") or "")
                fbytes_b = font_cache.get(fid_b) if (font_cache and fid_b) else None
                for idx, ch in enumerate(chars):
                    ox_b = start_x + idx * (bead_w + gap)
                    mf_b = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(bead_w, bead_h, 2.6, 8)]).extrude(bead_t)
                    mf_b = (mf_b - hole_cyl).translate((ox_b, 0.0, 0.0))
                    bead_mfs.append(mf_b)
                    polys_c = []
                    if fbytes_b and FontVectorHelper.available():
                        fp = FontVectorHelper.extract_text_polygons(fbytes_b, ch, bead_w * 0.66, bead_h * 0.66)
                        if fp:
                            polys_c = SmoothVectorizer.transform_polys(fp, ox_b, 0.0, 0.0)
                    if not polys_c:
                        cm = None
                        cm_info = char_masks.get(ch)
                        if isinstance(cm_info, dict) and cm_info.get("b64"):
                            cm = cls._decode_mask_b64(cm_info["b64"], int(cm_info.get("w", 0)), int(cm_info.get("h", 0)))
                        if cm is None or not np.any(cm):
                            cm = fallback_text_mask(ch)
                        mh_c, mw_c = cm.shape
                        px_c = min((bead_w * 0.72) / float(mw_c), (bead_h * 0.72) / float(mh_c))
                        polys_c = SmoothVectorizer.extract_polygons(cm, px_c, smooth_iters=2, simplify_mm=0.05)
                        polys_c = SmoothVectorizer.transform_polys(polys_c, ox_b - mw_c * px_c * 0.5, -mh_c * px_c * 0.5, 0.0)
                    if polys_c:
                        letter_mfs.append(m3d.CrossSection(polys_c).extrude(1.2).translate((0.0, 0.0, bead_t)))
                # Also support extra Image / Icon / Shape / QR layers as matching Paracord Charm Beads!
                charm_art_by_col: Dict[str, List[Any]] = collections.defaultdict(list)
                for lyr, cs_t, hx_u in art_items:
                    if lyr is txt_lyr or lyr.get("type") == "text":
                        continue
                    cb = cs_t.bounds()
                    cw_c = max(14.0, float(cb[2] - cb[0]) + 4.0)
                    ch_c = max(14.0, float(cb[3] - cb[1]) + 4.0)
                    cx_c = 0.5 * (float(cb[0]) + float(cb[2]))
                    cy_c = 0.5 * (float(cb[1]) + float(cb[3]))
                    mf_cb = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(cw_c, ch_c, min(cw_c, ch_c) * 0.22, 8)]).extrude(bead_t)
                    hole_c = m3d.Manifold.cylinder(cw_c + 4.0, 2.25, 2.25, 28).rotate((0.0, 90.0, 0.0)).translate((-(cw_c + 4.0) * 0.5, 0.0, bead_t * 0.5))
                    mf_cb = (mf_cb - hole_c).translate((cx_c, cy_c, 0.0))
                    bead_mfs.append(mf_cb)
                    zh_c = max(0.6, min(2.4, float(lyr.get("z_h", 1.2))))
                    charm_art_by_col[hx_u].append(cs_t.extrude(zh_c).translate((0.0, 0.0, bead_t)))

                parts_out.append({"name": "Paracord_Beads", "mesh": MeshData.from_manifold(cls._union_mf(bead_mfs)), "hex": b_col, "color_idx": 0})
                if letter_mfs:
                    parts_out.append({"name": "Bead_Letters", "mesh": MeshData.from_manifold(cls._union_mf(letter_mfs)), "hex": txt_col, "color_idx": cidx_t})
                for hx_u, mlist in charm_art_by_col.items():
                    cidx_c = pal_out.index(hx_u) if hx_u in pal_out else (pal_out.append(hx_u) or len(pal_out) - 1)
                    parts_out.append({"name": f"Charm_{hx_u.lstrip('#')}", "mesh": MeshData.from_manifold(cls._union_mf(mlist)), "hex": hx_u, "color_idx": cidx_c})
                return parts_out, pal_out

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 2: Cookie Cutter + Fondant Stamp (2-Piece)
            # -----------------------------------------------------------------
            if builder == "cookie_cutter":
                cut_h = 14.0
                cs_flange_o = SmoothVectorizer.cs_offset(cs_base, 3.6) or cs_base
                cs_wall_i = SmoothVectorizer.cs_offset(cs_base, -1.1)
                cs_tip_o = SmoothVectorizer.cs_offset(cs_base, 0.1) or cs_base
                cs_tip_i = SmoothVectorizer.cs_offset(cs_base, -0.7)
                mf_flange = (cs_flange_o - cs_wall_i).extrude(3.0) if (cs_wall_i and not cs_wall_i.is_empty()) else cs_flange_o.extrude(3.0)
                mf_wall = (cs_base - cs_wall_i).extrude(cut_h - 3.5).translate((0.0, 0.0, 2.8)) if (cs_wall_i and not cs_wall_i.is_empty()) else cs_base.extrude(cut_h)
                mf_blade = (cs_tip_o - cs_tip_i).extrude(3.5).translate((0.0, 0.0, cut_h - 3.5)) if (cs_tip_i and not cs_tip_i.is_empty()) else mf_wall
                mf_cutter = mf_flange + mf_wall + mf_blade

                # Matching Fondant Embosser Stamp placed side-by-side
                stamp_x = span_x + 14.0
                cs_stamp = SmoothVectorizer.cs_offset(cs_base, -1.6) or cs_base
                mf_stamp = cs_stamp.extrude(2.8)
                # Ergonomic rear handle knob on bottom? Print stamp face-up with handle on top or face-up stamp!
                # Print stamp face-up (base z=0..2.8, embossed design z=2.8..5.0) + finger tab on edge
                if cs_art_union is not None:
                    # Mirror artwork on X so fondant impression reads correctly
                    m_polys = SmoothVectorizer.mirror_x_polys(cs_art_union.to_polygons())
                    cs_art_m = m3d.CrossSection(m_polys)
                    if not cs_art_m.is_empty():
                        mf_stamp = mf_stamp + cs_art_m.extrude(2.2).translate((0.0, 0.0, 2.8))
                mf_stamp = mf_stamp.translate((stamp_x, 0.0, 0.0))
                stamp_col = art_items[0][2] if art_items else "#38BDF8"
                pal_cc = [b_col] if stamp_col == b_col else [b_col, stamp_col]
                return [
                    {"name": "Cookie_Cutter_Blade", "mesh": MeshData.from_manifold(mf_cutter), "hex": b_col, "color_idx": 0},
                    {"name": "Fondant_Embosser_Stamp", "mesh": MeshData.from_manifold(mf_stamp), "hex": stamp_col, "color_idx": pal_cc.index(stamp_col)},
                ], pal_cc

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 3: Paper Embosser (Male + Female Dies)
            # -----------------------------------------------------------------
            if builder == "paper_embosser":
                mf_male = cs_base.extrude(3.2)
                if cs_art_union is not None:
                    mf_male = mf_male + cs_art_union.extrude(1.4).translate((0.0, 0.0, 3.0))
                # Female die with mirrored + 0.35mm expanded recess (cuts cleanly through top z=3.8)
                mf_female = cs_base.extrude(3.8)
                if cs_art_union is not None:
                    m_polys = SmoothVectorizer.mirror_x_polys(cs_art_union.to_polygons())
                    cs_fem_cut = SmoothVectorizer.cs_offset(m3d.CrossSection(m_polys), 0.35)
                    if cs_fem_cut is not None and not cs_fem_cut.is_empty():
                        mf_female = mf_female - cs_fem_cut.extrude(1.8).translate((0.0, 0.0, 2.5))
                mf_female = mf_female.translate((span_x + 14.0, 0.0, 0.0))
                fem_col = art_items[0][2] if art_items else "#38BDF8"
                pal_pe = [b_col] if fem_col == b_col else [b_col, fem_col]
                return [
                    {"name": "Embosser_Male_Die", "mesh": MeshData.from_manifold(mf_male), "hex": b_col, "color_idx": 0},
                    {"name": "Embosser_Female_Die", "mesh": MeshData.from_manifold(mf_female), "hex": fem_col, "color_idx": pal_pe.index(fem_col)},
                ], pal_pe

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 4: LED Lightbox / Channel Sign (Shell + Diffuser)
            # -----------------------------------------------------------------
            if builder == "lightbox":
                wall_t = 2.4
                cs_in = SmoothVectorizer.cs_offset(cs_base, -wall_t)
                mf_shell = cs_base.extrude(box_depth)
                if cs_in is not None and not cs_in.is_empty():
                    mf_shell = mf_shell - cs_in.extrude(box_depth).translate((0.0, 0.0, 2.2))
                # Rear USB LED cable exit notch at bottom center
                usb_cut = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(10.0, wall_t * 3.0, 1.5)]).extrude(7.0).translate((cx_b, min_y_b, 2.2))
                mf_shell = mf_shell - usb_cut

                # Separate Snap-Fit Translucent Diffuser Lid + Multicolor Artwork side-by-side
                lid_x = span_x + 14.0
                cs_lid = SmoothVectorizer.cs_offset(cs_base, -(wall_t + 0.20)) or cs_base
                lid_t = 1.6
                mf_lid = cs_lid.extrude(lid_t)
                parts_lb = [
                    {"name": "Lightbox_Housing", "mesh": MeshData.from_manifold(mf_shell), "hex": b_col, "color_idx": 0},
                ]
                pal_lb = [b_col]
                diff_col = "#FFFFFF"
                cidx_d = pal_lb.index(diff_col) if diff_col in pal_lb else (pal_lb.append(diff_col) or len(pal_lb) - 1)
                color_mfs_lb: Dict[str, List[Any]] = collections.defaultdict(list)
                for lyr, cs_t, hx_u in art_items:
                    if str(lyr.get("mode", "raise")) == "cut":
                        mf_lid = mf_lid - cs_t.extrude(lid_t + 2.0).translate((0.0, 0.0, -1.0))
                    else:
                        zh_l = max(0.4, min(2.4, float(lyr.get("z_h", 0.6))))
                        color_mfs_lb[hx_u].append(cs_t.extrude(zh_l).translate((lid_x, 0.0, lid_t)))
                parts_lb.append({"name": "Lightbox_Diffuser", "mesh": MeshData.from_manifold(mf_lid.translate((lid_x, 0.0, 0.0))), "hex": diff_col, "color_idx": cidx_d})
                for hx_u, mlist in color_mfs_lb.items():
                    cidx = pal_lb.index(hx_u) if hx_u in pal_lb else (pal_lb.append(hx_u) or len(pal_lb) - 1)
                    parts_lb.append({"name": f"Diffuser_{hx_u.lstrip('#')}", "mesh": MeshData.from_manifold(cls._union_mf(mlist)), "hex": hx_u, "color_idx": cidx})
                return parts_lb, pal_lb

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 4B: Café Napkin & Sugar Caddy (3D Organizer)
            # -----------------------------------------------------------------
            if builder == "cafe_caddy":
                cw = max(80.0, span_x)
                ch = max(48.0, span_y)
                cd = max(48.0, min(120.0, float(base.get("box_depth", 68.0))))
                wt = max(2.0, min(5.0, float(base.get("wall_t", 2.8))))
                cs_co = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(cw, cd, 5.0)])
                cs_ci = SmoothVectorizer.cs_offset(cs_co, -wt)
                mf_cad = cs_co.extrude(ch)
                if cs_ci is not None and not cs_ci.is_empty():
                    mf_cad = mf_cad - cs_ci.extrude(ch).translate((0.0, 0.0, 2.8))
                div_w = cw - wt * 1.4
                mf_div = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(div_w, wt, 0.4)]).extrude(ch * 0.72).translate((0.0, -cd * 0.08, 2.4))
                mf_cad = mf_cad + mf_div
                scoop = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(cw * 0.42, wt * 3.0, 2.0)]).extrude(ch * 0.45).translate((0.0, -cd * 0.5, ch * 0.58))
                mf_cad = mf_cad - scoop
                plaque_y = -(cd * 0.5 + ch * 0.5 + 14.0)
                mf_sign = cs_base.extrude(bt).translate((0.0, plaque_y, 0.0))
                parts_cd = [
                    {"name": "Cafe_Caddy_Body", "mesh": MeshData.from_manifold(mf_cad), "hex": b_col, "color_idx": 0},
                    {"name": "Cafe_Caddy_FrontSign", "mesh": MeshData.from_manifold(mf_sign), "hex": b_col, "color_idx": 0},
                ]
                pal_cd = [b_col]
                color_mfs_cd: Dict[str, List[Any]] = collections.defaultdict(list)
                for lyr, cs_t, hx_u in art_items:
                    zh_l = max(0.4, min(2.4, float(lyr.get("z_h", 0.8))))
                    color_mfs_cd[hx_u].append(cs_t.extrude(zh_l).translate((0.0, plaque_y, bt)))
                for hx_u, mlist in color_mfs_cd.items():
                    cidx = pal_cd.index(hx_u) if hx_u in pal_cd else (pal_cd.append(hx_u) or len(pal_cd) - 1)
                    parts_cd.append({"name": f"CaddyArt_{hx_u.lstrip('#')}", "mesh": MeshData.from_manifold(cls._union_mf(mlist)), "hex": hx_u, "color_idx": cidx})
                return parts_cd, pal_cd

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 5: Parametric Box + Custom Lid
            # -----------------------------------------------------------------
            if builder == "box_case":
                wall_t = max(1.6, min(5.0, float(base.get("wall_t", 2.4))))
                cs_in = SmoothVectorizer.cs_offset(cs_base, -wall_t)
                mf_box = cs_base.extrude(box_depth)
                if cs_in is not None and not cs_in.is_empty():
                    mf_box = mf_box - cs_in.extrude(box_depth).translate((0.0, 0.0, 2.4))
                # Snap-fit Custom Lid with artwork placed side-by-side
                lid_x = span_x + 14.0
                lid_t = max(2.4, min(4.0, bt))
                mf_lid = cs_base.extrude(lid_t)
                cs_lip_o = SmoothVectorizer.cs_offset(cs_base, -(wall_t + 0.25))
                cs_lip_i = SmoothVectorizer.cs_offset(cs_base, -(wall_t + 2.0))
                if cs_lip_o is not None and not cs_lip_o.is_empty():
                    cs_lip = (cs_lip_o - cs_lip_i) if (cs_lip_i and not cs_lip_i.is_empty()) else cs_lip_o
                    mf_lid = mf_lid + cs_lip.extrude(3.2).translate((0.0, 0.0, lid_t))
                parts_bx = [{"name": "Box_Body", "mesh": MeshData.from_manifold(mf_box), "hex": b_col, "color_idx": 0}]
                pal_bx = [b_col]
                color_mfs_bx: Dict[str, List[Any]] = collections.defaultdict(list)
                # Put lid artwork face-down (flush at z=0) so lip prints upward cleanly without supports!
                flush_cuts_bx = []
                for lyr, cs_t, hx_u in art_items:
                    m_polys = SmoothVectorizer.mirror_x_polys(cs_t.to_polygons())
                    cs_tm = m3d.CrossSection(m_polys)
                    if cs_tm.is_empty():
                        continue
                    in_h = min(lid_t - 0.8, max(0.4, float(lyr.get("z_h", 0.6))))
                    mf_in = cs_tm.extrude(in_h)
                    flush_cuts_bx.append(mf_in)
                    color_mfs_bx[hx_u].append(mf_in.translate((lid_x, 0.0, 0.0)))
                if flush_cuts_bx:
                    mf_lid = mf_lid - cls._union_mf(flush_cuts_bx)
                parts_bx.append({"name": "Box_Lid", "mesh": MeshData.from_manifold(mf_lid.translate((lid_x, 0.0, 0.0))), "hex": b_col, "color_idx": 0})
                for hx_u, mlist in color_mfs_bx.items():
                    cidx = pal_bx.index(hx_u) if hx_u in pal_bx else (pal_bx.append(hx_u) or len(pal_bx) - 1)
                    parts_bx.append({"name": f"Lid_{hx_u.lstrip('#')}", "mesh": MeshData.from_manifold(cls._union_mf(mlist)), "hex": hx_u, "color_idx": cidx})
                return parts_bx, pal_bx

            # -----------------------------------------------------------------
            # SPECIALIZED BUILDER 5B: True Continuous 3D Pillow-Dome Bubble Keychain
            # -----------------------------------------------------------------
            if builder == "bubble_puffy":
                eff_bt_b = max(bt, 4.4)
                cs_bub_base = SmoothVectorizer.cs_offset(cs_base, 1.0) or cs_base
                hole_circles = []
                for lyr in layers:
                    if lyr.get("hidden") or str(lyr.get("type", "")) != "loop":
                        continue
                    od = max(6.0, min(20.0, float(lyr.get("od", 10.4))))
                    id_ = max(2.0, min(od - 2.4, float(lyr.get("id_mm", 4.8))))
                    lx_l, ly_l = float(lyr.get("x", 0.0)), float(lyr.get("y", 0.0))
                    # Find closest point on any EDGE segment of cs_bub_base (never snaps to diagonal corner!)
                    near_pt = (cx_b, cy_b)
                    best_d2 = 1e18
                    for poly in cs_bub_base.to_polygons():
                        np_len = len(poly)
                        for idx_p in range(np_len):
                            ax, ay = float(poly[idx_p][0]), float(poly[idx_p][1])
                            bx, by = float(poly[(idx_p + 1) % np_len][0]), float(poly[(idx_p + 1) % np_len][1])
                            abx, aby = bx - ax, by - ay
                            ab2 = abx * abx + aby * aby
                            t_p = max(0.0, min(1.0, ((lx_l - ax) * abx + (ly_l - ay) * aby) / ab2)) if ab2 > 1e-9 else 0.0
                            qx, qy = ax + t_p * abx, ay + t_p * aby
                            d2 = (qx - lx_l) ** 2 + (qy - ly_l) ** 2
                            if d2 < best_d2:
                                best_d2 = d2; near_pt = (qx, qy)
                    ang = math.atan2(ly_l - near_pt[1], lx_l - near_pt[0])
                    nx_v, ny_v = -math.sin(ang) * (od * 0.36), math.cos(ang) * (od * 0.36)
                    ux_v, uy_v = math.cos(ang) * 2.5, math.sin(ang) * 2.5
                    neck = [
                        (near_pt[0] - ux_v + nx_v, near_pt[1] - uy_v + ny_v),
                        (lx_l + nx_v, ly_l + ny_v), (lx_l - nx_v, ly_l - ny_v),
                        (near_pt[0] - ux_v - nx_v, near_pt[1] - uy_v - ny_v),
                    ]
                    if SmoothVectorizer._signed_area(neck) < 0.0:
                        neck.reverse()
                    cs_bub_base = cs_bub_base + m3d.CrossSection([SmoothVectorizer.circle_poly(lx_l, ly_l, od * 0.5, od * 0.5, 32)]) + m3d.CrossSection([neck])
                    hole_circles.append((lx_l, ly_l, id_ * 0.5))

                raw_b_polys = cs_bub_base.to_polygons()
                max_rad = max(span_x, span_y, 80.0) * 1.15 + 35.0
                b_polys = [
                    pl for pl in raw_b_polys
                    if len(pl) >= 3
                    and abs(SmoothVectorizer._signed_area(pl)) >= 1.0
                    and all(math.isfinite(pt[0]) and math.isfinite(pt[1]) and abs(pt[0] - cx_b) <= max_rad and abs(pt[1] - cy_b) <= max_rad for pt in pl)
                ]
                if not b_polys:
                    b_polys = [base_poly]
                all_xy = [pt for pl in b_polys for pt in pl]
                gx0 = min(pt[0] for pt in all_xy) - 2.0
                gy0 = min(pt[1] for pt in all_xy) - 2.0
                gx1 = max(pt[0] for pt in all_xy) + 2.0
                gy1 = max(pt[1] for pt in all_xy) + 2.0
                step = max(0.28, min(0.40, max(gx1 - gx0, gy1 - gy0) / 260.0))
                gw = max(16, int(math.ceil((gx1 - gx0) / step)))
                gh = max(16, int(math.ceil((gy1 - gy0) / step)))
                xs_c = gx0 + (np.arange(gw, dtype=np.float32) + 0.5) * step
                ys_c = gy0 + (np.arange(gh, dtype=np.float32) + 0.5) * step

                base_mask = _rasterize_polys_even_odd(b_polys, xs_c, ys_c)
                for hx_c, hy_c, hr_c in hole_circles:
                    base_mask &= (((xs_c[None, :] - hx_c) ** 2 + (ys_c[:, None] - hy_c) ** 2) >= (hr_c * hr_c))

                md_base = _build_puffy_meshdata(
                    base_mask, gx0, gy0, step,
                    z_bot=0.0, z_base_height=eff_bt_b * 0.54, dome_height=eff_bt_b * 0.46,
                    dome_radius=min(3.2, max(2.0, eff_bt_b * 0.65))
                )
                parts_bub = [{"name": "Bubble_Puffy_Base", "mesh": md_base, "hex": b_col, "color_idx": 0}]
                pal_bub = [b_col]

                art_by_col: Dict[str, List[Tuple[Any, float]]] = collections.defaultdict(list)
                for lyr, cs_t, hx_u in art_items:
                    zh_l = max(2.2, min(5.0, float(lyr.get("z_h", 2.8))))
                    art_by_col[hx_u].append((cs_t, zh_l))
                for hx_u, items_c in art_by_col.items():
                    cs_u = items_c[0][0]
                    for cs_nxt, _ in items_c[1:]:
                        cs_u = cs_u + cs_nxt
                    max_zh = max(zh_l for _, zh_l in items_c)
                    a_polys = [
                        pl for pl in cs_u.to_polygons()
                        if len(pl) >= 3
                        and abs(SmoothVectorizer._signed_area(pl)) >= 0.25
                        and all(math.isfinite(pt[0]) and math.isfinite(pt[1]) and (gx0 - 2.0) <= pt[0] <= (gx1 + 2.0) and (gy0 - 2.0) <= pt[1] <= (gy1 + 2.0) for pt in pl)
                    ]
                    if not a_polys:
                        continue
                    t_mask = _rasterize_polys_even_odd(a_polys, xs_c, ys_c)
                    if not np.any(t_mask):
                        continue
                    dt_t = _distance_transform_2d(t_mask, step)
                    max_d = float(dt_t.max()) if dt_t.size else 1.8
                    md_art = _build_puffy_meshdata(
                        t_mask, gx0, gy0, step,
                        z_bot=eff_bt_b - 0.45, z_base_height=0.55, dome_height=max_zh,
                        dome_radius=max(1.2, min(3.4, max_d * 0.94)),
                        drop_isolated=True,
                    )
                    if len(md_art.tris) == 0:
                        continue
                    cidx = pal_bub.index(hx_u) if hx_u in pal_bub else (pal_bub.append(hx_u) or len(pal_bub) - 1)
                    parts_bub.append({"name": f"Bubble_Art_{hx_u.lstrip('#')}", "mesh": md_art, "hex": hx_u, "color_idx": cidx})
                return parts_bub, pal_bub

            # -----------------------------------------------------------------
            # STANDARD & ENHANCED BUILDERS: plaque | bubble_puffy | standup_3d | flexi_pip | rubber_stamp
            # -----------------------------------------------------------------
            eff_bt = max(bt, 12.0) if builder == "standup_3d" else (3.2 if builder == "rubber_stamp" else bt)
            bevel_mm = max(0.0, min(1.5, float(base.get("bevel_mm", 0.0))))

            mf_base = cs_base.extrude(eff_bt)
            if bevel_mm > 0.05 and builder in ("plaque", "standup_3d", "flexi_pip") and eff_bt >= 1.8:
                b_d = min(bevel_mm, eff_bt * 0.35)
                cs_b1 = SmoothVectorizer.cs_offset(cs_base, -b_d * 0.5)
                cs_b2 = SmoothVectorizer.cs_offset(cs_base, -b_d)
                if cs_b1 is not None and not cs_b1.is_empty() and cs_b2 is not None and not cs_b2.is_empty():
                    core_h = max(0.4, eff_bt - b_d)
                    mf_base = (
                        cs_base.extrude(core_h)
                        + cs_b1.extrude(b_d * 0.55).translate((0.0, 0.0, core_h - 0.05))
                        + cs_b2.extrude(b_d * 0.50).translate((0.0, 0.0, eff_bt - b_d * 0.50))
                    )

            # Stand-Up 3D flat integrated base foot
            if builder == "standup_3d":
                foot_poly = SmoothVectorizer.rounded_rect_poly(span_x * 0.96, 5.2, 1.6)
                mf_foot = m3d.CrossSection([foot_poly]).extrude(eff_bt).translate((cx_b, min_y_b + 1.4, 0.0))
                mf_base = mf_base + mf_foot

            # Rubber/TPU Stamp ergonomic handle on back (z=0..14, stamp face up at z=14+eff_bt)
            stamp_z_off = 0.0
            if builder == "rubber_stamp":
                # Print stamp face-up so rubber detail is crisp; handle sits nicely as a separate snap-in piece or flat grip rib
                # Even better: keep base at z=0..3.2, mirrored stamp relief at z=3.2..5.4, and place ergonomic handle side-by-side!
                pass

            # Optional raised drip/decorative border rim (for coasters & plaques)
            if rim_on and not is_fd and builder == "plaque":
                cs_in = SmoothVectorizer.cs_offset(cs_base, -2.6)
                if cs_in is not None and not cs_in.is_empty():
                    mf_rim = (cs_base - cs_in).extrude(rim_h + 0.1).translate((0.0, 0.0, eff_bt - 0.1))
                    mf_base = mf_base + mf_rim

            # Optional Bookmark Page Clip U-slot cut directly through plaque
            if accessory == "bookmark_clip" and builder == "plaque":
                clip_w = min(span_x * 0.48, 22.0)
                clip_h = min(span_y * 0.55, 42.0)
                cs_co = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(clip_w, clip_h, 3.0)])
                cs_ci = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(max(4.0, clip_w - 3.6), max(6.0, clip_h - 3.6), 1.6)])
                cs_u = (cs_co - cs_ci) - m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(clip_w + 4.0, 8.0, 0.5)]).translate((0.0, clip_h * 0.5))
                mf_base = mf_base - cs_u.extrude(eff_bt + 2.0).translate((cx_b, min_y_b + clip_h * 0.5 + 8.0, -1.0))

            # Optional Cake Topper pointed stakes fused deeply inside ANY base silhouette (Cloud/Heart/Circle/Wreath/Freeform!)
            if accessory == "cake_stake":
                st_h, st_w = 52.0, 5.4
                xs_st = [cx_b - span_x * 0.20, cx_b + span_x * 0.20] if span_x >= 72.0 else [cx_b]
                stake_top_y = (min_y_b + 8.0) if b_shape in ("wreath_circle", "wreath_hex") else cy_b
                for sx in xs_st:
                    stake_poly = [
                        (sx - st_w * 0.5, stake_top_y),
                        (sx + st_w * 0.5, stake_top_y),
                        (sx + st_w * 0.38, min_y_b - st_h + 9.0),
                        (sx, min_y_b - st_h),
                        (sx - st_w * 0.38, min_y_b - st_h + 9.0),
                    ]
                    mf_base = mf_base + m3d.CrossSection([stake_poly]).extrude(min(eff_bt, 3.0))

            color_mfs: Dict[str, List[Any]] = collections.defaultdict(list)
            flush_cutters: List[Any] = []
            extra_parts: List[Tuple[str, Any, str]] = []

            if builder == "rubber_stamp":
                hw_s = min(span_x * 0.55, 34.0)
                hh_s = min(span_y * 0.45, 18.0)
                mf_hdl = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(hw_s, hh_s, 4.0)]).extrude(14.0).translate((span_x * 0.5 + hw_s * 0.5 + 14.0, 0.0, 0.0))
                extra_parts.append(("Stamp_Grip_Handle", mf_hdl, b_col))

            for lyr in layers:
                if lyr.get("hidden"):
                    continue
                ltype = str(lyr.get("type", "text"))
                lx, ly = float(lyr.get("x", 0.0)), float(lyr.get("y", 0.0))

                if ltype == "loop":
                    od = max(6.0, min(20.0, float(lyr.get("od", 10.4))))
                    id_ = max(2.0, min(od - 2.4, float(lyr.get("id_mm", 4.8))))
                    px_l = -lx if is_mirror else lx
                    near_pt = (cx_b, cy_b)
                    best_d2 = 1e18
                    for poly in cs_base.to_polygons():
                        np_len = len(poly)
                        for idx_p in range(np_len):
                            ax, ay = float(poly[idx_p][0]), float(poly[idx_p][1])
                            bx, by = float(poly[(idx_p + 1) % np_len][0]), float(poly[(idx_p + 1) % np_len][1])
                            abx, aby = bx - ax, by - ay
                            ab2 = abx * abx + aby * aby
                            t_p = max(0.0, min(1.0, ((px_l - ax) * abx + (ly - ay) * aby) / ab2)) if ab2 > 1e-9 else 0.0
                            qx, qy = ax + t_p * abx, ay + t_p * aby
                            d2 = (qx - px_l) ** 2 + (qy - ly) ** 2
                            if d2 < best_d2:
                                best_d2 = d2; near_pt = (qx, qy)
                    ang = math.atan2(ly - near_pt[1], px_l - near_pt[0])
                    nx_v, ny_v = -math.sin(ang) * (od * 0.36), math.cos(ang) * (od * 0.36)
                    ux_v, uy_v = math.cos(ang) * 2.0, math.sin(ang) * 2.0
                    neck = [
                        (near_pt[0] - ux_v + nx_v, near_pt[1] - uy_v + ny_v),
                        (px_l + nx_v, ly + ny_v), (px_l - nx_v, ly - ny_v),
                        (near_pt[0] - ux_v - nx_v, near_pt[1] - uy_v - ny_v),
                    ]
                    if SmoothVectorizer._signed_area(neck) < 0.0:
                        neck.reverse()
                    cs_lp = m3d.CrossSection([SmoothVectorizer.circle_poly(px_l, ly, od * 0.5, od * 0.5, 32)]) + m3d.CrossSection([neck])
                    cs_hl = m3d.CrossSection([SmoothVectorizer.circle_poly(px_l, ly, id_ * 0.5, id_ * 0.5, 28)])
                    mf_base = (mf_base + cs_lp.extrude(eff_bt)) - cs_hl.extrude(eff_bt + 2.0).translate((0.0, 0.0, -1.0))
                    continue

                if ltype == "hole":
                    diam_h = max(1.5, min(40.0, float(lyr.get("diam", 5.0))))
                    rim_od = max(0.0, min(50.0, float(lyr.get("rim_od", 0.0))))
                    through_h = bool(lyr.get("through", True))
                    dep_h = eff_bt + 2.0 if through_h else max(0.6, min(eff_bt - 0.4, float(lyr.get("depth", 2.0))))
                    px_h = -lx if is_mirror else lx
                    if rim_od > diam_h + 1.2:
                        cs_rim = m3d.CrossSection([SmoothVectorizer.circle_poly(px_h, ly, rim_od * 0.5, rim_od * 0.5, 36)])
                        mf_base = mf_base + cs_rim.extrude(eff_bt)
                    cs_hl = m3d.CrossSection([SmoothVectorizer.circle_poly(px_h, ly, diam_h * 0.5, diam_h * 0.5, 32)])
                    if through_h:
                        mf_base = mf_base - cs_hl.extrude(eff_bt + 2.0).translate((0.0, 0.0, -1.0))
                    else:
                        z_hs = (eff_bt - dep_h) if is_fd else -0.2
                        mf_base = mf_base - cs_hl.extrude(dep_h + 0.2).translate((0.0, 0.0, z_hs))
                    continue

                if ltype == "nfc":
                    preset = cls.NFC_PRESETS.get(str(lyr.get("preset", "nfc_25_recess")), cls.NFC_PRESETS["nfc_25_recess"])
                    diam_n = max(4.0, min(50.0, float(lyr.get("custom_diam", preset["diam"]))))
                    r_p = diam_n * 0.5
                    dep_raw = float(lyr.get("custom_depth", preset["depth"]))
                    dep = max(0.4, min(eff_bt - 0.6, dep_raw))
                    is_emb = bool(lyr.get("embedded", preset["embedded"]))
                    px_n = -lx if is_mirror else lx
                    cs_p = m3d.CrossSection([SmoothVectorizer.circle_poly(px_n, ly, r_p, r_p, 40)])
                    if is_emb:
                        z_start = max(0.8, (eff_bt - dep) * 0.5)
                        mf_base = mf_base - cs_p.extrude(dep).translate((0.0, 0.0, z_start))
                    else:
                        if is_fd:
                            mf_base = mf_base - cs_p.extrude(dep + 0.5).translate((0.0, 0.0, eff_bt - dep))
                        else:
                            mf_base = mf_base - cs_p.extrude(dep + 0.5).translate((0.0, 0.0, -0.5))
                        if preset.get("cap"):
                            cap_r = r_p - 0.18
                            mf_cap = m3d.CrossSection([SmoothVectorizer.circle_poly(0.0, 0.0, cap_r, cap_r, 36)]).extrude(max(0.6, dep - 0.05))
                            extra_parts.append(("NFC_SnapIn_Cap", mf_cap.translate((span_x * 0.5 + cap_r + 10.0, 0.0, 0.0)), b_col))
                    continue

            # Apply pre-collected content layers
            for lyr, cs_t, hx_u in art_items:
                zh = 2.2 if builder == "rubber_stamp" else max(0.4, min(6.0, float(lyr.get("z_h", 0.8))))
                lmode = str(lyr.get("mode", "flush" if is_fd else "raise"))
                if lmode == "cut":
                    cut_d = eff_bt + 2.0 if lyr.get("through", True) else min(eff_bt - 0.6, zh)
                    z_c = -1.0 if lyr.get("through", True) else (0.0 if is_fd else eff_bt - cut_d)
                    mf_base = mf_base - cs_t.extrude(cut_d).translate((0.0, 0.0, z_c))
                elif print_mode == "recessed" and builder == "plaque":
                    rec_d = min(eff_bt - 0.8, zh)
                    mf_base = mf_base - cs_t.extrude(rec_d + 0.2).translate((0.0, 0.0, eff_bt - rec_d))
                elif print_mode == "snap_fit" and builder == "plaque":
                    rec_d = min(eff_bt - 0.8, max(0.8, zh))
                    mf_base = mf_base - cs_t.extrude(rec_d + 0.2).translate((0.0, 0.0, eff_bt - rec_d))
                    cs_sf = SmoothVectorizer.cs_offset(cs_t, -0.18) or cs_t
                    color_mfs[hx_u].append(cs_sf.extrude(rec_d + 0.3).translate((0.0, -(span_y + 12.0), 0.0)))
                elif lmode == "flush" or is_fd:
                    inlay_h = min(eff_bt - 0.6, zh)
                    z_in = 0.0 if is_fd else (eff_bt - inlay_h)
                    mf_in = cs_t.extrude(inlay_h).translate((0.0, 0.0, z_in))
                    color_mfs[hx_u].append(mf_in)
                    flush_cutters.append(mf_in)
                else:
                    mf_r = cs_t.extrude(zh).translate((0.0, 0.0, eff_bt))
                    color_mfs[hx_u].append(mf_r)

            if flush_cutters:
                mf_base = mf_base - cls._union_mf(flush_cutters)

            # Flexi Articulated Print-in-Place Hinge Slicing (applies to mf_base + raised layers!)
            if builder == "flexi_pip":
                n_s = flexi_segs
                step_x = span_x / float(n_s)
                gap_w = 0.65
                pin_r = max(1.1, min(eff_bt * 0.32, 1.8))
                clr_r = pin_r + 0.42
                cut_slots = []
                hinge_pins = []
                for k in range(1, n_s):
                    sx = min_x_b + k * step_x
                    # Vertical articulation slot
                    slot = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(gap_w, span_y + 16.0, 0.1)]).extrude(eff_bt + 10.0).translate((sx, cy_b, -1.0))
                    # Socket bore for horizontal pin
                    bore = m3d.Manifold.cylinder(span_y * 0.56, clr_r, clr_r, 24).rotate((90.0, 0.0, 0.0)).translate((sx, cy_b + span_y * 0.28, eff_bt * 0.5))
                    cut_slots.append(slot + bore)
                    # Interlocking pin anchored to right segment via thin bridge
                    pin = m3d.Manifold.cylinder(span_y * 0.52, pin_r, pin_r, 24).rotate((90.0, 0.0, 0.0)).translate((sx, cy_b + span_y * 0.26, eff_bt * 0.5))
                    bridge = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(gap_w * 2.2, span_y * 0.22, 0.2)]).extrude(pin_r * 1.4).translate((sx + gap_w * 0.7, cy_b, eff_bt * 0.5 - pin_r * 0.7))
                    hinge_pins.append(pin + bridge)
                if cut_slots:
                    mf_cut_flex = cls._union_mf(cut_slots)
                    mf_base = (mf_base - mf_cut_flex) + cls._union_mf(hinge_pins)
                    for hx_u in list(color_mfs.keys()):
                        color_mfs[hx_u] = [m - mf_cut_flex for m in color_mfs[hx_u]]

            # Side-by-Side 3D Accessories
            if accessory == "stand" and builder == "plaque":
                sw_s, sd_s, sh_s = min(span_x * 0.78, 86.0), 38.0, 12.0
                slot_w = eff_bt + 0.30
                mf_st = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(sw_s, sd_s, 4.0)]).extrude(sh_s)
                mf_slot = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(sw_s + 2.0, slot_w, 0.2)]).extrude(sh_s - 2.2).translate((0.0, 0.0, 2.4))
                mf_st = (mf_st - mf_slot).translate((0.0, -(span_y * 0.5 + sd_s * 0.5 + 12.0), 0.0))
                extra_parts.append(("Display_Stand_Foot", mf_st, b_col))
            elif accessory == "card_cradle" and builder == "plaque":
                cw, cd, ch = max(span_x, 96.0), 32.0, 26.0
                mf_cr = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(cw, cd, 3.0)]).extrude(ch)
                mf_in = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(cw - 6.0, cd - 7.0, 1.5)]).extrude(ch).translate((0.0, 0.0, 3.0))
                mf_front = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(cw - 18.0, 10.0, 1.0)]).extrude(ch).translate((0.0, -cd * 0.5, 8.0))
                mf_cr = (mf_cr - mf_in - mf_front).translate((0.0, -(span_y * 0.5 + cd * 0.5 + 12.0), 0.0))
                extra_parts.append(("Business_Card_Cradle", mf_cr, b_col))
            elif accessory == "coaster_stacker" and builder == "plaque":
                sh_h = 26.0
                cs_so = SmoothVectorizer.cs_offset(cs_base, 3.6) or cs_base
                cs_si = SmoothVectorizer.cs_offset(cs_base, 0.8) or cs_base
                mf_st = cs_so.extrude(sh_h) - cs_si.extrude(sh_h).translate((0.0, 0.0, 2.8))
                notch = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(min(span_x * 0.34, 30.0), span_y * 0.6, 4.0)]).extrude(sh_h).translate((0.0, -span_y * 0.45, 5.0))
                mf_st = (mf_st - notch).translate((span_x + 16.0, 0.0, 0.0))
                extra_parts.append(("Coaster_Stacker_Holder", mf_st, b_col))

            parts: List[Dict[str, Any]] = []
            pal: List[str] = [b_col]
            parts.append({"name": f"Base_{builder}", "mesh": MeshData.from_manifold(mf_base), "hex": b_col, "color_idx": 0})
            for ename, emf, ehx in extra_parts:
                parts.append({"name": ename, "mesh": MeshData.from_manifold(emf), "hex": ehx, "color_idx": 0})
            for hx_u, mlist in color_mfs.items():
                if not mlist:
                    continue
                mf_col = cls._union_mf(mlist)
                cidx = pal.index(hx_u) if hx_u in pal else (pal.append(hx_u) or len(pal) - 1)
                parts.append({"name": f"Layer_{hx_u.lstrip('#')}", "mesh": MeshData.from_manifold(mf_col), "hex": hx_u, "color_idx": cidx})
            return parts, pal

        # Pure-NumPy Watertight Fallback (used ONLY in VM CLI self-tests when manifold3d is absent)
        eff_bt = max(bt, 12.0) if builder == "standup_3d" else (box_depth if builder in ("lightbox", "box_case") else bt)
        parts = [{"name": f"Base_{builder}", "mesh": MeshData.extrude_poly_fan(base_poly, 0.0, eff_bt), "hex": b_col, "color_idx": 0}]
        pal = [b_col]
        if builder in ("cookie_cutter", "paper_embosser", "lightbox", "box_case"):
            shifted = [(p[0] + bw + 14.0, p[1]) for p in base_poly]
            parts.append({"name": f"Companion_{builder}", "mesh": MeshData.extrude_poly_fan(shifted, 0.0, 2.8), "hex": b_col, "color_idx": 0})
        for lyr in layers:
            if lyr.get("hidden") or lyr.get("type") in ("loop", "nfc", "hole"):
                continue
            _, fb = cls._build_layer_cs(lyr, image_cache, mono_relief=(builder in ("paper_embosser", "cookie_cutter", "rubber_stamp")))
            if fb is None:
                continue
            lx, ly = float(lyr.get("x", 0.0)), float(lyr.get("y", 0.0))
            zh = max(0.4, float(lyr.get("z_h", 0.8)))
            kind = fb[0]
            if kind == "poly":
                hx = str(fb[2]).upper()
                cidx = pal.index(hx) if hx in pal else (pal.append(hx) or len(pal) - 1)
                md = MeshData.extrude_poly_fan(SmoothVectorizer.transform_polys([fb[1]], lx, ly, float(lyr.get("rot", 0.0)))[0], eff_bt, eff_bt + zh)
                parts.append({"name": f"Layer_{lyr.get('id','s')}", "mesh": md, "hex": hx, "color_idx": cidx})
            elif kind == "mask":
                mask, px, hx = fb[1], fb[2], str(fb[3]).upper()
                mh, mw = mask.shape
                cidx = pal.index(hx) if hx in pal else (pal.append(hx) or len(pal) - 1)
                md = MeshData.extrude_mask(mask, eff_bt, eff_bt + zh, px, ox=lx - mw * px * 0.5, oy=ly - mh * px * 0.5)
                parts.append({"name": f"Layer_{lyr.get('id','m')}", "mesh": md, "hex": hx, "color_idx": cidx})
            elif kind == "lmap":
                lmap, ipal, px = fb[1], fb[2], fb[3]
                mh, mw = lmap.shape
                for ci, hx in enumerate(ipal):
                    cm = lmap == ci
                    if not np.any(cm):
                        continue
                    hxu = str(hx).upper()
                    cidx = pal.index(hxu) if hxu in pal else (pal.append(hxu) or len(pal) - 1)
                    md = MeshData.extrude_mask(cm, eff_bt, eff_bt + zh, px, ox=lx - mw * px * 0.5, oy=ly - mh * px * 0.5)
                    parts.append({"name": f"Img_{ci}", "mesh": md, "hex": hxu, "color_idx": cidx})
        return parts, pal

    @classmethod
    def build_batch_3mf(
        cls,
        scene: Dict[str, Any],
        rows: Sequence[Any],
        image_cache: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
        bed_w: float = 250.0,
        bed_h: float = 210.0,
        spacing: float = 8.0,
        force_raised: bool = True,
    ) -> Tuple[bytes, int, int, int]:
        clean_rows: List[Dict[str, Any]] = []
        for r in (rows or []):
            if isinstance(r, dict):
                nm = str(r.get("name", "")).strip()
                qr = str(r.get("qr", "")).strip()
                if nm or qr:
                    clean_rows.append({"name": nm, "qr": qr, "mask_b64": r.get("mask_b64"), "mask_w": r.get("mask_w"), "mask_h": r.get("mask_h"), "char_masks": r.get("char_masks")})
            elif isinstance(r, (list, tuple)) and len(r) >= 2:
                nm, qr = str(r[0]).strip(), str(r[1]).strip()
                if nm or qr:
                    clean_rows.append({"name": nm, "qr": qr})
            else:
                s = str(r).strip()
                if s:
                    a, b = (s.split("|", 1) if "|" in s else (s, ""))
                    clean_rows.append({"name": a.strip(), "qr": b.strip()})
            if len(clean_rows) >= 30:
                break
        if not clean_rows:
            clean_rows = [{"name": "ORCA", "qr": ""}]

        built_items: List[Tuple[str, List[Dict[str, Any]], Tuple[float, float, float, float]]] = []
        for idx, row_d in enumerate(clean_rows):
            nm, qrt = row_d["name"], row_d["qr"]
            sc_i = json.loads(json.dumps(scene))
            if force_raised:
                b_i = sc_i.get("base", {}) or {}
                if str(b_i.get("print_mode", "raised")).lower() == "face_down":
                    b_i["print_mode"] = "raised"
                    sc_i["base"] = b_i
                    for lyr in sc_i.get("layers", []):
                        if str(lyr.get("mode", "")) == "flush":
                            lyr["mode"] = "raise"
            replaced_txt = False
            replaced_qr = False
            for lyr in sc_i.get("layers", []):
                if lyr.get("hidden"):
                    continue
                if lyr.get("type") == "text" and not replaced_txt and nm:
                    lyr["text"] = nm
                    if row_d.get("mask_b64") and row_d.get("mask_w") and row_d.get("mask_h") and not lyr.get("font_id"):
                        lyr["mask_b64"] = row_d["mask_b64"]
                        lyr["mask_w"] = int(row_d["mask_w"])
                        lyr["mask_h"] = int(row_d["mask_h"])
                    else:
                        lyr.pop("mask_b64", None)
                        lyr.pop("mask_w", None)
                        lyr.pop("mask_h", None)
                    if row_d.get("char_masks"):
                        lyr["char_masks"] = row_d["char_masks"]
                    replaced_txt = True
                elif lyr.get("type") == "qr" and not replaced_qr and qrt:
                    lyr["qr_text"] = qrt
                    replaced_qr = True
            iparts, _ = cls.build_scene(sc_i, image_cache, font_cache=font_cache)
            xs_all, ys_all = [], []
            for p in iparts:
                if len(p["mesh"].verts) > 0:
                    xs_all.extend([float(p["mesh"].verts[:, 0].min()), float(p["mesh"].verts[:, 0].max())])
                    ys_all.extend([float(p["mesh"].verts[:, 1].min()), float(p["mesh"].verts[:, 1].max())])
            bnds = (min(xs_all), min(ys_all), max(xs_all), max(ys_all)) if xs_all else (-40.0, -20.0, 40.0, 20.0)
            label = nm or f"Item_{idx + 1}"
            built_items.append((label, iparts, bnds))

        # Safe usable bed with 10 mm margin on all sides so pieces never touch/cross bed edges
        margin = 10.0
        use_w = max(60.0, bed_w - 2.0 * margin)
        use_h = max(60.0, bed_h - 2.0 * margin)
        offsets: Dict[int, Tuple[float, float]] = {}
        if _rp_new_packer is not None:
            packer = _rp_new_packer(rotation=False)
            for idx, (_, _, (x0, y0, x1, y1)) in enumerate(built_items):
                packer.add_rect(max(4.0, (x1 - x0) + spacing), max(4.0, (y1 - y0) + spacing), rid=idx)
            n_bins = max(4, len(built_items))
            for _ in range(n_bins):
                packer.add_bin(use_w, use_h)
            packer.pack()
            for b_idx, abin in enumerate(packer):
                bin_ox = b_idx * (bed_w + 20.0)
                for rect in abin:
                    idx = int(rect.rid)
                    x0, y0, _, _ = built_items[idx][2]
                    offsets[idx] = (bin_ox + margin + rect.x - x0 + spacing * 0.5, margin + rect.y - y0 + spacing * 0.5)

        if len(offsets) < len(built_items):
            cur_x, cur_y, row_h, plate_idx = 0.0, 0.0, 0.0, 0
            for idx, (_, _, (x0, y0, x1, y1)) in enumerate(built_items):
                if idx in offsets:
                    continue
                iw, ih = max(4.0, x1 - x0) + spacing, max(4.0, y1 - y0) + spacing
                if cur_x + iw > use_w and cur_x > 0.0:
                    cur_x = 0.0
                    cur_y += row_h
                    row_h = 0.0
                if cur_y + ih > use_h and cur_y > 0.0:
                    plate_idx += 1
                    cur_x, cur_y, row_h = 0.0, 0.0, 0.0
                bin_ox = plate_idx * (bed_w + 20.0)
                offsets[idx] = (bin_ox + margin + cur_x - x0, margin + cur_y - y0)
                cur_x += iw
                row_h = max(row_h, ih)

        groups: List[Tuple[str, List[Dict[str, Any]], float, float]] = []
        all_pal: List[str] = []
        tot_parts = 0
        tot_tris = 0
        tot_oe = 0
        for idx, (label, iparts, (x0, y0, x1, y1)) in enumerate(built_items):
            dx, dy = offsets.get(idx, (margin - x0, margin - y0))
            cx_i = 0.5 * (x0 + x1)
            cy_i = 0.5 * (y0 + y1)
            g_parts: List[Dict[str, Any]] = []
            for p in iparts:
                if len(p["mesh"].tris) == 0:
                    continue
                hx = str(p.get("hex", "#FFFFFF")).upper()
                cidx = all_pal.index(hx) if hx in all_pal else (all_pal.append(hx) or len(all_pal) - 1)
                nv = p["mesh"].verts.copy()
                nv[:, 0] -= cx_i
                nv[:, 1] -= cy_i
                md = MeshData(nv, p["mesh"].tris)
                tot_parts += 1
                tot_tris += len(md.tris)
                tot_oe += md.count_open_edges()
                g_parts.append({"name": p["name"], "mesh": md, "hex": hx, "color_idx": cidx})
            if g_parts:
                groups.append((f"{idx + 1}_{label}", g_parts, dx + cx_i, dy + cy_i))

        raw = cls.export_batch_3mf_bytes(groups, all_pal, title=str(scene.get("title", "batch_v35")))
        return raw, tot_parts, tot_tris, tot_oe

    @staticmethod
    def export_batch_3mf_bytes(
        groups: Sequence[Tuple[str, List[Dict[str, Any]], float, float]],
        palette_hex: Sequence[str],
        title: str = "batch_v35",
    ) -> bytes:
        """Export each batch item as its OWN independent multicolor assembly on the build plate."""
        clean_title = re.sub(r"[<>&\"']", "", str(title or "batch_v35"))[:64] or "batch_v35"
        clean_pal: List[str] = []
        for hx in (palette_hex or ["#FFFFFF"]):
            h = re.sub(r"[^0-9A-Fa-f]", "", str(hx or "FFFFFF"))[:6].upper().ljust(6, "0")
            clean_pal.append(f"#{h}")
        if not clean_pal:
            clean_pal = ["#FFFFFF"]

        xml = [
            '<?xml version="1.0" encoding="UTF-8"?>',
            '<model unit="millimeter" xml:lang="en-US" requiredextensions="m" '
            'xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02" '
            'xmlns:m="http://schemas.microsoft.com/3dmanufacturing/material/2015/02">',
            f'  <metadata name="Title">{clean_title}</metadata>',
            f'  <metadata name="Application">{PLUGIN_NAME} v{PLUGIN_VERSION} by {PLUGIN_AUTHOR}</metadata>',
            '  <resources>',
            '    <m:colorgroup id="1">',
        ]
        for h in clean_pal:
            xml.append(f'      <m:color color="{h}FF"/>')
        xml.append('    </m:colorgroup>')

        next_oid = 2
        asm_entries: List[Tuple[int, str, float, float, List[Tuple[int, str, int]]]] = []
        for g_name, g_parts, tx, ty in groups:
            g_clean = re.sub(r"[<>&\"']", "", str(g_name))[:48] or "Item"
            part_metas: List[Tuple[int, str, int]] = []
            for p in g_parts:
                oid = next_oid
                next_oid += 1
                cidx = max(0, min(len(clean_pal) - 1, int(p.get("color_idx", 0))))
                nm = re.sub(r"[<>&\"']", "", str(p.get("name", f"Part_{oid}")))[:64] or f"Part_{oid}"
                part_metas.append((oid, nm, cidx + 1))
                verts = p["mesh"].verts
                tris = p["mesh"].tris
                xml.append(f'    <object id="{oid}" name="{nm}" type="model" pid="1" pindex="{cidx}"><mesh><vertices>')
                for x, y, z in verts.tolist():
                    xml.append(f'      <vertex x="{x:.4f}" y="{y:.4f}" z="{z:.4f}"/>')
                xml.append('    </vertices><triangles>')
                for a, b, c in tris.tolist():
                    xml.append(f'      <triangle v1="{a}" v2="{b}" v3="{c}" pid="1" p1="{cidx}"/>')
                xml.append('    </triangles></mesh></object>')
            if part_metas:
                asm_id = next_oid
                next_oid += 1
                xml.append(f'    <object id="{asm_id}" name="{g_clean}" type="model"><components>')
                for oid, _, _ in part_metas:
                    xml.append(f'      <component objectid="{oid}" transform="1 0 0 0 1 0 0 0 1 0 0 0"/>')
                xml.append('    </components></object>')
                asm_entries.append((asm_id, g_clean, float(tx), float(ty), part_metas))

        xml.append('  </resources><build>')
        for asm_id, _, tx, ty, _ in asm_entries:
            xml.append(f'    <item objectid="{asm_id}" transform="1 0 0 0 1 0 0 0 1 {tx:.4f} {ty:.4f} 0"/>')
        xml.append('  </build></model>')

        settings_lines = ['<?xml version="1.0" encoding="UTF-8"?>', '<config>']
        for asm_id, g_clean, _, _, part_metas in asm_entries:
            settings_lines.append(f'  <object id="{asm_id}">')
            settings_lines.append(f'    <metadata key="name" value="{g_clean}"/>')
            settings_lines.append('    <metadata key="extruder" value="1"/>')
            for oid, nm, ext_id in part_metas:
                settings_lines.append(f'    <part id="{oid}" subtype="normal_part">')
                settings_lines.append(f'      <metadata key="name" value="{nm}"/>')
                settings_lines.append(f'      <metadata key="extruder" value="{ext_id}"/>')
                settings_lines.append('    </part>')
            settings_lines.append('  </object>')
        settings_lines.append('</config>')

        ct = ('<?xml version="1.0" encoding="UTF-8"?>'
              '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
              '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
              '<Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/>'
              '<Default Extension="config" ContentType="text/xml"/>'
              '</Types>')
        rels = ('<?xml version="1.0" encoding="UTF-8"?>'
                '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                '<Relationship Target="/3D/3dmodel.model" Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/>'
                '</Relationships>')
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("[Content_Types].xml", ct)
            zf.writestr("_rels/.rels", rels)
            zf.writestr("3D/3dmodel.model", "\n".join(xml))
            zf.writestr("Metadata/model_settings.config", "\n".join(settings_lines))
        return buf.getvalue()

    @staticmethod
    def export_3mf_bytes(parts: Sequence[Dict[str, Any]], palette_hex: Sequence[str], title: str = "customizer_v3") -> bytes:
        valid = [p for p in parts if len(p["mesh"].tris) > 0]
        clean_title = re.sub(r'[<>&"\']', "", str(title or "customizer_v3"))[:64] or "customizer_v3"
        clean_pal: List[str] = []
        for hx in (palette_hex or ["#FFFFFF"]):
            h = re.sub(r"[^0-9A-Fa-f]", "", str(hx or "FFFFFF"))[:6].upper().ljust(6, "0")
            clean_pal.append(f"#{h}")
        if not clean_pal:
            clean_pal = ["#FFFFFF"]

        xml = [
            '<?xml version="1.0" encoding="UTF-8"?>',
            '<model unit="millimeter" xml:lang="en-US" requiredextensions="m" '
            'xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02" '
            'xmlns:m="http://schemas.microsoft.com/3dmanufacturing/material/2015/02">',
            f'  <metadata name="Title">{clean_title}</metadata>',
            f'  <metadata name="Application">{PLUGIN_NAME} v{PLUGIN_VERSION} by {PLUGIN_AUTHOR}</metadata>',
            '  <resources>',
            '    <m:colorgroup id="1">',
        ]
        for h in clean_pal:
            xml.append(f'      <m:color color="{h}FF"/>')
        xml.append('    </m:colorgroup>')

        comp_meta: List[Tuple[int, str, int]] = []
        for idx, p in enumerate(valid):
            oid = idx + 2
            cidx = max(0, min(len(clean_pal) - 1, int(p.get("color_idx", 0))))
            nm = re.sub(r'[<>&"\']', "", str(p.get("name", f"Part_{idx + 1}")))[:64] or f"Part_{idx + 1}"
            comp_meta.append((oid, nm, cidx + 1))
            verts = p["mesh"].verts
            tris = p["mesh"].tris
            xml.append(f'    <object id="{oid}" name="{nm}" type="model" pid="1" pindex="{cidx}"><mesh><vertices>')
            for x, y, z in verts.tolist():
                xml.append(f'      <vertex x="{x:.4f}" y="{y:.4f}" z="{z:.4f}"/>')
            xml.append('    </vertices><triangles>')
            for a, b, c in tris.tolist():
                xml.append(f'      <triangle v1="{a}" v2="{b}" v3="{c}" pid="1" p1="{cidx}"/>')
            xml.append('    </triangles></mesh></object>')

        asm_id = len(valid) + 10
        if comp_meta:
            xml.append(f'    <object id="{asm_id}" name="{clean_title}" type="model"><components>')
            for oid, _, _ in comp_meta:
                xml.append(f'      <component objectid="{oid}" transform="1 0 0 0 1 0 0 0 1 0 0 0"/>')
            xml.append('    </components></object>')
        xml.append('  </resources><build>')
        if comp_meta:
            xml.append(f'    <item objectid="{asm_id}"/>')
        xml.append('  </build></model>')

        settings_lines = [
            '<?xml version="1.0" encoding="UTF-8"?>',
            '<config>',
            f'  <object id="{asm_id}">',
            f'    <metadata key="name" value="{clean_title}"/>',
            '    <metadata key="extruder" value="1"/>',
        ]
        for oid, nm, ext_id in comp_meta:
            settings_lines.append(f'    <part id="{oid}" subtype="normal_part">')
            settings_lines.append(f'      <metadata key="name" value="{nm}"/>')
            settings_lines.append(f'      <metadata key="extruder" value="{ext_id}"/>')
            settings_lines.append('    </part>')
        settings_lines.append('  </object>')
        settings_lines.append('</config>')

        ct = ('<?xml version="1.0" encoding="UTF-8"?>'
              '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
              '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
              '<Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/>'
              '<Default Extension="config" ContentType="text/xml"/>'
              '</Types>')
        rels = ('<?xml version="1.0" encoding="UTF-8"?>'
                '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                '<Relationship Target="/3D/3dmodel.model" Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/>'
                '</Relationships>')
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("[Content_Types].xml", ct)
            zf.writestr("_rels/.rels", rels)
            zf.writestr("3D/3dmodel.model", "\n".join(xml))
            zf.writestr("Metadata/model_settings.config", "\n".join(settings_lines))
        return buf.getvalue()

    @staticmethod
    def export_stl_bytes(parts: Sequence[Dict[str, Any]]) -> bytes:
        tot = sum(len(p["mesh"].tris) for p in parts)
        out = bytearray(80 + 4 + tot * 50)
        hdr = f"{PLUGIN_NAME} v{PLUGIN_VERSION} by {PLUGIN_AUTHOR}".encode("ascii")[:80]
        out[:len(hdr)] = hdr
        struct.pack_into("<I", out, 80, tot)
        pos = 84
        for p in parts:
            v = p["mesh"].verts
            for a, b, c in p["mesh"].tris.tolist():
                v0, v1, v2 = v[a], v[b], v[c]
                ux, uy, uz = v1[0] - v0[0], v1[1] - v0[1], v1[2] - v0[2]
                vx, vy, vz = v2[0] - v0[0], v2[1] - v0[1], v2[2] - v0[2]
                nx, ny, nz = uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx
                nl = math.sqrt(nx * nx + ny * ny + nz * nz) or 1.0
                struct.pack_into(
                    "<12fH", out, pos,
                    nx / nl, ny / nl, nz / nl,
                    float(v0[0]), float(v0[1]), float(v0[2]),
                    float(v1[0]), float(v1[1]), float(v1[2]),
                    float(v2[0]), float(v2[1]), float(v2[2]), 0,
                )
                pos += 50
        return bytes(out)


# =============================================================================
# 6. Controller & OrcaSlicer Bridge
# =============================================================================
class CustomizerV3Controller:
    _dock_handle: Any = None
    _image_cache: Dict[str, Any] = {}
    _font_cache: Dict[str, bytes] = {}

    @classmethod
    def render_html(cls) -> str:
        lang = "en"
        if orca and hasattr(orca, "get_language"):
            try:
                lc = str(orca.get_language() or "en").lower()[:2]
                if lc in ("en", "pt", "es", "de", "fr", "zh", "ja"):
                    lang = lc
            except Exception:
                pass
        return PANEL_HTML.replace("__INIT_LANG__", lang)

    @classmethod
    def open_or_show_dock(cls, cap: Any) -> Any:
        if cls._dock_handle is not None:
            try:
                cls._dock_handle.show()
                return cls._dock_handle
            except Exception:
                cls._dock_handle = None
        ui = getattr(orca, "ui", None) if orca else None
        if ui is None or not hasattr(ui, "create_dock_panel"):
            return None

        def _on_msg(raw: Any) -> None:
            try:
                d = json.loads(raw) if isinstance(raw, str) else dict(raw or {})
            except Exception:
                return
            post_fn = (lambda m: cls._dock_handle.post(json.dumps(m))) if cls._dock_handle and hasattr(cls._dock_handle, "post") else (lambda _m: None)
            cls.handle_message(d, post_fn)

        def _on_close() -> None:
            cls._dock_handle = None

        cls._dock_handle = ui.create_dock_panel(
            html=cls.render_html(), title=f"🎨 {PLUGIN_NAME} v{PLUGIN_VERSION}",
            width=1020, height=700, on_message=_on_msg, on_close=_on_close, dock="right",
        )
        return cls._dock_handle

    @classmethod
    def close_dock(cls) -> None:
        if cls._dock_handle is not None:
            try:
                cls._dock_handle.close()
            except Exception:
                pass
            cls._dock_handle = None

    @classmethod
    def handle_message(cls, data: Dict[str, Any], post_fn: Any) -> Dict[str, Any]:
        act = str(data.get("action", "")).strip()
        try:
            if act == "render_qr":
                mat = QREncoder.encode(str(data.get("qr_text", "https://orcaslicer.com")))
                h, w = mat.shape
                rows_str = ["".join("1" if mat[r, c] else "0" for c in range(w)) for r in range(h)]
                resp = {"type": "qr_ready", "ok": True, "layer_id": data.get("layer_id"), "size": w, "rows": rows_str}
                post_fn(resp)
                return resp

            if act in ("upload_layer_img", "repreview_layer_img"):
                img_id = str(data.get("img_id", "img1"))
                if act == "upload_layer_img":
                    w, h = int(data.get("width", 0)), int(data.get("height", 0))
                    b64 = str(data.get("rgba_b64", ""))
                    if w > 0 and h > 0 and b64:
                        raw = base64.b64decode(b64)
                        cls._image_cache[img_id] = np.frombuffer(raw, dtype=np.uint8).reshape((h, w, 4)).copy()
                rgba = cls._image_cache.get(img_id)
                if rgba is None:
                    resp = {"type": "img_ready", "ok": False, "img_id": img_id}
                    post_fn(resp)
                    return resp
                h, w = rgba.shape[:2]
                lmap, pal = quantize_rgba_smooth(
                    rgba,
                    n_colors=int(data.get("img_colors", 4)),
                    remove_bg=bool(data.get("img_rembg", True)),
                    bg_tol=float(data.get("img_bgtol", 16.0)),
                )
                prev = np.zeros((h, w, 4), dtype=np.uint8)
                for ci, hx in enumerate(pal):
                    s = hx.lstrip("#")
                    rgb = (int(s[0:2], 16), int(s[2:4], 16), int(s[4:6], 16))
                    prev[lmap == ci] = [rgb[0], rgb[1], rgb[2], 255]
                step = max(1, max(h, w) // 110)
                ps = np.ascontiguousarray(prev[::step, ::step, :])
                ph, pw = ps.shape[:2]
                resp = {
                    "type": "img_ready", "ok": True, "img_id": img_id, "layer_id": data.get("layer_id"),
                    "pw": pw, "ph": ph, "palette": pal,
                    "prev_b64": base64.b64encode(ps.tobytes()).decode("ascii"),
                }
                post_fn(resp)
                return resp

            if act == "upload_font":
                fid = str(data.get("font_id", "font1"))
                fb64 = str(data.get("font_b64", ""))
                if not fb64:
                    err = {"type": "error", "ok": False, "message": "Empty font file."}
                    post_fn(err)
                    return err
                cls._font_cache[fid] = base64.b64decode(fb64)
                resp = {"type": "font_ready", "ok": True, "font_id": fid, "font_name": str(data.get("font_name", fid))}
                post_fn(resp)
                return resp

            if act == "preview_3d":
                t0 = time.perf_counter()
                scene = data.get("scene", {}) or {}
                parts, pal = CustomizerV3Engine.build_scene(scene, cls._image_cache, cls._font_cache)
                bundles = []
                min_b = [1e9, 1e9, 1e9]
                max_b = [-1e9, -1e9, -1e9]
                tot_tris = 0
                open_e = 0
                for p in parts:
                    tot_tris += len(p["mesh"].tris)
                    open_e += p["mesh"].count_open_edges()
                    bd = p["mesh"].to_preview_bundle(max_tris=900)
                    bd["name"] = p["name"]
                    bd["hex"] = p["hex"]
                    bundles.append(bd)
                    if len(p["mesh"].verts) > 0:
                        lo, hi = p["mesh"].bounds()
                        for k in range(3):
                            min_b[k] = min(min_b[k], float(lo[k]))
                            max_b[k] = max(max_b[k], float(hi[k]))
                if min_b[0] > max_b[0]:
                    min_b, max_b = [-40.0, -20.0, 0.0], [40.0, 20.0, 4.0]
                resp = {
                    "type": "preview_3d_ready", "ok": True,
                    "parts": bundles, "bounds": {"min": min_b, "max": max_b},
                    "total_tris": tot_tris, "open_edges": open_e,
                    "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
                }
                post_fn(resp)
                return resp

            if act == "batch_export":
                t0 = time.perf_counter()
                scene = data.get("scene", {}) or {}
                raw_rows = data.get("rows", []) or []
                bed_w = max(100.0, min(500.0, float(data.get("bed_w", 250.0))))
                bed_h = max(100.0, min(500.0, float(data.get("bed_h", 210.0))))
                spacing = max(2.0, min(30.0, float(data.get("spacing", 8.0))))
                force_raised = bool(data.get("force_raised", True))
                raw, pcnt, tot_tris, open_e = CustomizerV3Engine.build_batch_3mf(
                    scene, raw_rows, cls._image_cache, font_cache=cls._font_cache,
                    bed_w=bed_w, bed_h=bed_h, spacing=spacing, force_raised=force_raised,
                )
                slug = str(scene.get("title", "batch_v35")).strip().lower().replace(" ", "_") or "batch_v35"
                resp = {
                    "type": "export_ready", "ok": True,
                    "filename": f"orca_{slug}_batch_{min(30, max(1, len(raw_rows)))}.3mf",
                    "mime": "model/3mf",
                    "b64": base64.b64encode(raw).decode("ascii"),
                    "parts_count": pcnt, "total_tris": tot_tris, "open_edges": open_e,
                    "engine": ("manifold3d" if m3d is not None else "native"),
                    "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
                }
                post_fn(resp)
                return resp

            if act == "export":
                t0 = time.perf_counter()
                scene = data.get("scene", {}) or {}
                fmt = str(data.get("format", "3mf")).lower()
                parts, pal = CustomizerV3Engine.build_scene(scene, cls._image_cache, cls._font_cache)
                open_e = sum(p["mesh"].count_open_edges() for p in parts)
                tot_tris = sum(len(p["mesh"].tris) for p in parts)
                slug = str(scene.get("title", "customizer_v3")).strip().lower().replace(" ", "_") or "customizer_v3"
                raw = CustomizerV3Engine.export_stl_bytes(parts) if fmt == "stl" else CustomizerV3Engine.export_3mf_bytes(parts, pal, title=slug)
                resp = {
                    "type": "export_ready", "ok": True,
                    "filename": f"orca_{slug}.{fmt}",
                    "mime": "model/stl" if fmt == "stl" else "model/3mf",
                    "b64": base64.b64encode(raw).decode("ascii"),
                    "parts_count": len(parts), "total_tris": tot_tris, "open_edges": open_e,
                    "engine": ("manifold3d" if m3d is not None else "native"),
                    "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
                }
                post_fn(resp)
                return resp
        except Exception as exc:
            err = {"type": "error", "ok": False, "message": str(exc)}
            post_fn(err)
            return err
        return {"ok": False}



# =============================================================================
# 7. Canva-Style Visual Drag-and-Drop 3D Studio UI (Isolated Dark-Mode CSS)
# =============================================================================
PANEL_HTML = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Orca Customizer Studio v3.5.0</title>
<style>
:root{--cs-bg:#0b1120;--cs-card:#111827;--cs-card2:#162033;--cs-border:#1f2937;--cs-fg:#f1f5f9;--cs-muted:#94a3b8;--cs-pri:#0ea5e9;--cs-pri2:#38bdf8;--cs-amb:#f59e0b;}
*{box-sizing:border-box;margin:0;padding:0;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;}
html,body{color-scheme:dark;background:#0b1120 !important;color:#f1f5f9 !important;height:100%;overflow:hidden;font-size:12px;}
.app{position:fixed;inset:0;width:100%;max-width:1440px;margin:0 auto;height:100%;display:flex;flex-direction:column;background:#0b1120 !important;overflow:hidden;border-left:1px solid #1f2937;border-right:1px solid #1f2937;}
.recipes{display:flex;align-items:center;gap:6px;padding:4px 10px;background:#0d1526 !important;border-bottom:1px solid #1f2937;overflow-x:auto;flex-shrink:0;}
.rec-lbl{font-size:10px;font-weight:700;color:#64748b;text-transform:uppercase;letter-spacing:.4px;white-space:nowrap;}
.recbtn{background:#162033 !important;color:#e2e8f0 !important;border:1px solid #334155 !important;border-radius:99px;padding:3px 9px;font-size:10.5px;font-weight:600;cursor:pointer;white-space:nowrap;}
.recbtn:hover{border-color:#38bdf8 !important;background:#1e3a5f !important;color:#fff !important;}
.est-pill{font-size:10.5px;font-weight:700;color:#38bdf8;background:#0ea5e918;border:1px solid #0ea5e944;border-radius:99px;padding:4px 9px;white-space:nowrap;}
.topbar{display:flex;align-items:center;gap:8px;padding:7px 10px;background:#111827 !important;border-bottom:1px solid #1f2937;flex-wrap:wrap;}
.brand{font-weight:800;font-size:13.5px;color:#38bdf8;display:flex;align-items:center;gap:6px;margin-right:4px;}
.badge{font-size:10px;padding:2px 6px;border-radius:99px;background:#0ea5e922;color:#38bdf8;border:1px solid #0ea5e955;font-weight:700;}
.tbtn{background:#1e293b !important;color:#f1f5f9 !important;border:1px solid #334155 !important;border-radius:6px;padding:4px 9px;font-size:11px;font-weight:600;cursor:pointer;display:inline-flex;align-items:center;gap:4px;}
.tbtn:hover{border-color:#38bdf8 !important;background:#1e3a5f !important;}
.tbtn.active{background:#0284c7 !important;border-color:#38bdf8 !important;color:#fff !important;}
.tbtn.pri{background:#0284c7 !important;border-color:#38bdf8 !important;color:#fff !important;padding:6px 14px;font-size:12px;font-weight:700;}
.tbtn.pri:hover{background:#0369a1 !important;}
.tbtn.danger{border-color:#7f1d1d !important;color:#fca5a5 !important;}
.tbtn.danger:hover{background:#7f1d1d !important;color:#fff !important;}
select,input[type="text"],input[type="number"],textarea{background:#0f172a !important;color:#f1f5f9 !important;border:1px solid #334155 !important;border-radius:6px;padding:4px 7px;font-size:11.5px;width:100%;}
select option{background:#0f172a !important;color:#f1f5f9 !important;}
input[type="color"]{width:100%;height:26px;border:1px solid #334155 !important;border-radius:6px;background:#0f172a !important;padding:1px;cursor:pointer;}
.main{display:grid;grid-template-columns:118px 1fr 278px;flex:1;min-height:0;overflow:hidden;}
.rail{background:#111827 !important;border-right:1px solid #1f2937;padding:8px 6px;display:flex;flex-direction:column;gap:5px;overflow-y:auto;}
.rail-lbl{font-size:9.5px;font-weight:700;color:#64748b;text-transform:uppercase;letter-spacing:.5px;padding:2px 4px;margin-top:2px;}
.addbtn{width:100%;text-align:left;padding:7px 8px;border-radius:7px;background:#162033 !important;color:#e2e8f0 !important;border:1px solid #1f2937 !important;font-size:11.5px;font-weight:600;cursor:pointer;display:flex;align-items:center;gap:6px;}
.addbtn:hover{border-color:#38bdf8 !important;background:#1e3a5f !important;color:#fff !important;}
.stage-wrap{display:flex;flex-direction:column;align-items:center;justify-content:center;background:#090f1d !important;position:relative;padding:10px;overflow:hidden;}
.stage-hud{position:absolute;top:8px;left:10px;right:10px;display:flex;justify-content:space-between;align-items:center;pointer-events:none;font-size:10.5px;color:#94a3b8;}
.stage-hud span{background:#111827cc;padding:3px 8px;border-radius:6px;border:1px solid #1f2937;}
canvas#stage{background:#0b1120;border:1px solid #1f2937;border-radius:10px;box-shadow:0 8px 28px rgba(0,0,0,.45);cursor:default;max-width:100%;max-height:calc(100vh - 118px);object-fit:contain;}
.insp{background:#111827 !important;border-left:1px solid #1f2937;display:flex;flex-direction:column;min-height:0;overflow:hidden;}
.insp-body{flex:1;min-height:0;overflow-y:auto;padding:10px;display:flex;flex-direction:column;gap:8px;}
.sec-h{font-size:11px;font-weight:800;color:#38bdf8;text-transform:uppercase;letter-spacing:.4px;display:flex;justify-content:space-between;align-items:center;border-bottom:1px solid #1f2937;padding-bottom:4px;}
.fld{display:flex;flex-direction:column;gap:3px;}
.fld label{font-size:10px;color:#94a3b8;font-weight:600;}
.g2{display:grid;grid-template-columns:1fr 1fr;gap:6px;}
.g3{display:grid;grid-template-columns:1fr 1fr 1fr;gap:5px;}
.chk{display:flex;align-items:center;gap:6px;font-size:11px;color:#e2e8f0;cursor:pointer;}
.layers-box{border-top:1px solid #1f2937;background:#0d1526 !important;padding:7px 8px;max-height:155px;overflow-y:auto;}
.litem{display:flex;align-items:center;justify-content:space-between;gap:5px;padding:4px 7px;border-radius:6px;margin-top:3px;background:#162033;border:1px solid transparent;cursor:pointer;font-size:11px;}
.litem:hover{border-color:#334155;}
.litem.sel{border-color:#38bdf8;background:#0c4a6e55;}
.litem .ldot{width:10px;height:10px;border-radius:50%;border:1px solid #fff4;flex-shrink:0;}
.litem .lname{flex:1;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;}
.botbar{display:flex;align-items:center;gap:8px;padding:6px 10px;background:#111827 !important;border-top:1px solid #1f2937;flex-shrink:0;}
.status{flex:1;font-size:11px;color:#94a3b8;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:4px 8px;border-radius:6px;background:#0f172a;border:1px solid #1f2937;}
.status.ok{color:#4ade80;border-color:#166534;background:#052e1655;}
.status.err{color:#fca5a5;border-color:#7f1d1d;background:#450a0a55;}
.view-sw{display:inline-flex;background:#0f172a;border:1px solid #334155;border-radius:7px;padding:2px;gap:2px;}
.view-sw button{border:none !important;padding:3px 9px !important;border-radius:5px !important;font-size:11px !important;}
.bar3d{display:none;align-items:center;gap:6px;padding:4px 10px;background:#111827ee;border:1px solid #1f2937;border-radius:8px;margin-bottom:6px;flex-wrap:wrap;z-index:5;}
.bar3d.show{display:flex;}
.modal-bg{position:fixed;inset:0;background:rgba(2,6,23,0.78);display:none;align-items:center;justify-content:center;z-index:50;padding:14px;}
.modal-bg.show{display:flex;}
.modal{width:100%;max-width:460px;background:#111827;border:1px solid #334155;border-radius:10px;padding:14px;display:flex;flex-direction:column;gap:10px;box-shadow:0 16px 40px rgba(0,0,0,0.6);}
.warn-box{font-size:10.5px;color:#fbbf24;background:#78350f44;border:1px solid #f59e0b66;border-radius:6px;padding:5px 8px;line-height:1.35;}
.proj-row{display:flex;align-items:center;justify-content:space-between;gap:6px;padding:5px 8px;background:#0f172a;border:1px solid #1f2937;border-radius:6px;font-size:11px;}
.toast{position:fixed;top:54px;right:18px;z-index:60;background:#052e16ee;border:1.5px solid #22c55e;color:#dcfce7;border-radius:10px;padding:10px 14px;box-shadow:0 12px 30px rgba(0,0,0,0.55);display:none;align-items:center;gap:10px;max-width:420px;font-size:12px;}
.toast.show{display:flex;}
</style></head>
<body>
<div class="app">
  <div class="topbar">
    <div class="brand">Customizer Studio <span class="badge">v3.5.0 · 3D Pro Studio</span></div>
    <select id="tplSel" title="3D Product Templates" style="max-width:245px;">
      <optgroup label="Keychains, Beads &amp; Tags">
        <option value="keychain">Keychain / Name Tag</option>
        <option value="pet_tag">Pet Tag (Dog Bone)</option>
        <option value="kc_monogram">Monogram + Script (Auto-Contour)</option>
        <option value="kc_bubble">Bubble / Puffy 3D Name Keychain</option>
        <option value="kc_standup">Stand-Up 3D Initial / Name</option>
        <option value="kc_beads">Paracord Letter Beads (Through-Hole)</option>
      </optgroup>
      <optgroup label="Cake Toppers">
        <option value="cake_topper">Cake Topper (Cloud / Freeform)</option>
        <option value="cake_wreath">Cake Topper Wreath / Hoop</option>
      </optgroup>
      <optgroup label="Signs, QR, Home &amp; Business">
        <option value="cafe_qr">Cafe / Wi-Fi QR + NFC Stand</option>
        <option value="cafe_caddy">Cafe Napkin &amp; Sugar Caddy</option>
        <option value="sign">Desk Name / RESERVADO Sign</option>
        <option value="card_holder">Business Card Holder</option>
        <option value="coaster">Drink Coaster (+ Stacker)</option>
        <option value="bookmark">Bookmark (with Page Clip)</option>
        <option value="wall_art">Framed Wall Art / Panel</option>
        <option value="blank">Blank Canvas</option>
      </optgroup>
      <optgroup label="3D Lightboxes &amp; Boxes">
        <option value="lightbox">LED Lightbox (Shell + Diffuser)</option>
        <option value="box_case">Parametric Box + Snap-Fit Lid</option>
      </optgroup>
      <optgroup label="Monochrome Geometry Kits">
        <option value="paper_embosser">Paper Embosser (Male + Female)</option>
        <option value="cookie_cutter">Cookie Cutter + Fondant Stamp</option>
        <option value="rubber_stamp">Rubber / TPU Stamp (Mirrored)</option>
      </optgroup>
    </select>
    <div class="view-sw">
      <button type="button" class="tbtn active" id="btnView2D">2D Editor</button>
      <button type="button" class="tbtn" id="btnView3D">3D Preview</button>
    </div>
    <button type="button" class="tbtn" id="btnUndo" title="Undo (Ctrl+Z)">Undo</button>
    <button type="button" class="tbtn" id="btnRedo" title="Redo (Ctrl+Y)">Redo</button>
    <button type="button" class="tbtn active" id="btnSnap" title="Magnetic Center Snap">Snap</button>
    <button type="button" class="tbtn" id="btnFlip" title="Flip Front / Back View">Front</button>
    <button type="button" class="tbtn" id="btnProjModal" title="Projects Gallery &amp; .JSON">Projects</button>
    <button type="button" class="tbtn" id="btnBatchModal" title="Batch Generator (Auto-Nest)">Batch</button>
    <div style="flex:1;"></div>
    <select id="langSel" style="width:62px;">
      <option value="en">EN</option><option value="pt">PT</option><option value="es">ES</option>
      <option value="de">DE</option><option value="fr">FR</option><option value="zh">ZH</option><option value="ja">JA</option>
    </select>
  </div>
  <div class="recipes">
    <span class="rec-lbl">1-Click Recipes:</span>
    <button type="button" class="recbtn" data-recipe="cafe_qr">Cafe Wi-Fi QR Stand</button>
    <button type="button" class="recbtn" data-recipe="kc_bubble">Puffy Name Keychain</button>
    <button type="button" class="recbtn" data-recipe="cake_topper">Birthday Cake Topper</button>
    <button type="button" class="recbtn" data-recipe="coaster">4-Coaster Stacker</button>
    <button type="button" class="recbtn" data-recipe="lightbox">LED Lightbox</button>
  </div>

  <div class="main">
    <div class="rail">
      <div class="rail-lbl" data-i18n="add_el">Add Element</div>
      <button type="button" class="addbtn" data-add="text">🔤 <span data-i18n="el_text">Text</span></button>
      <button type="button" class="addbtn" data-add="image">🖼️ <span data-i18n="el_img">Image</span></button>
      <button type="button" class="addbtn" data-add="qr">📱 <span data-i18n="el_qr">QR Code</span></button>
      <button type="button" class="addbtn" data-add="icon">⭐ <span data-i18n="el_icon">Icon</span></button>
      <button type="button" class="addbtn" data-add="shape">⬟ <span data-i18n="el_shape">Shape/Hole</span></button>
      <div class="rail-lbl" data-i18n="add_hw">Hardware</div>
      <button type="button" class="addbtn" data-add="loop">🔗 <span data-i18n="el_loop">Loop</span></button>
      <button type="button" class="addbtn" data-add="hole">⭕ <span data-i18n="el_hole">Hole</span></button>
      <button type="button" class="addbtn" data-add="nfc">📡 <span data-i18n="el_nfc">NFC / Mag</span></button>
      <div style="flex:1;"></div>
      <button type="button" class="tbtn" id="btnBaseFocus" style="width:100%;justify-content:center;">⚙️ Base</button>
      <input type="file" id="imgUpload" accept="image/*,.svg" style="display:none;">
      <input type="file" id="iconUpload" accept="image/*,.svg" style="display:none;">
      <input type="file" id="fontUpload" accept=".ttf,.otf" style="display:none;">
      <input type="file" id="jsonImport" accept=".json" style="display:none;">
    </div>

    <div class="stage-wrap">
      <div class="stage-hud">
        <span id="hudInfo">Click to select · Drag to move · Corner to resize · Top dot to rotate</span>
        <span id="hudDim">68 × 32 × 3.0 mm</span>
      </div>
      <div class="bar3d" id="bar3d">
        <button type="button" class="tbtn active" data-cam="orbit">Orbit</button>
        <button type="button" class="tbtn" data-cam="top">Top</button>
        <button type="button" class="tbtn" data-cam="front">Front</button>
        <button type="button" class="tbtn" data-cam="bottom">Bottom PEI</button>
        <span style="font-size:10.5px;color:#94a3b8;margin-left:4px;">Explode Z:</span>
        <input type="range" id="explodeZ" min="0" max="12" step="0.5" value="0" style="width:85px;">
        <button type="button" class="tbtn" id="btnRef3D">Refresh 3D</button>
      </div>
      <canvas id="stage" width="580" height="370"></canvas>
      <canvas id="stage3d" width="640" height="390" style="display:none;background:#0b1120;border:1px solid #1f2937;border-radius:10px;max-width:100%;max-height:calc(100vh - 150px);cursor:grab;"></canvas>
    </div>

    <div class="insp">
      <div class="insp-body" id="inspBody"></div>
      <div class="layers-box">
        <div class="sec-h"><span data-i18n="lbl_layers">Layers</span><span id="layerCnt" style="color:#64748b;font-weight:600;">0</span></div>
        <div id="layerList"></div>
      </div>
    </div>
  </div>

  <div class="botbar">
    <button type="button" class="tbtn pri" id="btn3mf" data-i18n="btn_3mf">⬇️ Export Multicolor .3MF</button>
    <button type="button" class="tbtn" id="btnStl" style="padding:6px 12px;" data-i18n="btn_stl">⬇️ Export .STL</button>
    <span id="estBadge" class="est-pill">~12g PLA · 2 colors · 0-Error</span>
    <div id="statusBox" class="status">Ready · Drag any element freely on the canvas!</div>
  </div>
</div>

<div class="toast" id="toastBanner">
  <span style="font-size:18px;">✅</span>
  <div style="flex:1;line-height:1.35;" id="toastText">Exported!</div>
  <button type="button" class="tbtn" id="btnCloseToast" style="padding:2px 6px;">✕</button>
</div>

<div class="modal-bg" id="batchModal">
  <div class="modal" style="max-width:680px;">
    <div class="sec-h"><span>📦 Visual Batch Generator (Auto-Nest .3MF)</span><button type="button" class="tbtn" id="btnCloseBatch">✕</button></div>
    <div style="font-size:11px;color:#94a3b8;">Paste 1–30 lines (<code>Name</code> or <code>Name | QR_URL</code>), adjust bed &amp; spacing, preview the layout below, then click <b>Generate Batch .3MF</b>.</div>
    <div class="g2" style="grid-template-columns:1fr 1.25fr;gap:10px;align-items:stretch;">
      <div style="display:flex;flex-direction:column;gap:6px;">
        <textarea id="batchRows" rows="7" placeholder="ALICE&#10;BRUNO | https://orcaslicer.com&#10;CARLA&#10;DIEGO">ALICE
BRUNO
CARLA
DIEGO</textarea>
        <div class="g3">
          <div class="fld"><label>Spacing (mm)</label><input type="number" id="batchSpacing" min="2" max="30" step="1" value="8"></div>
          <div class="fld"><label>Bed W (mm)</label><input type="number" id="batchBedW" min="120" max="450" step="10" value="250"></div>
          <div class="fld"><label>Bed H (mm)</label><input type="number" id="batchBedH" min="120" max="450" step="10" value="210"></div>
        </div>
        <label class="chk"><input type="checkbox" id="batchRaised" checked> Raised 3D Letters on Top (Recommended)</label>
      </div>
      <div style="display:flex;flex-direction:column;gap:4px;">
        <div style="display:flex;justify-content:space-between;font-size:10.5px;color:#38bdf8;font-weight:700;">
          <span>Live Bed Nest Preview</span>
          <span id="batchMeta">4 items</span>
        </div>
        <canvas id="batchPrevCv" width="360" height="230" style="width:100%;height:210px;background:#080e1a;border:1px solid #334155;border-radius:8px;"></canvas>
      </div>
    </div>
    <div class="g2">
      <button type="button" class="tbtn" id="btnBatchCancel" style="justify-content:center;">Cancel</button>
      <button type="button" class="tbtn pri" id="btnBatchGo" style="justify-content:center;">⬇️ Generate Batch .3MF</button>
    </div>
  </div>
</div>

<div class="modal-bg" id="projModal">
  <div class="modal">
    <div class="sec-h"><span>💾 Portable Projects (.JSON &amp; Gallery)</span><button type="button" class="tbtn" id="btnCloseProj">✕</button></div>
    <div class="g2">
      <input type="text" id="projNameInp" placeholder="Project name (e.g. Cafe Tag)">
      <button type="button" class="tbtn pri" id="btnSaveNamed" style="justify-content:center;">Save Project</button>
    </div>
    <div id="projListBox" style="max-height:170px;overflow-y:auto;display:flex;flex-direction:column;gap:5px;"></div>
    <div class="g2">
      <button type="button" class="tbtn" id="btnExpJson" style="justify-content:center;">⬇️ Export .JSON</button>
      <button type="button" class="tbtn" id="btnImpJson" style="justify-content:center;">⬆️ Import .JSON</button>
    </div>
  </div>
</div>

<script>
const I18N = {
  en:{add_el:"Add Element",add_hw:"Hardware",el_text:"Text",el_img:"Image",el_qr:"QR Code",el_icon:"Icon",el_shape:"Shape/Hole",el_loop:"Loop",el_hole:"Hole",el_nfc:"NFC / Mag",lbl_layers:"Layers",btn_3mf:"⬇️ Export Multicolor .3MF",btn_stl:"⬇️ Export .STL"},
  pt:{add_el:"Adicionar",add_hw:"Encaixes",el_text:"Texto",el_img:"Imagem",el_qr:"QR Code",el_icon:"Ícone",el_shape:"Forma/Furo",el_loop:"Argola",el_hole:"Furo",el_nfc:"NFC / Ímã",lbl_layers:"Camadas",btn_3mf:"⬇️ Exportar .3MF Multicolor",btn_stl:"⬇️ Exportar .STL"},
  es:{add_el:"Añadir",add_hw:"Herrajes",el_text:"Texto",el_img:"Imagen",el_qr:"Código QR",el_icon:"Icono",el_shape:"Forma/Hueco",el_loop:"Anilla",el_nfc:"NFC / Imán",lbl_layers:"Capas",btn_3mf:"⬇️ Exportar .3MF Multicolor",btn_stl:"⬇️ Exportar .STL"},
  de:{add_el:"Elemente",add_hw:"Zubehör",el_text:"Text",el_img:"Bild",el_qr:"QR-Code",el_icon:"Symbol",el_shape:"Form/Loch",el_loop:"Öse",el_nfc:"NFC / Mag",lbl_layers:"Ebenen",btn_3mf:"⬇️ Multicolor .3MF",btn_stl:"⬇️ .STL"},
  fr:{add_el:"Ajouter",add_hw:"Fixations",el_text:"Texte",el_img:"Image",el_qr:"Code QR",el_icon:"Icône",el_shape:"Forme/Trou",el_loop:"Anneau",el_nfc:"NFC / Aimant",lbl_layers:"Calques",btn_3mf:"⬇️ Exporter .3MF",btn_stl:"⬇️ Exporter .STL"},
  zh:{add_el:"添加元素",add_hw:"结构件",el_text:"文字",el_img:"图片",el_qr:"二维码",el_icon:"图标",el_shape:"形状/孔",el_loop:"钥匙环",el_nfc:"NFC/磁铁",lbl_layers:"图层",btn_3mf:"⬇️ 导出多色 .3MF",btn_stl:"⬇️ 导出 .STL"},
  ja:{add_el:"要素追加",add_hw:"パーツ",el_text:"テキスト",el_img:"画像",el_qr:"QRコード",el_icon:"アイコン",el_shape:"図形/穴",el_loop:"キー環",el_nfc:"NFC/磁石",lbl_layers:"レイヤー",btn_3mf:"⬇️ マルチカラー .3MF",btn_stl:"⬇️ .STL"}
};
const ICON_GLYPHS = {
  heart:"♥",star:"★",crown:"👑",paw:"🐾",coffee:"☕",wifi:"📶",camera:"📷",bolt:"⚡",
  music:"♪",home:"🏠",phone:"📞",mail:"✉",flame:"🔥",skull:"💀",smile:"☺",check:"✔"
};
const FONT_MAP = {
  sans:"system-ui,Arial,Helvetica,sans-serif",
  impact:"Impact,'Arial Black',system-ui,sans-serif",
  serif:"Georgia,'Times New Roman',serif",
  mono:"'Courier New',Consolas,monospace",
  script:"'Brush Script MT','Segoe Script','Comic Sans MS',cursive"
};
const NFC_DIAMS = {nfc_25_recess:25.6,nfc_30_recess:30.6,nfc_25_embed:25.8,mag_6x2:6.3,mag_8x3:8.3,mag_10x2:10.3};

let nextId = 1;
const mkId = () => "el_" + (nextId++);
let scene = null;
let selId = null;
let backView = false;
let snapOn = true;
let undoStack = [];
let redoStack = [];
let qrCache = {};       // layer_id -> {size, rows}
let imgPrevCache = {};  // img_id -> offscreen canvas
let customIconPrev = {}; // layer_id -> offscreen canvas
let dragOp = null;      // {mode:'move'|'resize'|'rotate', id, startX, startY, orig}
let activeGuides = {x:false, y:false};
let pendingImgTargetId = null;
let drawFreeMode = false;
let freeStroke = [];
let viewMode = "2d";
let preview3dData = null;
let cam3d = {yaw: -0.62, pitch: 0.58, zoom: 1.0, explode: 0.0};
let customFonts = {}; // font_id -> {name, cssFamily}
let pendingFontTargetId = null;

function makeTemplate(key){
  const t = {
    keychain: {
      title:"keychain_tag",
      base:{builder:"plaque",shape:"pill",w:72,h:30,t:3.2,corner_r:14,border_rim:false,rim_h:1.0,print_mode:"face_down",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"loop",x:-40,y:0,w:10.4,h:10.4,rot:0,z_h:3.2,color:"#0F172A",mode:"raise",od:10.4,id_mm:4.8},
        {id:mkId(),type:"icon",x:-20,y:0,w:13,h:13,rot:0,z_h:0.8,color:"#F59E0B",mode:"flush",icon:"star"},
        {id:mkId(),type:"text",x:7,y:0,w:42,h:14,rot:0,z_h:0.8,color:"#38BDF8",mode:"flush",text:"SEVENLABS",font:"sans",bold:true,italic:false},
      ]
    },
    pet_tag: {
      title:"pet_tag_bone",
      base:{builder:"plaque",shape:"dog_bone",w:72,h:32,t:3.2,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"face_down",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"loop",x:-38,y:0,w:10.4,h:10.4,rot:0,z_h:3.2,color:"#0F172A",mode:"raise",od:10.4,id_mm:4.8},
        {id:mkId(),type:"icon",x:-17,y:0,w:12,h:12,rot:0,z_h:0.6,color:"#F59E0B",mode:"flush",icon:"paw"},
        {id:mkId(),type:"text",x:8,y:0,w:34,h:12,rot:0,z_h:0.6,color:"#38BDF8",mode:"flush",text:"MAX",font:"impact",bold:true,italic:false},
      ]
    },
    kc_monogram: {
      title:"monogram_keychain",
      base:{builder:"plaque",shape:"auto_contour",contour_margin:4.5,w:78,h:40,t:3.2,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#1E293B",accessory:"none"},
      layers:[
        {id:mkId(),type:"loop",x:-36,y:8,w:10.4,h:10.4,rot:0,z_h:3.2,color:"#1E293B",mode:"raise",od:10.4,id_mm:4.8},
        {id:mkId(),type:"text",x:-14,y:0,w:26,h:28,rot:0,z_h:1.0,color:"#EC4899",mode:"raise",text:"S",font:"serif",bold:true,italic:false},
        {id:mkId(),type:"text",x:10,y:-2,w:42,h:13,rot:0,z_h:1.6,color:"#F8FAFC",mode:"raise",text:"Sofia",font:"script",bold:true,italic:false},
      ]
    },
    kc_bubble: {
      title:"bubble_keychain",
      base:{builder:"bubble_puffy",shape:"pill",contour_margin:5.0,w:84,h:34,t:4.8,corner_r:17,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#EC4899",accessory:"none"},
      layers:[
        {id:mkId(),type:"loop",x:-44,y:0,w:10.4,h:10.4,rot:0,z_h:4.8,color:"#EC4899",mode:"raise",od:10.4,id_mm:4.8},
        {id:mkId(),type:"text",x:2,y:0,w:66,h:18,rot:0,z_h:2.4,color:"#FFFFFF",mode:"raise",text:"BUBBLE",font:"sans",bold:true,italic:false},
      ]
    },
    kc_standup: {
      title:"standup_3d_name",
      base:{builder:"standup_3d",shape:"auto_contour",contour_margin:4.0,w:96,h:38,t:14.0,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#1E293B",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:-22,y:2,w:30,h:32,rot:0,z_h:2.0,color:"#F59E0B",mode:"raise",text:"S",font:"serif",bold:true,italic:false},
        {id:mkId(),type:"text",x:14,y:0,w:52,h:16,rot:0,z_h:2.4,color:"#38BDF8",mode:"raise",text:"SEVEN",font:"sans",bold:true,italic:false},
      ]
    },
    kc_beads: {
      title:"paracord_beads",
      base:{builder:"paracord_beads",shape:"rounded_rect",w:76,h:20,t:10.0,corner_r:3,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:66,h:14,rot:0,z_h:1.2,color:"#38BDF8",mode:"raise",text:"ORCA",font:"sans",bold:true,italic:false},
      ]
    },
    cake_topper: {
      title:"cake_topper",
      base:{builder:"plaque",shape:"cloud",w:110,h:68,t:3.0,corner_r:10,border_rim:true,rim_h:1.0,print_mode:"raised",color:"#EC4899",accessory:"cake_stake"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:20,w:16,h:16,rot:0,z_h:1.0,color:"#FBBF24",mode:"raise",icon:"crown"},
        {id:mkId(),type:"text",x:0,y:0,w:92,h:18,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"HAPPY",font:"script",bold:true,italic:false},
        {id:mkId(),type:"text",x:0,y:-17,w:88,h:14,rot:0,z_h:1.0,color:"#FDE68A",mode:"raise",text:"BIRTHDAY!",font:"sans",bold:true,italic:false},
      ]
    },
    cake_wreath: {
      title:"cake_wreath",
      base:{builder:"plaque",shape:"wreath_circle",w:108,h:108,t:3.2,corner_r:10,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#D97706",accessory:"cake_stake"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:30,w:18,h:16,rot:0,z_h:1.2,color:"#FEF08A",mode:"raise",icon:"crown"},
        {id:mkId(),type:"text",x:0,y:4,w:68,h:22,rot:0,z_h:1.4,color:"#FFFFFF",mode:"raise",text:"Ana",font:"script",bold:true,italic:false},
        {id:mkId(),type:"text",x:0,y:-18,w:52,h:12,rot:0,z_h:1.2,color:"#FEF08A",mode:"raise",text:"15 ANOS",font:"sans",bold:true,italic:false},
      ]
    },
    cafe_qr: {
      title:"cafe_wifi_stand",
      base:{builder:"plaque",shape:"rounded_rect",w:96,h:126,t:3.6,corner_r:8,border_rim:true,rim_h:1.0,print_mode:"raised",color:"#0F172A",accessory:"stand"},
      layers:[
        {id:mkId(),type:"icon",x:-28,y:45,w:14,h:14,rot:0,z_h:0.8,color:"#F59E0B",mode:"raise",icon:"coffee"},
        {id:mkId(),type:"text",x:8,y:45,w:54,h:14,rot:0,z_h:0.8,color:"#F8FAFC",mode:"raise",text:"FREE WI-FI",font:"impact",bold:true,italic:false},
        {id:mkId(),type:"qr",x:0,y:4,w:52,h:52,rot:0,z_h:0.8,color:"#38BDF8",mode:"raise",qr_text:"WIFI:T:WPA;S:SevenLabs_Guest;P:orca3d2026;;"},
        {id:mkId(),type:"text",x:0,y:-38,w:76,h:11,rot:0,z_h:0.8,color:"#94A3B8",mode:"raise",text:"Scan to Connect",font:"sans",bold:true,italic:false},
        {id:mkId(),type:"nfc",x:0,y:-48,w:25.6,h:25.6,rot:0,z_h:0.8,color:"#F59E0B",mode:"cut",preset:"nfc_25_recess"},
      ]
    },
    sign: {
      title:"desk_sign",
      base:{builder:"plaque",shape:"rounded_rect",w:140,h:58,t:3.6,corner_r:8,border_rim:true,rim_h:1.2,print_mode:"raised",color:"#1E293B",accessory:"stand"},
      layers:[
        {id:mkId(),type:"text",x:0,y:8,w:110,h:20,rot:0,z_h:1.2,color:"#38BDF8",mode:"raise",text:"MAKER LAB",font:"impact",bold:true,italic:false},
        {id:mkId(),type:"text",x:0,y:-12,w:98,h:11,rot:0,z_h:0.8,color:"#F8FAFC",mode:"raise",text:"3D PRINTING STUDIO",font:"sans",bold:true,italic:false},
      ]
    },
    card_holder: {
      title:"business_card_stand",
      base:{builder:"plaque",shape:"rounded_rect",w:98,h:56,t:3.2,corner_r:6,border_rim:true,rim_h:1.0,print_mode:"raised",color:"#0F172A",accessory:"card_cradle"},
      layers:[
        {id:mkId(),type:"text",x:-12,y:10,w:60,h:14,rot:0,z_h:0.8,color:"#38BDF8",mode:"raise",text:"SEVENLABS 3D",font:"impact",bold:true,italic:false},
        {id:mkId(),type:"text",x:-12,y:-8,w:58,h:9,rot:0,z_h:0.8,color:"#E2E8F0",mode:"raise",text:"@sevenlabs3d",font:"mono",bold:true,italic:false},
        {id:mkId(),type:"qr",x:30,y:0,w:26,h:26,rot:0,z_h:0.8,color:"#F8FAFC",mode:"raise",qr_text:"https://github.com/hdonin"},
      ]
    },
    coaster: {
      title:"drink_coaster",
      base:{builder:"plaque",shape:"circle",w:96,h:96,t:4.0,corner_r:8,border_rim:true,rim_h:1.6,print_mode:"raised",color:"#1E293B",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:12,w:26,h:26,rot:0,z_h:0.8,color:"#F59E0B",mode:"raise",icon:"coffee"},
        {id:mkId(),type:"text",x:0,y:-18,w:66,h:13,rot:0,z_h:0.8,color:"#F8FAFC",mode:"raise",text:"COFFEE TIME",font:"sans",bold:true,italic:false},
      ]
    },
    bookmark: {
      title:"bookmark_clip",
      base:{builder:"plaque",shape:"rounded_rect",w:38,h:122,t:2.2,corner_r:10,border_rim:false,rim_h:1.0,print_mode:"face_down",color:"#1E293B",accessory:"bookmark_clip"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:38,w:16,h:16,rot:0,z_h:0.6,color:"#F59E0B",mode:"flush",icon:"star"},
        {id:mkId(),type:"text",x:0,y:16,w:28,h:10,rot:0,z_h:0.6,color:"#38BDF8",mode:"flush",text:"READ",font:"impact",bold:true,italic:false},
      ]
    },
    paper_embosser: {
      title:"paper_embosser",
      base:{builder:"paper_embosser",shape:"circle",w:48,h:48,t:3.2,corner_r:6,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#475569",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:10,w:13,h:11,rot:0,z_h:1.1,color:"#E2E8F0",mode:"raise",icon:"crown"},
        {id:mkId(),type:"text",x:0,y:-6,w:34,h:8,rot:0,z_h:1.1,color:"#E2E8F0",mode:"raise",text:"EX LIBRIS",font:"serif",bold:true,italic:false},
      ]
    },
    cookie_cutter: {
      title:"cookie_cutter_kit",
      base:{builder:"cookie_cutter",shape:"heart",w:76,h:70,t:3.0,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#475569",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:12,w:16,h:16,rot:0,z_h:2.2,color:"#E2E8F0",mode:"raise",icon:"star"},
        {id:mkId(),type:"text",x:0,y:-8,w:42,h:14,rot:0,z_h:2.2,color:"#E2E8F0",mode:"raise",text:"LOVE",font:"impact",bold:true,italic:false},
      ]
    },
    rubber_stamp: {
      title:"tpu_stamp",
      base:{builder:"rubber_stamp",shape:"rounded_rect",w:64,h:34,t:3.2,corner_r:5,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#475569",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:52,h:14,rot:0,z_h:2.2,color:"#E2E8F0",mode:"raise",text:"APPROVED",font:"impact",bold:true,italic:false},
      ]
    },
    cafe_caddy: {
      title:"cafe_caddy",
      base:{builder:"cafe_caddy",shape:"rounded_rect",w:116,h:62,t:3.2,box_depth:68,wall_t:2.8,corner_r:6,border_rim:true,rim_h:1.0,print_mode:"raised",color:"#1E293B",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:-38,y:0,w:18,h:18,rot:0,z_h:0.8,color:"#F59E0B",mode:"raise",icon:"coffee"},
        {id:mkId(),type:"text",x:10,y:8,w:72,h:15,rot:0,z_h:0.8,color:"#FFFFFF",mode:"raise",text:"MESA 05",font:"impact",bold:true,italic:false},
        {id:mkId(),type:"text",x:10,y:-10,w:68,h:10,rot:0,z_h:0.8,color:"#38BDF8",mode:"raise",text:"SEVEN CAFÉ",font:"sans",bold:true,italic:false},
      ]
    },
    wall_art: {
      title:"wall_art_panel",
      base:{builder:"plaque",shape:"rounded_rect",w:140,h:96,t:3.6,corner_r:6,border_rim:true,rim_h:2.2,print_mode:"raised",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:12,w:34,h:34,rot:0,z_h:1.4,color:"#F59E0B",mode:"raise",icon:"star"},
        {id:mkId(),type:"text",x:0,y:-20,w:108,h:18,rot:0,z_h:1.4,color:"#F8FAFC",mode:"raise",text:"MAKE IT 3D",font:"impact",bold:true,italic:false},
      ]
    },
    lightbox: {
      title:"led_lightbox",
      base:{builder:"lightbox",shape:"rounded_rect",w:140,h:76,t:2.0,box_depth:28,wall_t:2.4,corner_r:10,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:-42,y:0,w:22,h:22,rot:0,z_h:0.6,color:"#FACC15",mode:"raise",icon:"bolt"},
        {id:mkId(),type:"text",x:12,y:0,w:88,h:24,rot:0,z_h:0.6,color:"#38BDF8",mode:"raise",text:"ON AIR",font:"impact",bold:true,italic:false},
      ]
    },
    box_case: {
      title:"parametric_box",
      base:{builder:"box_case",shape:"rounded_rect",w:96,h:64,t:3.0,box_depth:30,wall_t:2.4,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"face_down",color:"#1E293B",accessory:"none"},
      layers:[
        {id:mkId(),type:"icon",x:0,y:10,w:18,h:18,rot:0,z_h:0.6,color:"#F59E0B",mode:"flush",icon:"star"},
        {id:mkId(),type:"text",x:0,y:-10,w:68,h:14,rot:0,z_h:0.6,color:"#38BDF8",mode:"flush",text:"MY TOOLS",font:"sans",bold:true,italic:false},
      ]
    },
    blank: {
      title:"custom_plate",
      base:{builder:"plaque",shape:"rounded_rect",w:90,h:54,t:3.2,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#0F172A",accessory:"none"},
      layers:[]
    }
  };
  return JSON.parse(JSON.stringify(t[key] || t.keychain));
}

function sendMsg(o){ if (window.orca && typeof window.orca.postMessage === "function") window.orca.postMessage(JSON.stringify(o)); }
function showStatus(m, kind){ const b = document.getElementById("statusBox"); b.className = "status" + (kind ? " " + kind : ""); b.textContent = m; }
function pushUndo(){ undoStack.push(JSON.stringify(scene)); if (undoStack.length > 35) undoStack.shift(); redoStack = []; }
function doUndo(){ if (!undoStack.length) return; redoStack.push(JSON.stringify(scene)); scene = JSON.parse(undoStack.pop()); selId = null; refreshAll(); }
function doRedo(){ if (!redoStack.length) return; undoStack.push(JSON.stringify(scene)); scene = JSON.parse(redoStack.pop()); selId = null; refreshAll(); }

function getSel(){ return scene.layers.find(l => l.id === selId) || null; }

function requestQR(lyr){
  if (!lyr || lyr.type !== "qr") return;
  sendMsg({action:"render_qr", layer_id:lyr.id, qr_text:lyr.qr_text || "https://orcaslicer.com"});
}
function syncAllQRs(){ scene.layers.filter(l => l.type === "qr").forEach(requestQR); }

// Coordinate transforms between mm (origin at canvas center, Y up) and canvas px
function makeMonoReliefCanvas(srcC, fillHex, rmode){
  const tmp = document.createElement("canvas");
  const W = srcC.width, H = srcC.height;
  tmp.width = W; tmp.height = H;
  const tctx = tmp.getContext("2d");
  tctx.drawImage(srcC, 0, 0);
  const id = tctx.getImageData(0, 0, W, H);
  const d = id.data;
  const mode = rmode || "dark";
  let lo = 255, hi = 0, sum = 0, cnt = 0, whiteCutCnt = 0, keepCnt = 0;
  for (let i = 0; i < d.length; i += 4) {
    if (d[i + 3] < 20) continue;
    const r = d[i], g = d[i + 1], b = d[i + 2];
    const lm = 0.299 * r + 0.587 * g + 0.114 * b;
    const sat = Math.max(r, g, b) - Math.min(r, g, b);
    if (lm < lo) lo = lm;
    if (lm > hi) hi = lm;
    if (lm > 215 && sat < 45) whiteCutCnt++;
    sum += lm; cnt++;
  }
  const hasContrast = (hi - lo) > 25;
  const thr = cnt > 0 ? (sum / cnt) : 128;
  const mask = new Uint8Array(W * H);
  for (let p = 0; p < W * H; p++) {
    const i = p * 4;
    if (d[i + 3] < 20) continue;
    if (mode === "silhouette") { mask[p] = 1; keepCnt++; continue; }
    const r = d[i], g = d[i + 1], b = d[i + 2];
    const lm = 0.299 * r + 0.587 * g + 0.114 * b;
    const sat = Math.max(r, g, b) - Math.min(r, g, b);
    const isWhiteCutout = (lm > 215 && sat < 45);
    let keep = 0;
    if (mode === "light") {
      keep = (whiteCutCnt > 0 ? isWhiteCutout : (hasContrast ? lm >= thr : true)) ? 1 : 0;
    } else {
      keep = (!isWhiteCutout) ? 1 : 0;
    }
    if (keep) { mask[p] = 1; keepCnt++; }
  }
  if (keepCnt === 0 && cnt > 0) {
    for (let p = 0; p < W * H; p++) { if (d[p * 4 + 3] >= 20) mask[p] = 1; }
  }
  // 3x3 morphological opening (despeckle 1-px drop-shadow rings)
  const er = new Uint8Array(W * H);
  let erCnt = 0;
  for (let y = 1; y < H - 1; y++) {
    for (let x = 1; x < W - 1; x++) {
      const p = y * W + x;
      if (mask[p] && mask[p-1] && mask[p+1] && mask[p-W] && mask[p+W]) { er[p] = 1; erCnt++; }
    }
  }
  const clean = erCnt > 0 ? new Uint8Array(W * H) : mask;
  if (erCnt > 0) {
    for (let y = 1; y < H - 1; y++) {
      for (let x = 1; x < W - 1; x++) {
        const p = y * W + x;
        if (er[p] || er[p-1] || er[p+1] || er[p-W] || er[p+W]) clean[p] = 1;
      }
    }
  }
  // Remove tiny isolated dust specks (< max(12, 0.25% of fg area)) so preview matches 3D mesh 1:1
  let totClean = 0;
  for (let p = 0; p < W * H; p++) if (clean[p]) totClean++;
  const minIsland = Math.max(12, Math.floor(totClean * 0.0025));
  if (totClean > minIsland * 3) {
    const vis = new Uint8Array(W * H);
    const q = new Int32Array(W * H);
    for (let p = 0; p < W * H; p++) {
      if (!clean[p] || vis[p]) continue;
      let head = 0, tail = 0;
      vis[p] = 1; q[tail++] = p;
      while (head < tail) {
        const cur = q[head++];
        const cx = cur % W, cy = (cur - cx) / W;
        if (cx > 0 && clean[cur - 1] && !vis[cur - 1]) { vis[cur - 1] = 1; q[tail++] = cur - 1; }
        if (cx + 1 < W && clean[cur + 1] && !vis[cur + 1]) { vis[cur + 1] = 1; q[tail++] = cur + 1; }
        if (cy > 0 && clean[cur - W] && !vis[cur - W]) { vis[cur - W] = 1; q[tail++] = cur - W; }
        if (cy + 1 < H && clean[cur + W] && !vis[cur + W]) { vis[cur + W] = 1; q[tail++] = cur + W; }
      }
      if (tail < minIsland) {
        for (let k = 0; k < tail; k++) clean[q[k]] = 0;
      }
    }
  }
  const hx = (fillHex || "#e2e8f0").replace("#", "");
  const fr = parseInt(hx.slice(0, 2), 16) || 226;
  const fg = parseInt(hx.slice(2, 4), 16) || 232;
  const fb = parseInt(hx.slice(4, 6), 16) || 240;
  for (let p = 0; p < W * H; p++) {
    const i = p * 4;
    if (clean[p]) { d[i] = fr; d[i + 1] = fg; d[i + 2] = fb; d[i + 3] = 255; }
    else { d[i + 3] = 0; }
  }
  tctx.putImageData(id, 0, 0);
  return tmp;
}
function isMonoKit(){
  const bld = (scene && scene.base && scene.base.builder) || "plaque";
  return bld === "paper_embosser" || bld === "cookie_cutter" || bld === "rubber_stamp";
}
function isSideBySide(){
  const b = (scene && scene.base) || {};
  const bld = b.builder || "plaque";
  return isMonoKit() || bld === "lightbox" || bld === "box_case" || b.accessory === "coaster_stacker";
}
function getCenterX(){
  const cv = document.getElementById("stage");
  return isSideBySide() ? cv.width * 0.27 : cv.width * 0.5;
}
function getScale(){
  const cv = document.getElementById("stage");
  const sbs = isSideBySide();
  const b = (scene && scene.base) || {};
  const acc = b.accessory || "none";
  const extraY = (acc === "stand" || acc === "card_cradle" || b.builder === "cafe_caddy") ? 68 : (acc === "cake_stake" ? 42 : 0);
  const availW = sbs ? (cv.width * 0.45 - 16) : (cv.width - 36);
  const padX = scene.base.w + (sbs ? 16 : 38), padY = scene.base.h + 38 + extraY;
  return Math.min(availW / Math.max(40, padX), (cv.height - 36) / Math.max(40, padY));
}
function mmToPx(mx, my){
  const cv = document.getElementById("stage");
  const s = getScale();
  const vx = backView ? -mx : mx;
  return {x: getCenterX() + vx * s, y: cv.height * 0.5 - my * s, s};
}
function pxToMm(px, py){
  const cv = document.getElementById("stage");
  const s = getScale();
  const mx = (px - getCenterX()) / s;
  return {x: backView ? -mx : mx, y: (cv.height * 0.5 - py) / s};
}

function traceShapePath(ctx, shape, w, h, cr){
  const hw = w * 0.5, hh = h * 0.5;
  ctx.beginPath();
  if (shape === "circle") {
    ctx.ellipse(0, 0, hw, hh, 0, 0, Math.PI * 2);
  } else if (shape === "pill") {
    const r = Math.min(hw, hh);
    if (ctx.roundRect) ctx.roundRect(-hw, -hh, w, h, r); else ctx.rect(-hw, -hh, w, h);
  } else if (shape === "hexagon") {
    for (let i = 0; i < 6; i++) {
      const a = Math.PI / 3 * i;
      const x = hw * Math.cos(a), y = -hh * Math.sin(a);
      if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    }
    ctx.closePath();
  } else if (shape === "arch") {
    const r = Math.min(hw, h * 0.45);
    ctx.moveTo(-hw, hh); ctx.lineTo(hw, hh); ctx.lineTo(hw, -hh + r);
    ctx.ellipse(0, -hh + r, hw, r, 0, 0, Math.PI, true);
    ctx.closePath();
  } else if (shape === "shield") {
    ctx.moveTo(0, hh); ctx.lineTo(hw*0.65, hh*0.55); ctx.lineTo(hw, -hh*0.15);
    ctx.lineTo(hw*0.92, -hh*0.85); ctx.lineTo(0, -hh);
    ctx.lineTo(-hw*0.92, -hh*0.85); ctx.lineTo(-hw, -hh*0.15); ctx.lineTo(-hw*0.65, hh*0.55);
    ctx.closePath();
  } else if (shape === "heart") {
    for (let i = 0; i <= 40; i++) {
      const t = Math.PI * 2 * i / 40;
      const x = 16 * Math.pow(Math.sin(t), 3) * (w / 34);
      const y = -(13*Math.cos(t) - 5*Math.cos(2*t) - 2*Math.cos(3*t) - Math.cos(4*t) + 2) * (h / 32);
      if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    }
    ctx.closePath();
  } else if (shape === "star") {
    for (let i = 0; i < 10; i++) {
      const a = -Math.PI * 0.5 + Math.PI * i / 5;
      const sc = i % 2 === 0 ? 1.0 : 0.44;
      const x = hw * sc * Math.cos(a), y = hh * sc * Math.sin(a);
      if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    }
    ctx.closePath();
  } else if (shape === "cloud") {
    for (let i = 0; i <= 48; i++) {
      const a = Math.PI * 2 * i / 48;
      const b = 1 + 0.14 * Math.sin(6 * a);
      const x = hw * 0.88 * b * Math.cos(a), y = hh * 0.84 * b * Math.sin(a);
      if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    }
    ctx.closePath();
  } else if (shape === "wreath_circle") {
    ctx.ellipse(0, 0, hw, hh, 0, 0, Math.PI * 2);
  } else if (shape === "wreath_hex") {
    for (let i = 0; i < 6; i++) {
      const a = Math.PI * 2 * i / 6;
      const x = hw * Math.cos(a), y = hh * Math.sin(a);
      if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    }
    ctx.closePath();
  } else if (shape === "octagon") {
    const ch = Math.min(hw, hh) * 0.42;
    const pts = [[-hw+ch,-hh],[hw-ch,-hh],[hw,-hh+ch],[hw,hh-ch],[hw-ch,hh],[-hw+ch,hh],[-hw,hh-ch],[-hw,-hh+ch]];
    pts.forEach((p, i) => i === 0 ? ctx.moveTo(p[0], p[1]) : ctx.lineTo(p[0], p[1]));
    ctx.closePath();
  } else if (shape === "luggage_tag") {
    const ch = Math.min(hw * 0.35, hh * 0.65);
    const pts = [[-hw,-hh],[hw-ch,-hh],[hw,-hh+ch],[hw,hh-ch],[hw-ch,hh],[-hw,hh]];
    pts.forEach((p, i) => i === 0 ? ctx.moveTo(p[0], p[1]) : ctx.lineTo(p[0], p[1]));
    ctx.closePath();
  } else if (shape === "dog_bone") {
    const r = hh * 0.46, bx = hw - r, by = hh - r;
    const arcs = [
      [bx, -by, -Math.PI*0.5, Math.PI*0.25],
      [bx,  by, -Math.PI*0.25, Math.PI*0.5],
      [-bx, by,  Math.PI*0.5, Math.PI*1.25],
      [-bx,-by,  Math.PI*0.75, Math.PI*1.5],
    ];
    let first = true;
    arcs.forEach(([cx, cy, a0, a1]) => {
      for (let i = 0; i < 10; i++) {
        const a = a0 + (a1 - a0) * i / 9;
        const px = cx + r * Math.cos(a), py = cy + r * Math.sin(a);
        if (first) { ctx.moveTo(px, py); first = false; } else ctx.lineTo(px, py);
      }
    });
    ctx.closePath();
  } else if (shape === "freeform" && scene && scene.base && Array.isArray(scene.base.freeform_poly) && scene.base.freeform_poly.length >= 3) {
    const s = getScale();
    const pts = scene.base.freeform_poly;
    pts.forEach((pt, idx) => {
      const px = (backView ? -pt[0] : pt[0]) * s;
      const py = -pt[1] * s;
      if (idx === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
    });
    ctx.closePath();
  } else {
    const r = Math.min(cr, hw * 0.9, hh * 0.9);
    if (ctx.roundRect) ctx.roundRect(-hw, -hh, w, h, r); else ctx.rect(-hw, -hh, w, h);
  }
}

function drawStage(){
  const cv = document.getElementById("stage");
  const ctx = cv.getContext("2d");
  const W = cv.width, H = cv.height;
  const s = getScale();
  ctx.clearRect(0, 0, W, H);

  // Subtle build-plate grid (10mm pitch)
  const step = Math.max(12, 10 * s);
  ctx.strokeStyle = "rgba(148,163,184,0.08)"; ctx.lineWidth = 1;
  for (let x = (W*0.5) % step; x < W; x += step){ ctx.beginPath(); ctx.moveTo(x,0); ctx.lineTo(x,H); ctx.stroke(); }
  for (let y = (H*0.5) % step; y < H; y += step){ ctx.beginPath(); ctx.moveTo(0,y); ctx.lineTo(W,y); ctx.stroke(); }

  // Magnetic center snap guides
  if (activeGuides.x){ ctx.strokeStyle = "#22d3ee"; ctx.setLineDash([4,3]); ctx.beginPath(); ctx.moveTo(W*0.5, 0); ctx.lineTo(W*0.5, H); ctx.stroke(); ctx.setLineDash([]); }
  if (activeGuides.y){ ctx.strokeStyle = "#22d3ee"; ctx.setLineDash([4,3]); ctx.beginPath(); ctx.moveTo(0, H*0.5); ctx.lineTo(W, H*0.5); ctx.stroke(); ctx.setLineDash([]); }

  const b = scene.base;
  const bwPx = b.w * s, bhPx = b.h * s;

  // Draw external Keychain Loops first (behind/fused with base)
  scene.layers.filter(l => !l.hidden && l.type === "loop").forEach(l => {
    const p = mmToPx(l.x, l.y);
    const or = (l.od || 10.4) * 0.5 * s, ir = (l.id_mm || 4.8) * 0.5 * s;
    ctx.save();
    ctx.beginPath(); ctx.arc(p.x, p.y, or, 0, Math.PI * 2);
    ctx.fillStyle = b.color; ctx.fill(); ctx.strokeStyle = l.id === selId ? "#38bdf8" : "#64748b"; ctx.lineWidth = 2; ctx.stroke();
    ctx.beginPath(); ctx.arc(p.x, p.y, ir, 0, Math.PI * 2);
    ctx.fillStyle = "#0b1120"; ctx.fill(); ctx.strokeStyle = "#475569"; ctx.lineWidth = 1.2; ctx.stroke();
    ctx.restore();
  });

  // Draw Cake Topper Stakes emerging seamlessly from center behind ANY base shape!
  if (b.accessory === "cake_stake") {
    ctx.save();
    ctx.fillStyle = b.color; ctx.strokeStyle = "#64748b"; ctx.lineWidth = 1.2;
    const xs = b.w >= 72 ? [-b.w * 0.20, b.w * 0.20] : [0];
    xs.forEach(sx => {
      const pTop = mmToPx(sx, 0);
      const pBot = mmToPx(sx, -b.h * 0.5 - 26);
      const stW = 5.4 * s;
      ctx.beginPath();
      ctx.moveTo(pTop.x - stW * 0.5, pTop.y);
      ctx.lineTo(pTop.x + stW * 0.5, pTop.y);
      ctx.lineTo(pBot.x + stW * 0.35, pBot.y - 6 * s);
      ctx.lineTo(pBot.x, pBot.y);
      ctx.lineTo(pBot.x - stW * 0.35, pBot.y - 6 * s);
      ctx.closePath();
      ctx.fill(); ctx.stroke();
    });
    ctx.restore();
  }

  const mono = isMonoKit();
  const cxStage = getCenterX();

  // Draw 3D Base Shape (Left / Main Editable Part)
  ctx.save();
  ctx.translate(cxStage, H * 0.5);
  ctx.shadowColor = "rgba(0,0,0,0.5)"; ctx.shadowBlur = 14;
  if (b.shape === "auto_contour") {
    traceShapePath(ctx, "rounded_rect", bwPx, bhPx, 12 * s);
    ctx.fillStyle = mono ? "#1e293b" : b.color; ctx.fill();
    ctx.shadowBlur = 0;
    ctx.strokeStyle = "rgba(56,189,248,0.75)"; ctx.lineWidth = 1.8; ctx.setLineDash([5, 4]); ctx.stroke(); ctx.setLineDash([]);
  } else {
    traceShapePath(ctx, b.shape, bwPx, bhPx, (b.corner_r || 6) * s);
    ctx.fillStyle = mono ? "#1e293b" : b.color; ctx.fill();
    ctx.shadowBlur = 0;
    ctx.strokeStyle = mono ? "#94a3b8" : (backView ? "#f59e0b" : "#64748b"); ctx.lineWidth = 2; ctx.stroke();
  }
  if (b.shape === "wreath_circle" || b.shape === "wreath_hex") {
    ctx.save();
    traceShapePath(ctx, b.shape, bwPx * 0.78, bhPx * 0.78, (b.corner_r || 6) * s * 0.78);
    ctx.fillStyle = "#0b1120"; ctx.fill();
    ctx.strokeStyle = "#475569"; ctx.lineWidth = 1.2; ctx.stroke();
    // Draw horizontal connecting bridge bar so user sees how inner text attaches to the hoop
    ctx.fillStyle = b.color;
    ctx.fillRect(-bwPx * 0.47, -2.2 * s, bwPx * 0.94, 4.4 * s);
    ctx.restore();
  }
  if (b.builder === "cookie_cutter") {
    ctx.save();
    traceShapePath(ctx, b.shape, bwPx + 7 * s, bhPx + 7 * s, (b.corner_r || 6) * s + 3);
    ctx.strokeStyle = "rgba(236,72,153,0.75)"; ctx.lineWidth = 1.6; ctx.setLineDash([5, 3]); ctx.stroke();
    traceShapePath(ctx, b.shape, Math.max(10, bwPx - 4 * s), Math.max(10, bhPx - 4 * s), Math.max(1, (b.corner_r || 6) * s - 2));
    ctx.strokeStyle = "rgba(255,255,255,0.45)"; ctx.lineWidth = 1.2; ctx.setLineDash([]); ctx.stroke();
    ctx.restore();
  }
  if (b.builder === "lightbox" || b.builder === "box_case") {
    ctx.save();
    traceShapePath(ctx, b.shape, Math.max(10, bwPx - 5 * s), Math.max(10, bhPx - 5 * s), Math.max(1, (b.corner_r || 6) * s - 2));
    ctx.strokeStyle = b.builder === "lightbox" ? "rgba(250,204,21,0.55)" : "rgba(56,189,248,0.55)";
    ctx.lineWidth = 1.5; ctx.setLineDash([4, 3]); ctx.stroke();
    if (b.builder === "lightbox") {
      // Rear USB cable exit notch cue at bottom center
      ctx.setLineDash([]); ctx.fillStyle = "#facc15";
      ctx.fillRect(-5 * s, bhPx * 0.5 - 2.5, 10 * s, 5);
    }
    ctx.restore();
  }
  if (b.builder === "bubble_puffy") {
    ctx.save();
    ctx.fillStyle = "rgba(255,255,255,0.22)";
    ctx.font = "bold 9px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "top";
    ctx.fillText("SMOOTH 3D PILLOW DOME (BASE + LETTERS)", 0, bhPx * 0.5 + 8);
    ctx.restore();
  }
  if (b.builder === "standup_3d") {
    ctx.save();
    const fw = bwPx * 0.96, fh = 5.5 * s;
    ctx.fillStyle = b.color; ctx.strokeStyle = "#38bdf8"; ctx.lineWidth = 1.4;
    ctx.beginPath();
    if (ctx.roundRect) ctx.roundRect(-fw * 0.5, bhPx * 0.5 - fh * 0.4, fw, fh, 2 * s); else ctx.rect(-fw * 0.5, bhPx * 0.5 - fh * 0.4, fw, fh);
    ctx.fill(); ctx.stroke();
    ctx.fillStyle = "#38bdf8"; ctx.font = "bold 9px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "top";
    ctx.fillText("STAND-UP 3D BASE (" + b.t + " mm DEEP)", 0, bhPx * 0.5 + fh + 4);
    ctx.restore();
  }
  if (b.builder === "paracord_beads") {
    ctx.save();
    let txt = "ORCA", tcol = "#38BDF8";
    const tl = scene.layers.find(x => !x.hidden && x.type === "text" && (x.text || "").trim());
    if (tl) { txt = tl.text.trim().slice(0, 10); tcol = tl.color || "#38BDF8"; }
    const chars = txt.split("").filter(c => c.trim());
    const n = Math.max(1, chars.length);
    const bs = 14 * s, gap = 3.5 * s, totW = n * bs + (n - 1) * gap;
    ctx.fillStyle = "#0b1120";
    ctx.fillRect(-bwPx * 0.65, -bhPx * 0.65, bwPx * 1.3, bhPx * 1.3);
    ctx.strokeStyle = "#f59e0b"; ctx.lineWidth = 3.2; ctx.setLineDash([6, 4]);
    ctx.beginPath(); ctx.moveTo(-totW * 0.5 - 18 * s, 0); ctx.lineTo(totW * 0.5 + 18 * s, 0); ctx.stroke();
    ctx.setLineDash([]);
    for (let i = 0; i < n; i++) {
      const bx = -totW * 0.5 + i * (bs + gap);
      ctx.fillStyle = b.color; ctx.strokeStyle = "#94a3b8"; ctx.lineWidth = 1.6;
      ctx.beginPath();
      if (ctx.roundRect) ctx.roundRect(bx, -bs * 0.5, bs, bs, 2.6 * s); else ctx.rect(bx, -bs * 0.5, bs, bs);
      ctx.fill(); ctx.stroke();
      ctx.fillStyle = tcol; ctx.font = "900 " + Math.round(bs * 0.58) + "px Arial,sans-serif";
      ctx.textAlign = "center"; ctx.textBaseline = "middle";
      ctx.fillText(chars[i] || "A", bx + bs * 0.5, 1);
    }
    ctx.fillStyle = "#f59e0b"; ctx.font = "bold 9px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "top";
    ctx.fillText(n + " PARACORD BEADS · Ø4.5mm THROUGH-HOLE", 0, bs * 0.5 + 8);
    ctx.restore();
  }
  if (b.builder === "cafe_caddy") {
    ctx.save();
    const cw = bwPx, ch = 28 * s, cy = bhPx * 0.5 + 10 * s;
    ctx.fillStyle = b.color; ctx.strokeStyle = "#38bdf8"; ctx.lineWidth = 1.4;
    ctx.beginPath();
    if (ctx.roundRect) ctx.roundRect(-cw * 0.5, cy, cw, ch, 4 * s); else ctx.rect(-cw * 0.5, cy, cw, ch);
    ctx.fill(); ctx.stroke();
    ctx.fillStyle = "#0b1120";
    ctx.fillRect(-cw * 0.45, cy + 3 * s, cw * 0.90, ch * 0.36);
    ctx.fillRect(-cw * 0.45, cy + ch * 0.52, cw * 0.90, ch * 0.36);
    ctx.fillStyle = "#38bdf8"; ctx.font = "bold 9px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "top";
    ctx.fillText("+ NAPKIN & SUGAR CADDY (" + (b.box_depth || 68) + " mm DEEP)", 0, cy + ch + 4);
    ctx.restore();
  }
  // Visual preview of Bookmark Page Clip U-slot directly on the plaque
  if (b.accessory === "bookmark_clip" && b.builder === "plaque") {
    ctx.save();
    const cw = Math.min(b.w * 0.48, 22) * s;
    const ch = Math.min(b.h * 0.55, 42) * s;
    const slotW = Math.max(2.0, 1.8 * s);
    const cySlot = bhPx * 0.5 - ch * 0.5 - 8 * s;
    ctx.strokeStyle = "#0b1120";
    ctx.lineWidth = slotW;
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    ctx.beginPath();
    ctx.moveTo(-cw * 0.5, cySlot - ch * 0.45);
    ctx.lineTo(-cw * 0.5, cySlot + ch * 0.35);
    ctx.quadraticCurveTo(-cw * 0.5, cySlot + ch * 0.5, -cw * 0.3, cySlot + ch * 0.5);
    ctx.lineTo(cw * 0.3, cySlot + ch * 0.5);
    ctx.quadraticCurveTo(cw * 0.5, cySlot + ch * 0.5, cw * 0.5, cySlot + ch * 0.35);
    ctx.lineTo(cw * 0.5, cySlot - ch * 0.45);
    ctx.stroke();
    ctx.strokeStyle = "rgba(56,189,248,0.65)";
    ctx.lineWidth = 1;
    ctx.stroke();
    ctx.restore();
  }
  // Visual preview of Companion Display Stand Foot / Business Card Cradle below the plaque
  if ((b.accessory === "stand" || b.accessory === "card_cradle") && b.builder === "plaque") {
    ctx.save();
    const isStand = b.accessory === "stand";
    const aw = (isStand ? Math.min(b.w * 0.78, 86) : Math.max(b.w, 96)) * s;
    const ah = (isStand ? 22 : 24) * s;
    const ay = bhPx * 0.5 + 10 * s;
    ctx.fillStyle = b.color;
    ctx.strokeStyle = "#38bdf8";
    ctx.lineWidth = 1.4;
    ctx.beginPath();
    if (ctx.roundRect) ctx.roundRect(-aw * 0.5, ay, aw, ah, 4 * s); else ctx.rect(-aw * 0.5, ay, aw, ah);
    ctx.fill(); ctx.stroke();
    // Draw slot or front notch
    ctx.fillStyle = "#0b1120";
    if (isStand) {
      ctx.fillRect(-aw * 0.46, ay + ah * 0.42, aw * 0.92, Math.max(3, (b.t || 3.2) * s));
    } else {
      ctx.fillRect(-aw * 0.42, ay + 4 * s, aw * 0.84, ah - 8 * s);
      ctx.fillRect(-aw * 0.32, ay + ah - 5 * s, aw * 0.64, 6 * s);
    }
    ctx.fillStyle = "#38bdf8";
    ctx.font = "bold 9px system-ui,sans-serif";
    ctx.textAlign = "center";
    ctx.textBaseline = "top";
    ctx.fillText(isStand ? "+ ANGLED DISPLAY STAND FOOT" : "+ BUSINESS CARD CRADLE", 0, ay + ah + 4);
    ctx.restore();
  }
  if (b.border_rim && !backView && b.print_mode !== "face_down") {
    traceShapePath(ctx, b.shape, Math.max(8, bwPx - 5.2 * s), Math.max(8, bhPx - 5.2 * s), Math.max(1, (b.corner_r || 6) * s - 2));
    ctx.strokeStyle = "rgba(255,255,255,0.22)"; ctx.lineWidth = 2.2; ctx.stroke();
  }
  ctx.restore();

  // Draw Keychain Loop holes & outline on top of base edge so loops never vanish behind the base
  scene.layers.filter(l => !l.hidden && l.type === "loop").forEach(l => {
    const p = mmToPx(l.x, l.y);
    const or = (l.od || 10.4) * 0.5 * s, ir = (l.id_mm || 4.8) * 0.5 * s;
    ctx.save();
    ctx.beginPath(); ctx.arc(p.x, p.y, ir, 0, Math.PI * 2);
    ctx.fillStyle = "#0b1120"; ctx.fill();
    ctx.strokeStyle = l.id === selId ? "#38bdf8" : "rgba(148,163,184,0.75)"; ctx.lineWidth = 1.4; ctx.stroke();
    ctx.beginPath(); ctx.arc(p.x, p.y, or, 0, Math.PI * 2);
    ctx.strokeStyle = l.id === selId ? "#38bdf8" : "rgba(148,163,184,0.45)"; ctx.lineWidth = 1.2; ctx.stroke();
    ctx.restore();
  });

  // Draw Layers
  scene.layers.forEach(l => {
    if (l.hidden || l.type === "loop") return;
    if (b.builder === "paracord_beads" && l.type === "text") return;
    const p = mmToPx(l.x, l.y);
    const lwPx = l.w * s, lhPx = l.h * s;
    const isHole = l.type === "hole";
    if (isHole) {
      const diamPx = (l.diam || 5.0) * s;
      const rimPx = (l.rim_od || 0) * s;
      const rMm = Math.max(l.diam || 5.0, l.rim_od || 0) * 0.5;
      const edgeWarn = (Math.abs(l.x) + rMm > b.w * 0.5 - 1.8) || (Math.abs(l.y) + rMm > b.h * 0.5 - 1.8);
      ctx.save();
      if (rimPx > diamPx + 1.2 * s) {
        ctx.beginPath(); ctx.arc(p.x, p.y, rimPx * 0.5, 0, Math.PI * 2);
        ctx.fillStyle = b.color; ctx.fill();
        ctx.strokeStyle = "#94a3b8"; ctx.lineWidth = 1.4; ctx.stroke();
      }
      ctx.beginPath(); ctx.arc(p.x, p.y, diamPx * 0.5, 0, Math.PI * 2);
      ctx.fillStyle = "#090f1d"; ctx.fill();
      ctx.strokeStyle = edgeWarn ? "#f59e0b" : (l.id === selId ? "#38bdf8" : "#ef4444");
      ctx.lineWidth = edgeWarn ? 2.4 : 1.8;
      if (l.through === false) ctx.setLineDash([4, 3]);
      ctx.stroke(); ctx.setLineDash([]);
      ctx.restore();
      return;
    }
    const isNfc = l.type === "nfc";
    if (!backView && isNfc) {
      ctx.save();
      ctx.setLineDash([5, 4]);
      ctx.beginPath(); ctx.arc(p.x, p.y, lwPx * 0.5, 0, Math.PI * 2);
      ctx.strokeStyle = l.id === selId ? "#fbbf24" : "rgba(245,158,11,0.65)"; ctx.lineWidth = 1.8; ctx.stroke();
      ctx.fillStyle = "rgba(245,158,11,0.12)"; ctx.fill();
      ctx.fillStyle = "#fbbf24"; ctx.font = "bold 9px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
      ctx.fillText("NFC/MAG", p.x, p.y);
      ctx.restore();
      return;
    }
    if (backView && !isNfc && !(l.type === "shape" && l.mode === "cut" && l.through)) return;

    ctx.save();
    ctx.translate(p.x, p.y);
    ctx.rotate(-(backView ? -(l.rot || 0) : (l.rot || 0)) * Math.PI / 180);

    if (isNfc) {
      ctx.beginPath(); ctx.arc(0, 0, lwPx * 0.5, 0, Math.PI * 2);
      ctx.fillStyle = "rgba(245,158,11,0.28)"; ctx.fill();
      ctx.strokeStyle = "#f59e0b"; ctx.lineWidth = 2; ctx.stroke();
      ctx.fillStyle = "#fde68a"; ctx.font = "bold 10px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
      ctx.fillText((l.preset || "NFC").toUpperCase(), 0, 0);
    } else if (l.type === "shape") {
      traceShapePath(ctx, l.shape || "rounded_rect", lwPx, lhPx, Math.min(lwPx, lhPx) * 0.15);
      if (l.mode === "cut") {
        ctx.fillStyle = "#090f1d"; ctx.fill();
        ctx.strokeStyle = "#ef4444"; ctx.lineWidth = 1.6; ctx.setLineDash([3,2]); ctx.stroke(); ctx.setLineDash([]);
      } else if (l.shape === "frame") {
        ctx.strokeStyle = l.color; ctx.lineWidth = Math.max(2, 2.2 * s); ctx.stroke();
      } else {
        ctx.fillStyle = l.color; ctx.fill();
      }
    } else if (l.type === "text") {
      const fFam = (l.font_id && customFonts[l.font_id]) ? `"${customFonts[l.font_id].cssFamily}",sans-serif` : (FONT_MAP[l.font || "sans"] || FONT_MAP.sans);
      const lines = String(l.text || "TEXT").split("\n");
      const lineH = lhPx / Math.max(1, lines.length);
      let fsz = Math.max(8, lineH * 0.86);
      const wt = l.bold === false ? "normal" : "bold";
      const st = l.italic ? "italic " : "";
      ctx.font = st + wt + " " + fsz + "px " + fFam;
      const maxTw = Math.max(...lines.map(ln => ctx.measureText(ln).width), 1);
      if (maxTw > lwPx) { fsz = Math.max(7, fsz * (lwPx / maxTw)); ctx.font = st + wt + " " + fsz + "px " + fFam; }
      ctx.fillStyle = l.mode === "cut" ? "#090f1d" : l.color;
      ctx.textAlign = "center"; ctx.textBaseline = "middle";
      lines.forEach((ln, idx) => {
        const yy = (idx - (lines.length - 1) * 0.5) * (fsz * 1.12);
        ctx.fillText(ln, 0, yy);
        if (l.mode === "cut") { ctx.strokeStyle = "#ef4444"; ctx.lineWidth = 0.8; ctx.strokeText(ln, 0, yy); }
      });
    } else if (l.type === "icon") {
      if (l.icon === "custom" && customIconPrev[l.id]) {
        ctx.drawImage(customIconPrev[l.id], -lwPx * 0.5, -lhPx * 0.5, lwPx, lhPx);
      } else {
        const g = ICON_GLYPHS[l.icon || "star"] || "★";
        ctx.save();
        if (mono) ctx.filter = "grayscale(1) brightness(1.45)";
        ctx.fillStyle = mono ? "#e2e8f0" : (l.mode === "cut" ? "#090f1d" : l.color);
        ctx.font = "bold " + Math.round(Math.min(lwPx, lhPx) * 0.88) + "px system-ui,sans-serif";
        ctx.textAlign = "center"; ctx.textBaseline = "middle";
        ctx.fillText(g, 0, 1);
        ctx.restore();
      }
    } else if (l.type === "qr") {
      const qr = qrCache[l.id];
      ctx.fillStyle = "rgba(255,255,255,0.06)"; ctx.fillRect(-lwPx*0.5, -lhPx*0.5, lwPx, lhPx);
      if (qr && qr.rows) {
        const n = qr.size, cell = Math.min(lwPx, lhPx) / n;
        const ox = -n * cell * 0.5, oy = -n * cell * 0.5;
        ctx.fillStyle = l.color;
        for (let r = 0; r < n; r++) {
          const row = qr.rows[r];
          for (let c = 0; c < n; c++) if (row[c] === "1") ctx.fillRect(ox + c * cell, oy + r * cell, cell + 0.3, cell + 0.3);
        }
      } else {
        ctx.strokeStyle = l.color; ctx.strokeRect(-lwPx*0.45, -lhPx*0.45, lwPx*0.9, lhPx*0.9);
        ctx.fillStyle = l.color; ctx.font = "bold 10px monospace"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
        ctx.fillText("QR", 0, 0);
      }
    } else if (l.type === "image") {
      const im = imgPrevCache[l.img_id];
      if (im) {
        const drawIm = mono ? makeMonoReliefCanvas(im, "#e2e8f0", l.relief_mode || "dark") : im;
        ctx.drawImage(drawIm, -lwPx * 0.5, -lhPx * 0.5, lwPx, lhPx);
      } else {
        ctx.strokeStyle = "#38bdf8"; ctx.setLineDash([4,3]); ctx.strokeRect(-lwPx*0.5, -lhPx*0.5, lwPx, lhPx); ctx.setLineDash([]);
        ctx.fillStyle = "#94a3b8"; ctx.font = "10px system-ui,sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
        ctx.fillText("Upload Image", 0, 0);
      }
    }
    ctx.restore();
  });

  // Draw Canva-style Selection Box + Resize Corner + Rotate Handle
  const sel = getSel();
  if (sel && !sel.hidden) {
    const p = mmToPx(sel.x, sel.y);
    const sw = (sel.type === "loop" ? (sel.od || 10.4) : sel.w) * s;
    const sh = (sel.type === "loop" ? (sel.od || 10.4) : sel.h) * s;
    ctx.save();
    ctx.translate(p.x, p.y);
    ctx.rotate(-(backView ? -(sel.rot || 0) : (sel.rot || 0)) * Math.PI / 180);
    ctx.strokeStyle = "#38bdf8"; ctx.lineWidth = 1.6; ctx.setLineDash([4, 3]);
    ctx.strokeRect(-sw*0.5 - 3, -sh*0.5 - 3, sw + 6, sh + 6);
    ctx.setLineDash([]);
    if (sel.type !== "loop" && sel.type !== "nfc") {
      // Bottom-right Resize Handle
      ctx.fillStyle = "#38bdf8"; ctx.fillRect(sw*0.5 - 1, sh*0.5 - 1, 9, 9);
      ctx.strokeStyle = "#0b1120"; ctx.lineWidth = 1.2; ctx.strokeRect(sw*0.5 - 1, sh*0.5 - 1, 9, 9);
      // Top Rotate Handle
      ctx.beginPath(); ctx.moveTo(0, -sh*0.5 - 3); ctx.lineTo(0, -sh*0.5 - 16); ctx.strokeStyle = "#38bdf8"; ctx.stroke();
      ctx.beginPath(); ctx.arc(0, -sh*0.5 - 18, 5, 0, Math.PI * 2); ctx.fillStyle = "#f59e0b"; ctx.fill(); ctx.stroke();
    }
    ctx.restore();
  }

  if (drawFreeMode && freeStroke.length > 1) {
    ctx.save();
    ctx.strokeStyle = "#22d3ee"; ctx.lineWidth = 2.5; ctx.setLineDash([5, 3]);
    ctx.beginPath();
    freeStroke.forEach((pt, idx) => { const p = mmToPx(pt[0], pt[1]); if (idx === 0) ctx.moveTo(p.x, p.y); else ctx.lineTo(p.x, p.y); });
    ctx.stroke(); ctx.setLineDash([]);
    ctx.restore();
  }
  // Side-by-Side Monochrome Companion Preview (Paper Embosser Female Die / Fondant Stamp / Mirrored TPU Stamp)
  if (mono) {
    const cxR = W * 0.73;
    const bld = b.builder;
    // Center divider
    ctx.save();
    ctx.strokeStyle = "#1e293b"; ctx.lineWidth = 1; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(W * 0.5, 24); ctx.lineTo(W * 0.5, H - 18); ctx.stroke();
    ctx.setLineDash([]);
    // Labels under left and right parts
    ctx.font = "700 10.5px system-ui,sans-serif"; ctx.textAlign = "center";
    const lblL = bld === "paper_embosser" ? "MALE DIE (Raised +1.1 mm · Edit Here)" : (bld === "cookie_cutter" ? "CUTTER BLADE (14 mm + Flange · Edit Here)" : "DESIGN (Readable · Edit Here)");
    const lblR = bld === "paper_embosser" ? "FEMALE DIE (Recessed · Mirrored · +0.35 mm)" : (bld === "cookie_cutter" ? "FONDANT STAMP (Mirrored Emboss)" : "PRINT FACE (Auto-Mirrored +2.2 mm)");
    ctx.fillStyle = "#38bdf8"; ctx.fillText(lblL, cxStage, H - 10);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(lblR, cxR, H - 10);

    // Draw Right-Side Companion Base
    ctx.translate(cxR, H * 0.5);
    const rw = bld === "cookie_cutter" ? Math.max(12, bwPx - 4 * s) : bwPx;
    const rh = bld === "cookie_cutter" ? Math.max(12, bhPx - 4 * s) : bhPx;
    traceShapePath(ctx, b.shape, rw, rh, (b.corner_r || 6) * s);
    ctx.fillStyle = bld === "paper_embosser" ? "#334155" : "#1e293b";
    ctx.fill();
    ctx.strokeStyle = "#94a3b8"; ctx.lineWidth = 1.8; ctx.stroke();

    // Draw Mirrored Monochrome Relief/Recess of ALL visible content layers on Right-Side Companion!
    ctx.scale(-1, 1); // True X-mirror for Female Die / Fondant Stamp / Rubber Stamp!
    scene.layers.forEach(l => {
      if (l.hidden || l.type === "loop" || l.type === "nfc") return;
      ctx.save();
      ctx.translate(l.x * s, -l.y * s);
      ctx.rotate(-(l.rot || 0) * Math.PI / 180);
      const lw = l.w * s, lh = l.h * s;
      const monoFill = bld === "paper_embosser" ? "#090f1d" : "#e2e8f0";
      const monoStroke = bld === "paper_embosser" ? "rgba(148,163,184,0.65)" : "rgba(15,23,42,0.5)";
      if (l.type === "text") {
        const fMap = {sans:"Arial,sans-serif",impact:"Impact,Arial Black,sans-serif",serif:"Georgia,serif",script:"Brush Script MT,Segoe Script,cursive",mono:"Consolas,monospace"};
        const fam = fMap[l.font] || fMap.sans;
        ctx.font = `${l.italic?"italic ":""}${l.bold?"900 ":"600 "}${Math.max(8, lh * 0.82)}px ${fam}`;
        ctx.textAlign = "center"; ctx.textBaseline = "middle";
        ctx.fillStyle = monoFill;
        ctx.fillText(l.text || "", 0, 0, lw);
        ctx.strokeStyle = monoStroke; ctx.lineWidth = 0.8; ctx.strokeText(l.text || "", 0, 0, lw);
      } else if (l.type === "icon") {
        if (l.icon === "custom" && customIconPrev[l.id]) {
          const srcC = customIconPrev[l.id];
          const tmp = document.createElement("canvas"); tmp.width = srcC.width; tmp.height = srcC.height;
          const tctx = tmp.getContext("2d");
          tctx.drawImage(srcC, 0, 0);
          tctx.globalCompositeOperation = "source-in";
          tctx.fillStyle = monoFill;
          tctx.fillRect(0, 0, tmp.width, tmp.height);
          ctx.drawImage(tmp, -lw * 0.5, -lh * 0.5, lw, lh);
        } else {
          const g = ICON_GLYPHS[l.icon || "star"] || "★";
          ctx.save();
          ctx.filter = bld === "paper_embosser" ? "grayscale(1) brightness(0.22)" : "grayscale(1) brightness(1.45)";
          ctx.fillStyle = monoFill;
          ctx.font = "bold " + Math.round(Math.min(lw, lh) * 0.88) + "px system-ui,sans-serif";
          ctx.textAlign = "center"; ctx.textBaseline = "middle";
          ctx.fillText(g, 0, 1);
          ctx.restore();
        }
      } else if (l.type === "image" && l.img_id && imgPrevCache[l.img_id]) {
        const tmp = makeMonoReliefCanvas(imgPrevCache[l.img_id], monoFill, l.relief_mode || "dark");
        ctx.drawImage(tmp, -lw * 0.5, -lh * 0.5, lw, lh);
      } else if (l.type === "shape") {
        traceShapePath(ctx, l.shape || "circle", lw, lh, 4);
        ctx.fillStyle = monoFill; ctx.fill();
      }
      ctx.restore();
    });
    ctx.restore();
  } else if (isSideBySide()) {
    const cxR = W * 0.73;
    const bld = b.builder || "plaque";
    ctx.save();
    ctx.strokeStyle = "rgba(148,163,184,0.22)"; ctx.lineWidth = 1; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(W * 0.5, 16); ctx.lineTo(W * 0.5, H - 16); ctx.stroke();
    ctx.setLineDash([]);
    ctx.font = "700 10.5px system-ui,sans-serif"; ctx.textAlign = "center";
    const lblL = bld === "lightbox" ? "DIFFUSER FRONT (Edit Artwork Here)" : (bld === "box_case" ? "SNAP-FIT CUSTOM LID (Edit Here)" : "DRINK COASTER (Edit Here)");
    const lblR = bld === "lightbox" ? ("LED HOUSING (" + (b.box_depth || 28) + " mm Deep + USB Notch)") : (bld === "box_case" ? ("HOLLOW BOX BODY (" + (b.box_depth || 30) + " mm Deep)") : "4-COASTER STACKER HOLDER (+26 mm)");
    ctx.fillStyle = "#38bdf8"; ctx.fillText(lblL, cxStage, H - 10);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(lblR, cxR, H - 10);

    ctx.translate(cxR, H * 0.5);
    const rw = b.accessory === "coaster_stacker" ? (bwPx + 7 * s) : bwPx;
    const rh = b.accessory === "coaster_stacker" ? (bhPx + 7 * s) : bhPx;
    traceShapePath(ctx, b.shape === "auto_contour" ? "rounded_rect" : b.shape, rw, rh, (b.corner_r || 6) * s);
    ctx.fillStyle = b.color; ctx.fill();
    ctx.strokeStyle = "#94a3b8"; ctx.lineWidth = 2; ctx.stroke();
    const wallPx = Math.max(4, (b.wall_t || 2.4) * s * 1.4);
    traceShapePath(ctx, b.shape === "auto_contour" ? "rounded_rect" : b.shape, Math.max(10, rw - wallPx * 2), Math.max(10, rh - wallPx * 2), Math.max(1, (b.corner_r || 6) * s - 2));
    ctx.fillStyle = "#0b1120"; ctx.fill();
    ctx.strokeStyle = bld === "lightbox" ? "rgba(250,204,21,0.55)" : "rgba(56,189,248,0.45)"; ctx.lineWidth = 1.4; ctx.stroke();
    if (bld === "lightbox") {
      ctx.fillStyle = "#facc15"; ctx.fillRect(-6 * s, rh * 0.5 - wallPx, 12 * s, wallPx + 2);
      ctx.fillStyle = "#facc15"; ctx.font = "bold 9px system-ui,sans-serif"; ctx.fillText("USB", 0, rh * 0.5 - wallPx - 6);
    }
    if (b.accessory === "coaster_stacker") {
      ctx.fillStyle = "#0b1120"; ctx.fillRect(-rw * 0.16, rh * 0.5 - wallPx - 4, rw * 0.32, wallPx + 8);
    }
    ctx.restore();
  }

    const accTag = b.accessory !== "none" ? " · +" + b.accessory.replace("_", " ") : "";
  document.getElementById("hudDim").textContent = b.w + " × " + b.h + " × " + b.t + " mm" + (b.print_mode === "face_down" ? " · Face-Down AMS" : " · Raised") + accTag;
}

function renderLayersList(){
  const box = document.getElementById("layerList");
  document.getElementById("layerCnt").textContent = String(scene.layers.length);
  box.innerHTML = "";
  [...scene.layers].reverse().forEach(l => {
    const div = document.createElement("div");
    div.className = "litem" + (l.id === selId ? " sel" : "");
    const title = l.type === "text" ? ("🔤 " + (l.text || "Text")) :
                  l.type === "qr" ? ("📱 QR") :
                  l.type === "image" ? ("🖼️ Image") :
                  l.type === "icon" ? ("⭐ " + (l.icon || "Icon")) :
                  l.type === "loop" ? ("🔗 Loop") :
                  l.type === "hole" ? ("⭕ Hole Ø" + (l.diam || 5)) :
                  l.type === "nfc" ? ("📡 " + (l.preset || "NFC")) :
                  ("⬟ " + (l.shape || "Shape"));
    div.innerHTML = '<span class="ldot" style="background:' + (l.color || "#38bdf8") + '"></span><span class="lname"></span><span style="font-size:10px;color:#64748b;">' + (l.mode === "cut" ? "CUT" : (l.type === "loop" ? "EXT" : "")) + '</span>';
    div.querySelector(".lname").textContent = title;
    div.onclick = () => { selId = l.id; refreshAll(); };
    box.appendChild(div);
  });
}

function renderInspector(){
  const box = document.getElementById("inspBody");
  const l = getSel();
  if (!l) {
    const b = scene.base;
    const bld = b.builder || "plaque";
    const tpl = scene.title || "";
    const isCake = (bld === "plaque" && b.accessory === "cake_stake");
    const isMono = (bld === "cookie_cutter" || bld === "paper_embosser" || bld === "rubber_stamp");
    const isKeychainTpl = (bld === "plaque" && (tpl === "keychain_tag" || tpl === "pet_tag_bone" || tpl === "monogram_keychain"));
    const isCoaster = (bld === "plaque" && tpl === "drink_coaster");
    const isBookmark = (bld === "plaque" && tpl === "bookmark_clip");
    const isCardHolder = (bld === "plaque" && tpl === "business_card_holder");
    const isStandSign = (bld === "plaque" && (tpl === "cafe_wifi_stand" || tpl === "desk_name_sign"));
    const isWallArt = (bld === "plaque" && tpl === "wall_art_panel");
    const isEnclosure = (bld === "lightbox" || bld === "box_case" || bld === "cafe_caddy");

    const plaqueBadge = isCake ? "🎂 Cake Topper (Fused Stakes)" :
      isKeychainTpl ? "🔑 Keychain / Pet Tag" :
      isCoaster ? "🥤 Drink Coaster (+ Optional Stacker)" :
      isBookmark ? "🔖 Bookmark (Page Clip)" :
      isCardHolder ? "💼 Business Card Holder" :
      isWallArt ? "🖼️ Framed Wall Art / Panel" :
      tpl === "cafe_wifi_stand" ? "☕ Café / Wi-Fi QR + NFC Stand" :
      tpl === "desk_name_sign" ? "📋 Desk Name / Table Sign" :
      "⬜ Blank Custom 3D Canvas";

    const modeBadges = {
      plaque: plaqueBadge,
      bubble_puffy: "🎈 Bubble / Puffy 3D Name Keychain",
      standup_3d: "🏛️ Stand-Up 3D Initial / Name (Self-Standing)",
      paracord_beads: "📿 Paracord Letter Beads (Ø4.5mm Through-Hole)",
      lightbox: "💡 LED Lightbox (Hollow Shell + Diffuser + USB)",
      box_case: "📦 Parametric Box + Snap-Fit Custom Lid",
      cafe_caddy: "🍽️ Café Napkin & Sugar Caddy + Front Sign",
      cookie_cutter: "🍪 Monochrome 2-Piece: Cutter Blade + Fondant Stamp",
      paper_embosser: "📜 Monochrome 2-Piece: Male + Female Dies",
      rubber_stamp: "🖋️ Monochrome Auto-Mirrored Stamp + Handle",
    };

    const shapeOpts = isCake ? `
      <option value="cloud">Cute Cloud</option>
      <option value="arch">Arch Sign</option>
      <option value="wreath_circle">Circular Wreath / Hoop</option>
      <option value="wreath_hex">Hexagonal Hoop</option>
      <option value="heart">Heart</option>
      <option value="star">Star</option>
      <option value="circle">Circle / Medal</option>
      <option value="auto_contour">Auto-Contour (Hugs Artwork)</option>
      <option value="freeform">Freeform (Draw Custom)</option>
    ` : isMono ? `
      <option value="circle">Circle / Seal</option>
      <option value="rounded_rect">Rounded Rectangle</option>
      <option value="heart">Heart</option>
      <option value="star">Star</option>
      <option value="cloud">Cute Cloud</option>
      <option value="hexagon">Hexagon</option>
      <option value="octagon">Chamfered Octagon</option>
      <option value="shield">Shield / Crest</option>
      <option value="auto_contour">Auto-Contour (Hugs Artwork)</option>
      <option value="freeform">Freeform (Draw Custom)</option>
    ` : isCoaster ? `
      <option value="circle">Circle / Classic Coaster</option>
      <option value="hexagon">Hexagon</option>
      <option value="octagon">Chamfered Octagon</option>
      <option value="rounded_rect">Rounded Square</option>
      <option value="heart">Heart</option>
      <option value="star">Star</option>
      <option value="cloud">Cute Cloud</option>
    ` : isBookmark ? `
      <option value="rounded_rect">Rounded Rectangle</option>
      <option value="pill">Pill / Capsule</option>
      <option value="luggage_tag">Tapered Tag</option>
      <option value="arch">Arch Top</option>
      <option value="auto_contour">Auto-Contour (Hugs Artwork)</option>
    ` : isCardHolder ? `
      <option value="rounded_rect">Rounded Rectangle</option>
      <option value="arch">Arch Sign</option>
      <option value="octagon">Chamfered Octagon</option>
      <option value="shield">Shield / Crest</option>
    ` : isStandSign ? `
      <option value="rounded_rect">Rounded Rectangle</option>
      <option value="arch">Arch Sign</option>
      <option value="pill">Pill / Capsule</option>
      <option value="octagon">Chamfered Octagon</option>
      <option value="shield">Shield / Crest</option>
      <option value="auto_contour">Auto-Contour (Hugs Artwork)</option>
    ` : `
      <option value="pill">Pill / Capsule</option>
      <option value="rounded_rect">Rounded Rectangle</option>
      <option value="auto_contour">Auto-Contour (Hugs Artwork)</option>
      <option value="dog_bone">Dog Bone (Pet Tag)</option>
      <option value="circle">Circle / Medal</option>
      <option value="hexagon">Hexagon</option>
      <option value="octagon">Chamfered Octagon</option>
      <option value="luggage_tag">Luggage Tag</option>
      <option value="arch">Arch Sign</option>
      <option value="shield">Shield / Crest</option>
      <option value="heart">Heart</option>
      <option value="star">Star</option>
      <option value="cloud">Cute Cloud</option>
      <option value="freeform">Freeform (Draw Custom)</option>
    `;

    const kcStyleHtml = "";
    const isTwoPart = isMono;
    const isKcStyle = false;

    const extraNumHtml = (isEnclosure || b.shape === "auto_contour") ? `
      <div class="g2">
        ${isEnclosure ? `<div class="fld"><label>Depth (mm)</label><input type="number" id="b_depth" min="14" max="120" value="${b.box_depth || 28}"></div>` : ""}
        ${(bld === "box_case" || bld === "cafe_caddy") ? `<div class="fld"><label>Wall (mm)</label><input type="number" id="b_wall" min="1.6" max="5" step="0.2" value="${b.wall_t || 2.4}"></div>` : ""}
        ${b.shape === "auto_contour" ? `<div class="fld"><label>Contour Margin</label><input type="number" id="b_cmarg" min="1.5" max="14" step="0.5" value="${b.contour_margin || 4}"></div>` : ""}
      </div>` : "";

    const printModeHtml = (!isCake && !isTwoPart && bld === "plaque") ? `
      <div class="fld"><label>Print Mode</label>
        <select id="b_pm">
          <option value="raised">Raised Relief (Classic Top)</option>
          <option value="face_down">Face-Down AMS (Glass PEI Top)</option>
          <option value="recessed">Recessed / Engraved</option>
          <option value="snap_fit">Snap-Fit Inlays (No AMS!)</option>
        </select>
      </div>` : "";

    const accOpts = isStandSign ? `
          <option value="stand">Angled Display Stand Foot</option>
          <option value="none">None (Flat / Wall Plaque)</option>
    ` : isCardHolder ? `
          <option value="card_cradle">Business Card Cradle</option>
          <option value="none">None (Backplate Only)</option>
    ` : isBookmark ? `
          <option value="bookmark_clip">Bookmark Page Clip (U-Slot)</option>
          <option value="none">None (Solid Bookmark)</option>
    ` : isCoaster ? `
          <option value="none">Single Coaster Only</option>
          <option value="coaster_stacker">+ 4-Coaster Stacker Holder</option>
    ` : `
          <option value="none">None</option>
          <option value="stand">Angled Display Stand Foot</option>
          <option value="card_cradle">Business Card Cradle</option>
          <option value="bookmark_clip">Bookmark Page Clip</option>
    `;

    const accHtml = (!isCake && !isTwoPart && !isKeychainTpl && !isWallArt && bld === "plaque") ? `
      <div class="fld"><label>${isCoaster ? "Coaster Holder" : (isBookmark ? "Page Clip" : (isCardHolder ? "Card Tray" : (isStandSign ? "Display Stand" : "3D Accessory")))}</label>
        <select id="b_acc">${accOpts}</select>
      </div>` : "";

    const rimHtml = (!isTwoPart && !isKcStyle && !isBookmark && !isKeychainTpl && bld === "plaque") ? `
      <div class="g2" style="align-items:end;">
        <label class="chk"><input type="checkbox" id="b_rim" ${b.border_rim ? "checked" : ""}> ${isCoaster ? "Drip Rim" : "Border Rim"}</label>
        <div class="fld"><label>Rim H (mm)</label><input type="number" id="b_rimh" min="0.4" max="4" step="0.2" value="${b.rim_h || 1.0}"></div>
      </div>` : "";

    box.innerHTML = `
      <div class="sec-h"><span>⚙️ 3D Base Settings</span></div>
      <div style="font-size:10.5px;font-weight:700;color:#38bdf8;background:#0ea5e918;border:1px solid #0ea5e944;border-radius:6px;padding:5px 8px;">${modeBadges[bld] || "🎨 Custom 3D"}</div>
      ${kcStyleHtml}
      ${bld !== "paracord_beads" ? `<div class="fld"><label style="display:flex;justify-content:space-between;align-items:center;"><span>Base Shape</span><button type="button" class="tbtn" id="btnQuickContour" style="padding:1px 6px;font-size:9.5px;">Sticker Outline</button></label><select id="b_shape">${shapeOpts}</select></div>` : ""}
      <div class="g3">
        <div class="fld"><label>Width</label><input type="number" id="b_w" min="20" max="240" value="${b.w}"></div>
        <div class="fld"><label>Height</label><input type="number" id="b_h" min="20" max="240" value="${b.h}"></div>
        <div class="fld"><label>Thick</label><input type="number" id="b_t" min="1.2" max="20" step="0.2" value="${b.t}"></div>
      </div>
      ${extraNumHtml}
      <div class="g3">
        <div class="fld"><label>Corner R</label><input type="number" id="b_cr" min="0" max="40" value="${b.corner_r}"></div>
        <div class="fld"><label>Bevel (mm)</label><input type="number" id="b_bevel" min="0" max="1.5" step="0.1" value="${b.bevel_mm || 0}"></div>
        ${isMono ? `<div class="fld"><label>Geometry</label><div style="padding:5px 7px;border-radius:6px;background:#0f172a;border:1px solid #334155;color:#94a3b8;font-size:11px;">1-Color</div></div>` : `<div class="fld"><label>Base Color</label><input type="color" id="b_col" value="${b.color}"></div>`}
      </div>
      ${printModeHtml}
      ${accHtml}
      ${rimHtml}
      <div id="freeformBar" style="display:${b.shape === "freeform" ? "flex" : "none"};gap:6px;margin-top:4px;">
        <button type="button" class="tbtn ${drawFreeMode ? "active" : "pri"}" id="btnDrawFree" style="flex:1;justify-content:center;">${drawFreeMode ? "✏️ Drawing... (Drag on Canvas)" : "✏️ Draw Freeform Base"}</button>
      </div>
    `;
    const bind = (id, fn) => { const el = box.querySelector("#" + id); if (el) { el.oninput = fn; el.onchange = fn; } };
    if (box.querySelector("#b_kcstyle")) {
      box.querySelector("#b_kcstyle").value = bld;
      box.querySelector("#b_kcstyle").onchange = e => {
        pushUndo(); b.builder = e.target.value;
        if (b.builder === "standup_3d" && b.t < 10) b.t = 14.0;
        if (b.builder === "flexi_pip" && b.t < 4.0) b.t = 4.6;
        if (b.builder === "plaque" && b.t > 8) b.t = 3.2;
        refreshAll();
      };
    }
    if (box.querySelector("#b_shape")) {
      box.querySelector("#b_shape").value = b.shape;
      bind("b_shape", e => {
        b.shape = e.target.value;
        if (b.shape === "freeform") {
          drawFreeMode = true;
          showStatus("✏️ Click and drag on the canvas to draw your custom freeform 3D base shape!", "");
        } else {
          drawFreeMode = false;
        }
        refreshAll();
      });
    }
    if (box.querySelector("#b_pm")) { box.querySelector("#b_pm").value = b.print_mode; bind("b_pm", e => { b.print_mode = e.target.value; drawStage(); }); }
    if (box.querySelector("#b_acc")) { box.querySelector("#b_acc").value = b.accessory; bind("b_acc", e => { b.accessory = e.target.value; drawStage(); }); }
    if (box.querySelector("#b_depth")) bind("b_depth", e => { b.box_depth = Math.max(14, Math.min(120, parseFloat(e.target.value) || 28)); drawStage(); });
    if (box.querySelector("#b_wall")) bind("b_wall", e => { b.wall_t = Math.max(1.6, Math.min(5, parseFloat(e.target.value) || 2.4)); drawStage(); });
    if (box.querySelector("#b_fsegs")) bind("b_fsegs", e => { b.flexi_segs = Math.max(3, Math.min(8, parseInt(e.target.value, 10) || 4)); drawStage(); });
    if (box.querySelector("#b_cmarg")) bind("b_cmarg", e => { b.contour_margin = Math.max(1.5, parseFloat(e.target.value) || 4); drawStage(); });
    const bdf = box.querySelector("#btnDrawFree");
    if (bdf) bdf.onclick = () => {
      drawFreeMode = !drawFreeMode;
      showStatus(drawFreeMode ? "✏️ Click and drag on the canvas to draw your custom freeform base!" : "Ready", "");
      refreshAll();
    };
    bind("b_w", e => { b.w = Math.max(20, parseFloat(e.target.value) || 60); drawStage(); });
    bind("b_h", e => { b.h = Math.max(20, parseFloat(e.target.value) || 30); drawStage(); });
    bind("b_t", e => { b.t = Math.max(1.2, parseFloat(e.target.value) || 3.0); drawStage(); });
    bind("b_cr", e => { b.corner_r = Math.max(0, parseFloat(e.target.value) || 0); drawStage(); });
    bind("b_bevel", e => { b.bevel_mm = Math.max(0, Math.min(1.5, parseFloat(e.target.value) || 0)); drawStage(); });
    const bqc = box.querySelector("#btnQuickContour");
    if (bqc) bqc.onclick = () => { pushUndo(); b.shape = "auto_contour"; b.contour_margin = b.contour_margin || 4; refreshAll(); };
    bind("b_col", e => { b.color = e.target.value; drawStage(); });
    bind("b_rim", e => { b.border_rim = e.target.checked; drawStage(); });
    bind("b_rimh", e => { b.rim_h = Math.max(0.4, parseFloat(e.target.value) || 1.0); drawStage(); });
    return;
  }

  let extra = "";
  if (l.type === "text") {
    extra = `
      <div class="fld"><label>Text (multi-line supported)</label><textarea id="e_txt" rows="2"></textarea></div>
      <div class="g2">
        <div class="fld"><label>Font</label>
          <select id="e_font"><option value="sans">Bold Sans</option><option value="impact">Impact Display</option><option value="serif">Classic Serif</option><option value="mono">Tech Mono</option><option value="script">Brush Script</option></select>
        </div>
        <div style="display:flex;flex-direction:column;gap:4px;justify-content:center;padding-top:10px;">
          <label class="chk"><input type="checkbox" id="e_bold" ${l.bold !== false ? "checked" : ""}> Bold</label>
          <label class="chk"><input type="checkbox" id="e_ital" ${l.italic ? "checked" : ""}> Italic</label>
        </div>
      </div>
      <div class="g2" style="align-items:center;">
        <button type="button" class="tbtn" id="btnUpFont" style="justify-content:center;">🔤 Upload .TTF / .OTF</button>
        ${l.font_id && customFonts[l.font_id] ? `<button type="button" class="tbtn danger" id="btnClrFont" style="justify-content:center;">Reset (${customFonts[l.font_id].name.slice(0,12)})</button>` : `<span style="font-size:10px;color:#64748b;">Built-in or Custom</span>`}
      </div>`;
  } else if (l.type === "qr") {
    extra = `
      <div class="fld"><label>QR URL / Text / Wi-Fi</label><textarea id="e_qr" rows="2"></textarea></div>
      <button type="button" class="tbtn" id="btnWifiHelp" style="width:100%;justify-content:center;">📶 Insert Wi-Fi QR Format</button>`;
  } else if (l.type === "icon") {
    extra = `
      <div class="fld"><label>Icon</label>
        <select id="e_ic">
          ${Object.keys(ICON_GLYPHS).map(k => `<option value="${k}">${ICON_GLYPHS[k]} ${k}</option>`).join("")}
          <option value="custom">Custom Uploaded</option>
        </select>
      </div>
      <button type="button" class="tbtn" id="btnUpCustIc" style="width:100%;justify-content:center;">📤 Upload Custom PNG/SVG</button>`;
  } else if (l.type === "shape") {
    extra = `
      <div class="fld"><label>Shape</label>
        <select id="e_sh"><option value="rounded_rect">Rounded Rect</option><option value="circle">Circle / Hole</option><option value="star">Star</option><option value="heart">Heart</option><option value="hexagon">Hexagon</option><option value="frame">Border Frame</option></select>
      </div>
      <label class="chk"><input type="checkbox" id="e_thru" ${l.through !== false ? "checked" : ""}> Through-Hole (when Cut)</label>`;
  } else if (l.type === "image") {
    extra = `
      <button type="button" class="tbtn pri" id="btnUpLayerImg" style="width:100%;justify-content:center;">📤 Upload / Replace Image</button>
      <div class="g2">
        <div class="fld"><label>Colors (2-20)</label><input type="number" id="e_ic_cols" min="2" max="20" value="${l.img_colors || 4}"></div>
        <div class="fld"><label>BG Tol</label><input type="number" id="e_ic_bgt" min="4" max="80" value="${l.img_bgtol || 16}"></div>
      </div>
      <label class="chk"><input type="checkbox" id="e_ic_rem" ${l.img_rembg !== false ? "checked" : ""}> Auto-remove Background</label>
      ${isMonoKit() ? `<div class="fld"><label>Relief Extraction</label>
        <select id="e_rmode">
          <option value="dark">Auto Smart (Badges &amp; Color Logos)</option>
          <option value="silhouette">Full Silhouette (Keep White Too)</option>
          <option value="light">Inverted (White / Bright Detail)</option>
        </select>
      </div>` : ""}`;
  } else if (l.type === "loop") {
    extra = `
      <div class="g2">
        <div class="fld"><label>Outer Ø (mm)</label><input type="number" id="e_od" min="6" max="20" step="0.4" value="${l.od || 10.4}"></div>
        <div class="fld"><label>Hole Ø (mm)</label><input type="number" id="e_id" min="2" max="14" step="0.2" value="${l.id_mm || 4.8}"></div>
      </div>`;
  } else if (l.type === "hole") {
    const rH = Math.max(l.diam || 5, l.rim_od || 0) * 0.5;
    const warnH = (Math.abs(l.x) + rH > scene.base.w * 0.5 - 1.8) || (Math.abs(l.y) + rH > scene.base.h * 0.5 - 1.8);
    extra = `
      ${warnH ? `<div class="warn-box">⚠️ Edge clearance &lt; 1.8 mm! Move inward to avoid weak wall.</div>` : ""}
      <div class="g2">
        <div class="fld"><label>Hole Ø (mm)</label><input type="number" id="e_hdiam" min="1.5" max="40" step="0.5" value="${l.diam || 5.0}"></div>
        <div class="fld"><label>Eyelet Rim Ø</label><input type="number" id="e_hrim" min="0" max="50" step="0.5" value="${l.rim_od || 0}"></div>
      </div>
      <div class="g2" style="align-items:center;">
        <label class="chk"><input type="checkbox" id="e_hthru" ${l.through !== false ? "checked" : ""}> Through-Hole</label>
        ${l.through === false ? `<div class="fld"><label>Depth (mm)</label><input type="number" id="e_hdep" min="0.6" max="15" step="0.2" value="${l.depth || 2.0}"></div>` : ""}
      </div>`;
  } else if (l.type === "nfc") {
    const dCur = l.custom_diam || NFC_DIAMS[l.preset || "nfc_25_recess"] || 25.6;
    const warnN = (Math.abs(l.x) + dCur * 0.5 > scene.base.w * 0.5 - 1.8) || (Math.abs(l.y) + dCur * 0.5 > scene.base.h * 0.5 - 1.8);
    extra = `
      ${warnN ? `<div class="warn-box">⚠️ Pocket &lt; 1.8 mm from base border!</div>` : ""}
      <div class="fld"><label>NFC / Magnet Preset</label>
        <select id="e_nfc">
          <option value="nfc_25_recess">NFC 25mm Recess + Cap</option>
          <option value="nfc_30_recess">NFC 30mm Recess + Cap</option>
          <option value="nfc_25_embed">NFC 25mm Sealed Cavity</option>
          <option value="mag_6x2">Magnet 6×2mm Recess</option>
          <option value="mag_8x3">Magnet 8×3mm Recess</option>
          <option value="mag_10x2">Magnet 10×2mm Recess</option>
        </select>
      </div>
      <div class="g2">
        <div class="fld"><label>Custom Ø (mm)</label><input type="number" id="e_ndiam" min="4" max="50" step="0.2" value="${dCur}"></div>
        <div class="fld"><label>Depth (mm)</label><input type="number" id="e_ndep" min="0.4" max="12" step="0.2" value="${l.custom_depth || 1.2}"></div>
      </div>
      <label class="chk"><input type="checkbox" id="e_nemb" ${l.embedded ? "checked" : ""}> Sealed Cavity (Pause-to-Insert)</label>`;
  }

  const showStyle = (l.type !== "loop" && l.type !== "nfc" && l.type !== "hole");
  box.innerHTML = `
    <div class="sec-h"><span>✨ ${l.type.toUpperCase()}</span><button type="button" class="tbtn" id="btnBackBase" style="padding:2px 6px;font-size:10px;">Base ↗</button></div>
    ${extra}
    ${showStyle ? `
    <div class="g3">
      <div class="fld"><label>Mode</label><select id="e_mode"><option value="raise">Raise</option><option value="flush">Flush AMS</option><option value="cut">Cut / Hole</option></select></div>
      <div class="fld"><label>Depth/H</label><input type="number" id="e_zh" min="0.4" max="6" step="0.2" value="${l.z_h || 0.8}"></div>
      <div class="fld"><label>Color</label><input type="color" id="e_col" value="${l.color || "#38BDF8"}"></div>
    </div>` : ""}
    <div class="g3">
      <div class="fld"><label>X (mm)</label><input type="number" id="e_x" step="0.5" value="${Number(l.x).toFixed(1)}"></div>
      <div class="fld"><label>Y (mm)</label><input type="number" id="e_y" step="0.5" value="${Number(l.y).toFixed(1)}"></div>
      <div class="fld"><label>Rot °</label><input type="number" id="e_rot" step="5" value="${Math.round(l.rot || 0)}"></div>
    </div>
    ${showStyle ? `
    <div class="g2">
      <div class="fld"><label>W (mm)</label><input type="number" id="e_w" min="2" max="220" step="1" value="${Math.round(l.w)}"></div>
      <div class="fld"><label>H (mm)</label><input type="number" id="e_h" min="2" max="220" step="1" value="${Math.round(l.h)}"></div>
    </div>` : ""}
    <div class="g2" style="margin-top:4px;">
      <button type="button" class="tbtn" id="btnDup" style="justify-content:center;">📋 Duplicate</button>
      <button type="button" class="tbtn danger" id="btnDel" style="justify-content:center;">🗑️ Delete</button>
    </div>
  `;

  box.querySelector("#btnBackBase").onclick = () => { selId = null; refreshAll(); };
  box.querySelector("#btnDup").onclick = () => {
    pushUndo();
    const copy = JSON.parse(JSON.stringify(l));
    copy.id = mkId(); copy.x += 5; copy.y -= 5;
    scene.layers.push(copy); selId = copy.id;
    if (copy.type === "qr") requestQR(copy);
    refreshAll();
  };
  box.querySelector("#btnDel").onclick = () => {
    pushUndo();
    scene.layers = scene.layers.filter(x => x.id !== l.id);
    selId = null; refreshAll();
  };

  const bnd = (id, fn) => { const el = box.querySelector("#" + id); if (el) { el.oninput = fn; el.onchange = fn; } };
  bnd("e_x", e => { l.x = parseFloat(e.target.value) || 0; drawStage(); });
  bnd("e_y", e => { l.y = parseFloat(e.target.value) || 0; drawStage(); });
  bnd("e_rot", e => { l.rot = parseFloat(e.target.value) || 0; drawStage(); });
  if (showStyle) {
    box.querySelector("#e_mode").value = l.mode || "raise";
    bnd("e_mode", e => { l.mode = e.target.value; drawStage(); renderLayersList(); });
    bnd("e_zh", e => { l.z_h = Math.max(0.4, parseFloat(e.target.value) || 0.8); });
    bnd("e_col", e => { l.color = e.target.value; drawStage(); renderLayersList(); });
    bnd("e_w", e => { l.w = Math.max(2, parseFloat(e.target.value) || 10); drawStage(); });
    bnd("e_h", e => { l.h = Math.max(2, parseFloat(e.target.value) || 10); drawStage(); });
  }
  if (l.type === "text") {
    box.querySelector("#e_txt").value = l.text || "";
    box.querySelector("#e_font").value = l.font || "sans";
    bnd("e_txt", e => { l.text = e.target.value; drawStage(); renderLayersList(); });
    bnd("e_font", e => { l.font = e.target.value; drawStage(); });
    bnd("e_bold", e => { l.bold = e.target.checked; drawStage(); });
    bnd("e_ital", e => { l.italic = e.target.checked; drawStage(); });
    const buf = box.querySelector("#btnUpFont");
    if (buf) buf.onclick = () => { pendingFontTargetId = l.id; document.getElementById("fontUpload").click(); };
    const bcf = box.querySelector("#btnClrFont");
    if (bcf) bcf.onclick = () => { delete l.font_id; refreshAll(); };
  } else if (l.type === "qr") {
    box.querySelector("#e_qr").value = l.qr_text || "";
    let qrT = null;
    bnd("e_qr", e => { l.qr_text = e.target.value; clearTimeout(qrT); qrT = setTimeout(() => requestQR(l), 180); });
    box.querySelector("#btnWifiHelp").onclick = () => {
      l.qr_text = "WIFI:T:WPA;S:MyWiFi;P:MyPassword;;";
      box.querySelector("#e_qr").value = l.qr_text; requestQR(l);
    };
  } else if (l.type === "icon") {
    box.querySelector("#e_ic").value = l.icon || "star";
    bnd("e_ic", e => { l.icon = e.target.value; drawStage(); renderLayersList(); });
    box.querySelector("#btnUpCustIc").onclick = () => { pendingImgTargetId = l.id; document.getElementById("iconUpload").click(); };
  } else if (l.type === "shape") {
    box.querySelector("#e_sh").value = l.shape || "rounded_rect";
    bnd("e_sh", e => { l.shape = e.target.value; drawStage(); renderLayersList(); });
    bnd("e_thru", e => { l.through = e.target.checked; });
  } else if (l.type === "image") {
    box.querySelector("#btnUpLayerImg").onclick = () => { pendingImgTargetId = l.id; document.getElementById("imgUpload").click(); };
    let imT = null;
    const reqRe = () => {
      if (!l.img_id) return;
      clearTimeout(imT);
      imT = setTimeout(() => sendMsg({action:"repreview_layer_img", img_id:l.img_id, layer_id:l.id, img_colors:l.img_colors||4, img_bgtol:l.img_bgtol||16, img_rembg:l.img_rembg!==false}), 180);
    };
    bnd("e_ic_cols", e => { l.img_colors = parseInt(e.target.value,10)||4; reqRe(); });
    bnd("e_ic_bgt", e => { l.img_bgtol = parseFloat(e.target.value)||16; reqRe(); });
    bnd("e_ic_rem", e => { l.img_rembg = e.target.checked; reqRe(); });
    if (box.querySelector("#e_rmode")) { box.querySelector("#e_rmode").value = l.relief_mode || "dark"; bnd("e_rmode", e => { l.relief_mode = e.target.value; drawStage(); }); }
  } else if (l.type === "loop") {
    bnd("e_od", e => { l.od = Math.max(6, parseFloat(e.target.value)||10.4); drawStage(); });
    bnd("e_id", e => { l.id_mm = Math.max(2, parseFloat(e.target.value)||4.8); drawStage(); });
  } else if (l.type === "hole") {
    bnd("e_hdiam", e => { l.diam = Math.max(1.5, Math.min(40, parseFloat(e.target.value)||5)); l.w = l.diam; l.h = l.diam; drawStage(); renderLayersList(); });
    bnd("e_hrim", e => { l.rim_od = Math.max(0, Math.min(50, parseFloat(e.target.value)||0)); drawStage(); });
    bnd("e_hthru", e => { l.through = e.target.checked; refreshAll(); });
    if (box.querySelector("#e_hdep")) bnd("e_hdep", e => { l.depth = Math.max(0.6, parseFloat(e.target.value)||2); });
  } else if (l.type === "nfc") {
    box.querySelector("#e_nfc").value = l.preset || "nfc_25_recess";
    bnd("e_nfc", e => {
      l.preset = e.target.value;
      const d = NFC_DIAMS[l.preset] || 25.6;
      l.custom_diam = d; l.w = d; l.h = d;
      l.embedded = (l.preset === "nfc_25_embed");
      refreshAll();
    });
    bnd("e_ndiam", e => { const d = Math.max(4, Math.min(50, parseFloat(e.target.value)||25.6)); l.custom_diam = d; l.w = d; l.h = d; drawStage(); });
    bnd("e_ndep", e => { l.custom_depth = Math.max(0.4, Math.min(12, parseFloat(e.target.value)||1.2)); });
    bnd("e_nemb", e => { l.embedded = e.target.checked; });
  }
}

function updateEstimator(){
  const el = document.getElementById("estBadge");
  if (!el || !scene || !scene.base) return;
  const b = scene.base;
  const volCm3 = Math.max(1.2, (Number(b.w||60) * Number(b.h||30) * Number(b.t||3.2)) / 1000.0 * 0.55);
  const grams = Math.max(2, Math.round(volCm3 * 1.24));
  const cols = new Set([String(b.color || "#0F172A").toUpperCase()]);
  (scene.layers || []).forEach(l => { if (l.mode !== "cut" && l.color) cols.add(String(l.color).toUpperCase()); });
  el.textContent = "~" + grams + "g PLA · " + cols.size + (cols.size === 1 ? " color" : " colors") + " · 0-Error";
}
function refreshAll(){ drawStage(); renderInspector(); renderLayersList(); updateEstimator(); }

// High-res browser canvas text rasterizer -> crisp SmoothVectorizer + manifold3d typography with FULL accents!
function rasterizeTextLayer(l){
  const lines = String(l.text || "TEXT").split("\n");
  const scalePx = 5.0; // 5 px/mm -> silky smooth Marching Squares!
  const w = Math.max(40, Math.min(360, Math.round(l.w * scalePx)));
  const h = Math.max(24, Math.min(220, Math.round(l.h * scalePx)));
  const c = document.createElement("canvas"); c.width = w; c.height = h;
  const ctx = c.getContext("2d");
  const fFam = (l.font_id && customFonts[l.font_id]) ? `"${customFonts[l.font_id].cssFamily}",sans-serif` : (FONT_MAP[l.font || "sans"] || FONT_MAP.sans);
  const wt = (l.font === "impact" || l.bold === false) ? "normal" : "bold";
  const st = l.italic ? "italic " : "";
  let fsz = Math.max(12, (h / Math.max(1, lines.length)) * 0.84);
  ctx.font = st + wt + " " + fsz + "px " + fFam;
  const maxTw = Math.max(...lines.map(ln => ctx.measureText(ln).width), 1);
  if (maxTw > w * 0.94) { fsz = Math.max(10, fsz * ((w * 0.94) / maxTw)); ctx.font = st + wt + " " + fsz + "px " + fFam; }
  ctx.fillStyle = "#FFFFFF"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
  lines.forEach((ln, idx) => ctx.fillText(ln, w * 0.5, h * 0.5 + (idx - (lines.length - 1) * 0.5) * (fsz * 1.12)));
  const data = ctx.getImageData(0, 0, w, h).data;
  const alpha = new Uint8Array(w * h);
  for (let i = 0; i < w * h; i++) alpha[i] = data[i * 4 + 3] >= 135 ? 255 : 0;
  let bin = ""; for (let i = 0; i < alpha.length; i += 0x8000) bin += String.fromCharCode.apply(null, alpha.subarray(i, i + 0x8000));
  return {mask_b64: btoa(bin), mask_w: w, mask_h: h};
}

function rasterizeCharMasksForText(txt, l){
  const out = {};
  const chars = Array.from(String(txt || "ORCA").trim().slice(0, 10)).filter(c => !/\s/.test(c));
  const fFam = (l.font_id && customFonts[l.font_id]) ? `"${customFonts[l.font_id].cssFamily}",sans-serif` : (FONT_MAP[l.font || "sans"] || FONT_MAP.sans);
  const wt = (l.font === "impact" || l.bold === false) ? "normal" : "bold";
  const st = l.italic ? "italic " : "";
  chars.forEach(ch => {
    if (out[ch]) return;
    const sz = 48;
    const c = document.createElement("canvas"); c.width = sz; c.height = sz;
    const ctx = c.getContext("2d");
    ctx.font = st + wt + " 34px " + fFam;
    const tw = Math.max(1, ctx.measureText(ch).width);
    if (tw > sz * 0.84) ctx.font = st + wt + " " + Math.max(16, Math.round(34 * (sz * 0.84 / tw))) + "px " + fFam;
    ctx.fillStyle = "#FFFFFF"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
    ctx.fillText(ch, sz * 0.5, sz * 0.54);
    const data = ctx.getImageData(0, 0, sz, sz).data;
    const alpha = new Uint8Array(sz * sz);
    for (let i = 0; i < sz * sz; i++) alpha[i] = data[i * 4 + 3] >= 120 ? 255 : 0;
    let bin = ""; for (let i = 0; i < alpha.length; i += 0x8000) bin += String.fromCharCode.apply(null, alpha.subarray(i, i + 0x8000));
    out[ch] = {b64: btoa(bin), w: sz, h: sz};
  });
  return out;
}

function doExport(fmt){
  showStatus("⏳ Compiling watertight " + fmt.toUpperCase() + " with manifold3d...", "");
  const payload = JSON.parse(JSON.stringify(scene));
  payload.layers.forEach(l => {
    if (l.type === "text" && !l.hidden && !l.font_id) {
      const r = rasterizeTextLayer(l);
      l.mask_b64 = r.mask_b64; l.mask_w = r.mask_w; l.mask_h = r.mask_h;
      if (payload.base && payload.base.builder === "paracord_beads") l.char_masks = rasterizeCharMasksForText(l.text, l);
    }
  });
  sendMsg({action:"export", format:fmt, scene:payload});
}

// Add Element Buttons
document.querySelectorAll(".addbtn").forEach(btn => {
  btn.onclick = () => {
    pushUndo();
    const t = btn.getAttribute("data-add");
    const defMode = scene.base.print_mode === "face_down" ? "flush" : "raise";
    let lyr = null;
    if (t === "text") lyr = {id:mkId(),type:"text",x:0,y:0,w:46,h:14,rot:0,z_h:0.8,color:"#38BDF8",mode:defMode,text:"HELLO 3D",font:"sans",bold:true,italic:false};
    else if (t === "qr") lyr = {id:mkId(),type:"qr",x:0,y:0,w:32,h:32,rot:0,z_h:0.8,color:"#F8FAFC",mode:defMode,qr_text:"https://orcaslicer.com"};
    else if (t === "icon") lyr = {id:mkId(),type:"icon",x:0,y:0,w:16,h:16,rot:0,z_h:0.8,color:"#F59E0B",mode:defMode,icon:"heart"};
    else if (t === "shape") lyr = {id:mkId(),type:"shape",x:0,y:0,w:18,h:18,rot:0,z_h:1.0,color:"#38BDF8",mode:defMode,shape:"circle",through:true};
    else if (t === "loop") lyr = {id:mkId(),type:"loop",x:-(scene.base.w*0.5 + 4),y:0,w:10.4,h:10.4,rot:0,z_h:scene.base.t,color:scene.base.color,mode:"raise",od:10.4,id_mm:4.8};
    else if (t === "hole") lyr = {id:mkId(),type:"hole",x:-(scene.base.w*0.35),y:0,w:5.0,h:5.0,rot:0,diam:5.0,rim_od:0,through:true,depth:2.0,color:"#EF4444",mode:"cut"};
    else if (t === "nfc") lyr = {id:mkId(),type:"nfc",x:0,y:0,w:25.6,h:25.6,rot:0,z_h:0.8,color:"#F59E0B",mode:"cut",preset:"nfc_25_recess",custom_diam:25.6,custom_depth:1.2,embedded:false};
    else if (t === "image") {
      lyr = {id:mkId(),type:"image",x:0,y:0,w:30,h:30,rot:0,z_h:0.8,color:"#FFFFFF",mode:defMode,img_id:"",img_colors:4,img_bgtol:16,img_rembg:true};
      scene.layers.push(lyr); selId = lyr.id; refreshAll();
      pendingImgTargetId = lyr.id; document.getElementById("imgUpload").click();
      return;
    }
    if (lyr) {
      scene.layers.push(lyr); selId = lyr.id;
      if (lyr.type === "qr") requestQR(lyr);
      refreshAll();
    }
  };
});

// Image & Custom Icon Upload Handlers
document.getElementById("imgUpload").onchange = ev => {
  const f = ev.target.files && ev.target.files[0]; if (!f) return;
  const target = scene.layers.find(x => x.id === pendingImgTargetId);
  if (!target) return;
  const rd = new FileReader();
  rd.onload = e => {
    const img = new Image();
    img.onload = () => {
      const s = 150 / Math.max(img.width, img.height, 1);
      const tw = Math.max(16, Math.round(img.width * s)), th = Math.max(16, Math.round(img.height * s));
      const cv = document.createElement("canvas"); cv.width = tw; cv.height = th;
      const ctx = cv.getContext("2d"); ctx.drawImage(img, 0, 0, tw, th);
      const bytes = ctx.getImageData(0, 0, tw, th).data;
      let bin = ""; for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
      const imgId = "im_" + Date.now();
      target.img_id = imgId;
      target.h = Math.max(8, Math.round(target.w * (th / Math.max(1, tw))));
      sendMsg({action:"upload_layer_img", img_id:imgId, layer_id:target.id, width:tw, height:th, rgba_b64:btoa(bin), img_colors:target.img_colors||4, img_bgtol:target.img_bgtol||16, img_rembg:target.img_rembg!==false});
      ev.target.value = "";
    };
    img.src = e.target.result;
  };
  rd.readAsDataURL(f);
};

document.getElementById("iconUpload").onchange = ev => {
  const f = ev.target.files && ev.target.files[0]; if (!f) return;
  const target = scene.layers.find(x => x.id === pendingImgTargetId);
  if (!target) return;
  const rd = new FileReader();
  rd.onload = e => {
    const img = new Image();
    img.onload = () => {
      const s = 48 / Math.max(img.width, img.height, 1);
      const tw = Math.max(10, Math.round(img.width * s)), th = Math.max(10, Math.round(img.height * s));
      const cv = document.createElement("canvas"); cv.width = tw; cv.height = th;
      const ctx = cv.getContext("2d"); ctx.drawImage(img, 0, 0, tw, th);
      const d = ctx.getImageData(0, 0, tw, th).data;
      const mask = new Uint8Array(tw * th);
      let trans = 0;
      for (let i = 0; i < tw * th; i++) if (d[i*4+3] < 128) trans++;
      const hasAlpha = trans > tw * th * 0.05;
      const bgR = d[0], bgG = d[1], bgB = d[2];
      for (let i = 0; i < tw * th; i++) {
        const on = hasAlpha ? (d[i*4+3] >= 128) : (Math.max(Math.abs(d[i*4]-bgR), Math.abs(d[i*4+1]-bgG), Math.abs(d[i*4+2]-bgB)) > 24);
        mask[i] = on ? 255 : 0;
        d[i*4+3] = on ? 255 : 0;
      }
      ctx.putImageData(new ImageData(d, tw, th), 0, 0);
      customIconPrev[target.id] = cv;
      let bin = ""; for (let i = 0; i < mask.length; i += 0x8000) bin += String.fromCharCode.apply(null, mask.subarray(i, i + 0x8000));
      target.icon = "custom"; target.mask_b64 = btoa(bin); target.mask_w = tw; target.mask_h = th;
      refreshAll();
      ev.target.value = "";
    };
    img.src = e.target.result;
  };
  rd.readAsDataURL(f);
};

// Interactive Canvas Pointer Hit-Testing (Select, Move, Resize, Rotate!)
(function initCanvasDrag(){
  const cv = document.getElementById("stage");
  function getPt(ev){
    const r = cv.getBoundingClientRect();
    return {x: (ev.clientX - r.left) * (cv.width / Math.max(1, r.width)), y: (ev.clientY - r.top) * (cv.height / Math.max(1, r.height))};
  }
  cv.addEventListener("pointerdown", ev => {
    const pt = getPt(ev);
    if (drawFreeMode) {
      pushUndo();
      const mm = pxToMm(pt.x, pt.y);
      freeStroke = [[mm.x, mm.y]];
      dragOp = {mode:"freeform"};
      cv.setPointerCapture(ev.pointerId);
      drawStage(); return;
    }
    const s = getScale();
    // 1. Check Resize & Rotate handles of currently selected element
    const cur = getSel();
    if (cur && !cur.hidden && cur.type !== "loop" && cur.type !== "nfc") {
      const p = mmToPx(cur.x, cur.y);
      const ang = (backView ? -(cur.rot || 0) : (cur.rot || 0)) * Math.PI / 180;
      const dx = pt.x - p.x, dy = pt.y - p.y;
      const lx = dx * Math.cos(ang) - dy * Math.sin(ang);
      const ly = dx * Math.sin(ang) + dy * Math.cos(ang);
      const hw = cur.w * s * 0.5, hh = cur.h * s * 0.5;
      if (Math.hypot(lx - (hw + 3), ly - (hh + 3)) <= 12) {
        pushUndo();
        dragOp = {mode:"resize", id:cur.id, orig:{w:cur.w, h:cur.h, x:cur.x, y:cur.y}, startPt:pt};
        cv.setPointerCapture(ev.pointerId); return;
      }
      if (Math.hypot(lx, ly - (-hh - 18)) <= 12) {
        pushUndo();
        dragOp = {mode:"rotate", id:cur.id, center:p};
        cv.setPointerCapture(ev.pointerId); return;
      }
    }
    // 2. Hit-test layers top-to-bottom
    let hit = null;
    for (let i = scene.layers.length - 1; i >= 0; i--) {
      const l = scene.layers[i];
      if (l.hidden) continue;
      if (backView && l.type !== "nfc" && l.type !== "loop" && !(l.type === "shape" && l.mode === "cut")) continue;
      const p = mmToPx(l.x, l.y);
      const hw = Math.max(10, (l.type === "loop" ? (l.od || 10.4) : l.w) * s * 0.5 + 4);
      const hh = Math.max(10, (l.type === "loop" ? (l.od || 10.4) : l.h) * s * 0.5 + 4);
      if (Math.abs(pt.x - p.x) <= hw && Math.abs(pt.y - p.y) <= hh) { hit = l; break; }
    }
    selId = hit ? hit.id : null;
    if (hit) {
      pushUndo();
      const mm = pxToMm(pt.x, pt.y);
      dragOp = {mode:"move", id:hit.id, offX:hit.x - mm.x, offY:hit.y - mm.y};
      cv.setPointerCapture(ev.pointerId);
    }
    refreshAll();
  });

  cv.addEventListener("pointermove", ev => {
    if (!dragOp) return;
    if (dragOp.mode === "freeform") {
      const pt = getPt(ev);
      const mm = pxToMm(pt.x, pt.y);
      const last = freeStroke[freeStroke.length - 1];
      if (!last || Math.hypot(mm.x - last[0], mm.y - last[1]) >= 2.2) {
        freeStroke.push([Math.round(mm.x * 10) / 10, Math.round(mm.y * 10) / 10]);
        drawStage();
      }
      return;
    }
    const l = scene.layers.find(x => x.id === dragOp.id);
    if (!l) return;
    const pt = getPt(ev);
    const s = getScale();
    activeGuides = {x:false, y:false};
    if (dragOp.mode === "move") {
      const mm = pxToMm(pt.x, pt.y);
      let nx = mm.x + dragOp.offX, ny = mm.y + dragOp.offY;
      if (snapOn) {
        if (Math.abs(nx) < 1.8) { nx = 0; activeGuides.x = true; }
        if (Math.abs(ny) < 1.8) { ny = 0; activeGuides.y = true; }
      }
      l.x = Math.round(nx * 2) / 2;
      l.y = Math.round(ny * 2) / 2;
    } else if (dragOp.mode === "resize") {
      const dxMm = (pt.x - dragOp.startPt.x) / s;
      const dyMm = (pt.y - dragOp.startPt.y) / s;
      if (l.type === "qr" || l.type === "icon" || l.type === "image") {
        const rat = dragOp.orig.h / Math.max(1, dragOp.orig.w);
        l.w = Math.max(6, Math.round(dragOp.orig.w + dxMm * 2));
        l.h = Math.max(6, Math.round(l.w * rat));
      } else {
        l.w = Math.max(4, Math.round(dragOp.orig.w + dxMm * 2));
        l.h = Math.max(4, Math.round(dragOp.orig.h + dyMm * 2));
      }
    } else if (dragOp.mode === "rotate") {
      const ang = Math.atan2(pt.x - dragOp.center.x, -(pt.y - dragOp.center.y)) * 180 / Math.PI;
      let deg = backView ? ang : -ang;
      if (snapOn) {
        for (const a of [0, 45, 90, 135, 180, -45, -90, -135, -180]) if (Math.abs(deg - a) < 5) deg = a;
      }
      l.rot = Math.round(deg);
    }
    drawStage();
  });

  const endDrag = () => {
    if (!dragOp) return;
    if (dragOp.mode === "freeform") {
      if (freeStroke.length >= 4) {
        scene.base.shape = "freeform";
        scene.base.freeform_poly = freeStroke.slice();
        const xs = freeStroke.map(p => p[0]), ys = freeStroke.map(p => p[1]);
        scene.base.w = Math.max(24, Math.round(Math.max(...xs) - Math.min(...xs)));
        scene.base.h = Math.max(24, Math.round(Math.max(...ys) - Math.min(...ys)));
        showStatus("✅ Freeform 3D base drawn (" + freeStroke.length + " pts)!", "ok");
      }
      freeStroke = []; drawFreeMode = false;
    }
    dragOp = null; activeGuides = {x:false, y:false}; refreshAll();
  };
  cv.addEventListener("pointerup", endDrag);
  cv.addEventListener("pointercancel", endDrag);
})();

// Keyboard Shortcuts (Undo, Redo, Duplicate, Delete)
window.addEventListener("keydown", ev => {
  const tag = (document.activeElement && document.activeElement.tagName || "").toLowerCase();
  if (tag === "input" || tag === "textarea" || tag === "select") return;
  if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "z") { ev.preventDefault(); doUndo(); }
  else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "y") { ev.preventDefault(); doRedo(); }
  else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "d") {
    const l = getSel(); if (!l) return; ev.preventDefault();
    pushUndo(); const cp = JSON.parse(JSON.stringify(l)); cp.id = mkId(); cp.x += 5; cp.y -= 5;
    scene.layers.push(cp); selId = cp.id; if (cp.type === "qr") requestQR(cp); refreshAll();
  } else if (ev.key === "Delete" || ev.key === "Backspace") {
    if (!selId) return; ev.preventDefault(); pushUndo();
    scene.layers = scene.layers.filter(x => x.id !== selId); selId = null; refreshAll();
  }
});

// Topbar & Export Bindings
document.getElementById("tplSel").onchange = e => { pushUndo(); scene = makeTemplate(e.target.value); selId = null; syncAllQRs(); refreshAll(); };
document.getElementById("btnUndo").onclick = doUndo;
document.getElementById("btnRedo").onclick = doRedo;
document.getElementById("btnBaseFocus").onclick = () => { selId = null; refreshAll(); };
document.getElementById("btnSnap").onclick = e => { snapOn = !snapOn; e.target.classList.toggle("active", snapOn); };
document.getElementById("btnFlip").onclick = e => {
  backView = !backView;
  e.target.textContent = backView ? "Back (NFC)" : "Front";
  e.target.classList.toggle("active", backView);
  drawStage();
};
document.querySelectorAll(".recbtn").forEach(btn => {
  btn.onclick = () => {
    const key = btn.getAttribute("data-recipe");
    if (!key) return;
    pushUndo();
    scene = makeTemplate(key);
    const tpl = document.getElementById("tplSel");
    if (tpl) tpl.value = key;
    selId = null; syncAllQRs(); refreshAll();
    showStatus("Recipe loaded: " + btn.textContent, "ok");
  };
});
// Custom .TTF / .OTF Font Upload
document.getElementById("fontUpload").onchange = ev => {
  const f = ev.target.files && ev.target.files[0]; if (!f) return;
  const target = scene.layers.find(x => x.id === pendingFontTargetId);
  if (!target) return;
  const rd = new FileReader();
  rd.onload = async e => {
    try {
      const buf = e.target.result;
      const fid = "fnt_" + Date.now();
      const fam = "OrcaCust_" + fid;
      const ff = new FontFace(fam, buf);
      await ff.load();
      document.fonts.add(ff);
      customFonts[fid] = {name: f.name, cssFamily: fam};
      target.font_id = fid;
      const bytes = new Uint8Array(buf);
      let bin = "";
      for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
      sendMsg({action:"upload_font", font_id:fid, font_name:f.name, font_b64:btoa(bin)});
      refreshAll();
      showStatus("✅ Font loaded: " + f.name, "ok");
    } catch (err) {
      showStatus("⚠️ Could not load font: " + err.message, "err");
    }
    ev.target.value = "";
  };
  rd.readAsArrayBuffer(f);
};

// Real 3D Shaded Orbit Viewport
function request3DPreview(){
  showStatus("⏳ Generating 3D preview mesh...", "");
  const payload = JSON.parse(JSON.stringify(scene));
  payload.layers.forEach(l => {
    if (l.type === "text" && !l.hidden && !l.font_id) {
      const r = rasterizeTextLayer(l);
      l.mask_b64 = r.mask_b64; l.mask_w = r.mask_w; l.mask_h = r.mask_h;
      if (payload.base && payload.base.builder === "paracord_beads") l.char_masks = rasterizeCharMasksForText(l.text, l);
    }
  });
  sendMsg({action:"preview_3d", scene:payload});
}

function draw3DStage(){
  const cv = document.getElementById("stage3d");
  const ctx = cv.getContext("2d");
  const W = cv.width, H = cv.height;
  ctx.clearRect(0, 0, W, H);
  ctx.fillStyle = "#080e1a"; ctx.fillRect(0, 0, W, H);
  if (!preview3dData || !preview3dData.parts || !preview3dData.parts.length) {
    ctx.fillStyle = "#94a3b8"; ctx.font = "13px system-ui,sans-serif"; ctx.textAlign = "center";
    ctx.fillText("Loading 3D preview...", W * 0.5, H * 0.5);
    return;
  }
  const bMin = preview3dData.bounds.min, bMax = preview3dData.bounds.max;
  const cx = 0.5 * (bMin[0] + bMax[0]), cy = 0.5 * (bMin[1] + bMax[1]), cz = 0.5 * (bMin[2] + bMax[2]);
  const span = Math.max(25, bMax[0] - bMin[0], bMax[1] - bMin[1], bMax[2] - bMin[2]);
  const sc = Math.min(W, H) * 0.66 / span * cam3d.zoom;
  const cyaw = Math.cos(cam3d.yaw), syaw = Math.sin(cam3d.yaw);
  const cpch = Math.cos(cam3d.pitch), spch = Math.sin(cam3d.pitch);
  const proj = (x, y, z) => {
    const dx = x - cx, dy = y - cy, dz = z - cz;
    const x1 = dx * cyaw - dy * syaw;
    const y1 = dx * syaw + dy * cyaw;
    const y2 = y1 * cpch - dz * spch;
    const z2 = y1 * spch + dz * cpch;
    return [W * 0.5 + x1 * sc, H * 0.52 - z2 * sc, y2];
  };
  ctx.strokeStyle = "rgba(56,189,248,0.12)"; ctx.lineWidth = 1;
  const gHalf = Math.ceil(span * 0.65 / 10) * 10;
  for (let g = -gHalf; g <= gHalf; g += 10) {
    const a = proj(cx + g, cy - gHalf, 0), b = proj(cx + g, cy + gHalf, 0);
    ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke();
    const c = proj(cx - gHalf, cy + g, 0), d = proj(cx + gHalf, cy + g, 0);
    ctx.beginPath(); ctx.moveTo(c[0], c[1]); ctx.lineTo(d[0], d[1]); ctx.stroke();
  }
  const lx = 0.38, ly = -0.52, lz = 0.76;
  const faces = [];
  preview3dData.parts.forEach((p, pIdx) => {
    const zOff = pIdx === 0 ? 0 : cam3d.explode * (0.4 + pIdx * 0.5);
    const v = p.v, f = p.f, hx = p.hex || "#38BDF8";
    const r0 = parseInt(hx.slice(1,3),16)||120, g0 = parseInt(hx.slice(3,5),16)||140, b0 = parseInt(hx.slice(5,7),16)||180;
    const pv = new Array(v.length);
    for (let i = 0; i < v.length; i++) pv[i] = proj(v[i][0], v[i][1], v[i][2] + zOff);
    for (let i = 0; i < f.length; i++) {
      const a = f[i][0], b = f[i][1], c = f[i][2];
      const pa = pv[a], pb = pv[b], pc = pv[c];
      const ux = pb[0] - pa[0], uy = pb[1] - pa[1], vx = pc[0] - pa[0], vy = pc[1] - pa[1];
      if (ux * vy - uy * vx > 0) continue;
      const va = v[a], vb = v[b], vc = v[c];
      const e1x = vb[0]-va[0], e1y = vb[1]-va[1], e1z = vb[2]-va[2];
      const e2x = vc[0]-va[0], e2y = vc[1]-va[1], e2z = vc[2]-va[2];
      let nx = e1y*e2z - e1z*e2y, ny = e1z*e2x - e1x*e2z, nz = e1x*e2y - e1y*e2x;
      const nl = Math.hypot(nx, ny, nz) || 1;
      nx /= nl; ny /= nl; nz /= nl;
      const diff = Math.max(0.22, Math.min(1.0, 0.34 + 0.66 * Math.max(0, nx*lx + ny*ly + nz*lz)));
      const depth = (pa[2] + pb[2] + pc[2]) / 3;
      faces.push({d: depth, p: [pa, pb, pc], col: `rgb(${Math.round(r0*diff)},${Math.round(g0*diff)},${Math.round(b0*diff)})`});
    }
  });
  faces.sort((a, b) => b.d - a.d);
  for (let i = 0; i < faces.length; i++) {
    const fc = faces[i];
    ctx.beginPath();
    ctx.moveTo(fc.p[0][0], fc.p[0][1]);
    ctx.lineTo(fc.p[1][0], fc.p[1][1]);
    ctx.lineTo(fc.p[2][0], fc.p[2][1]);
    ctx.closePath();
    ctx.fillStyle = fc.col; ctx.fill();
  }
}

(function init3DOrbit(){
  const cv = document.getElementById("stage3d");
  let drag3 = null;
  cv.addEventListener("pointerdown", ev => { drag3 = {x: ev.clientX, y: ev.clientY, yaw: cam3d.yaw, pitch: cam3d.pitch}; cv.setPointerCapture(ev.pointerId); });
  cv.addEventListener("pointermove", ev => {
    if (!drag3) return;
    cam3d.yaw = drag3.yaw + (ev.clientX - drag3.x) * 0.01;
    cam3d.pitch = Math.max(-1.45, Math.min(1.45, drag3.pitch + (ev.clientY - drag3.y) * 0.01));
    draw3DStage();
  });
  cv.addEventListener("pointerup", () => { drag3 = null; });
  cv.addEventListener("wheel", ev => { ev.preventDefault(); cam3d.zoom = Math.max(0.35, Math.min(3.5, cam3d.zoom * (ev.deltaY > 0 ? 0.92 : 1.08))); draw3DStage(); }, {passive:false});
})();

function setViewMode(m){
  viewMode = m;
  document.getElementById("btnView2D").classList.toggle("active", m === "2d");
  document.getElementById("btnView3D").classList.toggle("active", m === "3d");
  document.getElementById("stage").style.display = m === "2d" ? "block" : "none";
  document.getElementById("stage3d").style.display = m === "3d" ? "block" : "none";
  document.getElementById("bar3d").classList.toggle("show", m === "3d");
  document.getElementById("hudInfo").textContent = m === "3d" ? "Drag to orbit 3D · Scroll to zoom · Explode Z to inspect layers" : "Click to select · Drag to move · Corner to resize · Top dot to rotate";
  if (m === "3d") request3DPreview();
  else drawStage();
}
document.getElementById("btnView2D").onclick = () => setViewMode("2d");
document.getElementById("btnView3D").onclick = () => setViewMode("3d");
document.getElementById("btnRef3D").onclick = () => request3DPreview();
document.getElementById("explodeZ").oninput = e => { cam3d.explode = parseFloat(e.target.value) || 0; draw3DStage(); };
document.querySelectorAll("#bar3d [data-cam]").forEach(b => {
  b.onclick = () => {
    document.querySelectorAll("#bar3d [data-cam]").forEach(x => x.classList.remove("active"));
    b.classList.add("active");
    const c = b.getAttribute("data-cam");
    if (c === "orbit") { cam3d.yaw = -0.62; cam3d.pitch = 0.58; }
    else if (c === "top") { cam3d.yaw = 0.0; cam3d.pitch = 1.45; }
    else if (c === "front") { cam3d.yaw = 0.0; cam3d.pitch = 0.05; }
    else if (c === "bottom") { cam3d.yaw = 0.0; cam3d.pitch = -1.45; }
    draw3DStage();
  };
});

// Batch Modal with Live Visual Plate Preview
let toastTimer = null;
function showToast(htmlMsg){
  const el = document.getElementById("toastBanner");
  document.getElementById("toastText").innerHTML = htmlMsg;
  el.classList.add("show");
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => el.classList.remove("show"), 6500);
}
document.getElementById("btnCloseToast").onclick = () => document.getElementById("toastBanner").classList.remove("show");

function parseBatchLines(){
  return String(document.getElementById("batchRows").value || "")
    .split(/\r?\n/).map(s => s.trim()).filter(Boolean).slice(0, 30)
    .map(s => {
      const idx = s.indexOf("|");
      return idx >= 0 ? {name: s.slice(0, idx).trim(), qr: s.slice(idx + 1).trim()} : {name: s, qr: ""};
    });
}
function drawBatchPreview(){
  const cv = document.getElementById("batchPrevCv");
  if (!cv || !scene) return;
  const ctx = cv.getContext("2d");
  const W = cv.width, H = cv.height;
  ctx.clearRect(0, 0, W, H);
  ctx.fillStyle = "#080e1a"; ctx.fillRect(0, 0, W, H);
  const items = parseBatchLines();
  const bedW = Math.max(120, parseFloat(document.getElementById("batchBedW").value) || 250);
  const bedH = Math.max(120, parseFloat(document.getElementById("batchBedH").value) || 210);
  const sp = Math.max(2, parseFloat(document.getElementById("batchSpacing").value) || 8);
  const iw = Math.max(16, Number(scene.base.w || 72));
  const ih = Math.max(16, Number(scene.base.h || 32));
  const sc = Math.min((W - 16) / bedW, (H - 16) / bedH);
  const ox = (W - bedW * sc) * 0.5, oy = (H - bedH * sc) * 0.5;
  ctx.strokeStyle = "rgba(56,189,248,0.35)"; ctx.lineWidth = 1.2;
  ctx.strokeRect(ox, oy, bedW * sc, bedH * sc);
  let cx = sp * 0.5, cy = sp * 0.5, fits = 0;
  const txtLyr = (scene.layers || []).find(l => !l.hidden && l.type === "text");
  const accCol = (txtLyr && txtLyr.color) || "#38BDF8";
  items.forEach((it, idx) => {
    if (cx + iw > bedW) { cx = sp * 0.5; cy += ih + sp; }
    const x = ox + cx * sc, y = oy + (bedH - cy - ih) * sc;
    const w = iw * sc, h = ih * sc;
    ctx.save();
    ctx.fillStyle = scene.base.color || "#1e293b";
    ctx.strokeStyle = cy + ih <= bedH ? "#94a3b8" : "#f59e0b";
    ctx.lineWidth = 1;
    ctx.beginPath(); ctx.roundRect ? ctx.roundRect(x, y, w, h, Math.min(w, h) * 0.2) : ctx.rect(x, y, w, h);
    ctx.fill(); ctx.stroke();
    ctx.fillStyle = accCol;
    ctx.font = "bold " + Math.max(7, Math.min(12, h * 0.42)) + "px system-ui,sans-serif";
    ctx.textAlign = "center"; ctx.textBaseline = "middle";
    ctx.fillText((it.name || ("#" + (idx + 1))).slice(0, 12), x + w * 0.5, y + h * 0.5, Math.max(8, w - 4));
    ctx.restore();
    cx += iw + sp;
    if (cy + ih <= bedH) fits++;
  });
  document.getElementById("batchMeta").textContent = items.length + " items (" + fits + " on plate 1 · " + Math.round(bedW) + "×" + Math.round(bedH) + "mm)";
}
document.getElementById("btnBatchModal").onclick = () => { drawBatchPreview(); document.getElementById("batchModal").classList.add("show"); };
document.getElementById("btnCloseBatch").onclick = () => document.getElementById("batchModal").classList.remove("show");
document.getElementById("btnBatchCancel").onclick = () => document.getElementById("batchModal").classList.remove("show");
["batchRows","batchSpacing","batchBedW","batchBedH"].forEach(id => {
  document.getElementById(id).addEventListener("input", drawBatchPreview);
});
document.getElementById("btnBatchGo").onclick = () => {
  const items = parseBatchLines();
  if (!items.length) { showStatus("⚠️ Enter at least 1 line in Batch Generator.", "err"); return; }
  const bedW = Math.max(120, parseFloat(document.getElementById("batchBedW").value) || 250);
  const bedH = Math.max(120, parseFloat(document.getElementById("batchBedH").value) || 210);
  const sp = Math.max(2, parseFloat(document.getElementById("batchSpacing").value) || 8);
  const txtLyr = (scene.layers || []).find(l => !l.hidden && l.type === "text");
  const rowsPayload = items.map(it => {
    const out = {name: it.name, qr: it.qr};
    if (txtLyr && it.name && !txtLyr.font_id) {
      const tmp = Object.assign({}, txtLyr, {text: it.name});
      const r = rasterizeTextLayer(tmp);
      out.mask_b64 = r.mask_b64; out.mask_w = r.mask_w; out.mask_h = r.mask_h;
      if (scene.base && scene.base.builder === "paracord_beads") out.char_masks = rasterizeCharMasksForText(it.name, tmp);
    }
    return out;
  });
  document.getElementById("batchModal").classList.remove("show");
  showStatus("⏳ Packing " + items.length + " items with rectpack + manifold3d...", "");
  const payload = JSON.parse(JSON.stringify(scene));
  const forceRaised = !!document.getElementById("batchRaised").checked;
  sendMsg({action:"batch_export", scene:payload, rows:rowsPayload, bed_w:bedW, bed_h:bedH, spacing:sp, force_raised:forceRaised});
};

// Portable Projects Gallery + .JSON Export/Import
function getProjectsDict(){
  try { return JSON.parse(localStorage.getItem("orca_cust_v35_projects") || "{}"); } catch(e) { return {}; }
}
function renderProjectsList(){
  const box = document.getElementById("projListBox");
  const dict = getProjectsDict();
  const keys = Object.keys(dict);
  if (!keys.length) { box.innerHTML = '<div style="font-size:11px;color:#64748b;padding:6px;">No named projects saved yet.</div>'; return; }
  box.innerHTML = "";
  keys.forEach(k => {
    const row = document.createElement("div"); row.className = "proj-row";
    const nm = document.createElement("span"); nm.textContent = k; nm.style.fontWeight = "600";
    const btns = document.createElement("div"); btns.style.display = "flex"; btns.style.gap = "5px";
    const bLd = document.createElement("button"); bLd.type = "button"; bLd.className = "tbtn"; bLd.textContent = "Load";
    bLd.onclick = () => { pushUndo(); scene = JSON.parse(JSON.stringify(dict[k])); selId = null; syncAllQRs(); refreshAll(); document.getElementById("projModal").classList.remove("show"); showStatus("📂 Loaded: " + k, "ok"); };
    const bDl = document.createElement("button"); bDl.type = "button"; bDl.className = "tbtn danger"; bDl.textContent = "✕";
    bDl.onclick = () => { const d = getProjectsDict(); delete d[k]; localStorage.setItem("orca_cust_v35_projects", JSON.stringify(d)); renderProjectsList(); };
    btns.appendChild(bLd); btns.appendChild(bDl);
    row.appendChild(nm); row.appendChild(btns);
    box.appendChild(row);
  });
}
document.getElementById("btnProjModal").onclick = () => { renderProjectsList(); document.getElementById("projModal").classList.add("show"); };
document.getElementById("btnCloseProj").onclick = () => document.getElementById("projModal").classList.remove("show");
document.getElementById("btnSaveNamed").onclick = () => {
  const nm = (document.getElementById("projNameInp").value || scene.title || "My Project").trim();
  const d = getProjectsDict();
  d[nm] = scene;
  localStorage.setItem("orca_cust_v35_projects", JSON.stringify(d));
  renderProjectsList();
  showStatus("💾 Saved project: " + nm, "ok");
};
document.getElementById("btnExpJson").onclick = () => {
  const blob = new Blob([JSON.stringify(scene, null, 2)], {type:"application/json"});
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a"); a.href = url; a.download = (scene.title || "customizer_project") + ".json";
  document.body.appendChild(a); a.click(); document.body.removeChild(a);
  setTimeout(() => URL.revokeObjectURL(url), 3000);
  showStatus("⬇️ Exported project .JSON", "ok");
};
document.getElementById("btnImpJson").onclick = () => document.getElementById("jsonImport").click();
document.getElementById("jsonImport").onchange = ev => {
  const f = ev.target.files && ev.target.files[0]; if (!f) return;
  const rd = new FileReader();
  rd.onload = e => {
    try {
      const obj = JSON.parse(e.target.result);
      if (!obj || !obj.base || !Array.isArray(obj.layers)) throw new Error("Invalid project JSON");
      pushUndo(); scene = obj; selId = null; syncAllQRs(); refreshAll();
      document.getElementById("projModal").classList.remove("show");
      showStatus("✅ Imported .JSON project: " + f.name, "ok");
    } catch (err) {
      showStatus("⚠️ Invalid .JSON: " + err.message, "err");
    }
    ev.target.value = "";
  };
  rd.readAsText(f);
};
document.getElementById("btn3mf").onclick = () => doExport("3mf");
document.getElementById("btnStl").onclick = () => doExport("stl");

function applyLang(lc){
  const d = I18N[lc] || I18N.en;
  document.querySelectorAll("[data-i18n]").forEach(el => { const k = el.getAttribute("data-i18n"); if (d[k]) el.textContent = d[k]; });
}
const ls = document.getElementById("langSel");
ls.value = "__INIT_LANG__"; applyLang(ls.value);
ls.onchange = () => applyLang(ls.value);

function onHostMessage(raw){
  let d = raw; if (typeof raw === "string") { try { d = JSON.parse(raw); } catch(e){ return; } }
  if (!d) return;
  if (d.type === "qr_ready" && d.ok) {
    qrCache[d.layer_id] = {size: d.size, rows: d.rows};
    drawStage();
  } else if (d.type === "img_ready" && d.ok && d.prev_b64) {
    const bin = atob(d.prev_b64); const arr = new Uint8ClampedArray(bin.length);
    for (let i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
    const c = document.createElement("canvas"); c.width = d.pw; c.height = d.ph;
    c.getContext("2d").putImageData(new ImageData(arr, d.pw, d.ph), 0, 0);
    imgPrevCache[d.img_id] = c;
    showStatus("✅ Image loaded (" + (d.palette ? d.palette.length : 0) + " colors · BG removed)", "ok");
    drawStage();
  } else if (d.type === "export_ready" && d.ok) {
    const bin = atob(d.b64); const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    const url = URL.createObjectURL(new Blob([bytes], {type: d.mime}));
    const a = document.createElement("a"); a.href = url; a.download = d.filename;
    document.body.appendChild(a); a.click(); document.body.removeChild(a);
    setTimeout(() => URL.revokeObjectURL(url), 4000);
    const msg = d.filename + " (" + d.parts_count + " parts · " + d.total_tris.toLocaleString() + " tris · " + d.open_edges + " open edges · " + d.elapsed_ms + " ms)";
    showStatus("✅ " + msg, "ok");
    showToast("<b>Export Complete!</b><br>" + msg);
  } else if (d.type === "preview_3d_ready" && d.ok) {
    preview3dData = d;
    draw3DStage();
    showStatus("✅ 3D Preview (" + d.parts.length + " parts · " + d.total_tris.toLocaleString() + " tris · " + d.open_edges + " open edges · " + d.elapsed_ms + " ms)", "ok");
  } else if (d.type === "font_ready" && d.ok) {
    showStatus("✅ Font synced for 3D extrusion: " + d.font_name, "ok");
  } else if (d.type === "error") {
    showStatus("⚠️ " + d.message, "err");
  }
}
if (window.orca && typeof window.orca.onMessage === "function") window.orca.onMessage(onHostMessage);
window.__orca_on_message = onHostMessage;

// Boot with Keychain Starter Template
scene = makeTemplate("keychain");
syncAllQRs();
refreshAll();
</script></body></html>
"""

_ScriptBase = getattr(getattr(orca, "script", None), "ScriptPluginCapabilityBase", object) if orca else object
_PagesBase = getattr(getattr(orca, "pages", None), "PagesPluginCapabilityBase", object) if orca else object
_PluginBase = getattr(orca, "base", object) if orca else object



# =============================================================================
# 8. Native Dark-Mode v3.5.0 Configuration Page
# =============================================================================
CONFIG_UI_V3_HTML = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Orca Customizer Studio v3.5.0 Settings</title>
<style>
:root{
  --bg:#f8fafc;--card:#ffffff;--border:#e2e8f0;--fg:#0f172a;--muted:#64748b;
  --inp-bg:#ffffff;--inp-bd:#cbd5e1;--pri:#0284c7;--pill-bg:#e0f2fe;--pill-fg:#0369a1;
  --note-bg:#f1f5f9;--note-bd:#e2e8f0;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#0b1120;--card:#111827;--border:#1f2937;--fg:#f1f5f9;--muted:#94a3b8;
    --inp-bg:#0f172a;--inp-bd:#334155;--pri:#38bdf8;--pill-bg:#0ea5e922;--pill-fg:#38bdf8;
    --note-bg:#0f172a;--note-bd:#1e293b;
  }
}
:root[data-theme="dark"]{
  --bg:#0b1120;--card:#111827;--border:#1f2937;--fg:#f1f5f9;--muted:#94a3b8;
  --inp-bg:#0f172a;--inp-bd:#334155;--pri:#38bdf8;--pill-bg:#0ea5e922;--pill-fg:#38bdf8;
  --note-bg:#0f172a;--note-bd:#1e293b;
}
*{box-sizing:border-box;margin:0;padding:0;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;}
html,body{background:var(--bg);color:var(--fg);padding:8px 10px;font-size:12.5px;}
.card{max-width:640px;margin:0 auto;background:var(--card);border:1px solid var(--border);border-radius:10px;padding:12px 14px;}
.hdr{display:flex;align-items:center;justify-content:space-between;gap:8px;margin-bottom:3px;flex-wrap:wrap;}
h1{font-size:14.5px;font-weight:800;color:var(--pri);display:flex;align-items:center;gap:6px;}
.pill{font-size:10.5px;padding:2px 7px;border-radius:99px;background:var(--pill-bg);color:var(--pill-fg);font-weight:700;}
.sub{font-size:11.5px;color:var(--muted);margin-bottom:10px;}
.grid{display:grid;grid-template-columns:1fr 1fr 1fr;gap:10px;margin-bottom:10px;}
.fld{display:flex;flex-direction:column;gap:4px;}
label{font-size:11px;font-weight:600;color:var(--fg);}
select,input[type="number"]{background:var(--inp-bg);color:var(--fg);border:1px solid var(--inp-bd);border-radius:6px;padding:5px 7px;font-size:12px;width:100%;}
input[type="color"]{width:100%;height:30px;border:1px solid var(--inp-bd);border-radius:6px;background:var(--inp-bg);padding:2px;cursor:pointer;}
.note{font-size:11px;color:var(--muted);background:var(--note-bg);border:1px solid var(--note-bd);border-radius:7px;padding:7px 9px;line-height:1.4;}
</style></head>
<body>
<div class="card">
  <div class="hdr">
    <h1>Orca Customizer Studio <span class="pill">v3.5.0 · 3D Pro Studio</span></h1>
  </div>
  <div class="sub">100% Offline Visual Drag-and-Drop 3D Studio by @sevenlabs3d</div>
  <div class="grid">
    <div class="fld">
      <label>Config Theme</label>
      <select id="cfg_theme">
        <option value="auto">Auto (Follow System/Orca)</option>
        <option value="light">Light Mode</option>
        <option value="dark">Dark Mode</option>
      </select>
    </div>
    <div class="fld">
      <label>Interface Language</label>
      <select id="cfg_lang">
        <option value="auto">Auto (OrcaSlicer)</option>
        <option value="en">English</option>
        <option value="pt">Português</option>
        <option value="es">Español</option>
        <option value="de">Deutsch</option>
        <option value="fr">Français</option>
        <option value="zh">中文</option>
        <option value="ja">日本語</option>
      </select>
    </div>
    <div class="fld">
      <label>Default Thickness (mm)</label>
      <input type="number" id="cfg_thick" min="1.2" max="12" step="0.2" value="3.2">
    </div>
  </div>
  <div class="grid" style="grid-template-columns:1fr 1fr;">
    <div class="fld">
      <label>Default Base Color</label>
      <input type="color" id="cfg_bcol" value="#0F172A">
    </div>
    <div class="fld">
      <label>Default Accent Color</label>
      <input type="color" id="cfg_acol" value="#38BDF8">
    </div>
  </div>
  <div class="note">
    All geometry is generated 100% offline inside OrcaSlicer using <b>manifold3d</b>, <b>edt</b>, <b>shapely</b>, <b>contourpy</b>, <b>segno</b> &amp; <b>fonttools</b> (0 open edges).
  </div>
</div>
<script>
const INIT_CFG = __INIT_CFG__;
function applyTheme(t){
  if (t === "light" || t === "dark") document.documentElement.setAttribute("data-theme", t);
  else document.documentElement.removeAttribute("data-theme");
}
if (INIT_CFG.ui_theme) { document.getElementById("cfg_theme").value = INIT_CFG.ui_theme; applyTheme(INIT_CFG.ui_theme); }
if (INIT_CFG.ui_language) document.getElementById("cfg_lang").value = INIT_CFG.ui_language;
if (INIT_CFG.default_base_thickness) document.getElementById("cfg_thick").value = INIT_CFG.default_base_thickness;
if (INIT_CFG.default_base_color) document.getElementById("cfg_bcol").value = INIT_CFG.default_base_color;
if (INIT_CFG.default_accent_color) document.getElementById("cfg_acol").value = INIT_CFG.default_accent_color;
function emitCfg(){
  const th = document.getElementById("cfg_theme").value;
  applyTheme(th);
  const payload = {
    ui_theme: th,
    ui_language: document.getElementById("cfg_lang").value,
    default_base_thickness: parseFloat(document.getElementById("cfg_thick").value) || 3.2,
    default_base_color: document.getElementById("cfg_bcol").value,
    default_accent_color: document.getElementById("cfg_acol").value,
  };
  if (window.orca && typeof window.orca.postMessage === "function") {
    window.orca.postMessage(JSON.stringify({action:"save_config", ...payload}));
  }
}
["cfg_theme","cfg_lang","cfg_thick","cfg_bcol","cfg_acol"].forEach(id => {
  document.getElementById(id).addEventListener("change", emitCfg);
});
</script>
</body></html>"""


_DEFAULT_V3_CFG: Dict[str, Any] = {
    "ui_theme": "auto",
    "ui_language": "auto",
    "default_base_thickness": 3.2,
    "default_base_color": "#0F172A",
    "default_accent_color": "#38BDF8",
}


class OrcaCustomizerPageCapability(_PagesBase):
    def get_name(self) -> str: return f"🎨 {PLUGIN_NAME}"
    def has_config_ui(self) -> bool: return True
    def get_default_config(self) -> Dict[str, Any]: return dict(_DEFAULT_V3_CFG)
    def get_config_ui(self) -> str:
        return CONFIG_UI_V3_HTML.replace("__INIT_CFG__", json.dumps(_DEFAULT_V3_CFG))
    def get_ui(self) -> str: return CustomizerV3Controller.render_html()
    def get_html(self) -> str: return self.get_ui()
    def on_message(self, raw: Any) -> None:
        d = json.loads(raw) if isinstance(raw, str) else dict(raw or {})
        if str(d.get("action", "")) == "save_config":
            for k in _DEFAULT_V3_CFG:
                if k in d:
                    _DEFAULT_V3_CFG[k] = d[k]
            return
        post_fn = (lambda m: self.post_message(json.dumps(m))) if hasattr(self, "post_message") else (lambda _m: None)
        CustomizerV3Controller.handle_message(d, post_fn)


class OrcaCustomizerScriptCapability(_ScriptBase):
    def get_name(self) -> str: return f"🎨 {PLUGIN_NAME}"
    def has_config_ui(self) -> bool: return True
    def get_default_config(self) -> Dict[str, Any]: return dict(_DEFAULT_V3_CFG)
    def get_config_ui(self) -> str:
        return CONFIG_UI_V3_HTML.replace("__INIT_CFG__", json.dumps(_DEFAULT_V3_CFG))
    def on_unload(self) -> None: CustomizerV3Controller.close_dock()
    def execute(self) -> Any:
        if not orca:
            _run_self_test()
            return None
        CustomizerV3Controller.open_or_show_dock(self)
        return orca.ExecutionResult.success("Orca Customizer Studio v3.5.0 ready.")


if orca and hasattr(orca, "plugin"):
    @orca.plugin
    class OrcaCustomizerStudioPlugin(_PluginBase):
        def register_capabilities(self) -> None:
            orca.register_capability(OrcaCustomizerScriptCapability)
            orca.register_capability(OrcaCustomizerPageCapability)


def _run_self_test() -> None:
    t0 = time.perf_counter()
    print(f"=== Validation: {PLUGIN_NAME} v{PLUGIN_VERSION} 100% Native Unified (by {PLUGIN_AUTHOR}) ===")
    mat = QREncoder.encode("https://sevenlabs3d.com")
    assert mat.shape[0] >= 21 and mat.shape[0] == mat.shape[1]
    wifi_mat = QREncoder.encode("WIFI:T:WPA;S:SevenLabs3D_Guest;P:OrcaSlicer2026;;")
    assert wifi_mat.shape[0] >= 25 and wifi_mat.shape[0] == wifi_mat.shape[1]
    print(f"  [PASS] QR Encoder ({'segno' if _segno else 'builtin'}): URL {mat.shape[0]}x{mat.shape[1]}, Wi-Fi {wifi_mat.shape[0]}x{wifi_mat.shape[1]}")
    test_mask = np.zeros((32, 32), dtype=bool)
    test_mask[6:26, 6:26] = True
    dt = _distance_transform_2d(test_mask, 0.5)
    cx, cy = SmoothVectorizer.find_safe_center(test_mask, 0.5)
    assert float(dt.max()) > 3.0 and abs(cx) < 2.0 and abs(cy) < 2.0
    print(f"  [PASS] Vector/EDT Engine (contourpy={bool(_contourpy)}, shapely={bool(_shp_geom)}, edt={bool(_edt_lib)}, fonttools={FontVectorHelper.available()}): max_dt={float(dt.max()):.2f}mm, center=({cx:.2f},{cy:.2f})")

    tests = [
        ("plaque_dog_bone", {"title": "Pet Tag", "base": {"builder": "plaque", "shape": "dog_bone", "w": 72, "h": 32, "t": 3.2, "color": "#0F172A", "print_mode": "face_down"},
            "layers": [{"id": "t1", "type": "text", "text": "MAX", "x": 6, "y": 0, "w": 34, "h": 12, "z_h": 0.6, "color": "#38BDF8"}]}),
        ("plaque_auto_contour", {"title": "Monogram", "base": {"builder": "plaque", "shape": "auto_contour", "w": 78, "h": 40, "t": 3.2, "color": "#1E293B", "print_mode": "raised"},
            "layers": [{"id": "t1", "type": "text", "text": "SOFIA", "x": 0, "y": 0, "w": 48, "h": 14, "z_h": 1.2, "color": "#F8FAFC"}]}),
        ("flexi_pip_keychain", {"title": "Flexi", "base": {"builder": "flexi_pip", "flexi_segs": 4, "shape": "pill", "w": 82, "h": 28, "t": 4.6, "color": "#0F172A"},
            "layers": [{"id": "t1", "type": "text", "text": "FLEXI", "x": 0, "y": 0, "w": 54, "h": 12, "z_h": 0.8, "color": "#38BDF8"}]}),
        ("standup_3d_initial", {"title": "StandUp", "base": {"builder": "standup_3d", "shape": "rounded_rect", "w": 90, "h": 44, "t": 14.0, "color": "#0F172A"},
            "layers": [{"id": "t1", "type": "text", "text": "ALICE", "x": 0, "y": 0, "w": 60, "h": 16, "z_h": 1.6, "color": "#FFFFFF"}]}),
        ("paracord_beads", {"title": "Beads", "base": {"builder": "paracord_beads", "shape": "rounded_rect", "w": 76, "h": 22, "t": 10.0, "color": "#0F172A"},
            "layers": [{"id": "t1", "type": "text", "text": "ORCA", "x": 0, "y": 0, "w": 60, "h": 12, "z_h": 1.2, "color": "#38BDF8"}]}),
        ("bubble_puffy_name", {"title": "Bubble", "base": {"builder": "bubble_puffy", "shape": "cloud", "w": 80, "h": 36, "t": 4.4, "color": "#7C3AED"},
            "layers": [{"id": "t1", "type": "text", "text": "LEO", "x": 0, "y": 0, "w": 44, "h": 14, "z_h": 1.2, "color": "#FEF08A"}]}),
        ("cake_wreath_stakes", {"title": "Wreath", "base": {"builder": "plaque", "shape": "wreath_circle", "w": 108, "h": 108, "t": 3.2, "color": "#D97706", "accessory": "cake_stake"},
            "layers": [{"id": "t1", "type": "text", "text": "ANA", "x": 0, "y": 0, "w": 52, "h": 16, "z_h": 1.2, "color": "#FFFFFF"}]}),
        ("cookie_cutter_kit", {"title": "Cookie", "base": {"builder": "cookie_cutter", "shape": "heart", "w": 78, "h": 72, "t": 3.0, "color": "#EC4899"},
            "layers": [{"id": "t1", "type": "text", "text": "LOVE", "x": 0, "y": 0, "w": 42, "h": 14, "z_h": 2.2, "color": "#F59E0B"}]}),
        ("paper_embosser_dies", {"title": "Embosser", "base": {"builder": "paper_embosser", "shape": "circle", "w": 48, "h": 48, "t": 3.2, "color": "#1E293B"},
            "layers": [{"id": "t1", "type": "text", "text": "LAB", "x": 0, "y": 0, "w": 28, "h": 10, "z_h": 1.1, "color": "#38BDF8"}]}),
        ("rubber_tpu_stamp", {"title": "Stamp", "base": {"builder": "rubber_stamp", "shape": "rounded_rect", "w": 64, "h": 34, "t": 3.2, "color": "#0F172A"},
            "layers": [{"id": "t1", "type": "text", "text": "OK", "x": 0, "y": 0, "w": 36, "h": 14, "z_h": 2.2, "color": "#EF4444"}]}),
        ("led_lightbox_kit", {"title": "Lightbox", "base": {"builder": "lightbox", "box_depth": 26, "shape": "rounded_rect", "w": 140, "h": 64, "t": 3.0, "color": "#0F172A"},
            "layers": [{"id": "t1", "type": "text", "text": "STUDIO", "x": 0, "y": 0, "w": 84, "h": 22, "z_h": 0.8, "color": "#38BDF8"}]}),
        ("box_case_custom_lid", {"title": "Box", "base": {"builder": "box_case", "box_depth": 28, "shape": "octagon", "w": 88, "h": 60, "t": 3.0, "color": "#1E293B"},
            "layers": [{"id": "t1", "type": "text", "text": "PARTS", "x": 0, "y": 0, "w": 46, "h": 14, "z_h": 0.6, "color": "#F8FAFC"}]}),
        ("bookmark_page_clip", {"title": "Bookmark", "base": {"builder": "plaque", "shape": "luggage_tag", "w": 38, "h": 118, "t": 2.2, "color": "#1E293B", "accessory": "bookmark_clip"},
            "layers": [{"id": "t1", "type": "text", "text": "READ", "x": 0, "y": 16, "w": 28, "h": 10, "z_h": 0.6, "color": "#38BDF8"}]}),
    ]
    for name, sc in tests:
        parts, pal = CustomizerV3Engine.build_scene(sc, {})
        oe = sum(p["mesh"].count_open_edges() for p in parts)
        tris = sum(len(p["mesh"].tris) for p in parts)
        raw = CustomizerV3Engine.export_3mf_bytes(parts, pal, title=name)
        assert oe == 0 and tris > 20 and len(raw) > 500, f"{name} failed: oe={oe} tris={tris}"
        print(f"  [PASS] {name}: {len(parts)} parts, {tris} tris, {oe} open edges, {len(raw)} B")
    # Test 14: v3.5.0 Bevel + Hole + Custom NFC
    sc14 = {
        "title": "v35_hole_bevel",
        "base": {"builder": "plaque", "shape": "rounded_rect", "w": 84, "h": 42, "t": 3.6, "bevel_mm": 0.8, "color": "#0F172A"},
        "layers": [
            {"id": "t1", "type": "text", "text": "PRO", "x": 4, "y": 0, "w": 36, "h": 14, "z_h": 0.8, "color": "#38BDF8"},
            {"id": "h1", "type": "hole", "x": -32, "y": 0, "diam": 4.8, "rim_od": 9.6, "through": True},
            {"id": "n1", "type": "nfc", "x": 20, "y": 0, "preset": "nfc_25_embed", "custom_diam": 26.0, "custom_depth": 1.2, "embedded": True},
        ],
    }
    p14, pal14 = CustomizerV3Engine.build_scene(sc14, {})
    oe14 = sum(p["mesh"].count_open_edges() for p in p14)
    tr14 = sum(len(p["mesh"].tris) for p in p14)
    assert oe14 == 0 and tr14 > 40, f"v35_hole_bevel failed: oe={oe14} tris={tr14}"
    print(f"  [PASS] v35_hole_bevel: {len(p14)} parts, {tr14} tris, {oe14} open edges")

    # Test 15: v3.5.0 Batch Generator (rectpack Auto-Nest)
    sc15 = {
        "title": "batch_tags",
        "base": {"builder": "plaque", "shape": "pill", "w": 72, "h": 28, "t": 3.0, "color": "#0F172A"},
        "layers": [
            {"id": "t1", "type": "text", "text": "ORCA", "x": 0, "y": 0, "w": 46, "h": 12, "z_h": 0.8, "color": "#38BDF8"},
        ],
    }
    raw15, pc15, tr15, oe15 = CustomizerV3Engine.build_batch_3mf(
        sc15, [("ANA", ""), ("BRUNO", "https://orcaslicer.com"), ("CARLA", ""), ("DIEGO", "")], {}
    )
    assert oe15 == 0 and pc15 >= 4 and tr15 > 100 and len(raw15) > 2000, f"batch failed: oe={oe15} pc={pc15} tris={tr15}"
    print(f"  [PASS] v35_batch_rectpack: {pc15} parts, {tr15} tris, {oe15} open edges, {len(raw15)} B")

    # Test 16: v3.5.0 3D Preview JSON Serialization
    p3d_resp = CustomizerV3Controller.handle_message({"action": "preview_3d", "scene": sc14}, lambda _m: None)
    p3d_json = json.dumps(p3d_resp)
    assert p3d_resp.get("ok") and len(p3d_resp.get("parts", [])) >= 2 and len(p3d_json) > 100, "preview_3d failed"
    print(f"  [PASS] v35_preview_3d_json: {len(p3d_resp['parts'])} parts, {len(p3d_json)} B JSON")
    print(f"=== ALL 16 NATIVE UNIFIED TESTS PASSED in {(time.perf_counter()-t0)*1000:.1f} ms ===")


if __name__ == "__main__":
    _run_self_test()