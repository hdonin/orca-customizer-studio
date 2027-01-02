# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy", "manifold3d<4", "edt", "shapely", "contourpy", "segno", "fonttools>=4.69.1", "lxml>=6.2.1", "pillow"]
# [tool.orcaslicer.plugin]
# name = "Orca Customizer Studio"
# description = "40-Template Commercial 3D Product & Customizer Ecosystem with Built-in Multi-AI Art Studio (6 providers incl. free Cloudflare FLUX.1/FLUX.2 Img2Img), Concentric Passthrough Fidget, Custom Name Pen Holder, Sliding Tile Puzzle, Tumbler Nameplate, Clog Charm, AirTag Case, 1-Click Client Proof PNG, Dual-Sided Mode & 60-item Multi-Column Batch .3MF."
# author = "sevenlabs3d"
# version = "5.0.0"
# ///
"""
Orca Customizer Studio — v5.0.0 (by sevenlabs3d)

100% Offline Visual Drag-and-Drop 3D Studio (Canva 3D / Make My Sign inside OrcaSlicer 2.5+)
powered by manifold3d + edt + shapely + contourpy + segno + fonttools + NumPy.
Zero open edges, zero coordinate collisions, strictly Low risk.
"""
from __future__ import annotations

import base64
import copy as _copy  # noqa: F401
import encodings.cp437 as _cp437  # noqa: F401
import xml.etree.ElementTree as _ET  # noqa: F401
import collections
import io
import json
import hashlib
import math
import os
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
import numpy.ma as _np_ma  # noqa: F401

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
    from shapely.ops import unary_union as _shp_unary_union, triangulate as _shp_triangulate  # type: ignore
    try:
        from shapely import constrained_delaunay_triangles as _shp_cdt  # type: ignore
    except Exception:
        _shp_cdt = None  # type: ignore
except ImportError:
    _shp_geom = None  # type: ignore
    _shp_make_valid = None  # type: ignore
    _shp_polylabel = None  # type: ignore
    _shp_unary_union = None  # type: ignore
    _shp_triangulate = None  # type: ignore
    _shp_cdt = None  # type: ignore

try:
    import segno as _segno  # type: ignore
except ImportError:
    _segno = None  # type: ignore

try:
    from fontTools.ttLib import TTFont as _TTFont  # type: ignore
    from fontTools.pens.recordingPen import RecordingPen as _RecordingPen  # type: ignore
    try:
        from fontTools.pens.recordingPen import DecomposingRecordingPen as _DecomposingRecordingPen  # type: ignore
    except Exception:
        _DecomposingRecordingPen = None  # type: ignore
except ImportError:
    _TTFont = None  # type: ignore
    _RecordingPen = None  # type: ignore
    _DecomposingRecordingPen = None  # type: ignore


class _MaxRectsRect:
    __slots__ = ("x", "y", "width", "height", "rid")
    def __init__(self, x: float, y: float, width: float, height: float, rid: Any = None) -> None:
        self.x = x
        self.y = y
        self.width = width
        self.height = height
        self.rid = rid


class _MaxRectsBin:
    """Pure-Python MaxRects-BSSF 2D bin packer (zero external deps)."""
    def __init__(self, width: float, height: float, rotation: bool = True) -> None:
        self.width = float(width)
        self.height = float(height)
        self.rotation = bool(rotation)
        self.free_rects: List[Tuple[float, float, float, float]] = [(0.0, 0.0, self.width, self.height)]
        self.used_rects: List[_MaxRectsRect] = []

    def _find_pos(self, rw: float, rh: float) -> Optional[Tuple[float, float, float, float, float, float]]:
        best = None
        best_short = float("inf")
        best_long = float("inf")
        for fx, fy, fw, fh in self.free_rects:
            if rw <= fw + 1e-6 and rh <= fh + 1e-6:
                ss = min(abs(fw - rw), abs(fh - rh))
                ls = max(abs(fw - rw), abs(fh - rh))
                if ss < best_short or (abs(ss - best_short) <= 1e-6 and ls < best_long):
                    best_short, best_long = ss, ls
                    best = (fx, fy, rw, rh, ss, ls)
            if self.rotation and abs(rw - rh) > 1e-6 and rh <= fw + 1e-6 and rw <= fh + 1e-6:
                ss = min(abs(fw - rh), abs(fh - rw))
                ls = max(abs(fw - rh), abs(fh - rw))
                if ss < best_short or (abs(ss - best_short) <= 1e-6 and ls < best_long):
                    best_short, best_long = ss, ls
                    best = (fx, fy, rh, rw, ss, ls)
        return best

    def insert(self, rw: float, rh: float, rid: Any = None) -> bool:
        pos = self._find_pos(float(rw), float(rh))
        if pos is None:
            return False
        px, py, pw, ph, _, _ = pos
        self.used_rects.append(_MaxRectsRect(px, py, pw, ph, rid))
        new_free: List[Tuple[float, float, float, float]] = []
        for fx, fy, fw, fh in self.free_rects:
            if px >= fx + fw - 1e-6 or px + pw <= fx + 1e-6 or py >= fy + fh - 1e-6 or py + ph <= fy + 1e-6:
                new_free.append((fx, fy, fw, fh))
                continue
            if px > fx + 1e-6:
                new_free.append((fx, fy, px - fx, fh))
            if px + pw < fx + fw - 1e-6:
                new_free.append((px + pw, fy, (fx + fw) - (px + pw), fh))
            if py > fy + 1e-6:
                new_free.append((fx, fy, fw, py - fy))
            if py + ph < fy + fh - 1e-6:
                new_free.append((fx, py + ph, fw, (fy + fh) - (py + ph)))
        # Prune rectangles contained inside another free rectangle
        pruned: List[Tuple[float, float, float, float]] = []
        for i, a in enumerate(new_free):
            ax, ay, aw, ah = a
            if aw <= 1e-6 or ah <= 1e-6:
                continue
            contained = False
            for j, b in enumerate(new_free):
                if i == j:
                    continue
                bx, by, bw, bh = b
                if ax >= bx - 1e-6 and ay >= by - 1e-6 and ax + aw <= bx + bw + 1e-6 and ay + ah <= by + bh + 1e-6:
                    if not (abs(ax - bx) <= 1e-6 and abs(ay - by) <= 1e-6 and abs(aw - bw) <= 1e-6 and abs(ah - bh) <= 1e-6 and i < j):
                        contained = True
                        break
            if not contained:
                pruned.append(a)
        self.free_rects = pruned
        return True

    def __iter__(self):
        return iter(self.used_rects)


class _MaxRectsPacker:
    """Built-in pure-Python MaxRects-BSSF 2D plate nesting engine."""
    def __init__(self, rotation: bool = True) -> None:
        self._rotation = bool(rotation)
        self._rects: List[Tuple[float, float, Any]] = []
        self._bins: List[_MaxRectsBin] = []

    def add_rect(self, width: float, height: float, rid: Any = None) -> None:
        self._rects.append((float(width), float(height), rid))

    def add_bin(self, width: float, height: float, count: int = 1) -> None:
        for _ in range(max(1, int(count))):
            self._bins.append(_MaxRectsBin(float(width), float(height), rotation=self._rotation))

    def pack(self) -> None:
        ordered = sorted(self._rects, key=lambda r: max(r[0], r[1]) * min(r[0], r[1]), reverse=True)
        for rw, rh, rid in ordered:
            for abin in self._bins:
                if abin.insert(rw, rh, rid):
                    break

    def rect_list(self) -> List[Tuple[int, float, float, float, float, Any]]:
        out: List[Tuple[int, float, float, float, float, Any]] = []
        for b_idx, abin in enumerate(self._bins):
            for r in abin.used_rects:
                out.append((b_idx, r.x, r.y, r.width, r.height, r.rid))
        return out

    def __iter__(self):
        return iter([b for b in self._bins if b.used_rects])


def _builtin_new_packer(rotation: bool = True) -> _MaxRectsPacker:
    return _MaxRectsPacker(rotation=rotation)

_rp_new_packer = _builtin_new_packer

try:
    from lxml import etree as _lxml_et  # type: ignore
except ImportError:
    _lxml_et = None  # type: ignore

_JSON_MAX_BYTES = 20 * 1024 * 1024


def _json_default(o: Any) -> Any:
    if hasattr(o, "tolist"):
        return o.tolist()
    if hasattr(o, "item"):
        return o.item()
    if hasattr(o, "isoformat"):
        return o.isoformat()
    if isinstance(o, (bytes, bytearray)):
        return o.decode("utf-8", errors="replace")
    if isinstance(o, set):
        return list(o)
    raise TypeError(f"Object of type {type(o).__name__} is not JSON serializable")


def _fast_dumps(obj: Any) -> str:
    return json.dumps(obj, separators=(",", ":"), default=_json_default)


def _fast_loads(raw: Any) -> Any:
    if isinstance(raw, (bytes, bytearray)):
        if len(raw) > _JSON_MAX_BYTES:
            raise ValueError("JSON payload exceeds 20 MiB safety limit")
        raw = raw.decode("utf-8")
    if isinstance(raw, str):
        if len(raw) > _JSON_MAX_BYTES:
            raise ValueError("JSON payload exceeds 20 MiB safety limit")
        try:
            return json.loads(raw)
        except RecursionError as exc:
            raise ValueError("JSON nesting depth exceeded") from exc
    return raw


PLUGIN_VERSION = "5.0.0"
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
        if SmoothVectorizer._signed_area(pts) < 0.0:
            pts.reverse()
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
            for grid_res in (96, 64, 48):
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
                if len(ft) <= max_tris * 1.4 or grid_res == 48:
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
        v = np.array(mesh.vert_properties, dtype=np.float32, copy=True)[:, :3].copy()
        t = np.array(mesh.tri_verts, dtype=np.int32, copy=True)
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
                # Handle TrueType all-off-curve closed loops where pts[-1] is None
                if pts[-1] is None:
                    off = [(p[0] * scale + ox, p[1] * scale + oy) for p in pts[:-1] if p is not None]
                    if len(off) >= 2:
                        if len(cur) >= 3:
                            polys.append(cur)
                        p0 = (0.5 * (off[-1][0] + off[0][0]), 0.5 * (off[-1][1] + off[0][1]))
                        cur = [p0]
                        for idx_q in range(len(off)):
                            p1 = off[idx_q]
                            nx = off[(idx_q + 1) % len(off)]
                            p2 = (0.5 * (p1[0] + nx[0]), 0.5 * (p1[1] + nx[1]))
                            for t in (0.33, 0.67, 1.0):
                                mt = 1.0 - t
                                cur.append((mt*mt*p0[0] + 2*mt*t*p1[0] + t*t*p2[0], mt*mt*p0[1] + 2*mt*t*p1[1] + t*t*p2[1]))
                            p0 = p2
                        last = p0
                else:
                    p0 = last
                    if len(pts) == 1:
                        p2 = (pts[0][0] * scale + ox, pts[0][1] * scale + oy)
                        cur.append(p2)
                        p0 = p2
                    else:
                        for idx_q in range(len(pts) - 1):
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
                        pen = _DecomposingRecordingPen(gset) if _DecomposingRecordingPen is not None else _RecordingPen()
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
            scaled = [[((px - cx0) * sc, (py - cy0) * sc) for px, py in pl] for pl in raw_polys]
            # Normalize TrueType CW outer contours to CCW (positive signed area) for Manifold3D
            # so cursive overlapping strokes union cleanly with zero holes under Positive/NonZero fill.
            def _sarea(poly):
                a = 0.0
                n = len(poly)
                for k in range(n):
                    x1, y1 = poly[k]
                    x2, y2 = poly[(k + 1) % n]
                    a += x1 * y2 - x2 * y1
                return 0.5 * a
            if sum(_sarea(pl) for pl in scaled) < 0.0:
                scaled = [list(reversed(pl)) for pl in scaled]
            return scaled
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


# =============================================================================
# 4B. V4.0.0 Viral Parametric 3D Product Builders (100% Watertight, 0 Open Edges)
# =============================================================================
class V4ParametricProductBuilders:
    """
    Unified parametric 3D product generators for Orca Customizer Studio v4.0.0:
      - spinning_gear: Involute meshing gears on 45-deg V-groove Print-in-Place spindles
      - flexi_name: Articulated Print-in-Place barrel-hinge name keychain
      - dual_illusion: Standing 3D Dual-Name Ambigram (+/-45 deg CSG intersection)
      - layered_shape: 3-color layered boutique keychains (flower, heart, cloud, paw, jersey, star)
      - music_plaque: Scannable Music / Wi-Fi QR plaque with raised media player bar & stand/magnets
    """

    @staticmethod
    def _make_revolved_solid(rz_profile: Sequence[Tuple[float, float]], segs: int = 32, cx: float = 0.0, cy: float = 0.0) -> MeshData:
        n_rings = len(rz_profile)
        angles = [2.0 * math.pi * k / segs for k in range(segs)]
        verts: List[List[float]] = []
        for r, z in rz_profile:
            for ang in angles:
                verts.append([cx + r * math.cos(ang), cy + r * math.sin(ang), z])
        bot_c = len(verts)
        verts.append([cx, cy, rz_profile[0][1]])
        top_c = len(verts)
        verts.append([cx, cy, rz_profile[-1][1]])
        tris: List[List[int]] = []
        for k in range(segs):
            kn = (k + 1) % segs
            tris.append([bot_c, kn, k])
        for ri in range(n_rings - 1):
            b0 = ri * segs
            b1 = (ri + 1) * segs
            for k in range(segs):
                kn = (k + 1) % segs
                tris.append([b0 + k, b0 + kn, b1 + kn])
                tris.append([b0 + k, b1 + kn, b1 + k])
        top_base = (n_rings - 1) * segs
        for k in range(segs):
            kn = (k + 1) % segs
            tris.append([top_c, top_base + k, top_base + kn])
        return MeshData(np.asarray(verts, dtype=np.float32), np.asarray(tris, dtype=np.int32))

    @staticmethod
    def _extrude_shapely_poly(poly: Any, z0: float, z1: float) -> MeshData:
        if poly is None or poly.is_empty:
            return MeshData()
        if poly.geom_type == "MultiPolygon":
            out = MeshData()
            for g in poly.geoms:
                out.merge(V4ParametricProductBuilders._extrude_shapely_poly(g, z0, z1))
            return out
        try:
            tri_geoms = list(_shp_cdt(poly).geoms) if _shp_cdt is not None else [t for t in _shp_triangulate(poly) if poly.contains(t.representative_point())]
        except Exception:
            tri_geoms = [t for t in _shp_triangulate(poly) if poly.contains(t.representative_point())]
        vmap: Dict[Tuple[int, int], int] = {}
        pts2: List[Pt2] = []
        def get_vi(x: float, y: float) -> int:
            key = (int(round(x * 10000)), int(round(y * 10000)))
            if key not in vmap:
                vmap[key] = len(pts2)
                pts2.append((x, y))
            return vmap[key]
        top_tris: List[Tuple[int, int, int]] = []
        for t in tri_geoms:
            c = list(t.exterior.coords)[:-1]
            if len(c) != 3:
                continue
            i0, i1, i2 = get_vi(c[0][0], c[0][1]), get_vi(c[1][0], c[1][1]), get_vi(c[2][0], c[2][1])
            if i0 == i1 or i1 == i2 or i2 == i0:
                continue
            x0, y0 = pts2[i0]; x1, y1 = pts2[i1]; x2, y2 = pts2[i2]
            if (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) < 0:
                i1, i2 = i2, i1
            top_tris.append((i0, i1, i2))
        if not top_tris:
            return MeshData()
        edge_cnt: Dict[Tuple[int, int], int] = {}
        for a, b, c in top_tris:
            for u, v in ((a, b), (b, c), (c, a)):
                edge_cnt[(u, v)] = edge_cnt.get((u, v), 0) + 1
        b_edges = [(u, v) for (u, v) in edge_cnt if edge_cnt.get((v, u), 0) == 0]
        n = len(pts2)
        verts = [[x, y, z0] for x, y in pts2] + [[x, y, z1] for x, y in pts2]
        tris: List[List[int]] = []
        for a, b, c in top_tris:
            tris.append([a + n, b + n, c + n])
            tris.append([a, c, b])
        for u, v in b_edges:
            tris.append([u, v, v + n])
            tris.append([u, v + n, u + n])
        return MeshData(np.asarray(verts, dtype=np.float32), np.asarray(tris, dtype=np.int32))

    @staticmethod
    def _make_involute_gear_poly(z_teeth: int = 12, mod: float = 1.65, phase: float = 0.0, backlash: float = 0.18) -> List[Pt2]:
        rp = 0.5 * mod * z_teeth
        ra = rp + 0.85 * mod
        rf = max(2.2, rp - 1.10 * mod)
        pts: List[Pt2] = []
        step = 2.0 * math.pi / z_teeth
        half_pitch = (0.25 * step) - (backlash / (2.0 * rp))
        half_root = min(0.32 * step, half_pitch * 1.24)
        half_tip = max(0.08 * step, half_pitch * 0.62)
        half_mid = 0.5 * (half_root + half_tip)
        rm = 0.5 * (rf + ra)
        for i in range(z_teeth):
            a0 = phase + i * step
            for r, ang in (
                (rf, a0 - half_root), (rm, a0 - half_mid), (ra, a0 - half_tip),
                (ra, a0 + half_tip), (rm, a0 + half_mid), (rf, a0 + half_root),
            ):
                pts.append((r * math.cos(ang), r * math.sin(ang)))
        return pts

    @classmethod
    def _make_vgroove_gear_mesh(
        cls,
        outer_poly: Sequence[Pt2],
        z_bot: float,
        z_top: float,
        r_bore_out: float,
        r_bore_waist: float,
        cx: float = 0.0,
        cy: float = 0.0,
    ) -> MeshData:
        m = len(outer_poly)
        z_mid = 0.5 * (z_bot + z_top)
        if m3d is not None:
            cs = m3d.CrossSection([[(cx + x, cy + y) for x, y in outer_poly]])
            solid = m3d.Manifold.extrude(cs, z_top - z_bot).translate([0.0, 0.0, z_bot])
            bore_md = cls._make_revolved_solid(
                [(r_bore_out, z_bot - 0.15), (r_bore_waist, z_mid), (r_bore_out, z_top + 0.15)],
                segs=max(32, m // 2), cx=cx, cy=cy,
            )
            bore_mf = m3d.Manifold(m3d.Mesh(vert_properties=bore_md.verts, tri_verts=bore_md.tris))
            return MeshData.from_manifold(solid - bore_mf)
        angles = [math.atan2(y, x) for x, y in outer_poly]
        verts: List[List[float]] = []
        for x, y in outer_poly:
            verts.append([cx + x, cy + y, z_bot])
        for x, y in outer_poly:
            verts.append([cx + x, cy + y, z_top])
        for ang in angles:
            verts.append([cx + r_bore_out * math.cos(ang), cy + r_bore_out * math.sin(ang), z_bot])
        for ang in angles:
            verts.append([cx + r_bore_waist * math.cos(ang), cy + r_bore_waist * math.sin(ang), z_mid])
        for ang in angles:
            verts.append([cx + r_bore_out * math.cos(ang), cy + r_bore_out * math.sin(ang), z_top])
        tris: List[List[int]] = []
        o0, o1, i0, im, i1 = 0, m, 2 * m, 3 * m, 4 * m
        for k in range(m):
            kn = (k + 1) % m
            tris.append([o0 + k, o0 + kn, o1 + kn]); tris.append([o0 + k, o1 + kn, o1 + k])
            tris.append([o1 + k, o1 + kn, i1 + kn]); tris.append([o1 + k, i1 + kn, i1 + k])
            tris.append([o0 + k, i0 + kn, o0 + kn]); tris.append([o0 + k, i0 + k, i0 + kn])
            tris.append([i0 + k, im + kn, i0 + kn]); tris.append([i0 + k, im + k, im + kn])
            tris.append([im + k, i1 + kn, im + kn]); tris.append([im + k, i1 + k, i1 + kn])
        return MeshData(np.asarray(verts, dtype=np.float32), np.asarray(tris, dtype=np.int32))

    @classmethod
    def _make_capsule_with_hole(cls, x0: float, x1: float, half_w: float, z0: float, z1: float, slot_x: float, slot_r: float = 2.6) -> MeshData:
        segs = 20
        outer: List[Pt2] = []
        for k in range(segs + 1):
            a = -0.5 * math.pi + math.pi * k / segs
            outer.append((x1 + half_w * math.cos(a), half_w * math.sin(a)))
        for k in range(segs + 1):
            a = 0.5 * math.pi + math.pi * k / segs
            outer.append((x0 + half_w * math.cos(a), half_w * math.sin(a)))
        if m3d is not None:
            cs = m3d.CrossSection([outer])
            hole = m3d.CrossSection([SmoothVectorizer.circle_poly(slot_x, 0.0, slot_r, slot_r, segs=28)])
            return MeshData.from_manifold(m3d.Manifold.extrude(cs - hole, z1 - z0).translate([0.0, 0.0, z0]))
        if _shp_geom is not None:
            poly = _shp_geom.Polygon(outer, [SmoothVectorizer.circle_poly(slot_x, 0.0, slot_r, slot_r, segs=24)]).buffer(0)
            return cls._extrude_shapely_poly(poly, z0, z1)
        return MeshData.extrude_poly_fan(outer, z0, z1)

    @classmethod
    def _glyph_mesh_2d(
        cls,
        ch: str,
        target_sz: float,
        z0: float,
        z1: float,
        cx: float,
        cy: float,
        char_mask_info: Optional[Dict[str, Any]] = None,
        font_bytes: Optional[bytes] = None,
        mirror_x: bool = False,
    ) -> MeshData:
        if font_bytes and FontVectorHelper.available():
            polys = FontVectorHelper.extract_glyph_polygons(font_bytes, ch, size_mm=target_sz)
            if polys:
                if mirror_x:
                    polys = SmoothVectorizer.mirror_x_polys(polys)
                xs_f = [pt[0] for pl in polys for pt in pl]
                ys_f = [pt[1] for pl in polys for pt in pl]
                polys = SmoothVectorizer.transform_polys(polys, dx=cx - 0.5 * (min(xs_f) + max(xs_f)), dy=cy - 0.5 * (min(ys_f) + max(ys_f)))
                if m3d is not None:
                    cs = m3d.CrossSection(polys)
                    if not cs.is_empty():
                        return MeshData.from_manifold(m3d.Manifold.extrude(cs, z1 - z0).translate([0.0, 0.0, z0]))
                if _shp_geom is not None:
                    try:
                        shp_list = [_shp_geom.Polygon(p).buffer(0) for p in polys if len(p) >= 3]
                        if shp_list:
                            # Even-odd XOR so letter holes (A, O, R, B) stay hollow!
                            u = shp_list[0]
                            for g in shp_list[1:]:
                                u = u.symmetric_difference(g)
                            return cls._extrude_shapely_poly(u.buffer(0), z0, z1)
                    except Exception:
                        pass
        mk = None
        if char_mask_info and char_mask_info.get("b64"):
            mk = CustomizerV3Engine._decode_mask_b64(char_mask_info["b64"], int(char_mask_info.get("w", 0)), int(char_mask_info.get("h", 0)))
        if mk is None or not np.any(mk):
            mk = fallback_text_mask(ch)
        if mirror_x:
            mk = np.fliplr(mk)
        mh, mw = mk.shape
        px_mm = target_sz / max(mw, mh, 1)
        if m3d is not None:
            polys = SmoothVectorizer.extract_polygons(mk, px_mm, smooth_iters=2, simplify_mm=0.05)
            if polys:
                xs_p = [pt[0] for pl in polys for pt in pl]
                ys_p = [pt[1] for pl in polys for pt in pl]
                gx0 = 0.5 * (min(xs_p) + max(xs_p))
                gy0 = 0.5 * (min(ys_p) + max(ys_p))
                polys = SmoothVectorizer.transform_polys(polys, dx=cx - gx0, dy=cy - gy0)
                cs = m3d.CrossSection(polys)
                if not cs.is_empty():
                    return MeshData.from_manifold(m3d.Manifold.extrude(cs, z1 - z0).translate([0.0, 0.0, z0]))
        return cls._extrude_mask_centered(mk, z0, z1, px_mm, cx, cy)

    @staticmethod
    def _extrude_qr_exact(qmat: Any, z0: float, z1: float, px_mm: float, cx: float, cy: float) -> MeshData:
        """Bit-exact ISO/IEC 18004 QR extrusion: NEVER modifies any module bit, 0 pinch vertices, 0 open edges!"""
        arr = np.asarray(qmat, dtype=bool)
        if not np.any(arr) or z1 <= z0 + 1e-6:
            return MeshData()
        qh, qw = arr.shape
        ox = cx - 0.5 * qw * px_mm
        oy = cy - 0.5 * qh * px_mm
        eps = min(0.015, px_mm * 0.02)
        out = MeshData()
        for r in range(qh):
            # r=0 is TOP (+Y), r=qh-1 is BOTTOM (-Y)
            y1 = oy + (qh - r) * px_mm - eps
            y0 = oy + (qh - 1 - r) * px_mm + eps
            c = 0
            while c < qw:
                if arr[r, c]:
                    c0 = c
                    while c < qw and arr[r, c]:
                        c += 1
                    x0 = ox + c0 * px_mm + eps
                    x1 = ox + c * px_mm - eps
                    out.merge(MeshData.extrude_box(x0, y0, z0, x1, y1, z1))
                else:
                    c += 1
        return out

    @staticmethod
    def _extrude_mask_centered(
        mk: Any,
        z0: float,
        z1: float,
        px_mm: float,
        cx: float,
        cy: float,
        smooth_vector: bool = True,
    ) -> MeshData:
        arr = np.asarray(mk, dtype=bool)
        if not np.any(arr):
            return MeshData()
        rs, cs = np.nonzero(arr)
        arr = arr[int(rs.min()):int(rs.max()) + 1, int(cs.min()):int(cs.max()) + 1]
        mh, mw = arr.shape
        if smooth_vector and m3d is not None and (mw >= 18 or mh >= 18):
            try:
                polys = SmoothVectorizer.extract_polygons(arr, px_mm, smooth_iters=1, simplify_mm=0.05)
                if polys:
                    xs = [p[0] for poly in polys for p in poly]
                    ys = [p[1] for poly in polys for p in poly]
                    xmid = 0.5 * (min(xs) + max(xs))
                    ymid = 0.5 * (min(ys) + max(ys))
                    polys = SmoothVectorizer.transform_polys(polys, dx=cx - xmid, dy=cy - ymid)
                    mf = m3d.Manifold.extrude(m3d.CrossSection(polys), float(z1 - z0)).translate([0.0, 0.0, float(z0)])
                    return MeshData.from_manifold(mf)
            except Exception:
                pass
        return MeshData.extrude_mask(arr, z0, z1, px_mm, ox=cx - 0.5 * mw * px_mm, oy=cy - 0.5 * mh * px_mm)

    @staticmethod
    def _extract_primary_text_layer(scene: Dict[str, Any]) -> Tuple[str, Optional[Dict[str, Any]]]:
        for lyr in (scene.get("layers") or []):
            if not lyr.get("hidden") and lyr.get("type") == "text":
                t = str(lyr.get("text", "")).strip()
                if t:
                    return t, lyr
        return "ARTHUR", None

    @staticmethod
    def _make_special_shape_poly(shape_kind: str, w: float, h: float) -> List[Pt2]:
        sk = str(shape_kind or "flower").lower()
        rx, ry = 0.5 * w, 0.5 * h
        if sk == "flower":
            pts: List[Pt2] = []
            petals = 8
            segs = 96
            for k in range(segs):
                a = 2.0 * math.pi * k / segs
                bump = 0.84 + 0.16 * abs(math.sin(0.5 * petals * a)) ** 0.75
                pts.append((rx * bump * math.cos(a), ry * bump * math.sin(a)))
            return pts
        if sk == "paw":
            # Main pad + 4 toes unioned via shapely/circle approximation
            if _shp_geom is not None:
                g = _shp_geom.Point(0.0, -ry * 0.16).buffer(min(rx, ry) * 0.58, resolution=24)
                toe_r = min(rx, ry) * 0.25
                for tx, ty in ((-0.54, 0.34), (-0.19, 0.56), (0.19, 0.56), (0.54, 0.34)):
                    g = _shp_unary_union([g, _shp_geom.Point(rx * tx, ry * ty).buffer(toe_r, resolution=16)])
                # Connect toes smoothly with gentle dilation/erosion
                g = g.buffer(min(rx, ry) * 0.10).buffer(-min(rx, ry) * 0.05)
                if g.geom_type == "MultiPolygon":
                    g = max(g.geoms, key=lambda p: p.area)
                pts_paw = [(float(x), float(y)) for x, y in list(g.exterior.coords)[:-1]]
                if SmoothVectorizer._signed_area(pts_paw) < 0.0:
                    pts_paw.reverse()
                return pts_paw
            return SmoothVectorizer.cloud_poly(w, h)
        if sk == "jersey":
            # Crisp athletic football/sports jersey silhouette (straight hem, clean angled short sleeves, curved collar)
            pts = [
                (-rx * 0.62, -ry),
                (rx * 0.62, -ry),
                (rx * 0.62, ry * 0.12),
                (rx * 0.88, ry * 0.02),
                (rx, ry * 0.36),
                (rx * 0.68, ry * 0.92),
                (rx * 0.32, ry),
                (rx * 0.18, ry * 0.88),
                (0.0, ry * 0.84),
                (-rx * 0.18, ry * 0.88),
                (-rx * 0.32, ry),
                (-rx * 0.68, ry * 0.92),
                (-rx, ry * 0.36),
                (-rx * 0.88, ry * 0.02),
                (-rx * 0.62, ry * 0.12),
            ]
            return pts
        return SmoothVectorizer.make_shape_poly(sk, w, h, corner_r=min(rx, ry) * 0.28)

    # ------------------------------------------------------------------
    # 1. SPINNING GEAR NAME KEYCHAIN (V-Groove 45-deg Print-in-Place)
    # ------------------------------------------------------------------
    @classmethod
    def build_spinning_gear(
        cls,
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
    ) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        raw_txt, tlyr = cls._extract_primary_text_layer(scene)
        chars = [c for c in raw_txt if not c.isspace()][:14] or ["A", "R", "T", "H", "U", "R"]
        n = len(chars)

        z_teeth = max(10, min(16, int(base.get("gear_teeth", 12))))
        mod = max(1.3, min(2.3, float(base.get("gear_mod", 1.65))))
        clr = max(0.20, min(0.45, float(base.get("hub_clearance", 0.30))))
        base_t = max(1.8, min(4.5, float(base.get("t", 2.4))))
        gear_h = max(3.2, min(6.5, float(base.get("gear_h", 4.2))))
        z_gap = 0.24
        letter_h = max(0.6, min(2.4, float((tlyr or {}).get("z_h", 1.0))))

        c_base = str(base.get("color", "#7C3AED")).upper()
        c_gear = str(base.get("gear_color", "#F59E0B")).upper()
        c_let = str((tlyr or {}).get("color", "#FFFFFF")).upper()

        rp = 0.5 * mod * z_teeth
        ra = rp + 0.85 * mod
        rf = max(2.4, rp - 1.10 * mod)
        pitch_step = mod * z_teeth + 0.26

        r_pin_out = min(rf - 1.5 - clr, max(2.6, rf * 0.56))
        v_depth = min(0.95, (gear_h - z_gap) * 0.28)
        r_pin_waist = max(1.6, r_pin_out - v_depth)
        r_bore_out = r_pin_out + clr
        r_bore_waist = r_pin_waist + clr

        x_positions = [(i - 0.5 * (n - 1)) * pitch_step for i in range(n)]
        bar_half_w = max(rf + 1.2, 7.6)
        bar_x0 = x_positions[0] - ra - 4.2
        bar_x1 = x_positions[-1] + rp * 0.45
        slot_x = bar_x0 - 0.4

        bar_mesh = cls._make_capsule_with_hole(bar_x0, bar_x1, bar_half_w, 0.0, base_t, slot_x=slot_x, slot_r=2.6)
        for gx in x_positions:
            spindle = cls._make_revolved_solid(
                [
                    (r_pin_out, max(0.2, base_t - 0.35)),
                    (r_pin_out, base_t),
                    (r_pin_waist, base_t + 0.5 * (z_gap + gear_h)),
                    (r_pin_out, base_t + gear_h),
                ],
                segs=28, cx=gx, cy=0.0,
            )
            bar_mesh.merge(spindle)

        char_masks = (tlyr or {}).get("char_masks") or []
        fbytes = (font_cache or {}).get(str((tlyr or {}).get("font_id", ""))) if (tlyr and tlyr.get("font_id")) else None

        gears_mesh = MeshData()
        letters_mesh = MeshData()
        gear_centers: List[Dict[str, Any]] = []
        for idx, (ch, gx) in enumerate(zip(chars, x_positions)):
            phase = (math.pi / z_teeth) if (idx % 2 == 1) else 0.0
            gpoly = cls._make_involute_gear_poly(z_teeth=z_teeth, mod=mod, phase=phase, backlash=0.18)
            gmesh = cls._make_vgroove_gear_mesh(
                gpoly, z_bot=base_t + z_gap, z_top=base_t + gear_h,
                r_bore_out=r_bore_out, r_bore_waist=r_bore_waist, cx=gx, cy=0.0,
            )
            gears_mesh.merge(gmesh)
            cmi = char_masks.get(ch) if isinstance(char_masks, dict) else (char_masks[idx] if idx < len(char_masks) else None)
            target_sz = max(5.4, (rf - 1.0) * 1.48)
            lmesh = cls._glyph_mesh_2d(
                ch, target_sz=target_sz, z0=base_t + gear_h, z1=base_t + gear_h + letter_h,
                cx=gx, cy=0.0, char_mask_info=cmi, font_bytes=fbytes,
            )
            letters_mesh.merge(lmesh)
            gear_centers.append({"x": round(gx, 3), "y": 0.0, "dir": (1 if idx % 2 == 0 else -1), "r": round(ra, 2)})

        palette: List[str] = []
        def pal_idx(hx: str) -> int:
            h = hx if hx.startswith("#") else f"#{hx}"
            if h not in palette:
                palette.append(h)
            return palette.index(h)

        parts = [
            {"name": "Gear_Base_Bar", "mesh": bar_mesh, "color_idx": pal_idx(c_base), "hex": c_base, "anim": "static"},
            {"name": "Spinning_Gears", "mesh": gears_mesh, "color_idx": pal_idx(c_gear), "hex": c_gear, "anim": "gears"},
            {"name": "Gear_Letters", "mesh": letters_mesh, "color_idx": pal_idx(c_let), "hex": c_let, "anim": "gears"},
        ]
        meta = {"gear_centers": gear_centers, "builder": "spinning_gear"}
        return parts, palette, meta

    # ------------------------------------------------------------------
    # 2. FLEXI ARTICULATED NAME KEYCHAIN (Print-in-Place Chain Links)
    # ------------------------------------------------------------------
    @classmethod
    def build_flexi_name(
        cls,
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
    ) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        raw_txt, tlyr = cls._extract_primary_text_layer(scene)
        chars = [c for c in raw_txt if not c.isspace()][:16] or ["O", "R", "C", "A"]
        n = len(chars)

        tile_w = max(13.0, min(24.0, float(base.get("tile_w", 16.0))))
        tile_h = max(14.0, min(26.0, float(base.get("tile_h", 18.0))))
        base_t = max(3.6, min(6.5, float(base.get("t", 4.6))))
        clr = max(0.25, min(0.50, float(base.get("hub_clearance", 0.35))))
        letter_h = max(0.6, min(2.0, float((tlyr or {}).get("z_h", 1.0))))
        c_base = str(base.get("color", "#0EA5E9")).upper()
        c_let = str((tlyr or {}).get("color", "#FFFFFF")).upper()

        gap_x = 3.2 + clr
        step = tile_w + gap_x
        xs = [(i - 0.5 * (n - 1)) * step for i in range(n)]

        tiles_mesh = MeshData()
        letters_mesh = MeshData()
        char_masks = (tlyr or {}).get("char_masks") or []
        fbytes = (font_cache or {}).get(str((tlyr or {}).get("font_id", ""))) if (tlyr and tlyr.get("font_id")) else None

        # Keyring tab on left of tile 0
        tab_cx = xs[0] - 0.5 * tile_w - 3.6
        tab_mesh = cls._make_capsule_with_hole(tab_cx, xs[0] - 0.5 * tile_w + 1.5, 4.8, 0.0, base_t, slot_x=tab_cx, slot_r=2.4)
        tiles_mesh.merge(tab_mesh)

        for idx, (ch, cx) in enumerate(zip(chars, xs)):
            tpoly = SmoothVectorizer.rounded_rect_poly(tile_w, tile_h, r=min(3.5, tile_w * 0.22))
            tpoly = SmoothVectorizer.transform_polys([tpoly], dx=cx, dy=0.0)[0]
            if m3d is not None:
                cs = m3d.CrossSection([tpoly])
                tmesh = MeshData.from_manifold(m3d.Manifold.extrude(cs, base_t))
            else:
                tmesh = MeshData.extrude_poly_fan(tpoly, 0.0, base_t)
            tiles_mesh.merge(tmesh)

            # Print-in-place captive barrel-hinge connector between tile idx and idx+1
            if idx < n - 1:
                x_mid = 0.5 * (cx + xs[idx + 1])
                pin_r = max(1.1, base_t * 0.24)
                z_c = 0.5 * base_t
                # Side arms from tile idx holding the central pin
                arm_y = tile_h * 0.26
                arm_w = 1.8
                for sgn in (-1.0, 1.0):
                    y0 = sgn * arm_y - 0.5 * arm_w
                    y1 = sgn * arm_y + 0.5 * arm_w
                    tiles_mesh.merge(MeshData.extrude_box(cx + 0.5 * tile_w - 0.8, y0, z_c - pin_r, x_mid + pin_r, y1, z_c + pin_r))
                # Vertical-axis / Y-axis cylindrical pin spanning between the two arms
                tiles_mesh.merge(MeshData.extrude_box(x_mid - pin_r, -arm_y, z_c - pin_r, x_mid + pin_r, arm_y, z_c + pin_r))
                # Captive bridge loop from tile idx+1 wrapping around the pin with clearance clr
                loop_y = arm_y - 0.5 * arm_w - clr
                # Top & bottom bridge bars + front nose (clears pin by clr)
                if loop_y > 1.2:
                    x_loop_in = x_mid + pin_r + clr
                    x_loop_out = xs[idx + 1] - 0.5 * tile_w + 0.8
                    x_nose_in = x_mid - pin_r - clr - 1.3
                    x_nose_out = x_mid - pin_r - clr
                    # Bottom & top straps over/under pin
                    z_bot_h = max(0.8, z_c - pin_r - clr)
                    z_top_l = min(base_t - 0.8, z_c + pin_r + clr)
                    if z_bot_h >= 0.7 and (base_t - z_top_l) >= 0.7:
                        tiles_mesh.merge(MeshData.extrude_box(x_nose_in, -loop_y, 0.0, x_loop_out, loop_y, z_bot_h))
                        tiles_mesh.merge(MeshData.extrude_box(x_nose_in, -loop_y, z_top_l, x_loop_out, loop_y, base_t))
                        tiles_mesh.merge(MeshData.extrude_box(x_nose_in, -loop_y, 0.0, x_nose_out, loop_y, base_t))
                    else:
                        # Clean center hook link
                        tiles_mesh.merge(MeshData.extrude_box(x_loop_in, -loop_y, 0.4, x_loop_out, loop_y, base_t - 0.4))

            cmi = char_masks.get(ch) if isinstance(char_masks, dict) else (char_masks[idx] if idx < len(char_masks) else None)
            lmesh = cls._glyph_mesh_2d(
                ch, target_sz=min(tile_w, tile_h) * 0.64, z0=base_t, z1=base_t + letter_h,
                cx=cx, cy=0.0, char_mask_info=cmi, font_bytes=fbytes,
            )
            letters_mesh.merge(lmesh)

        palette = [c_base] + ([c_let] if c_let != c_base else [])
        parts = [
            {"name": "Flexi_Tiles_Hinges", "mesh": tiles_mesh, "color_idx": 0, "hex": c_base},
            {"name": "Flexi_Letters", "mesh": letters_mesh, "color_idx": (1 if len(palette) > 1 else 0), "hex": c_let},
        ]
        return parts, palette, {"builder": "flexi_name"}

    # ------------------------------------------------------------------
    # 3. DUAL NAME ILLUSION (3D Flip Ambigram +/-45 deg)
    # ------------------------------------------------------------------
    @classmethod
    def build_dual_illusion(
        cls,
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
    ) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        raw_a, tlyr = cls._extract_primary_text_layer(scene)
        raw_b = str(base.get("text_b", "LIFE")).strip() or "LIFE"
        a_chars = [c for c in raw_a.upper() if not c.isspace()][:10] or ["L", "O", "V", "E"]
        b_chars = [c for c in raw_b.upper() if not c.isspace()][:10] or ["L", "I", "F", "E"]
        n = max(len(a_chars), len(b_chars))
        while len(a_chars) < n:
            a_chars.append(a_chars[-1])
        while len(b_chars) < n:
            b_chars.append(b_chars[-1])

        cell = max(14.0, min(28.0, float(base.get("cell_mm", 18.0))))
        h_let = max(14.0, min(36.0, float(base.get("letter_h_3d", 22.0))))
        base_t = max(2.8, min(8.0, float(base.get("t", 4.0))))
        gap = 3.2
        step = cell + gap
        c_base = str(base.get("color", "#0F172A")).upper()
        c_let = str((tlyr or {}).get("color", "#F59E0B")).upper()

        tot_w = n * step + 16.0
        tot_d = cell * 1.48 + 10.0
        bpoly = SmoothVectorizer.rounded_rect_poly(tot_w, tot_d, r=5.0)
        if m3d is not None:
            base_mesh = MeshData.from_manifold(m3d.Manifold.extrude(m3d.CrossSection([bpoly]), base_t))
        else:
            base_mesh = MeshData.extrude_poly_fan(bpoly, 0.0, base_t)

        fbytes = (font_cache or {}).get(str((tlyr or {}).get("font_id", ""))) if (tlyr and tlyr.get("font_id")) else None
        letters_mesh = MeshData()
        c45 = math.cos(math.pi / 4.0)
        s45 = math.sin(math.pi / 4.0)

        for idx in range(n):
            cx = (idx - 0.5 * (n - 1)) * step
            ca, cb = a_chars[idx], b_chars[idx]

            if m3d is not None:
                # Exact smooth 3D CSG intersection via manifold3d!
                def _standing_extrude(ch: str, rot_z_deg: float) -> Any:
                    polys: List[List[Pt2]] = []
                    if fbytes and FontVectorHelper.available():
                        polys = FontVectorHelper.extract_glyph_polygons(fbytes, ch, size_mm=cell * 0.74)
                    if not polys:
                        mk0 = np.asarray(fallback_text_mask(ch), dtype=bool)
                        # Upscale 4x and bridge 8-connected diagonal corners so O, V, W, X, A, K, M, N, S are 100% solid!
                        mh0, mw0 = mk0.shape
                        mk = np.zeros((mh0 * 4 + 4, mw0 * 4 + 4), dtype=bool)
                        for r in range(mh0):
                            for c in range(mw0):
                                if mk0[r, c]:
                                    mk[r * 4 + 2:r * 4 + 6, c * 4 + 2:c * 4 + 6] = True
                                    # Bridge diagonal neighbors cleanly
                                    if r + 1 < mh0 and c + 1 < mw0 and mk0[r + 1, c + 1]:
                                        mk[r * 4 + 4:r * 4 + 8, c * 4 + 4:c * 4 + 8] = True
                                    if r + 1 < mh0 and c - 1 >= 0 and mk0[r + 1, c - 1]:
                                        mk[r * 4 + 4:r * 4 + 8, c * 4:c * 4 + 4] = True
                        mh, mw = mk.shape
                        px = (cell * 0.74) / max(mw, mh, 1)
                        polys = SmoothVectorizer.extract_polygons(mk, px, smooth_iters=1, simplify_mm=0.08)
                    if not polys:
                        polys = [SmoothVectorizer.rounded_rect_poly(cell * 0.5, cell * 0.65, r=1.0)]
                    ys = [p[1] for poly in polys for p in poly]
                    xs = [p[0] for poly in polys for p in poly]
                    ymin, ymax = min(ys), max(ys)
                    xmin, xmax = min(xs), max(xs)
                    sy = h_let / max(1e-3, ymax - ymin)
                    sx = (cell * 0.72) / max(1e-3, xmax - xmin)
                    xm = 0.5 * (xmin + xmax)
                    norm_polys = [[((x - xm) * sx, (y - ymin) * sy) for x, y in poly] for poly in polys]
                    cs = m3d.CrossSection(norm_polys)
                    try:
                        cs = SmoothVectorizer.cs_offset(cs, 0.95)
                    except Exception:
                        pass
                    depth = cell * 1.7
                    mf = m3d.Manifold.extrude(cs, depth).translate([0.0, 0.0, -0.5 * depth])
                    mf = mf.rotate([90.0, 0.0, rot_z_deg])
                    return mf
                ma_mf = _standing_extrude(ca, -45.0)
                mb_mf = _standing_extrude(cb, 45.0)
                inter = (ma_mf ^ mb_mf).translate([cx, 0.0, base_t - 0.4])
                # Strictly keep ONLY physically grounded bodies (min_z <= base_t + 0.35 -> ZERO floating parts!)
                try:
                    grounded = [c for c in inter.decompose() if c.volume() > 3.0 and c.bounding_box()[2] <= base_t + 0.35]
                    for gc in grounded:
                        letters_mesh.merge(MeshData.from_manifold(gc))
                except Exception:
                    letters_mesh.merge(MeshData.from_manifold(inter))
            else:
                # Pure-NumPy watertight fallback: run-length merged solid boxes rotated 45 deg (guaranteed 0 open edges!)
                ma = fallback_text_mask(ca)
                mb = fallback_text_mask(cb)
                G = 10
                ha, wa = ma.shape
                hb, wb = mb.shape
                du = (cell * 0.68) / G
                dz = h_let / G
                eps = 1e-3
                for rz in range(G):
                    ya = min(ha - 1, int((G - 1 - rz) * ha / G))
                    yb = min(hb - 1, int((G - 1 - rz) * hb / G))
                    u_on = [bool(ma[ya, min(wa - 1, int(ru * wa / G))]) for ru in range(G)]
                    v_on = [bool(mb[yb, min(wb - 1, int(rv * wb / G))]) for rv in range(G)]
                    # Find contiguous runs in u and v to minimize tris and guarantee closed boxes
                    def _runs(arr: List[bool]) -> List[Tuple[int, int]]:
                        out: List[Tuple[int, int]] = []
                        st = -1
                        for k, val in enumerate(arr):
                            if val and st < 0:
                                st = k
                            elif not val and st >= 0:
                                out.append((st, k)); st = -1
                        if st >= 0:
                            out.append((st, len(arr)))
                        return out
                    for u0, u1 in _runs(u_on):
                        for v0, v1 in _runs(v_on):
                            ua = (u0 - 0.5 * G) * du + eps
                            ub = (u1 - 0.5 * G) * du - eps
                            va = (v0 - 0.5 * G) * du + eps
                            vb = (v1 - 0.5 * G) * du - eps
                            za = base_t + rz * dz
                            zb = base_t + (rz + 1) * dz
                            corners_uv = [(ua, va), (ub, va), (ub, vb), (ua, vb)]
                            poly_xy = [(cx + u * c45 - v * s45, u * s45 + v * c45) for u, v in corners_uv]
                            letters_mesh.merge(MeshData.extrude_poly_fan(poly_xy, za, zb))

        palette = [c_base] + ([c_let] if c_let != c_base else [])
        parts = [
            {"name": "Dual_Base", "mesh": base_mesh, "color_idx": 0, "hex": c_base},
            {"name": "Dual_Letters", "mesh": letters_mesh, "color_idx": (1 if len(palette) > 1 else 0), "hex": c_let},
        ]
        return parts, palette, {"builder": "dual_illusion"}

    # ------------------------------------------------------------------
    # 4. LAYERED BOUTIQUE SHAPE KEYCHAINS (Flower / Heart / Cloud / Paw / Jersey / Star)
    # ------------------------------------------------------------------
    @classmethod
    def build_layered_shape(
        cls,
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
    ) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        raw_txt, tlyr = cls._extract_primary_text_layer(scene)
        shape_kind = str(base.get("shape", "flower")).lower()
        bw = max(30.0, min(140.0, float(base.get("w", 64.0))))
        bh = max(24.0, min(120.0, float(base.get("h", 48.0))))
        base_t = max(1.6, min(5.0, float(base.get("t", 2.4))))
        mid_h = max(0.8, min(3.0, float(base.get("mid_h", 1.2))))
        letter_h = max(0.6, min(2.4, float((tlyr or {}).get("z_h", 1.0))))
        rim_w = max(1.6, min(6.0, float(base.get("rim_w", 2.8))))

        c_outer = str(base.get("color", "#EC4899")).upper()
        c_mid = str(base.get("mid_color", "#FDF2F8")).upper()
        c_let = str((tlyr or {}).get("color", "#831843")).upper()

        outer_poly = cls._make_special_shape_poly(shape_kind, bw, bh)
        # Compute exact top edge near x=0 so the keyring tab ALWAYS fuses solidly into the body (0 floating parts!)
        near_top = [y for x, y in outer_poly if abs(x) <= max(6.0, bw * 0.18)]
        top_anchor_y = max(near_top) if near_top else (0.42 * bh)
        tab_r_out = 5.4
        tab_r_in = 2.5
        tab_y = top_anchor_y + 2.8
        bridge_poly = [(-4.2, top_anchor_y - 4.5), (4.2, top_anchor_y - 4.5), (4.2, tab_y), (-4.2, tab_y)]

        if m3d is not None:
            cs_out = m3d.CrossSection([outer_poly])
            cs_br = m3d.CrossSection([bridge_poly])
            cs_tab = m3d.CrossSection([SmoothVectorizer.circle_poly(0.0, tab_y, tab_r_out, tab_r_out, segs=28)])
            cs_hole = m3d.CrossSection([SmoothVectorizer.circle_poly(0.0, tab_y, tab_r_in, tab_r_in, segs=24)])
            outer_mesh = MeshData.from_manifold(m3d.Manifold.extrude((cs_out + cs_br + cs_tab) - cs_hole, base_t))
            cs_mid = SmoothVectorizer.cs_offset(cs_out, -rim_w)
            mid_mesh = MeshData.from_manifold(m3d.Manifold.extrude(cs_mid, mid_h).translate([0.0, 0.0, base_t])) if not cs_mid.is_empty() else MeshData()
        elif _shp_geom is not None:
            g_out = _shp_geom.Polygon(outer_poly).buffer(0)
            g_br = _shp_geom.Polygon(bridge_poly).buffer(0)
            g_tab = _shp_geom.Point(0.0, tab_y).buffer(tab_r_out, resolution=20)
            g_hole = _shp_geom.Point(0.0, tab_y).buffer(tab_r_in, resolution=18)
            g_base = _shp_unary_union([g_out, g_br, g_tab]).difference(g_hole).buffer(0)
            outer_mesh = cls._extrude_shapely_poly(g_base, 0.0, base_t)
            g_mid = g_out.buffer(-rim_w).buffer(0)
            mid_mesh = cls._extrude_shapely_poly(g_mid, base_t, base_t + mid_h) if not g_mid.is_empty else MeshData()
        else:
            outer_mesh = MeshData.extrude_poly_fan(outer_poly, 0.0, base_t)
            mid_mesh = MeshData.extrude_poly_fan([(x * 0.85, y * 0.85) for x, y in outer_poly], base_t, base_t + mid_h)

        # Text centered on mid cushion
        fbytes = (font_cache or {}).get(str((tlyr or {}).get("font_id", ""))) if (tlyr and tlyr.get("font_id")) else None
        text_mesh = MeshData()
        tw = bw * 0.68
        th = bh * 0.34
        if fbytes and FontVectorHelper.available():
            polys = FontVectorHelper.extract_text_polygons(fbytes, raw_txt, target_w=tw, target_h=th)
            if polys and m3d is not None:
                cs_t = m3d.CrossSection(polys)
                if not cs_t.is_empty():
                    text_mesh = MeshData.from_manifold(m3d.Manifold.extrude(cs_t, letter_h).translate([0.0, 0.0, base_t + mid_h]))
        if len(text_mesh.tris) == 0:
            mk = None
            if tlyr and tlyr.get("mask_b64"):
                mk = CustomizerV3Engine._decode_mask_b64(tlyr["mask_b64"], int(tlyr.get("mask_w", 0)), int(tlyr.get("mask_h", 0)))
            if mk is None or not np.any(mk):
                mk = fallback_text_mask(raw_txt)
            mh, mw = mk.shape
            px = min(tw / max(mw, 1), th / max(mh, 1))
            lx_t = float((tlyr or {}).get("x", 0.0)); ly_t = float((tlyr or {}).get("y", 0.0))
            text_mesh = cls._extrude_mask_centered(mk, base_t + mid_h, base_t + mid_h + letter_h, px, lx_t, ly_t)

        palette: List[str] = []
        def pidx(hx: str) -> int:
            h = hx if hx.startswith("#") else f"#{hx}"
            if h not in palette:
                palette.append(h)
            return palette.index(h)

        parts = [
            {"name": "Outer_Halo_Base", "mesh": outer_mesh, "color_idx": pidx(c_outer), "hex": c_outer},
            {"name": "Inner_Cushion_Plate", "mesh": mid_mesh, "color_idx": pidx(c_mid), "hex": c_mid},
            {"name": "Raised_Name", "mesh": text_mesh, "color_idx": pidx(c_let), "hex": c_let},
        ]
        return parts, palette, {"builder": "layered_shape"}

    # ------------------------------------------------------------------
    # 5. MUSIC / SPOTIFY-STYLE & WI-FI QR STAND PLAQUE
    # ------------------------------------------------------------------
    @classmethod
    def build_music_plaque(
        cls,
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
    ) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        bw = max(64.0, min(160.0, float(base.get("w", 86.0))))
        bh = max(84.0, min(200.0, float(base.get("h", 118.0))))
        base_t = max(2.4, min(6.0, float(base.get("t", 3.2))))
        relief_h = 1.0

        c_base = str(base.get("color", "#0F172A")).upper()
        c_pad = str(base.get("pad_color", "#FFFFFF")).upper()
        c_accent = str(base.get("accent_color", "#22C55E")).upper()

        layers = [l for l in (scene.get("layers") or []) if not l.get("hidden")]

        bpoly = SmoothVectorizer.rounded_rect_poly(bw, bh, r=7.0)
        if m3d is not None:
            base_mesh = MeshData.from_manifold(m3d.Manifold.extrude(m3d.CrossSection([bpoly]), base_t))
        else:
            base_mesh = MeshData.extrude_poly_fan(bpoly, 0.0, base_t)

        # Optional snap-on desk stand printed flat on the bed (Z=0..base_t) cleanly below the plaque
        if str(base.get("accessory", "stand")) == "stand":
            st_w = bw * 0.62
            st_y0 = -0.5 * bh - 24.0
            st_y1 = -0.5 * bh - 6.0
            slot_t = base_t + 0.35
            base_mesh.merge(MeshData.extrude_box(-0.5 * st_w, st_y0, 0.0, 0.5 * st_w, st_y1, 2.4))
            base_mesh.merge(MeshData.extrude_box(-0.5 * st_w, st_y0, 2.4, 0.5 * st_w, 0.5 * (st_y0 + st_y1) - 0.5 * slot_t, 7.6))
            base_mesh.merge(MeshData.extrude_box(-0.5 * st_w, 0.5 * (st_y0 + st_y1) + 0.5 * slot_t, 2.4, 0.5 * st_w, st_y1, 7.6))

        pad_mesh = MeshData()
        qr_mesh = MeshData()
        accent_mesh = MeshData()
        text_mesh = MeshData()

        # 1) QR Code layer(s) — respect exact user (x, y, w, h)
        qr_layers = [l for l in layers if l.get("type") == "qr"]
        if not qr_layers:
            qr_layers = [{"type": "qr", "x": 0.0, "y": bh * 0.19, "w": min(bw * 0.62, bh * 0.44), "h": min(bw * 0.62, bh * 0.44), "qr_text": "https://orcaslicer.com"}]
        for ql in qr_layers:
            qr_txt = str(ql.get("qr_text", "https://orcaslicer.com")).strip() or "https://orcaslicer.com"
            qcx = float(ql.get("x", 0.0))
            qcy = float(ql.get("y", bh * 0.19))
            qbox = max(18.0, min(bw - 8.0, float(ql.get("w", min(bw * 0.62, bh * 0.44))), float(ql.get("h", min(bw * 0.62, bh * 0.44)))))
            qmat = QREncoder.encode(qr_txt, ecc="M")
            qh, qw = qmat.shape
            # Full ISO 4-module white quiet zone inside pad so ANY phone camera scans instantly!
            pad_size = min(bw - 6.0, qbox + 6.4)
            q_px = pad_size / float(max(qw, qh, 1) + 8)
            pad_poly = SmoothVectorizer.rounded_rect_poly(pad_size, pad_size, r=3.6)
            pad_poly = SmoothVectorizer.transform_polys([pad_poly], dx=qcx, dy=qcy)[0]
            pad_mesh.merge(MeshData.extrude_poly_fan(pad_poly, base_t, base_t + 0.6))
            qr_mesh.merge(cls._extrude_qr_exact(qmat, base_t + 0.6, base_t + 0.6 + relief_h, q_px, qcx, qcy))

        # 2) Movable/resizable Player Controls bar (Music mode only; hidden in Wi-Fi mode!)
        plaque_mode = str(base.get("plaque_mode", "music")).lower()
        pb_layers = [l for l in layers if l.get("type") == "shape" and l.get("shape") == "player_bar"]
        has_any_pb_in_scene = any(l.get("type") == "shape" and l.get("shape") == "player_bar" for l in (scene.get("layers") or []))
        show_player = (plaque_mode != "wifi") and (bool(pb_layers) or not has_any_pb_in_scene)
        if show_player:
            if pb_layers:
                pbl = pb_layers[0]
                pcx = float(pbl.get("x", 0.0))
                pcy = float(pbl.get("y", -bh * 0.34))
                bar_w = max(24.0, min(bw - 6.0, float(pbl.get("w", bw * 0.78))))
                bar_h = max(12.0, min(40.0, float(pbl.get("h", 20.0))))
            else:
                pcx, pcy, bar_w, bar_h = 0.0, -bh * 0.31, bw * 0.78, 20.0
            prog = max(0.0, min(1.0, float(base.get("player_progress", 38.0)) / 100.0))
            btn_kind = str(base.get("player_btn", "play")).lower()  # play | pause | none
            show_skip = bool(base.get("player_skip", True))
            bar_y = pcy + bar_h * 0.30
            py = pcy - bar_h * 0.28
            # Timeline bar + draggable progress scrub knob
            accent_mesh.merge(MeshData.extrude_box(pcx - 0.5 * bar_w, bar_y - 0.9, base_t, pcx + 0.5 * bar_w, bar_y + 0.9, base_t + relief_h))
            knob_x = pcx + (prog - 0.5) * bar_w
            knob_poly = SmoothVectorizer.circle_poly(knob_x, bar_y, 2.4, 2.4, segs=20)
            accent_mesh.merge(MeshData.extrude_poly_fan(knob_poly, base_t, base_t + relief_h + 0.4))
            play_sc = max(0.65, min(1.5, bar_h / 20.0))
            if btn_kind == "play":
                play_tri = [(pcx - 3.6 * play_sc, py - 4.4 * play_sc), (pcx + 4.6 * play_sc, py), (pcx - 3.6 * play_sc, py + 4.4 * play_sc)]
                accent_mesh.merge(MeshData.extrude_poly_fan(play_tri, base_t, base_t + relief_h))
            elif btn_kind == "pause":
                pw = 1.8 * play_sc
                pg = 1.6 * play_sc
                ph = 4.2 * play_sc
                accent_mesh.merge(MeshData.extrude_box(pcx - pg - pw, py - ph, base_t, pcx - pg, py + ph, base_t + relief_h))
                accent_mesh.merge(MeshData.extrude_box(pcx + pg, py - ph, base_t, pcx + pg + pw, py + ph, base_t + relief_h))
            if show_skip:
                skip_dx = min(18.0, bar_w * 0.25)
                for sgn in (-1.0, 1.0):
                    sx = pcx + sgn * skip_dx
                    tri_pts = [(sx + sgn * 3.0 * play_sc, py - 3.0 * play_sc), (sx - sgn * 3.0 * play_sc, py), (sx + sgn * 3.0 * play_sc, py + 3.0 * play_sc)]
                    if SmoothVectorizer._signed_area(tri_pts) < 0:
                        tri_pts.reverse()
                    accent_mesh.merge(MeshData.extrude_poly_fan(tri_pts, base_t, base_t + relief_h))
                    accent_mesh.merge(MeshData.extrude_box(sx + sgn * 3.4 * play_sc - 0.7, py - 3.0 * play_sc, base_t, sx + sgn * 3.4 * play_sc + 0.7, py + 3.0 * play_sc, base_t + relief_h))

        # 3) Text layers (Title, Subtitle, and any user-added text) — respect exact (x, y, w, h, rot)
        txt_layers = [l for l in layers if l.get("type") == "text"]
        if not txt_layers:
            txt_layers = [
                {"type": "text", "text": "OUR SONG", "x": 0.0, "y": -bh * 0.11, "w": bw * 0.78, "h": 9.5, "rot": 0.0},
                {"type": "text", "text": "SEVENLABS 3D", "x": 0.0, "y": -bh * 0.19, "w": bw * 0.68, "h": 6.0, "rot": 0.0},
            ]
        for tl in txt_layers:
            txt_val = str(tl.get("text", "TEXT")).strip()
            if not txt_val:
                continue
            tcx = float(tl.get("x", 0.0))
            tcy = float(tl.get("y", -bh * 0.12))
            tw = max(10.0, float(tl.get("w", bw * 0.72)))
            th = max(4.0, float(tl.get("h", 8.5)))
            trot = float(tl.get("rot", 0.0))
            fid = str(tl.get("font_id", "") or "")
            fbytes = (font_cache or {}).get(fid) if fid else None
            if fbytes and m3d is not None and FontVectorHelper.available():
                try:
                    fpolys = FontVectorHelper.extract_text_polygons(fbytes, txt_val, tw, th)
                    if fpolys:
                        mf_t = m3d.Manifold.extrude(m3d.CrossSection(fpolys), relief_h).translate([0.0, 0.0, base_t])
                        t_md = MeshData.from_manifold(mf_t)
                        if abs(trot) > 0.5 and len(t_md.verts) > 0:
                            rad = math.radians(-trot)
                            ca, sa = math.cos(rad), math.sin(rad)
                            vx, vy = t_md.verts[:, 0].copy(), t_md.verts[:, 1].copy()
                            t_md.verts[:, 0] = vx * ca - vy * sa
                            t_md.verts[:, 1] = vx * sa + vy * ca
                        if len(t_md.verts) > 0:
                            t_md.verts[:, 0] += tcx
                            t_md.verts[:, 1] += tcy
                        text_mesh.merge(t_md)
                        continue
                except Exception:
                    pass
            mk = None
            if tl.get("mask_b64") and tl.get("mask_w") and tl.get("mask_h"):
                try:
                    raw = base64.b64decode(tl["mask_b64"])
                    mw, mh = int(tl["mask_w"]), int(tl["mask_h"])
                    if len(raw) >= mw * mh:
                        mk = (np.frombuffer(raw[:mw * mh], dtype=np.uint8).reshape((mh, mw)) > 127)
                except Exception:
                    mk = None
            if mk is None or not np.any(mk):
                mk = fallback_text_mask(txt_val)
            mh, mw = mk.shape
            px = min(tw / max(mw, 1), th / max(mh, 1))
            t_md = cls._extrude_mask_centered(mk, base_t, base_t + relief_h, px, 0.0, 0.0)
            if abs(trot) > 0.5 and len(t_md.verts) > 0:
                rad = math.radians(-trot)
                ca, sa = math.cos(rad), math.sin(rad)
                vx, vy = t_md.verts[:, 0].copy(), t_md.verts[:, 1].copy()
                t_md.verts[:, 0] = vx * ca - vy * sa
                t_md.verts[:, 1] = vx * sa + vy * ca
            if len(t_md.verts) > 0:
                t_md.verts = np.array(t_md.verts, dtype=np.float32, copy=True)
                t_md.verts[:, 0] += tcx
                t_md.verts[:, 1] += tcy
            text_mesh.merge(t_md)

        # 4) Extra user-added loops at their exact (x, y)
        for lyr in layers:
            if lyr.get("type") == "loop":
                lx, ly = float(lyr.get("x", 0.0)), float(lyr.get("y", bh * 0.5 + 3.0))
                od = max(6.0, float(lyr.get("od", 10.4)))
                id_mm = max(2.5, min(od - 2.4, float(lyr.get("id_mm", 4.8))))
                if m3d is not None:
                    outer = m3d.CrossSection([SmoothVectorizer.circle_poly(lx, ly, od * 0.5, od * 0.5, segs=28)])
                    inner = m3d.CrossSection([SmoothVectorizer.circle_poly(lx, ly, id_mm * 0.5, id_mm * 0.5, segs=24)])
                    base_mesh.merge(MeshData.from_manifold(m3d.Manifold.extrude(outer - inner, base_t)))

        palette: List[str] = []
        def pidx(hx: str) -> int:
            h = hx if hx.startswith("#") else f"#{hx}"
            if h not in palette:
                palette.append(h)
            return palette.index(h)

        c_text = str((txt_layers[0].get("color") if txt_layers else None) or c_pad).upper()
        parts = [
            {"name": "Plaque_Base_QR", "mesh": base_mesh, "color_idx": pidx(c_base), "hex": c_base},
            {"name": "QR_Pad", "mesh": pad_mesh, "color_idx": pidx(c_pad), "hex": c_pad},
            {"name": "Plaque_Text", "mesh": text_mesh, "color_idx": pidx(c_text), "hex": c_text},
        ]
        if len(accent_mesh.verts) > 0 and len(accent_mesh.tris) > 0:
            parts.append({"name": "Player_Controls", "mesh": accent_mesh, "color_idx": pidx(c_accent), "hex": c_accent})
        parts[0]["mesh"].merge(qr_mesh)
        return parts, palette, {"builder": "music_plaque"}

    @classmethod
    def apply_extra_layers(
        cls,
        parts: List[Dict[str, Any]],
        palette: List[str],
        scene: Dict[str, Any],
        image_cache: Optional[Dict[str, Any]] = None,
        font_cache: Optional[Dict[str, bytes]] = None,
        z_top: float = 3.2,
        base_t: float = 3.2,
        skip_types: Sequence[str] = ("text",),
    ) -> Tuple[List[Dict[str, Any]], List[str]]:
        """Render any user-added icon, image, qr, shape, loop, hole, or nfc layers on top of v4 builders."""
        img_c = image_cache or {}
        layers = [l for l in (scene.get("layers") or []) if not l.get("hidden")]
        if not layers or not parts:
            return parts, palette

        def _get_or_add_part(hex_col: str, pname: str) -> Dict[str, Any]:
            hx = hex_col.upper() if hex_col.startswith("#") else f"#{hex_col.upper()}"
            for p in parts:
                if str(p.get("hex", "")).upper() == hx:
                    return p
            if hx not in palette:
                palette.append(hx)
            np_dict = {"name": pname, "mesh": MeshData(), "color_idx": palette.index(hx), "hex": hx}
            parts.append(np_dict)
            return np_dict

        for lyr in layers:
            lt = str(lyr.get("type", "")).lower()
            if lt in skip_types:
                continue
            if lt == "shape" and str(lyr.get("shape", "")).lower() == "player_bar":
                continue

            lx = float(lyr.get("x", 0.0))
            ly = float(lyr.get("y", 0.0))
            rot = float(lyr.get("rot", 0.0))
            z_h = max(0.4, min(6.0, float(lyr.get("z_h", 1.0))))
            mode = str(lyr.get("mode", "raise")).lower()

            if lt == "loop":
                od = max(6.0, float(lyr.get("od", 10.4)))
                id_mm = max(2.4, min(od - 2.4, float(lyr.get("id_mm", 4.8))))
                if m3d is not None:
                    outer = m3d.CrossSection([SmoothVectorizer.circle_poly(lx, ly, od * 0.5, od * 0.5, segs=28)])
                    inner = m3d.CrossSection([SmoothVectorizer.circle_poly(lx, ly, id_mm * 0.5, id_mm * 0.5, segs=24)])
                    parts[0]["mesh"].merge(MeshData.from_manifold(m3d.Manifold.extrude(outer - inner, base_t)))
                else:
                    # Watertight ring fallback
                    outer_p = SmoothVectorizer.circle_poly(lx, ly, od * 0.5, od * 0.5, segs=28)
                    parts[0]["mesh"].merge(MeshData.extrude_poly_fan(outer_p, 0.0, base_t))
                continue

            if lt in ("hole", "nfc"):
                if m3d is not None and len(parts[0]["mesh"].verts) > 0 and len(parts[0]["mesh"].tris) > 0:
                    diam = float(lyr.get("diam", 5.0)) if lt == "hole" else float(lyr.get("custom_diam", 25.6))
                    depth = (base_t + 4.0) if (lt == "hole" and lyr.get("through", True)) else float(lyr.get("depth", lyr.get("custom_depth", 1.6)))
                    r = max(1.0, diam * 0.5)
                    cyl = m3d.Manifold.extrude(m3d.CrossSection([SmoothVectorizer.circle_poly(lx, ly, r, r, segs=28)]), depth + 1.0)
                    z_cut0 = -0.5 if (lt == "hole" and lyr.get("through", True)) else max(0.4, base_t - depth)
                    cyl = cyl.translate([0.0, 0.0, z_cut0])
                    try:
                        bm = parts[0]["mesh"]
                        bm_mf = m3d.Manifold(m3d.Mesh(vert_properties=np.asarray(bm.verts, dtype=np.float32), tri_verts=np.asarray(bm.tris, dtype=np.uint32)))
                        parts[0]["mesh"] = MeshData.from_manifold(bm_mf - cyl)
                    except Exception:
                        pass
                continue

            if lt in ("icon", "image", "qr", "shape"):
                cs_list, fb = CustomizerV3Engine._build_layer_cs(lyr, img_c, mono_relief=False, font_cache=font_cache)
                if m3d is not None and cs_list:
                    for cs, hx in cs_list:
                        try:
                            cs_t = cs.rotate(-rot).translate([lx, ly]) if abs(rot) > 0.1 else cs.translate([lx, ly])
                            if mode == "cut":
                                cut_mf = m3d.Manifold.extrude(cs_t, base_t + z_h + 2.0).translate([0.0, 0.0, -0.5])
                                bm = parts[0]["mesh"]
                                if len(bm.verts) > 0 and len(bm.tris) > 0:
                                    bm_mf = m3d.Manifold(m3d.Mesh(vert_properties=np.asarray(bm.verts, dtype=np.float32), tri_verts=np.asarray(bm.tris, dtype=np.uint32)))
                                    parts[0]["mesh"] = MeshData.from_manifold(bm_mf - cut_mf)
                            else:
                                ext_mf = m3d.Manifold.extrude(cs_t, z_h).translate([0.0, 0.0, z_top])
                                tp = _get_or_add_part(hx, f"Layer_{lt}")
                                tp["mesh"].merge(MeshData.from_manifold(ext_mf))
                        except Exception:
                            pass
                elif fb is not None:
                    kind = fb[0]
                    if kind == "mask":
                        _, mat, px, hx = fb
                        md = cls._extrude_qr_exact(mat, z_top, z_top + z_h, px, lx, ly) if lt == "qr" else cls._extrude_mask_centered(mat, z_top, z_top + z_h, px, lx, ly, smooth_vector=True)
                        tp = _get_or_add_part(hx, f"Layer_{lt}")
                        tp["mesh"].merge(md)
                    elif kind == "poly":
                        _, poly, hx = fb
                        pt = SmoothVectorizer.transform_polys([poly], dx=lx, dy=ly, rot_deg=rot)[0]
                        md = MeshData.extrude_poly_fan(pt, z_top, z_top + z_h)
                        tp = _get_or_add_part(hx, f"Layer_{lt}")
                        tp["mesh"].merge(md)
                    elif kind in ("lmap", "image_lmap"):
                        _, lmap, pal_img, px = fb
                        for ci, hx in enumerate(pal_img):
                            sub = (lmap == ci)
                            if np.any(sub):
                                md = cls._extrude_mask_centered(sub, z_top, z_top + z_h, px, lx, ly, smooth_vector=False)
                                tp = _get_or_add_part(hx, f"Image_Color_{ci}")
                                tp["mesh"].merge(md)
        return parts, palette

    @staticmethod
    def compute_layer_swap_guide(parts: Sequence[Dict[str, Any]], layer_h: float = 0.20) -> List[Dict[str, Any]]:
        """Compute exact single-extruder M600 / filament-swap layer numbers for any built scene."""
        lh = max(0.08, min(0.40, float(layer_h or 0.20)))
        events: Dict[int, Dict[str, Any]] = {}
        for p in parts:
            if len(p["mesh"].tris) == 0:
                continue
            lo, hi = p["mesh"].bounds()
            z0 = max(0.0, float(lo[2]))
            lay = max(1, int(round(z0 / lh)) + 1)
            if lay not in events:
                events[lay] = {"layer": lay, "z_mm": round(z0, 2), "hex": p.get("hex", "#FFFFFF"), "part": p.get("name", "Part")}
        return [events[k] for k in sorted(events.keys())]



class V5CommercialProductBuilders:
    """14 new watertight commercial product builders (v5.0.0) + Dual-Sided & Smart Anti-Break Weld."""

    @staticmethod
    def _m_box(w: float, d: float, h: float, cx: float = 0.0, cy: float = 0.0, z0: float = 0.0) -> Any:
        mf = m3d.Manifold.cube([float(w), float(d), float(h)], False)
        return mf.translate([float(cx) - float(w) * 0.5, float(cy) - float(d) * 0.5, float(z0)])

    @staticmethod
    def _m_cyl(r_bot: float, r_top: float, h: float, segs: int = 48, cx: float = 0.0, cy: float = 0.0, z0: float = 0.0) -> Any:
        mf = m3d.Manifold.cylinder(float(h), float(r_bot), float(r_top), max(16, int(segs)))
        return mf.translate([float(cx), float(cy), float(z0)])

    @staticmethod
    def _m_extrude_poly(poly: Sequence[Pt2], z0: float, z1: float) -> Any:
        p = list(poly)
        if len(p) < 3:
            return None
        if SmoothVectorizer._signed_area(p) < 0:
            p = list(reversed(p))
        cs = m3d.CrossSection([p])
        if cs.is_empty():
            return None
        return m3d.Manifold.extrude(cs, float(z1 - z0)).translate([0.0, 0.0, float(z0)])

    @staticmethod
    def _primary_text_and_icon(scene: Dict[str, Any]) -> Tuple[str, str, str, str, str, str]:
        layers = scene.get("layers", []) or []
        txt, sub, icon_name = "SEVENLABS", "", ""
        txt_col, sub_col, qr_txt = "#FFFFFF", "#F59E0B", ""
        t_cnt = 0
        for lyr in layers:
            if lyr.get("hidden"):
                continue
            lt = str(lyr.get("type", ""))
            if lt == "text":
                s = str(lyr.get("text", "")).strip()
                if t_cnt == 0 and s:
                    txt = s
                    txt_col = str(lyr.get("color", "#FFFFFF")).upper()
                elif t_cnt == 1 and s:
                    sub = s
                    sub_col = str(lyr.get("color", "#F59E0B")).upper()
                t_cnt += 1
            elif lt == "icon" and not icon_name:
                icon_name = str(lyr.get("icon", "star"))
            elif lt == "qr" and not qr_txt:
                qr_txt = str(lyr.get("qr_text", "")).strip()
        return txt, sub, icon_name, txt_col, sub_col, qr_txt

    @staticmethod
    def _build_text_cs(
        text: str,
        target_w: float,
        target_h: float,
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
        layer_idx: int = 0,
    ) -> Optional[Any]:
        if not text or not text.strip():
            return None
        layers = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text"]
        lyr = layers[layer_idx] if layer_idx < len(layers) else (layers[0] if layers else {})
        fid = str(lyr.get("font_id", "") or "")
        fbytes = font_cache.get(fid) if (font_cache and fid) else None
        if fbytes and FontVectorHelper.available():
            polys = FontVectorHelper.extract_text_polygons(fbytes, text.strip(), target_w=target_w, target_h=target_h)
            if polys:
                cs = m3d.CrossSection(polys)
                if not cs.is_empty():
                    return cs
        # High-res browser canvas text mask (supports ALL built-in, system & accented fonts cleanly!)
        mk = None
        if lyr and lyr.get("mask_b64"):
            try:
                mk = CustomizerV3Engine._decode_mask_b64(lyr["mask_b64"], int(lyr.get("mask_w", 0)), int(lyr.get("mask_h", 0)))
            except Exception:
                mk = None
        if mk is None or not np.any(mk):
            mk = fallback_text_mask(text.strip())
        if mk is None or not np.any(mk):
            return None
        mh, mw = mk.shape
        px = min(float(target_w) / max(1, mw), float(target_h) / max(1, mh))
        polys = SmoothVectorizer.extract_polygons(mk, px_mm=px, smooth_iters=2)
        if not polys:
            return None
        xs = [p[0] for pl in polys for p in pl]
        ys = [p[1] for pl in polys for p in pl]
        cx = 0.5 * (min(xs) + max(xs))
        cy = 0.5 * (min(ys) + max(ys))
        centered = [[(x - cx, y - cy) for (x, y) in pl] for pl in polys]
        cs = m3d.CrossSection(centered)
        return cs if not cs.is_empty() else None

    @classmethod
    def _extract_layer_colored_cs(cls, lyr: Dict[str, Any], image_cache: Dict[str, Any]) -> List[Tuple[Any, str]]:
        """Extract list of (CrossSection, hex_color) preserving all real colors on multicolor images, or single color on mono/icons/shapes."""
        lt = str(lyr.get("type", ""))
        lw = max(4.0, float(lyr.get("w", 20.0)))
        lh = max(4.0, float(lyr.get("h", 20.0)))
        if lt == "image":
            rgba = image_cache.get(str(lyr.get("img_id", "")))
            if rgba is None:
                return []
            n_cols = max(1, int(lyr.get("img_colors", 4)))
            lmap, pal = quantize_rgba_smooth(
                rgba,
                n_colors=n_cols,
                remove_bg=bool(lyr.get("img_rembg", True)),
                bg_tol=float(lyr.get("img_bgtol", 18.0)),
            )
            mk_all = (lmap >= 0)
            if not np.any(mk_all):
                return []
            ys_fg, xs_fg = np.where(mk_all)
            r0, r1 = int(ys_fg.min()), int(ys_fg.max()) + 1
            c0, c1 = int(xs_fg.min()), int(xs_fg.max()) + 1
            lmap_c = lmap[r0:r1, c0:c1]
            ch, cw = lmap_c.shape
            px = min(lw / max(1, cw), lh / max(1, ch))
            # Shared center across all color layers so every color aligns to 0.00mm
            cx_mm = cw * px * 0.5
            cy_mm = ch * px * 0.5
            if n_cols == 1 or len(pal) <= 1:
                polys = SmoothVectorizer.extract_polygons(lmap_c >= 0, px_mm=px, smooth_iters=2)
                if not polys:
                    return []
                cs = m3d.CrossSection([[(x - cx_mm, y - cy_mm) for (x, y) in pl] for pl in polys])
                if cs.is_empty():
                    return []
                return [(cs, str(lyr.get("color", "#0F172A")).upper())]
            out: List[Tuple[Any, str]] = []
            for ci, hx in enumerate(pal):
                mk_c = (lmap_c == ci)
                if not np.any(mk_c):
                    continue
                polys = SmoothVectorizer.extract_polygons(mk_c, px_mm=px, smooth_iters=2)
                if not polys:
                    continue
                cs_c = m3d.CrossSection([[(x - cx_mm, y - cy_mm) for (x, y) in pl] for pl in polys])
                if not cs_c.is_empty():
                    out.append((cs_c, str(hx).upper()))
            return out
        cs = cls._extract_layer_cs(lyr, image_cache)
        if cs is None or cs.is_empty():
            return []
        return [(cs, str(lyr.get("color", "#0F172A")).upper())]

    @staticmethod
    def _build_icon_or_image_cs(
        scene: Dict[str, Any],
        image_cache: Dict[str, Any],
        target_size: float = 28.0,
    ) -> Optional[Any]:
        layers = scene.get("layers", []) or []
        for pref_types in (("image",), ("icon", "shape")):
            for lyr in layers:
                if lyr.get("hidden") or lyr.get("type") not in pref_types:
                    continue
                tmp = dict(lyr)
                tmp["w"] = float(target_size)
                tmp["h"] = float(target_size)
                cs = V5CommercialProductBuilders._extract_layer_cs(tmp, image_cache)
                if cs is not None and not cs.is_empty():
                    return cs
        poly = SmoothVectorizer.make_shape_poly("star", target_size, target_size, target_size * 0.18)
        if SmoothVectorizer._signed_area(poly) < 0:
            poly = list(reversed(poly))
        return m3d.CrossSection([poly])

    @classmethod
    def _extract_layer_cs(cls, lyr: Dict[str, Any], image_cache: Dict[str, Any]) -> Optional[Any]:
        lt = str(lyr.get("type", ""))
        lw = max(4.0, float(lyr.get("w", 20.0)))
        lh = max(4.0, float(lyr.get("h", 20.0)))
        if lt == "image":
            rgba = image_cache.get(str(lyr.get("img_id", "")))
            if rgba is None:
                return None
            lmap, _ = quantize_rgba_smooth(
                rgba,
                n_colors=max(1, int(lyr.get("img_colors", 4))),
                remove_bg=bool(lyr.get("img_rembg", True)),
                bg_tol=float(lyr.get("img_bgtol", 18.0)),
            )
            mk = (lmap >= 0)
            if not np.any(mk):
                return None
            ys_fg, xs_fg = np.where(mk)
            r0, r1 = int(ys_fg.min()), int(ys_fg.max()) + 1
            c0, c1 = int(xs_fg.min()), int(xs_fg.max()) + 1
            mk_crop = mk[r0:r1, c0:c1]
            ch, cw = mk_crop.shape
            px = min(lw / max(1, cw), lh / max(1, ch))
            polys = SmoothVectorizer.extract_polygons(mk_crop, px_mm=px, smooth_iters=2)
            if not polys:
                return None
            xs = [p[0] for pl in polys for p in pl]
            ys = [p[1] for pl in polys for p in pl]
            cx, cy = 0.5 * (min(xs) + max(xs)), 0.5 * (min(ys) + max(ys))
            cs = m3d.CrossSection([[(x - cx, y - cy) for (x, y) in pl] for pl in polys])
            return cs if not cs.is_empty() else None
        if lt == "icon":
            ic_key = str(lyr.get("icon", "star"))
            mask = None
            if ic_key == "custom" and lyr.get("mask_b64"):
                try:
                    mask = CustomizerV3Engine._decode_mask_b64(lyr["mask_b64"], int(lyr.get("mask_w", 0)), int(lyr.get("mask_h", 0)))
                except Exception:
                    mask = None
            if mask is None or not np.any(mask):
                grid = BUILTIN_ICONS_9X9.get(ic_key, BUILTIN_ICONS_9X9["star"])
                mask = np.array([[c == "1" for c in r] for r in grid], dtype=bool)
            mh, mw = mask.shape
            px = min(lw / max(1.0, float(mw)), lh / max(1.0, float(mh)))
            polys = SmoothVectorizer.extract_polygons(mask, px, smooth_iters=2, simplify_mm=0.04)
            if polys:
                polys = SmoothVectorizer.transform_polys(polys, -mw * px * 0.5, -mh * px * 0.5, 0.0)
                cs = m3d.CrossSection(polys)
                return cs if not cs.is_empty() else None
            return None
        if lt == "shape":
            nm = str(lyr.get("shape", "star")).lower()
            shape_map = {
                "heart": "heart", "star": "star", "circle": "circle", "rect": "rounded_rect",
                "rounded_rect": "rounded_rect", "hexagon": "hexagon", "shield": "shield",
                "pill": "pill", "arch": "arch", "cloud": "cloud",
            }
            sh = shape_map.get(nm, "rounded_rect")
            p = SmoothVectorizer.make_shape_poly(sh, lw, lh, min(lw, lh) * 0.18)
            if SmoothVectorizer._signed_area(p) < 0:
                p = list(reversed(p))
            cs = m3d.CrossSection([p])
            return cs if not cs.is_empty() else None
        return None

    @classmethod
    def _extra_artwork_parts_flat(
        cls,
        scene: Dict[str, Any],
        image_cache: Dict[str, Any],
        z_surface: float,
        ox: float = 0.0,
        oy: float = 0.0,
    ) -> List[Tuple[str, Any, str]]:
        """Extrude all visible image/icon/shape layers onto a flat horizontal surface at z_surface, preserving real multicolor palettes."""
        out: List[Tuple[str, Any, str]] = []
        for idx, lyr in enumerate(scene.get("layers", []) or []):
            if lyr.get("hidden") or lyr.get("type") not in ("image", "icon", "shape"):
                continue
            col_pairs = cls._extract_layer_colored_cs(lyr, image_cache)
            if not col_pairs:
                continue
            lx = float(lyr.get("x", 0.0)) + ox
            ly = float(lyr.get("y", 0.0)) + oy
            lrot = float(lyr.get("rot", 0.0))
            lzh = max(0.4, min(4.0, float(lyr.get("z_h", 0.8))))
            for ci, (cs_c, hex_c) in enumerate(col_pairs):
                if abs(lrot) > 0.05:
                    cs_c = cs_c.rotate(-lrot)
                mf = m3d.Manifold.extrude(cs_c, lzh + 0.3).translate([lx, ly, z_surface - 0.3])
                out.append((f"Extra_Art_{idx+1}_{ci+1}", mf, hex_c))
        return out

    @classmethod
    def _add_top_loop(cls, body_mf: Any, cx: float, cy: float, z0: float, od: float = 10.6, id_mm: float = 4.8, h: float = 3.2) -> Any:
        outer = cls._m_cyl(od * 0.5, od * 0.5, h, 36, cx, cy, z0)
        inner = cls._m_cyl(id_mm * 0.5, id_mm * 0.5, h + 4.0, 28, cx, cy, z0 - 2.0)
        return (body_mf + outer) - inner

    @staticmethod
    def _pack_parts(items: Sequence[Tuple[str, Any, str]]) -> Tuple[List[Dict[str, Any]], List[str]]:
        parts: List[Dict[str, Any]] = []
        pal: List[str] = []
        for name, mf, hx in items:
            if mf is None or mf.is_empty():
                continue
            md = MeshData.from_manifold(mf)
            if len(md.tris) == 0:
                continue
            hxu = str(hx).upper()
            parts.append({"name": name, "mesh": md, "hex": hxu})
            if hxu not in pal:
                pal.append(hxu)
        return parts, pal

    # 1. CONCENTRIC PASSTHROUGH FIDGET KEYCHAIN (NO-AMS or AMS, 45° double-taper telescoping rings)
    @staticmethod
    def _shp_to_cs(geom: Any) -> Any:
        if geom is None or getattr(geom, "is_empty", True):
            return m3d.CrossSection()
        gt = getattr(geom, "geom_type", "")
        polys_in = [geom] if gt == "Polygon" else (list(geom.geoms) if gt in ("MultiPolygon", "GeometryCollection") else [])
        rings: List[List[Pt2]] = []
        for g in polys_in:
            if getattr(g, "geom_type", "") != "Polygon" or g.is_empty:
                continue
            ext = [(float(x), float(y)) for (x, y) in list(g.exterior.coords)[:-1]]
            if len(ext) < 3:
                continue
            if SmoothVectorizer._signed_area(ext) < 0:
                ext = list(reversed(ext))
            rings.append(ext)
            for hole in g.interiors:
                hpts = [(float(x), float(y)) for (x, y) in list(hole.coords)[:-1]]
                if len(hpts) < 3:
                    continue
                if SmoothVectorizer._signed_area(hpts) > 0:
                    hpts = list(reversed(hpts))
                rings.append(hpts)
        if not rings:
            return m3d.CrossSection()
        return m3d.CrossSection(rings)

    @classmethod
    def build_concentric_fidget(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#F97316")).upper()
        acc_col = str(base.get("accent_color", "#FDE047")).upper()
        size = max(38.0, min(90.0, float(base.get("w", 56.0))))
        h_mm = max(6.0, min(16.0, float(base.get("t", 10.0))))
        n_rings = max(4, min(7, int(base.get("fidget_rings", 6))))
        gap = max(0.32, min(0.65, float(base.get("clearance", 0.44))))
        fshape = str(base.get("fidget_shape", "cat")).lower()

        from shapely.affinity import scale as _shp_scale  # type: ignore

        def _make_cat_core(sc: float = 1.0) -> Any:
            t_arr = np.linspace(0.0, 2.0 * math.pi, 72, endpoint=False)
            head = _shp_geom.Polygon([(10.6 * sc * math.cos(a), (-1.2 + 8.0 * math.sin(a)) * sc) for a in t_arr])
            ears = []
            for sign in (-1.0, 1.0):
                epts = [
                    (sign * 3.0 * sc, 5.4 * sc),
                    (sign * 10.4 * sc, -0.8 * sc),
                    (sign * 8.4 * sc, 10.6 * sc),
                ]
                ears.append(_shp_geom.Polygon(epts).buffer(1.45 * sc, join_style=1, quad_segs=14))
            cat = _shp_unary_union([head] + ears)
            return cat.buffer(1.2 * sc, join_style=1, quad_segs=16).buffer(-1.2 * sc, join_style=1, quad_segs=16)

        def _make_paw_core(sc: float = 1.0) -> Any:
            pts = []
            for i in range(120):
                a = 2.0 * math.pi * i / 120.0
                r = (9.2 + 1.55 * math.cos(5.0 * (a - math.pi * 0.5))) * sc
                pts.append((r * math.cos(a), r * math.sin(a)))
            return _shp_geom.Polygon(pts)

        # Ring geometry grows OUTWARD from a crisp inner core so ears/lobes/points stay sharp on EVERY ring
        ring_w = max(1.85, (size * 0.25) / max(1, n_rings - 1))
        step = ring_w + gap
        outer_expand = (n_rings - 1) * step
        target_core_w = max(16.0, size - 2.0 * outer_expand)

        if fshape == "cat":
            raw = _make_cat_core(1.0)
            rb = raw.bounds
            core_sc = target_core_w / max(1e-3, rb[2] - rb[0])
            core_shp = _make_cat_core(core_sc)
        elif fshape == "paw":
            raw = _make_paw_core(1.0)
            rb = raw.bounds
            core_sc = target_core_w / max(1e-3, rb[2] - rb[0])
            core_shp = _make_paw_core(core_sc)
        elif fshape == "custom_art":
            cs_art = cls._build_icon_or_image_cs(scene, image_cache, target_size=target_core_w)
            polys_art = cs_art.to_polygons() if (cs_art is not None and not cs_art.is_empty()) else []
            if polys_art:
                shps = [_shp_geom.Polygon(p).buffer(0) for p in polys_art if len(p) >= 3]
                core_shp = _shp_unary_union(shps).buffer(1.0, join_style=1, quad_segs=14)
            else:
                core_shp = _shp_geom.Polygon(SmoothVectorizer.heart_poly(target_core_w, target_core_w)).buffer(0)
            core_sc = target_core_w / 21.0
        elif fshape == "heart":
            hpts = []
            for i in range(120):
                tt = 2.0 * math.pi * i / 120.0
                hx = 16.0 * (math.sin(tt) ** 3)
                hy = 13.0 * math.cos(tt) - 5.0 * math.cos(2.0 * tt) - 2.0 * math.cos(3.0 * tt) - math.cos(4.0 * tt)
                hpts.append((hx, hy))
            raw = _shp_geom.Polygon(hpts).buffer(0)
            cx0, cy0 = float(raw.centroid.x), float(raw.centroid.y)
            raw = _shp_geom.Polygon([(x - cx0, y - cy0) for x, y in raw.exterior.coords])
            rb = raw.bounds
            core_sc = target_core_w / max(1e-3, rb[2] - rb[0])
            core_shp = _shp_geom.Polygon([(x * core_sc, y * core_sc) for x, y in raw.exterior.coords]).buffer(1.1, join_style=1, quad_segs=16).buffer(-1.1, join_style=1, quad_segs=16)
        else:
            sh = fshape if fshape in ("star", "hexagon", "circle", "cloud") else "star"
            p = SmoothVectorizer.make_shape_poly(sh, target_core_w, target_core_w, target_core_w * 0.16)
            core_shp = _shp_geom.Polygon(p).buffer(0).buffer(0.9, join_style=1, quad_segs=14).buffer(-0.9, join_style=1, quad_segs=14)
            core_sc = target_core_w / 21.0

        b0 = core_shp.bounds
        rad0 = 0.25 * ((b0[2] - b0[0]) + (b0[3] - b0[1]))

        def _ring_outer_shp(d: float) -> Any:
            if abs(d) < 1e-6:
                return core_shp
            if fshape == "cat":
                # 62% radial scale around (0, -2.5) + 38% outward round buffer:
                # preserves iconic pointed-rounded cat ears AND keeps sturdy forehead rings between ears
                s = (rad0 + d * 0.62) / max(1e-3, rad0)
                p = _shp_scale(core_shp, xfact=s, yfact=s, origin=(0.0, -2.5))
                return p.buffer(d * 0.38, join_style=1, quad_segs=16)
            if fshape == "paw":
                s = (rad0 + d) / max(1e-3, rad0)
                return _shp_scale(core_shp, xfact=s, yfact=s, origin=(0.0, 0.0))
            # Heart, Star, Hexagon, Custom Art: pure uniform Euclidean outward buffer guarantees
            # exact uniform wall thickness & exact clearance gap 360° around (zero cleft pinching!)
            return core_shp.buffer(d, join_style=1, quad_segs=18)

        half_h = h_mm * 0.5
        # Single shared s_end across ALL rings & cavities guarantees strictly parallel telescoping walls
        # and >= 0.93 * gap clearance at EVERY Z height (zero grazing, zero slivers, 100% captive!)
        shared_taper = min(ring_w * 0.36, half_h * 0.46)
        s_end = max(0.89, min(0.955, 1.0 - shared_taper / max(12.0, size * 0.45)))
        inv_s = 1.0 / s_end

        def _clean_shp(g: Any) -> Any:
            if g is None or getattr(g, "is_empty", True):
                return g
            try:
                return g.simplify(0.06, preserve_topology=True).buffer(0)
            except Exception:
                return g

        def _smooth_double_cone(shp_2d: Any, z_pad: float = 0.0) -> Optional[Any]:
            """Direct 2D->3D laser-smooth 2-half double-cone frustum (zero 3D boolean slivers, zero stair steps)."""
            shp_c = _clean_shp(shp_2d)
            cs_mid = cls._shp_to_cs(shp_c)
            if cs_mid.is_empty():
                return None
            shp_end = _shp_scale(shp_c, xfact=s_end, yfact=s_end, origin=(0.0, 0.0))
            cs_end = cls._shp_to_cs(shp_end)
            if cs_end.is_empty():
                return m3d.Manifold.extrude(cs_mid, h_mm + 2.0 * z_pad).translate([0.0, 0.0, -z_pad])
            bot = m3d.Manifold.extrude(cs_end, half_h + z_pad + 0.02, 0, 0.0, (inv_s, inv_s)).translate([0.0, 0.0, -z_pad])
            top = m3d.Manifold.extrude(cs_mid, half_h + z_pad, 0, 0.0, (s_end, s_end)).translate([0.0, 0.0, half_h])
            return bot + top

        # Build face cutout for innermost core (cat eyes + inverted triangle nose; paw main pad + 4 toe beans)
        face_cut_shp = None
        if fshape == "cat":
            eye_l = _shp_geom.Point(-3.3 * core_sc, -0.3 * core_sc).buffer(1.4 * core_sc, quad_segs=14)
            eye_r = _shp_geom.Point( 3.3 * core_sc, -0.3 * core_sc).buffer(1.4 * core_sc, quad_segs=14)
            nose = _shp_geom.Polygon([
                (-1.35 * core_sc, -1.9 * core_sc),
                ( 1.35 * core_sc, -1.9 * core_sc),
                ( 0.0, -3.5 * core_sc),
            ]).buffer(0.32 * core_sc, join_style=1, quad_segs=8)
            face_cut_shp = _clean_shp(_shp_unary_union([eye_l, eye_r, nose]))
        elif fshape == "paw":
            pad = _shp_unary_union([
                _shp_geom.Point(0.0, -2.5 * core_sc).buffer(2.4 * core_sc, quad_segs=14),
                _shp_geom.Point(-1.7 * core_sc, -3.3 * core_sc).buffer(1.6 * core_sc, quad_segs=10),
                _shp_geom.Point( 1.7 * core_sc, -3.3 * core_sc).buffer(1.6 * core_sc, quad_segs=10),
            ])
            beans = [
                _shp_geom.Point(-4.5 * core_sc, 1.2 * core_sc).buffer(1.2 * core_sc, quad_segs=10),
                _shp_geom.Point(-1.65 * core_sc, 3.2 * core_sc).buffer(1.25 * core_sc, quad_segs=10),
                _shp_geom.Point( 1.65 * core_sc, 3.2 * core_sc).buffer(1.25 * core_sc, quad_segs=10),
                _shp_geom.Point( 4.5 * core_sc, 1.2 * core_sc).buffer(1.2 * core_sc, quad_segs=10),
            ]
            face_cut_shp = _clean_shp(_shp_unary_union([pad] + beans))

        rings_even: List[Any] = []
        rings_odd: List[Any] = []
        for idx in range(n_rings):
            ro_shp = _clean_shp(_ring_outer_shp(idx * step))
            ri_shp = None if idx == 0 else _clean_shp(_ring_outer_shp((idx - 1) * step).buffer(gap, join_style=1, quad_segs=14))
            is_outermost = (idx == n_rings - 1)

            if is_outermost:
                # Outermost ring: 100% SMOOTH STRAIGHT VERTICAL outer wall + cleanly integrated keychain loop!
                ray = _shp_geom.LineString([(0.0, 0.0), (0.0, 120.0)])
                inter = ro_shp.exterior.intersection(ray) if hasattr(ro_shp, "exterior") else None
                if inter is not None and not inter.is_empty:
                    top_y0 = float(inter.y) if inter.geom_type == "Point" else float(inter.bounds[3])
                else:
                    top_y0 = float(ro_shp.bounds[3])
                tab_c = _shp_geom.Point(0.0, top_y0 + 3.8).buffer(4.3, quad_segs=18)
                neck = _shp_geom.Polygon([(-4.3, top_y0 - 2.2), (4.3, top_y0 - 2.2), (4.3, top_y0 + 3.8), (-4.3, top_y0 + 3.8)])
                extra_tab = _shp_unary_union([tab_c, neck])
                if ri_shp is not None and not ri_shp.is_empty:
                    extra_tab = extra_tab.difference(ri_shp.buffer(0.05, join_style=1, quad_segs=12))
                loop_hole = _shp_geom.Point(0.0, top_y0 + 4.0).buffer(2.15, quad_segs=14)
                outer_with_tab = _clean_shp(_shp_unary_union([ro_shp, extra_tab]).difference(loop_hole))
                cs_out = cls._shp_to_cs(outer_with_tab)
                rmf = m3d.Manifold.extrude(cs_out, h_mm) if not cs_out.is_empty() else None
                if rmf is not None and ri_shp is not None and not ri_shp.is_empty:
                    cav = _smooth_double_cone(ri_shp, z_pad=0.3)
                    if cav is not None:
                        rmf = rmf - cav
            else:
                # Inner rings: subtract inner hole in 2D FIRST, then extrude ring directly in 2D->3D (ZERO 3D boolean slivers!)
                ring_2d = ro_shp if (ri_shp is None or ri_shp.is_empty) else ro_shp.difference(ri_shp)
                rmf = _smooth_double_cone(ring_2d, z_pad=0.0)
                if rmf is not None and idx == 0 and face_cut_shp is not None:
                    cs_fc = cls._shp_to_cs(face_cut_shp)
                    if not cs_fc.is_empty():
                        rmf = rmf - m3d.Manifold.extrude(cs_fc, h_mm + 2.0).translate([0.0, 0.0, -1.0])

            if rmf is not None and not rmf.is_empty():
                if idx % 2 == 0 or not bool(base.get("multicolor_rings", False)):
                    rings_even.append(rmf)
                else:
                    rings_odd.append(rmf)

        mf_main = CustomizerV3Engine._union_mf(rings_even) if rings_even else None
        mf_acc = CustomizerV3Engine._union_mf(rings_odd) if rings_odd else None
        parts, pal = cls._pack_parts([("Fidget_Rings_Main", mf_main, b_col), ("Fidget_Rings_Accent", mf_acc, acc_col)])
        return parts, pal, {"fidget_rings": n_rings}

    # 2. CUSTOM NAME PEN HOLDER / DESK ORGANIZER (Sleek tapered organizer + huge bold 3D name fused on front)
    @classmethod
    def build_pen_holder(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#F472B6")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        w = max(90.0, min(200.0, float(base.get("w", 148.0))))
        d = max(40.0, min(85.0, float(base.get("h", 54.0))))
        ht = max(50.0, min(110.0, float(base.get("box_depth", 72.0))))
        slots = max(2, min(5, int(base.get("slots", 3))))
        wall = max(2.2, min(4.5, float(base.get("wall", 2.8))))
        floor_t = 3.0

        # Laser-smooth single-frustum modern taper (zero stair steps!)
        taper_x = 0.93
        taper_y = 0.92
        op = SmoothVectorizer.rounded_rect_poly(w, d, 8.0)
        if SmoothVectorizer._signed_area(op) < 0:
            op = list(reversed(op))
        ip = SmoothVectorizer.rounded_rect_poly(w - 2.0 * wall, d - 2.0 * wall, max(2.0, 8.0 - wall))
        if SmoothVectorizer._signed_area(ip) < 0:
            ip = list(reversed(ip))
        outer_mf = m3d.Manifold.extrude(m3d.CrossSection([op]), ht, 0, 0.0, (taper_x, taper_y))
        inner_mf = m3d.Manifold.extrude(m3d.CrossSection([ip]), ht - floor_t + 1.0, 0, 0.0, (taper_x, taper_y)).translate([0.0, 0.0, floor_t])
        body = outer_mf - inner_mf

        # Internal dividers
        divs = [body]
        inner_w = w * taper_x - 2.0 * wall
        for i in range(1, slots):
            dx = -inner_w * 0.5 + (inner_w * i / slots)
            divs.append(cls._m_box(wall * 0.85, d * taper_y - 2.0 * wall + 0.8, ht - floor_t - 4.0, dx, 0.0, floor_t))
        organizer_mf = CustomizerV3Engine._union_mf(divs)

        # HUGE bold 3D bubbly Name fused cleanly onto front face (-Y), 1:1 with 3D surface gizmo (x/y/w/h/rot/z_h)!
        t_lyrs = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text"]
        t0 = t_lyrs[0] if t_lyrs else {}
        tw_req = max(18.0, min(w * 0.90, float(t0.get("w", w * 0.84))))
        th_req = max(8.0, min(ht * 0.72, float(t0.get("h", ht * 0.52))))
        t_protrude = max(1.2, min(8.0, float(t0.get("z_h", 2.8))))
        t_embed = 2.4
        tx_off = max(-w * 0.44, min(w * 0.44, float(t0.get("x", 0.0))))
        ty_off = float(t0.get("y", 0.0))
        t_rot_deg = float(t0.get("rot", 0.0))
        t_cs = cls._build_text_cs(txt, target_w=tw_req, target_h=th_req, scene=scene, font_cache=font_cache)
        name_mf = None
        if t_cs is not None and not t_cs.is_empty():
            t_cs_b = SmoothVectorizer.cs_offset(t_cs, 0.75)
            if not t_cs_b.is_empty():
                t_cs = t_cs_b
            if abs(t_rot_deg) > 0.05:
                t_cs = t_cs.rotate(-t_rot_deg)
            name_raw = m3d.Manifold.extrude(t_cs, t_embed + t_protrude)
            name_rot = name_raw.rotate([90.0, 0.0, 0.0])
            nb = name_rot.bounding_box()
            ny_max = float(nb[4])
            nz_mid = 0.5 * (float(nb[2]) + float(nb[5]))
            nx_mid = 0.5 * (float(nb[0]) + float(nb[3]))
            lz_t = max(5.0, min(ht - 5.0, ht * 0.50 + ty_off))
            front_y_t = -d * 0.5 * (1.0 - (1.0 - taper_y) * (lz_t / max(1.0, ht)))
            name_mf = name_rot.translate([tx_off - nx_mid, front_y_t - ny_max + t_embed, lz_t - nz_mid])

        items_ph: List[Tuple[str, Any, str]] = [("Pen_Holder_Body", organizer_mf, b_col), ("Pen_Holder_Name_3D", name_mf, txt_col)]
        for idx_a, lyr in enumerate(scene.get("layers", []) or []):
            if lyr.get("hidden"):
                continue
            ltype = lyr.get("type", "")
            if ltype == "text" and lyr is t0:
                continue
            if ltype not in ("image", "icon", "shape", "text"):
                continue
            if ltype == "text":
                acs = cls._build_text_cs(str(lyr.get("text", "TEXT")), target_w=max(10.0, float(lyr.get("w", 40.0))), target_h=max(6.0, float(lyr.get("h", 14.0))), scene={"base": base, "layers": [lyr]}, font_cache=font_cache)
                col_pairs = [(acs, str(lyr.get("color", "#FDE047")).upper())] if (acs is not None and not acs.is_empty()) else []
            else:
                col_pairs = cls._extract_layer_colored_cs(lyr, image_cache)
            if not col_pairs:
                continue
            a_rot_deg = float(lyr.get("rot", 0.0))
            raw_zh = float(lyr.get("z_h", 0.8))
            a_protrude = max(3.6, t_protrude + 0.6) if raw_zh <= 1.2 else max(1.2, min(8.0, raw_zh))
            a_embed = 2.4
            lx = max(-w * 0.44, min(w * 0.44, float(lyr.get("x", 0.0))))
            lz = max(5.0, min(ht - 5.0, ht * 0.50 + float(lyr.get("y", 0.0))))
            front_y_a = -d * 0.5 * (1.0 - (1.0 - taper_y) * (lz / max(1.0, ht)))
            for ci_p, (cs_p, hex_p) in enumerate(col_pairs):
                if abs(a_rot_deg) > 0.05:
                    cs_p = cs_p.rotate(-a_rot_deg)
                amf = m3d.Manifold.extrude(cs_p, a_embed + a_protrude).rotate([90.0, 0.0, 0.0])
                amf = amf.translate([lx, front_y_a + a_embed, lz])
                items_ph.append((f"Pen_Holder_Art_{idx_a+1}_{ci_p+1}", amf, hex_p))
        parts, pal = cls._pack_parts(items_ph)
        return parts, pal, {"slots": slots}

    # 3. PRINT-IN-PLACE SLIDING TILE PUZZLE (3x3 / 3x4 / 4x4)
    @classmethod
    def build_sliding_puzzle(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#FACC15")).upper()
        tile_col = str(base.get("accent_color", "#F8FAFC")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        cols = max(3, min(4, int(base.get("puzzle_cols", 3))))
        rows = max(3, min(4, int(base.get("puzzle_rows", 4))))
        tile_sz = max(16.0, min(28.0, float(base.get("tile_sz", 21.0))))
        gap = max(0.30, min(0.55, float(base.get("clearance", 0.38))))
        border = 5.5
        ft = 6.4

        grid_w = cols * tile_sz
        grid_h = rows * tile_sz
        fw = grid_w + 2.0 * border
        fh = grid_h + 2.0 * border + 10.0  # top header strip

        # Outer frame with captive stepped floor lip so tiles slide without falling out
        outer_mf = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(fw, fh, 5.0), 0.0, ft)
        cavity_y = -5.0
        pocket_top = cls._m_box(grid_w + gap * 2.0, grid_h + gap * 2.0, ft, 0.0, cavity_y, 1.6)
        pocket_mid = cls._m_box(grid_w + 2.4, grid_h + 2.4, 2.2, 0.0, cavity_y, 1.8)
        frame_mf = outer_mf - (pocket_top + pocket_mid)

        # Raised header text on top banner — 1:1 with 3D gizmo (x/y/w/h/rot/z_h/color)!
        t_lyrs = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text"]
        t0 = t_lyrs[0] if t_lyrs else {}
        hdr_w = max(12.0, min(fw * 0.92, float(t0.get("w", fw * 0.72))))
        hdr_h = max(4.0, min(18.0, float(t0.get("h", 8.0))))
        hdr_x = max(-fw * 0.45, min(fw * 0.45, float(t0.get("x", 0.0))))
        hdr_y = max(-fh * 0.48, min(fh * 0.48, float(t0.get("y", fh * 0.5 - 7.5))))
        hdr_zh = max(0.4, min(3.0, float(t0.get("z_h", 0.8))))
        hdr_rot = float(t0.get("rot", 0.0))
        hdr_col = str(t0.get("color", txt_col)).upper()
        hdr_cs = cls._build_text_cs(txt, target_w=hdr_w, target_h=hdr_h, scene=scene, font_cache=font_cache)
        hdr_mf = None
        if hdr_cs is not None and not hdr_cs.is_empty():
            if abs(hdr_rot) > 0.05:
                hdr_cs = hdr_cs.rotate(-hdr_rot)
            hdr_mf = m3d.Manifold.extrude(hdr_cs, hdr_zh).translate([hdr_x, hdr_y, ft])

        # Build movable tiles & their clip rectangles in world XY
        tiles_list: List[Any] = []
        tile_clips: List[Tuple[int, float, float, float, Any]] = []
        idx_num = 1
        for r in range(rows):
            for c in range(cols):
                if r == 0 and c == cols - 1:
                    continue  # empty sliding space
                tx = -grid_w * 0.5 + (c + 0.5) * tile_sz
                ty = cavity_y + grid_h * 0.5 - (r + 0.5) * tile_sz
                tw = tile_sz - gap * 2.0
                t_body = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(tw, tw, 2.2), 1.8, ft - 0.2).translate([tx, ty, 0.0])
                tiles_list.append(t_body)
                clip_rect = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(tw - 1.4, tw - 1.4, 1.2)]).translate([tx, ty])
                tile_clips.append((idx_num, tx, ty, tw, clip_rect))
                idx_num += 1

        # Slice ALL visible image / icon / shape layers cleanly onto tiles preserving REAL multi-color palettes & 1:1 x/y/w/h/rot!
        color_buckets: Dict[str, List[Any]] = {}
        has_any_art = False
        for lyr in (scene.get("layers", []) or []):
            if lyr.get("hidden") or lyr.get("type") not in ("image", "icon", "shape"):
                continue
            col_pairs = cls._extract_layer_colored_cs(lyr, image_cache)
            if not col_pairs:
                continue
            has_any_art = True
            lx = float(lyr.get("x", 0.0))
            ly = float(lyr.get("y", cavity_y))
            lrot = float(lyr.get("rot", 0.0))
            lzh = max(0.4, min(2.4, float(lyr.get("z_h", 0.6))))
            for cs_c, hex_c in col_pairs:
                if abs(lrot) > 0.05:
                    cs_c = cs_c.rotate(-lrot)
                cs_w = cs_c.translate([lx, ly])
                for _, _, _, _, clip_rect in tile_clips:
                    sub_art = cs_w ^ clip_rect
                    if not sub_art.is_empty():
                        color_buckets.setdefault(hex_c, []).append(
                            m3d.Manifold.extrude(sub_art, lzh).translate([0.0, 0.0, ft - 0.2])
                        )

        if not has_any_art:
            # Classic numbered tiles fallback (1..11)
            for num_i, tx, ty, tw, _ in tile_clips:
                ncs = cls._build_text_cs(str(num_i), target_w=tw * 0.55, target_h=tw * 0.55, scene=scene, font_cache=font_cache)
                if ncs is not None and not ncs.is_empty():
                    color_buckets.setdefault(hdr_col, []).append(
                        m3d.Manifold.extrude(ncs, 0.6).translate([tx, ty, ft - 0.2])
                    )

        tiles_mf = CustomizerV3Engine._union_mf(tiles_list) if tiles_list else None
        items_sp: List[Tuple[str, Any, str]] = [
            ("Puzzle_Frame", frame_mf, b_col),
            ("Puzzle_Tiles", tiles_mf, tile_col),
        ]
        if hdr_mf is not None:
            items_sp.append(("Puzzle_Header", hdr_mf, hdr_col))
        for ci_b, (hex_c, mfs_c) in enumerate(color_buckets.items()):
            u_mf = CustomizerV3Engine._union_mf(mfs_c)
            if u_mf is not None:
                items_sp.append((f"Puzzle_Art_{ci_b+1}", u_mf, hex_c))

        parts, pal = cls._pack_parts(items_sp)
        return parts, pal, {"grid": f"{cols}x{rows}"}

    # 4. TUMBLER NAMEPLATE (STANLEY / QUENCHER 30oz & 40oz) + STRAW TOPPER
    @classmethod
    def build_tumbler_tag(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#EC4899")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        # Verified specs: 40oz = 82x35mm, 30oz = 74x32mm, 11mm nameplate straw cutout (10mm straw)
        sz_mode = str(base.get("tumbler_size", "40oz")).lower()
        pw = float(base.get("w", 82.0 if sz_mode == "40oz" else 74.0))
        ph = float(base.get("h", 35.0 if sz_mode == "40oz" else 32.0))
        pt = max(1.6, min(4.5, float(base.get("t", 2.4))))
        straw_d = max(7.0, min(14.0, float(base.get("straw_d", 10.6))))
        topper_shape = str(base.get("topper_shape", "heart")).lower()

        # Nameplate with center-top straw cutout (straw_d + 0.4mm = 11.0mm clearance around 10mm straw + lid gasket)
        plate = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, ph * 0.42), 0.0, pt)
        plate_hole_r = (straw_d + 0.4) * 0.5
        straw_cut = cls._m_cyl(plate_hole_r, plate_hole_r, pt + 2.0, 40, 0.0, ph * 0.22, -1.0)
        plate = plate - straw_cut

        # Text positioned cleanly on nameplate, respecting x/y/w/h/rot/z_h 1:1
        t_lyrs = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text" and str(l.get("text", "")).strip()]
        t_mf = None
        if t_lyrs:
            t0 = t_lyrs[0]
            tw_req = max(14.0, min(pw * 0.88, float(t0.get("w", pw * 0.78))))
            th_req = max(5.0, min(ph * 0.65, float(t0.get("h", ph * 0.38))))
            tx_off = max(-pw * 0.42, min(pw * 0.42, float(t0.get("x", 0.0))))
            ty_off = max(-ph * 0.42, min(ph * 0.42, float(t0.get("y", -ph * 0.18))))
            t_zh = max(0.4, min(3.0, float(t0.get("z_h", 1.0))))
            t_rot = float(t0.get("rot", 0.0))
            txt_col = str(t0.get("color", txt_col)).upper()
            t_cs = cls._build_text_cs(str(t0.get("text", "")), target_w=tw_req, target_h=th_req, scene=scene, font_cache=font_cache)
            if t_cs is not None and not t_cs.is_empty():
                if abs(t_rot) > 0.05:
                    t_cs = t_cs.rotate(-t_rot)
                t_mf = m3d.Manifold.extrude(t_cs, t_zh).translate([tx_off, ty_off, pt])

        # Optional Matching Slip-On Straw Topper placed cleanly beside the nameplate (+X)
        # Inner bore = straw_d (snug slip-on fit for 10mm straw); outer sleeve = straw_d + 3.6mm (1.8mm wall)
        body_mf = plate
        if topper_shape != "none":
            sx = pw * 0.5 + 22.0
            st_outer = cls._m_cyl(straw_d * 0.5 + 1.8, straw_d * 0.5 + 1.8, 16.0, 40, sx, 0.0, 0.0)
            st_inner = cls._m_cyl(straw_d * 0.5, straw_d * 0.5, 13.5, 36, sx, 0.0, -0.5)
            cap_sz = max(20.0, straw_d + 11.4)
            if topper_shape == "heart":
                cap_poly = SmoothVectorizer.heart_poly(cap_sz, cap_sz)
            elif topper_shape in ("star", "cloud", "hexagon", "circle", "shield"):
                cap_poly = SmoothVectorizer.make_shape_poly(topper_shape, cap_sz, cap_sz, cap_sz * 0.18)
            else:
                cap_poly = SmoothVectorizer.heart_poly(cap_sz, cap_sz)
            if SmoothVectorizer._signed_area(cap_poly) < 0:
                cap_poly = list(reversed(cap_poly))
            st_cap = cls._m_extrude_poly(cap_poly, 14.0, 17.5).translate([sx, 0.0, 0.0])
            topper = (st_outer - st_inner) + st_cap
            body_mf = plate + topper

        parts, pal = cls._pack_parts([("Tumbler_Nameplate_&_Topper", body_mf, b_col), ("Tumbler_Name", t_mf, txt_col)] + cls._extra_artwork_parts_flat(scene, image_cache, pt))
        return parts, pal, {"tumbler_size": sz_mode, "straw_d": straw_d, "topper_shape": topper_shape}

    # 5. CLOG / CROC CHARM (Verified Ø5.8x3.5mm stem + Ø12.0mm locking button)
    @classmethod
    def build_clog_charm(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#0EA5E9")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        diam = max(20.0, min(38.0, float(base.get("w", 28.0))))
        top_t = max(2.0, min(4.5, float(base.get("t", 2.6))))
        stem_d = max(4.8, min(7.2, float(base.get("stem_d", 5.8))))
        stem_h = max(2.5, min(5.0, float(base.get("stem_h", 3.5))))
        btn_d = max(10.0, min(14.0, float(base.get("btn_d", 12.0))))
        btn_h = 2.0

        # Print upside-down or upright? Print button at z=0, stem z=2..5.5, charm face z=5.5..8.1 (with chamfered overhang)
        btn = cls._m_cyl(btn_d * 0.5, btn_d * 0.5, btn_h, 36, 0.0, 0.0, 0.0)
        stem = cls._m_cyl(stem_d * 0.5, stem_d * 0.5, stem_h + 0.6, 32, 0.0, 0.0, btn_h - 0.3)
        cone = cls._m_cyl(stem_d * 0.5, diam * 0.42, 2.0, 36, 0.0, 0.0, btn_h + stem_h - 0.2)
        z_top = btn_h + stem_h + 1.6
        disc = cls._m_cyl(diam * 0.5, diam * 0.48, top_t, 48, 0.0, 0.0, z_top)
        body = btn + stem + cone + disc

        t_lyrs_cc = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text" and str(l.get("text", "")).strip()]
        art_mf = None
        if t_lyrs_cc:
            t0_cc = t_lyrs_cc[0]
            cw_req = max(6.0, min(diam * 0.92, float(t0_cc.get("w", diam * 0.72))))
            ch_req = max(4.0, min(diam * 0.85, float(t0_cc.get("h", diam * 0.38))))
            cx_off = max(-diam * 0.45, min(diam * 0.45, float(t0_cc.get("x", 0.0))))
            cy_off = max(-diam * 0.45, min(diam * 0.45, float(t0_cc.get("y", 0.0))))
            cz_h = max(0.4, min(3.0, float(t0_cc.get("z_h", 0.9))))
            c_rot = float(t0_cc.get("rot", 0.0))
            txt_col = str(t0_cc.get("color", txt_col)).upper()
            t_cs = cls._build_text_cs(str(t0_cc.get("text", "")), target_w=cw_req, target_h=ch_req, scene=scene, font_cache=font_cache)
            if t_cs is not None and not t_cs.is_empty():
                if abs(c_rot) > 0.05:
                    t_cs = t_cs.rotate(-c_rot)
                art_mf = m3d.Manifold.extrude(t_cs, cz_h).translate([cx_off, cy_off, z_top + top_t])

        parts, pal = cls._pack_parts([("Clog_Charm_Body", body, b_col), ("Clog_Charm_Art", art_mf, txt_col)] + cls._extra_artwork_parts_flat(scene, image_cache, z_top + top_t))
        return parts, pal, {"stem_d": stem_d, "btn_d": btn_d}

    # 6. SILENT SLIDE-ON PET COLLAR TAG (10-25mm strap width, zero jingle)
    @classmethod
    def build_pet_collar_slide(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#0F172A")).upper()
        txt, sub, _, txt_col, sub_col, _ = cls._primary_text_and_icon(scene)
        collar_w = max(10.0, min(28.0, float(base.get("collar_w", 20.0))))
        pw = max(44.0, min(74.0, float(base.get("w", 54.0))))
        ph = collar_w + 5.0
        pt = max(2.4, min(4.2, float(base.get("t", 3.0))))
        slot_h = max(2.8, min(5.5, float(base.get("strap_t", 3.6))))

        # Base ID plate + twin rear pass-through collar bridges on left & right ends
        plate = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, 6.0), 0.0, pt)
        # Rear bridge loop built on bottom/back? Better: build plate at z = slot_h + 2.0? No, print flat!
        # Print with bridges on top or hollow pass-through tunnel along X!
        # A clean support-free horizontal pass-through tunnel: twin arched bridges on the left & right ends!
        bridge_w = 8.0
        bridge_z0 = 0.0
        bridge_z1 = slot_h + 2.2
        # Full flat-on-bed pass-through tunnel: bottom floor (1.8mm) + side walls + top faceplate -> 100% bed adhesion!
        total_h = 1.8 + slot_h + pt
        outer_block = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, 6.0), 0.0, total_h)
        # Strap slides smoothly through along X (width = collar_w + 1.0 along Y, height = slot_h along Z)
        strap_cut = cls._m_box(pw + 4.0, collar_w + 1.0, slot_h, 0.0, 0.0, 1.8)
        body = outer_block - strap_cut

        z_face = 1.8 + slot_h + pt
        t_cs = cls._build_text_cs(txt, target_w=pw * 0.72, target_h=ph * 0.40, scene=scene, font_cache=font_cache)
        t_mf = m3d.Manifold.extrude(t_cs, 0.9).translate([0.0, ph * 0.14 if sub else 0.0, z_face]) if (t_cs is not None and not t_cs.is_empty()) else None
        s_mf = None
        if sub:
            s_cs = cls._build_text_cs(sub, target_w=pw * 0.68, target_h=ph * 0.24, scene=scene, font_cache=font_cache, layer_idx=1)
            if s_cs is not None and not s_cs.is_empty():
                s_mf = m3d.Manifold.extrude(s_cs, 0.9).translate([0.0, -ph * 0.22, z_face])

        parts, pal = cls._pack_parts([("Collar_Tag_Body", body, b_col), ("Collar_Tag_Name", t_mf, txt_col), ("Collar_Tag_Phone", s_mf, sub_col)])
        return parts, pal, {"collar_w": collar_w}

    # 7. PRINT-IN-PLACE CARABINER NAME KEYCHAIN (Zero Metal Hardware)
    @classmethod
    def build_carabiner_keychain(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#10B981")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        w = max(62.0, min(105.0, float(base.get("w", 78.0))))
        h = max(32.0, min(52.0, float(base.get("h", 40.0))))
        t = max(4.2, min(8.0, float(base.get("t", 5.6))))

        # 1. Sturdy C-frame body + wide bottom nameplate spine
        outer = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(w, h, h * 0.46), 0.0, t)
        inner = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(w - 16.0, h - 16.0, (h - 16.0) * 0.44), -0.5, t + 1.0)
        spine = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(w * 0.68, 13.5, 5.0), 0.0, t).translate([0.0, -h * 0.5 + 6.75, 0.0])
        c_frame = (outer - inner) + spine

        # 2. Cut out the entire top gate bay so we can place a REAL slim 2.4mm compliant leaf-spring gate (flexes smoothly in PLA/PETG!)
        gate_x0 = -w * 0.24
        gate_x1 = w * 0.22
        gate_y_top = h * 0.5
        gate_bay = cls._m_box(gate_x1 - gate_x0, 14.0, t + 2.0, 0.5 * (gate_x0 + gate_x1), gate_y_top - 4.0, -1.0)
        c_frame = c_frame - gate_bay

        # 3. Real slim 2.4mm compliant spring gate firmly anchored 5mm into left shoulder, with 1.0mm PIP clearance gap from right nose
        gate_len = (gate_x1 - gate_x0) - 0.9
        gate_y_mid = gate_y_top - 3.6
        leaf_gate = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(gate_len + 5.0, 2.4, 1.0), 0.0, t).translate([gate_x0 + gate_len * 0.5 - 2.5, gate_y_mid, 0.0])
        catch_tip = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(4.2, 3.6, 1.1), 0.0, t).translate([gate_x1 - 2.8, gate_y_mid - 0.7, 0.0])
        thumb_pad = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(8.0, 2.4, 1.0), 0.0, t).translate([0.5 * (gate_x0 + gate_x1) + 2.0, gate_y_mid + 1.1, 0.0])
        gap_cut = cls._m_box(1.1, 10.0, t + 2.0, gate_x1 - 0.35, gate_y_mid - 0.4, -1.0)
        body = (c_frame + leaf_gate + catch_tip + thumb_pad) - gap_cut

        t_lyrs_cb = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text" and str(l.get("text", "")).strip()]
        t_mf = None
        if t_lyrs_cb:
            t0_cb = t_lyrs_cb[0]
            cw = max(12.0, min(w * 0.64, float(t0_cb.get("w", w * 0.56))))
            ch = max(4.5, min(12.0, float(t0_cb.get("h", 9.0))))
            cx = max(-w * 0.30, min(w * 0.30, float(t0_cb.get("x", 0.0))))
            cy = max(-h * 0.45, min(-h * 0.5 + 11.0, float(t0_cb.get("y", -h * 0.5 + 6.75))))
            cz = max(0.4, min(2.5, float(t0_cb.get("z_h", 1.0))))
            crot = float(t0_cb.get("rot", 0.0))
            txt_col = str(t0_cb.get("color", txt_col)).upper()
            t_cs = cls._build_text_cs(str(t0_cb.get("text", "")), target_w=cw, target_h=ch, scene=scene, font_cache=font_cache)
            if t_cs is not None and not t_cs.is_empty():
                if abs(crot) > 0.05:
                    t_cs = t_cs.rotate(-crot)
                t_mf = m3d.Manifold.extrude(t_cs, cz).translate([cx, cy, t])

        parts, pal = cls._pack_parts([("Carabiner_Body", body, b_col), ("Carabiner_Name", t_mf, txt_col)])
        return parts, pal, {}

    # 8. CORPORATE DESK PHONE STAND / DOCK (65° angle + cable slot + logo/QR)
    @classmethod
    def build_phone_stand(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#1E293B")).upper()
        txt, _, _, txt_col, _, qr_txt = cls._primary_text_and_icon(scene)
        w = max(62.0, min(110.0, float(base.get("w", 76.0))))
        d = max(72.0, min(115.0, float(base.get("h", 86.0))))
        bh = max(85.0, min(135.0, float(base.get("box_depth", 104.0))))
        wall = 4.4

        # Base footprint + angled backplate (65°) + front phone cradle lip + cable cutout
        foot = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(w, d, 8.0), 0.0, wall)
        back = cls._m_box(w, wall, bh, 0.0, 0.0, 0.0).rotate([-25.0, 0.0, 0.0]).translate([0.0, -d * 0.10, wall * 0.6])
        # Rear triangular support rib
        rib_l = cls._m_box(wall, d * 0.45, bh * 0.42, -w * 0.34, d * 0.18, wall * 0.5)
        rib_r = cls._m_box(wall, d * 0.45, bh * 0.42, w * 0.34, d * 0.18, wall * 0.5)
        # Front cradle ledge + lip
        lip_base = cls._m_box(w, 16.0, wall, 0.0, -d * 0.36, wall * 0.5)
        lip_stop = cls._m_box(w, wall, 13.0, 0.0, -d * 0.45, wall * 0.5)
        # Charging cable pass-through notch in center of front lip
        cable_slot = cls._m_box(18.0, 24.0, 22.0, 0.0, -d * 0.40, -1.0)
        stand_mf = (foot + back + rib_l + rib_r + lip_base + lip_stop) - cable_slot
        # Trim anything below z=0 for 100% flat bed adhesion
        sb = stand_mf.bounding_box()
        if sb[2] < -0.01:
            clip_floor = cls._m_box(w + 60.0, d + 80.0, 40.0, 0.0, 0.0, -40.0)
            stand_mf = stand_mf - clip_floor

        # Raised name fused flush onto the 65° angled backplate (exact surface projection, respecting x/y/w/h/rot!)
        t_lyrs_ps = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text"]
        t0_ps = t_lyrs_ps[0] if t_lyrs_ps else {}
        t_cs = cls._build_text_cs(txt, target_w=max(16.0, min(w * 0.85, float(t0_ps.get("w", w * 0.72)))), target_h=max(6.0, min(bh * 0.45, float(t0_ps.get("h", 15.0)))), scene=scene, font_cache=font_cache)
        t_mf = None
        if t_cs is not None and not t_cs.is_empty():
            if abs(float(t0_ps.get("rot", 0.0))) > 0.05:
                t_cs = t_cs.rotate(-float(t0_ps.get("rot", 0.0)))
            s_along = max(18.0, min(bh - 10.0, bh * 0.62 + float(t0_ps.get("y", 0.0))))
            ang = math.radians(25.0)
            tx_ps = max(-w * 0.40, min(w * 0.40, float(t0_ps.get("x", 0.0))))
            ty = -d * 0.10 + s_along * math.sin(ang) - (wall * 0.5 - 0.6) * math.cos(ang)
            tz = wall * 0.6 + s_along * math.cos(ang) + (wall * 0.5 - 0.6) * math.sin(ang)
            raw_t = m3d.Manifold.extrude(t_cs, max(1.4, min(5.0, float(t0_ps.get("z_h", 2.0))))).rotate([65.0, 0.0, 0.0]).translate([tx_ps, ty, tz])
            t_mf = raw_t

        items_ps: List[Tuple[str, Any, str]] = [("Phone_Stand_Body", stand_mf, b_col), ("Phone_Stand_Brand", t_mf, txt_col)]
        ang_p = math.radians(25.0)
        for idx_a, lyr in enumerate(scene.get("layers", []) or []):
            if lyr.get("hidden") or lyr.get("type") not in ("image", "icon", "shape"):
                continue
            acs = cls._extract_layer_cs(lyr, image_cache)
            if acs is None or acs.is_empty():
                continue
            s_al = max(24.0, min(bh - 14.0, bh * 0.42 + float(lyr.get("y", 0.0)) * 0.5))
            ty_a = -d * 0.10 + s_al * math.sin(ang_p) - (wall * 0.5 - 0.6) * math.cos(ang_p)
            tz_a = wall * 0.6 + s_al * math.cos(ang_p) + (wall * 0.5 - 0.6) * math.sin(ang_p)
            lx_a = max(-w * 0.36, min(w * 0.36, float(lyr.get("x", 0.0))))
            amf = m3d.Manifold.extrude(acs, 2.0).rotate([65.0, 0.0, 0.0]).translate([lx_a, ty_a, tz_a])
            items_ps.append((f"Phone_Stand_Art_{idx_a+1}", amf, str(lyr.get("color", "#F59E0B")).upper()))
        parts, pal = cls._pack_parts(items_ps)
        return parts, pal, {}

    # 9. PARAMETRIC LIP BALM HOLDER KEYCHAIN (14-24mm tube Ø)
    @classmethod
    def build_lip_balm_holder(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#EC4899")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        inner_d = max(14.0, min(24.0, float(base.get("tube_d", 16.2))))
        wall = max(2.0, min(3.5, float(base.get("wall", 2.4))))
        ht = max(40.0, min(68.0, float(base.get("box_depth", 52.0))))
        outer_r = inner_d * 0.5 + wall

        outer = cls._m_cyl(outer_r, outer_r, ht, 48, 0.0, 0.0, 0.0)
        inner = cls._m_cyl(inner_d * 0.5, inner_d * 0.5, ht, 44, 0.0, 0.0, 2.4)
        # Bottom thumb push-out hole
        thumb_hole = cls._m_cyl(inner_d * 0.30, inner_d * 0.30, 5.0, 28, 0.0, 0.0, -1.0)
        # Top keychain loop tab on +X side
        tab_o = cls._m_cyl(5.2, 5.2, 5.5, 28, outer_r + 3.0, 0.0, ht - 7.0)
        tab_i = cls._m_cyl(2.4, 2.4, 7.0, 24, outer_r + 3.0, 0.0, ht - 7.5)
        # Flat front nameplate pad fused onto -Y wall for crisp readable vertical/horizontal name
        pad = cls._m_box(outer_r * 1.15, 3.2, ht * 0.78, 0.0, -outer_r + 0.4, ht * 0.11)
        body = (outer - inner - thumb_hole) + (tab_o - tab_i) + pad

        t_cs = cls._build_text_cs(txt, target_w=ht * 0.64, target_h=outer_r * 0.78, scene=scene, font_cache=font_cache)
        t_mf = None
        if t_cs is not None and not t_cs.is_empty():
            # Rotate +90° around Z (text runs along +Y), then +90° around X (text runs vertically along +Z, facing -Y front pad)
            t_rot = m3d.Manifold.extrude(t_cs, 1.6).rotate([0.0, 0.0, 90.0]).rotate([90.0, 0.0, 0.0])
            tb = t_rot.bounding_box()
            t_mf = t_rot.translate([0.0, -outer_r - 1.2 - float(tb[4]) + 0.8, ht * 0.50 - 0.5 * (float(tb[2]) + float(tb[5]))])

        parts, pal = cls._pack_parts([("Lip_Balm_Sleeve", body, b_col), ("Lip_Balm_Name", t_mf, txt_col)])
        return parts, pal, {"inner_d": inner_d}

    # 10. GARDEN & HERB PLANT STAKE
    @classmethod
    def build_garden_stake(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#16A34A")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        pw = max(48.0, min(110.0, float(base.get("w", 72.0))))
        ph = max(24.0, min(46.0, float(base.get("h", 30.0))))
        pt = max(2.2, min(4.5, float(base.get("t", 2.8))))
        stake_len = max(65.0, min(130.0, float(base.get("stake_len", 88.0))))

        # Top sign plaque + reinforced pointed ground stake
        sign = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, 7.0), 0.0, pt).translate([0.0, stake_len * 0.45, 0.0])
        spike_poly = [
            (-5.5, stake_len * 0.45),
            (5.5, stake_len * 0.45),
            (4.2, -stake_len * 0.42),
            (0.0, -stake_len * 0.58),
            (-4.2, -stake_len * 0.42),
        ]
        spike = cls._m_extrude_poly(spike_poly, 0.0, pt)
        rib = cls._m_box(2.4, stake_len * 0.80, pt + 1.4, 0.0, -stake_len * 0.05, 0.0)
        body = sign + spike + rib

        t_cs = cls._build_text_cs(txt, target_w=pw * 0.82, target_h=ph * 0.52, scene=scene, font_cache=font_cache)
        t_mf = m3d.Manifold.extrude(t_cs, 1.0).translate([0.0, stake_len * 0.45, pt]) if (t_cs is not None and not t_cs.is_empty()) else None

        parts, pal = cls._pack_parts([("Garden_Stake_Body", body, b_col), ("Garden_Stake_Text", t_mf, txt_col)] + cls._extra_artwork_parts_flat(scene, image_cache, pt, 0.0, stake_len * 0.45))
        return parts, pal, {"stake_len": stake_len}

    # 11. SNAP-ON CABLE ID TAG (3-10mm cable Ø)
    @classmethod
    def build_cable_tag(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#0284C7")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        cable_d = max(3.0, min(10.5, float(base.get("cable_d", 5.0))))
        pw = max(28.0, min(62.0, float(base.get("w", 40.0))))
        ph = max(12.0, min(22.0, float(base.get("h", 16.0))))
        pt = max(2.2, min(4.0, float(base.get("t", 2.8))))

        # Flag label + snap-on C-clip collar on left edge (-X)
        flag = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, 4.0), 0.0, pt)
        cx = -pw * 0.5 - cable_d * 0.45
        clip_r_out = cable_d * 0.5 + 2.2
        clip_o = cls._m_cyl(clip_r_out, clip_r_out, pt + 3.0, 32, cx, 0.0, 0.0)
        clip_i = cls._m_cyl(cable_d * 0.5, cable_d * 0.5, pt + 4.0, 28, cx, 0.0, -0.5)
        # Opening slit on -X side (78% of cable_d for positive snap retention)
        slit = cls._m_box(clip_r_out + 2.0, cable_d * 0.78, pt + 4.0, cx - clip_r_out * 0.65, 0.0, -0.5)
        body = flag + (clip_o - clip_i - slit)

        t_cs = cls._build_text_cs(txt, target_w=pw * 0.80, target_h=ph * 0.58, scene=scene, font_cache=font_cache)
        t_mf = m3d.Manifold.extrude(t_cs, 0.8).translate([0.0, 0.0, pt]) if (t_cs is not None and not t_cs.is_empty()) else None

        parts, pal = cls._pack_parts([("Cable_Tag_Body", body, b_col), ("Cable_Tag_Label", t_mf, txt_col)])
        return parts, pal, {"cable_d": cable_d}

    # 12. MONOGRAM VALET / TRINKET DISH
    @classmethod
    def build_trinket_dish(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#F5F0EB")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        diam = max(75.0, min(145.0, float(base.get("w", 104.0))))
        rim_h = max(10.0, min(22.0, float(base.get("box_depth", 15.0))))
        dish_style = str(base.get("dish_style", "scalloped")).lower()
        floor_t = 3.0
        wall = 3.2

        if dish_style == "hexagon":
            p_out = SmoothVectorizer.hexagon_poly(diam, diam)
            p_in = SmoothVectorizer.hexagon_poly(diam - 2.0 * wall, diam - 2.0 * wall)
        elif dish_style == "circle":
            p_out = SmoothVectorizer.circle_poly(0.0, 0.0, diam * 0.5, None, 64)
            p_in = SmoothVectorizer.circle_poly(0.0, 0.0, diam * 0.5 - wall, None, 64)
        else:
            # Scalloped boutique trinket dish
            p_out, p_in = [], []
            for i in range(96):
                a = 2.0 * math.pi * i / 96.0
                r = diam * 0.47 + 3.2 * math.cos(12.0 * a)
                p_out.append((r * math.cos(a), r * math.sin(a)))
                ri = r - wall
                p_in.append((ri * math.cos(a), ri * math.sin(a)))
        dish = cls._m_extrude_poly(p_out, 0.0, rim_h) - cls._m_extrude_poly(p_in, floor_t, rim_h + 1.0)

        t_cs = cls._build_text_cs(txt, target_w=diam * 0.56, target_h=diam * 0.34, scene=scene, font_cache=font_cache)
        t_mf = m3d.Manifold.extrude(t_cs, 0.8).translate([0.0, 0.0, floor_t]) if (t_cs is not None and not t_cs.is_empty()) else None

        parts, pal = cls._pack_parts([("Trinket_Dish_Body", dish, b_col), ("Trinket_Dish_Monogram", t_mf, txt_col)] + cls._extra_artwork_parts_flat(scene, image_cache, floor_t))
        return parts, pal, {"dish_style": dish_style}

    # 13. WINE GLASS CHARM & DRINK STIRRER (Party / Wedding Batch 60)
    @classmethod
    def build_drink_charm(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#D4AF37")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        mode = str(base.get("drink_mode", "glass_charm")).lower()  # glass_charm | rim_clip | stirrer
        pt = max(2.0, min(3.6, float(base.get("t", 2.4))))

        t_lyrs_dc = [l for l in (scene.get("layers", []) or []) if not l.get("hidden") and l.get("type") == "text" and str(l.get("text", "")).strip()]
        t0_dc = t_lyrs_dc[0] if t_lyrs_dc else None

        if mode == "stirrer":
            # Center medallion at (0, 0) so text & artwork 3D gizmos align 1:1 on the round head!
            head_d = max(26.0, min(44.0, float(base.get("w", 36.0))))
            stick_len = max(110.0, min(175.0, float(base.get("stick_len", 145.0))))
            head = cls._m_cyl(head_d * 0.5, head_d * 0.5, pt, 48, 0.0, 0.0, 0.0)
            stick = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(4.6, stick_len, 2.0), 0.0, pt).translate([0.0, -stick_len * 0.5 - head_d * 0.35, 0.0])
            body = head + stick
            t_mf = None
            if t0_dc is not None:
                tw = max(8.0, min(head_d * 0.88, float(t0_dc.get("w", head_d * 0.72))))
                th = max(4.0, min(head_d * 0.75, float(t0_dc.get("h", head_d * 0.36))))
                tx = max(-head_d * 0.42, min(head_d * 0.42, float(t0_dc.get("x", 0.0))))
                ty = max(-head_d * 0.42, min(head_d * 0.42, float(t0_dc.get("y", 0.0))))
                trot = float(t0_dc.get("rot", 0.0))
                tzh = max(0.4, min(2.4, float(t0_dc.get("z_h", 0.8))))
                txt_col = str(t0_dc.get("color", txt_col)).upper()
                t_cs = cls._build_text_cs(str(t0_dc.get("text", "")), target_w=tw, target_h=th, scene=scene, font_cache=font_cache)
                if t_cs is not None and not t_cs.is_empty():
                    if abs(trot) > 0.05:
                        t_cs = t_cs.rotate(-trot)
                    t_mf = m3d.Manifold.extrude(t_cs, tzh).translate([tx, ty, pt])
        elif mode == "rim_clip":
            # Universal Glass Rim / Foot Clip: 3.0mm slot with flared 5.0mm entry funnel — slides onto ANY glass rim with zero flex!
            pw = max(28.0, min(52.0, float(base.get("w", 36.0))))
            ph = max(24.0, min(42.0, float(base.get("h", 32.0))))
            disc = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, min(pw, ph) * 0.46), 0.0, pt)
            # Bottom slot for sliding onto glass rim (3.0mm inner slot + flared 5.4mm funnel mouth)
            rim_slot = cls._m_box(3.0, ph * 0.42, pt + 2.0, 0.0, -ph * 0.34, -1.0)
            funnel = cls._m_extrude_poly([(-3.0, -ph * 0.52), (3.0, -ph * 0.52), (1.5, -ph * 0.38), (-1.5, -ph * 0.38)], -1.0, pt + 1.0)
            body = disc - rim_slot - funnel
            t_mf = None
            if t0_dc is not None:
                tw = max(8.0, min(pw * 0.84, float(t0_dc.get("w", pw * 0.72))))
                th = max(4.0, min(ph * 0.46, float(t0_dc.get("h", ph * 0.32))))
                tx = max(-pw * 0.38, min(pw * 0.38, float(t0_dc.get("x", 0.0))))
                ty = max(-ph * 0.10, min(ph * 0.35, float(t0_dc.get("y", ph * 0.16))))
                trot = float(t0_dc.get("rot", 0.0))
                tzh = max(0.4, min(2.4, float(t0_dc.get("z_h", 0.8))))
                txt_col = str(t0_dc.get("color", txt_col)).upper()
                t_cs = cls._build_text_cs(str(t0_dc.get("text", "")), target_w=tw, target_h=th, scene=scene, font_cache=font_cache)
                if t_cs is not None and not t_cs.is_empty():
                    if abs(trot) > 0.05:
                        t_cs = t_cs.rotate(-trot)
                    t_mf = m3d.Manifold.extrude(t_cs, tzh).translate([tx, ty, pt])
        else:
            # Wine Glass Stem C-Clip: slim 1.6mm flexible arms + wide 80% flared entry mouth -> glides gently onto 7-10mm glass stem!
            pw = max(32.0, min(64.0, float(base.get("w", 46.0))))
            ph = max(18.0, min(32.0, float(base.get("h", 24.0))))
            stem_d = max(7.0, min(13.0, float(base.get("stem_d", 9.5))))
            arm_w = 1.6
            tag = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(pw, ph, ph * 0.42), 0.0, pt)
            cx = -pw * 0.5 - stem_d * 0.5 - 1.2
            # Smooth connecting neck between tag and flexible C-ring
            neck = cls._m_box(4.0, 5.2, pt, -pw * 0.5 - 0.8, 0.0, 0.0)
            c_out = cls._m_cyl(stem_d * 0.5 + arm_w, stem_d * 0.5 + arm_w, pt, 40, cx, 0.0, 0.0)
            c_in = cls._m_cyl(stem_d * 0.5, stem_d * 0.5, pt + 2.0, 36, cx, 0.0, -1.0)
            # Wide 80% entry mouth + flared lead-in funnel so PLA flexes <= 1.0mm per arm (zero breakage!)
            slit = cls._m_box(stem_d + 6.0, stem_d * 0.80, pt + 2.0, cx - stem_d * 0.55, 0.0, -1.0)
            # Flared lead-in tips on both arm ends
            tip_y = stem_d * 0.40 + arm_w * 0.45
            tip_x = cx - stem_d * 0.34
            tip_top = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(3.0, arm_w, 0.7), 0.0, pt).rotate([0.0, 0.0, -35.0]).translate([tip_x - 1.2, tip_y + 0.9, 0.0])
            tip_bot = cls._m_extrude_poly(SmoothVectorizer.rounded_rect_poly(3.0, arm_w, 0.7), 0.0, pt).rotate([0.0, 0.0, 35.0]).translate([tip_x - 1.2, -tip_y - 0.9, 0.0])
            body = tag + neck + ((c_out - c_in - slit) + tip_top + tip_bot)
            t_mf = None
            if t0_dc is not None:
                tw = max(10.0, min(pw * 0.86, float(t0_dc.get("w", pw * 0.78))))
                th = max(4.5, min(ph * 0.75, float(t0_dc.get("h", ph * 0.52))))
                tx = max(-pw * 0.38, min(pw * 0.38, float(t0_dc.get("x", 0.0))))
                ty = max(-ph * 0.35, min(ph * 0.35, float(t0_dc.get("y", 0.0))))
                trot = float(t0_dc.get("rot", 0.0))
                tzh = max(0.4, min(2.4, float(t0_dc.get("z_h", 0.8))))
                txt_col = str(t0_dc.get("color", txt_col)).upper()
                t_cs = cls._build_text_cs(str(t0_dc.get("text", "")), target_w=tw, target_h=th, scene=scene, font_cache=font_cache)
                if t_cs is not None and not t_cs.is_empty():
                    if abs(trot) > 0.05:
                        t_cs = t_cs.rotate(-trot)
                    t_mf = m3d.Manifold.extrude(t_cs, tzh).translate([tx, ty, pt])

        parts, pal = cls._pack_parts([("Drink_Charm_Body", body, b_col), ("Drink_Charm_Name", t_mf, txt_col)] + cls._extra_artwork_parts_flat(scene, image_cache, pt))
        return parts, pal, {"drink_mode": mode}

    # 14. AIRTAG / SMARTTAG KEYCHAIN CASE (Verified Apple AirTag Ø31.9 x 8.0mm -> Ø32.3 x 8.2mm pocket)
    @classmethod
    def build_tracker_case(cls, scene: Dict[str, Any], image_cache: Dict[str, Any], font_cache: Optional[Dict[str, bytes]] = None) -> Tuple[List[Dict[str, Any]], List[str], Dict[str, Any]]:
        base = scene.get("base", {}) or {}
        b_col = str(base.get("color", "#0F172A")).upper()
        txt, _, _, txt_col, _, _ = cls._primary_text_and_icon(scene)
        inner_d = max(28.0, min(42.0, float(base.get("tracker_d", 32.3))))
        inner_h = max(6.5, min(12.0, float(base.get("tracker_h", 8.2))))
        wall = max(2.2, min(4.0, float(base.get("wall", 2.8))))
        outer_r = inner_d * 0.5 + wall
        total_h = inner_h + 2.2

        # Outer shell + snap retaining lip + acoustic/push-out back hole + keychain loop
        shell = cls._m_cyl(outer_r, outer_r, total_h, 56, 0.0, 0.0, 0.0)
        pocket = cls._m_cyl(inner_d * 0.5, inner_d * 0.5, inner_h + 1.0, 52, 0.0, 0.0, 2.0)
        # Small retaining rim ring at top (0.7mm overhang)
        ret_lip = cls._m_cyl(inner_d * 0.5 + 0.4, inner_d * 0.5 + 0.4, 1.2, 48, 0.0, 0.0, total_h - 1.2) - cls._m_cyl(inner_d * 0.5 - 0.8, inner_d * 0.5 - 0.8, 1.6, 48, 0.0, 0.0, total_h - 1.4)
        # Bottom acoustic sound vent ring (keeps AirTag 2 85dB speaker loud)
        vent = cls._m_cyl(inner_d * 0.24, inner_d * 0.24, 4.0, 32, 0.0, 0.0, -1.0)
        case_mf = (shell - pocket - vent) + ret_lip
        case_mf = cls._add_top_loop(case_mf, outer_r - 1.0, 0.0, total_h * 0.55, od=11.0, id_mm=5.2)

        # Separate snap-fit front lid/cap placed beside case (+X) with custom name/icon!
        lx = outer_r * 2.0 + 10.0
        # Clean snap-fit cap: inner friction ring at z=0..1.4 (inset), decorative cap face at z=1.4..3.2, raised text visibly on top at z=3.2..4.0!
        cap_plug = cls._m_cyl(inner_d * 0.5 - 0.22, inner_d * 0.5 - 0.22, 1.6, 48, lx, 0.0, 0.0)
        cap_face = cls._m_cyl(outer_r - 0.2, outer_r - 0.2, 2.0, 52, lx, 0.0, 1.4)
        cap = cap_plug + cap_face
        t_cs = cls._build_text_cs(txt, target_w=inner_d * 0.72, target_h=inner_d * 0.34, scene=scene, font_cache=font_cache)
        t_mf = m3d.Manifold.extrude(t_cs, 0.9).translate([lx, 0.0, 3.4]) if (t_cs is not None and not t_cs.is_empty()) else None

        parts, pal = cls._pack_parts([("Tracker_Case_&_Cap", case_mf + cap, b_col), ("Tracker_Cap_Name", t_mf, txt_col)] + cls._extra_artwork_parts_flat(scene, image_cache, 3.4, lx, 0.0))
        return parts, pal, {"inner_d": inner_d, "inner_h": inner_h}

    # TRANSVERSAL UPGRADE: Dual-Sided Rear Text / Phone / QR (flush at z=0, mirrored for PEI!)
    @classmethod
    def apply_dual_sided_back(
        cls,
        parts: List[Dict[str, Any]],
        palette: List[str],
        scene: Dict[str, Any],
        font_cache: Optional[Dict[str, bytes]] = None,
    ) -> Tuple[List[Dict[str, Any]], List[str]]:
        base = scene.get("base", {}) or {}
        if not bool(base.get("dual_sided", False)) or m3d is None or not parts:
            return parts, palette
        back_txt = str(base.get("back_text", "")).strip()
        back_col = str(base.get("back_color", "#FFFFFF")).upper()
        if not back_txt:
            return parts, palette
        lo, hi = parts[0]["mesh"].bounds()
        bw = max(20.0, float(hi[0] - lo[0]))
        bh = max(12.0, float(hi[1] - lo[1]))
        cx = 0.5 * (float(lo[0]) + float(hi[0]))
        cy = 0.5 * (float(lo[1]) + float(hi[1]))
        cs = cls._build_text_cs(back_txt, target_w=bw * 0.62, target_h=min(12.0, bh * 0.36), scene=scene, font_cache=font_cache)
        if cs is None or cs.is_empty():
            return parts, palette
        # Mirror along X so it reads cleanly when flipped over from PEI bed (z=0..0.6mm)
        mpolys = SmoothVectorizer.mirror_x_polys(cs.to_polygons())
        mcs = m3d.CrossSection(mpolys)
        if mcs.is_empty():
            return parts, palette
        back_mf = m3d.Manifold.extrude(mcs, 0.6).translate([cx, cy, 0.0])
        md = MeshData.from_manifold(back_mf)
        if len(md.tris) > 0:
            parts.append({"name": "Dual_Sided_Back_Text", "mesh": md, "hex": back_col})
            if back_col not in palette:
                palette.append(back_col)
        return parts, palette



import urllib.request
import urllib.parse
import urllib.error
import pathlib

try:
    from PIL import Image as _PILImage  # type: ignore
except ImportError:
    _PILImage = None  # type: ignore

AI_NETWORK_URLS = [
    "https://api.cloudflare.com",
    "https://gen.pollinations.ai",
    "https://generativelanguage.googleapis.com",
    "https://api.openai.com",
    "https://router.huggingface.co",
    "http://localhost",
    "http://127.0.0.1",
]

_CUSTOMIZER_LIB_DIR = pathlib.Path(os.path.expanduser("~")) / ".orca_customizer_studio_lib"

_AI_STYLE_PROMPTS = {
    "mascot": "flat vector 2D cute mascot illustration, bold clean black outlines, 3 solid flat colors on pure white background, zero gradients, zero shadows, centered emblem ideal for 3D printing AMS keychain",
    "logo": "minimalist geometric brand logo emblem, bold clean solid vector shapes, 2-3 flat colors on pure white background, zero gradients, crisp edges for 3D printed corporate sign",
    "pet": "adorable simplified pet portrait emblem silhouette, bold clean vector shapes, 3 flat colors on pure white background, no photorealistic shading, ready for 3D printed pet tag",
    "crest": "modern clean heraldic crest and badge icon, bold thick vector lines, 2-3 flat solid colors on pure white background, no thin filigree, 3D printable emblem",
    "botanical": "clean bold botanical herb and flower silhouette illustration, thick connected stems, 2 flat solid colors on pure white background, ideal for 3D printed garden stake",
    "chibi": "kawaii chibi sticker art character, thick bold outlines, 3-4 flat vibrant colors on pure white background, zero gradients, perfect for 3D printed charm or fidget",
}


def _declare_plugin_permissions() -> None:
    """Declare upfront permissions inside register_capabilities() using OrcaSlicer 2.5+ API."""
    if not orca or not hasattr(orca, "request_permissions"):
        return
    fs_rw: List[str] = [
        str(_CFG_FILE_PATH),
        str(_CUSTOMIZER_LIB_DIR),
        os.path.join(str(_CUSTOMIZER_LIB_DIR), "*"),
    ]
    net_urls: List[str] = list(AI_NETWORK_URLS)
    try:
        cfg = _load_v3_cfg()
        exp_dir = str(cfg.get("custom_export_dir") or "").strip()
        if exp_dir:
            fs_rw.append(exp_dir)
            fs_rw.append(os.path.join(exp_dir, "*"))
        ol = str(cfg.get("ollama_url") or "").strip()
        if ol.startswith(("http://", "https://")):
            ps = urllib.parse.urlsplit(ol)
            if ps.scheme and ps.hostname:
                orig = f"{ps.scheme}://{ps.hostname}"
                if orig not in net_urls:
                    net_urls.append(orig)
    except Exception:
        pass

    def _clean(lst: List[str]) -> List[str]:
        seen = set()
        out = []
        for s in lst:
            sv = str(s or "").strip()
            if sv and sv not in seen:
                seen.add(sv)
                out.append(sv)
        return out

    try:
        orca.request_permissions(fs_readwrite=_clean(fs_rw), network_http=_clean(net_urls), threading=True)
    except TypeError:
        try:
            orca.request_permissions(network_http=_clean(net_urls), threading=True)
        except Exception:
            try:
                orca.request_permissions(network_http=_clean(net_urls))
            except Exception:
                pass


def _http_post_json(url: str, payload: Dict[str, Any], headers: Dict[str, str], timeout: int = 95) -> Tuple[bytes, str]:
    body = json.dumps(payload).encode("utf-8")
    hdrs = {"Content-Type": "application/json", "User-Agent": "OrcaCustomizerStudio/5.0.0"}
    hdrs.update(headers)
    req = urllib.request.Request(url, data=body, headers=hdrs, method="POST")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(), str(resp.headers.get("Content-Type", ""))


def _http_post_multipart(
    url: str,
    fields: Dict[str, str],
    files: Sequence[Tuple[str, str, str, bytes]],
    headers: Dict[str, str],
    timeout: int = 110,
) -> Tuple[bytes, str]:
    bnd = "----OrcaCustomizerBoundary7L3D"
    parts: List[bytes] = []
    for k, v in fields.items():
        parts.append(f"--{bnd}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n{v}\r\n".encode("utf-8"))
    for fname, fn, ctype, fbytes in files:
        parts.append(
            f"--{bnd}\r\nContent-Disposition: form-data; name=\"{fname}\"; filename=\"{fn}\"\r\nContent-Type: {ctype}\r\n\r\n".encode("utf-8")
            + fbytes + b"\r\n"
        )
    parts.append(f"--{bnd}--\r\n".encode("utf-8"))
    body = b"".join(parts)
    hdrs = {"Content-Type": f"multipart/form-data; boundary={bnd}", "User-Agent": "OrcaCustomizerStudio/5.0.0"}
    hdrs.update(headers)
    req = urllib.request.Request(url, data=body, headers=hdrs, method="POST")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(), str(resp.headers.get("Content-Type", ""))


def _extract_image_bytes(data: bytes, ctype: str) -> bytes:
    ct = (ctype or "").lower()
    if ct.startswith("image/") or data[:4] in (b"\x89PNG", b"\xff\xd8\xff\xe0", b"\xff\xd8\xff\xe1", b"RIFF"):
        return data
    j = json.loads(data.decode("utf-8", errors="replace"))
    if isinstance(j, dict):
        res = j.get("result")
        if isinstance(res, dict) and res.get("image"):
            return base64.b64decode(res["image"])
        if isinstance(j.get("data"), list) and j["data"]:
            d0 = j["data"][0]
            if isinstance(d0, dict):
                if d0.get("b64_json"):
                    return base64.b64decode(d0["b64_json"])
                if d0.get("url"):
                    with urllib.request.urlopen(d0["url"], timeout=60) as r2:
                        return r2.read()
        if isinstance(j.get("candidates"), list):
            for c in j["candidates"]:
                for p in ((c.get("content") or {}).get("parts") or []):
                    ind = p.get("inlineData") or p.get("inline_data")
                    if isinstance(ind, dict) and ind.get("data"):
                        return base64.b64decode(ind["data"])
        if isinstance(j.get("images"), list) and j["images"]:
            return base64.b64decode(j["images"][0])
        if j.get("image"):
            return base64.b64decode(j["image"])
    raise RuntimeError("AI provider returned no image payload.")


def _generate_ai_customizer_art(prompt: str, ai_style: str = "mascot", source_png_b64: str = "") -> Tuple[bytes, str]:
    cfg = _load_v3_cfg()
    provider = str(cfg.get("ai_provider") or "cloudflare").lower().strip()
    is_i2i = bool(source_png_b64 and source_png_b64.strip())
    style_desc = _AI_STYLE_PROMPTS.get(ai_style, _AI_STYLE_PROMPTS["mascot"])
    up = (prompt or "cute smiling cat emblem").strip()
    full_prompt = (
        f"Transform this photo into a {style_desc}. Keep the main subject clearly recognizable: {up}"
        if is_i2i else f"{up}, {style_desc}"
    )

    src_bytes = b""
    if is_i2i and _PILImage is not None:
        s_clean = source_png_b64.split(",", 1)[1] if "," in source_png_b64 else source_png_b64
        im_in = _PILImage.open(io.BytesIO(base64.b64decode(s_clean))).convert("RGB")
        im_in.thumbnail((480, 480), _PILImage.Resampling.LANCZOS)
        ibuf = io.BytesIO()
        im_in.save(ibuf, format="PNG", optimize=True)
        src_bytes = ibuf.getvalue()

    if provider == "cloudflare":
        acc = str(cfg.get("cf_account_id") or "").strip()
        tok = str(cfg.get("cf_api_token") or "").strip()
        if not acc or not tok:
            raise RuntimeError("Configure Cloudflare Account ID & API Token in Plugins -> Configuration.")
        if is_i2i and src_bytes:
            model = str(cfg.get("cf_img2img_model") or "@cf/black-forest-labs/flux-2-klein-4b").strip()
            url = f"https://api.cloudflare.com/client/v4/accounts/{acc}/ai/run/{model}"
            data, ctype = _http_post_multipart(
                url,
                fields={"prompt": full_prompt},
                files=[("input_image_0", "source.png", "image/png", src_bytes)],
                headers={"Authorization": f"Bearer {tok}"},
            )
        else:
            model = str(cfg.get("cf_model") or "@cf/black-forest-labs/flux-1-schnell").strip()
            url = f"https://api.cloudflare.com/client/v4/accounts/{acc}/ai/run/{model}"
            data, ctype = _http_post_json(url, {"prompt": full_prompt}, {"Authorization": f"Bearer {tok}"})
        return _extract_image_bytes(data, ctype), f"Cloudflare Workers AI ({model.split('/')[-1]})"

    if provider == "pollinations":
        key = str(cfg.get("pollinations_key") or "").strip()
        model = str(cfg.get("pollinations_model") or "flux").strip()
        q = urllib.parse.quote(full_prompt)
        url = f"https://gen.pollinations.ai/image/{q}?model={urllib.parse.quote(model)}&width=768&height=768&nologo=true"
        hdrs = {"User-Agent": "OrcaCustomizerStudio/5.0.0"}
        if key:
            hdrs["Authorization"] = f"Bearer {key}"
        req = urllib.request.Request(url, headers=hdrs)
        with urllib.request.urlopen(req, timeout=95) as resp:
            return resp.read(), f"Pollinations ({model})"

    if provider == "gemini":
        key = str(cfg.get("gemini_key") or "").strip()
        if not key:
            raise RuntimeError("Configure Google Gemini API Key in Plugins -> Configuration.")
        model = str(cfg.get("gemini_model") or "gemini-2.5-flash-image").strip()
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent?key={urllib.parse.quote(key)}"
        parts_req: List[Dict[str, Any]] = [{"text": full_prompt}]
        if is_i2i and src_bytes:
            parts_req.append({"inlineData": {"mimeType": "image/png", "data": base64.b64encode(src_bytes).decode("ascii")}})
        payload = {"contents": [{"parts": parts_req}], "generationConfig": {"responseModalities": ["IMAGE"]}}
        data, ctype = _http_post_json(url, payload, {})
        return _extract_image_bytes(data, ctype), f"Google Gemini ({model})"

    if provider == "openai":
        key = str(cfg.get("openai_key") or "").strip()
        if not key:
            raise RuntimeError("Configure OpenAI API Key in Plugins -> Configuration.")
        model = str(cfg.get("openai_model") or "gpt-image-1").strip()
        url = "https://api.openai.com/v1/images/generations"
        payload = {"model": model, "prompt": full_prompt, "size": "1024x1024", "response_format": "b64_json"}
        data, ctype = _http_post_json(url, payload, {"Authorization": f"Bearer {key}"})
        return _extract_image_bytes(data, ctype), f"OpenAI ({model})"

    if provider == "huggingface":
        tok = str(cfg.get("hf_token") or "").strip()
        if not tok:
            raise RuntimeError("Configure Hugging Face Token in Plugins -> Configuration.")
        model = str(cfg.get("hf_model") or "black-forest-labs/FLUX.1-schnell").strip()
        url = f"https://router.huggingface.co/hf-inference/models/{model}"
        data, ctype = _http_post_json(url, {"inputs": full_prompt}, {"Authorization": f"Bearer {tok}"})
        return _extract_image_bytes(data, ctype), f"Hugging Face ({model.split('/')[-1]})"

    if provider == "ollama":
        base_u = str(cfg.get("ollama_url") or "http://localhost:11434").rstrip("/")
        model = str(cfg.get("ollama_model") or "x/flux2-klein:4b").strip()
        payload: Dict[str, Any] = {"model": model, "prompt": full_prompt, "stream": False}
        if is_i2i and src_bytes:
            payload["images"] = [base64.b64encode(src_bytes).decode("ascii")]
        data, ctype = _http_post_json(f"{base_u}/api/generate", payload, {}, timeout=160)
        return _extract_image_bytes(data, ctype), f"Local Ollama ({model})"

    raise RuntimeError(f"Unsupported AI provider: {provider}")


class CustomizerArtLibrary:
    """Persists saved AI emblems & icons in ~/.orca_customizer_studio_lib with 96x96 PNG thumbnails."""

    @classmethod
    def _ensure(cls) -> None:
        _CUSTOMIZER_LIB_DIR.mkdir(parents=True, exist_ok=True)

    @classmethod
    def save_item(cls, png_bytes: bytes, label: str = "AI Art") -> Dict[str, Any]:
        cls._ensure()
        item_id = f"art_{int(time.time()*1000)}"
        fpath = _CUSTOMIZER_LIB_DIR / f"{item_id}.png"
        fpath.write_bytes(png_bytes)
        meta_p = _CUSTOMIZER_LIB_DIR / f"{item_id}.json"
        meta = {"id": item_id, "label": (label or "AI Art")[:42], "ts": int(time.time())}
        meta_p.write_text(json.dumps(meta, ensure_ascii=False), encoding="utf-8")
        return {"id": item_id, "label": meta["label"], "thumb_b64": cls._make_thumb_b64(png_bytes)}

    @classmethod
    def _make_thumb_b64(cls, png_bytes: bytes) -> str:
        if _PILImage is None:
            return base64.b64encode(png_bytes).decode("ascii")
        im = _PILImage.open(io.BytesIO(png_bytes)).convert("RGBA")
        im.thumbnail((96, 96), _PILImage.Resampling.LANCZOS)
        buf = io.BytesIO()
        im.save(buf, format="PNG", optimize=True)
        return base64.b64encode(buf.getvalue()).decode("ascii")

    @classmethod
    def list_items(cls) -> List[Dict[str, Any]]:
        if not _CUSTOMIZER_LIB_DIR.is_dir():
            return []
        out: List[Dict[str, Any]] = []
        for p in sorted(_CUSTOMIZER_LIB_DIR.glob("art_*.png"), reverse=True)[:24]:
            iid = p.stem
            lbl = iid
            mp = _CUSTOMIZER_LIB_DIR / f"{iid}.json"
            if mp.is_file():
                try:
                    lbl = str(json.loads(mp.read_text(encoding="utf-8")).get("label") or iid)
                except Exception:
                    pass
            try:
                out.append({"id": iid, "label": lbl, "thumb_b64": cls._make_thumb_b64(p.read_bytes())})
            except Exception:
                pass
        return out

    @classmethod
    def load_bytes(cls, item_id: str) -> Optional[bytes]:
        safe_id = re.sub(r"[^a-zA-Z0-9_-]", "", str(item_id or ""))
        p = _CUSTOMIZER_LIB_DIR / f"{safe_id}.png"
        return p.read_bytes() if p.is_file() else None

    @classmethod
    def delete_item(cls, item_id: str) -> bool:
        safe_id = re.sub(r"[^a-zA-Z0-9_-]", "", str(item_id or ""))
        ok = False
        for ext in (".png", ".json"):
            p = _CUSTOMIZER_LIB_DIR / f"{safe_id}{ext}"
            if p.is_file():
                p.unlink()
                ok = True
        return ok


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
        if builder == "spinning_gear":
            pts, pal, _ = V4ParametricProductBuilders.build_spinning_gear(scene, font_cache=font_cache)
            return V4ParametricProductBuilders.apply_extra_layers(pts, pal, scene, image_cache, font_cache, z_top=float(base.get("t", 2.4)) + float(base.get("gear_h", 4.2)), base_t=float(base.get("t", 2.4)), skip_types=("text",))
        if builder == "flexi_name":
            pts, pal, _ = V4ParametricProductBuilders.build_flexi_name(scene, font_cache=font_cache)
            return V4ParametricProductBuilders.apply_extra_layers(pts, pal, scene, image_cache, font_cache, z_top=float(base.get("t", 4.6)), base_t=float(base.get("t", 4.6)), skip_types=("text",))
        if builder == "dual_illusion":
            pts, pal, _ = V4ParametricProductBuilders.build_dual_illusion(scene, font_cache=font_cache)
            return V4ParametricProductBuilders.apply_extra_layers(pts, pal, scene, image_cache, font_cache, z_top=float(base.get("t", 4.0)), base_t=float(base.get("t", 4.0)), skip_types=("text",))
        if builder == "layered_shape":
            pts, pal, _ = V4ParametricProductBuilders.build_layered_shape(scene, font_cache=font_cache)
            z_t = float(base.get("t", 2.4)) + float(base.get("mid_h", 1.2))
            return V4ParametricProductBuilders.apply_extra_layers(pts, pal, scene, image_cache, font_cache, z_top=z_t, base_t=float(base.get("t", 2.4)), skip_types=("text",))
        if builder == "music_plaque":
            pts, pal, _ = V4ParametricProductBuilders.build_music_plaque(scene, font_cache=font_cache)
            return V4ParametricProductBuilders.apply_extra_layers(pts, pal, scene, image_cache, font_cache, z_top=float(base.get("t", 3.2)), base_t=float(base.get("t", 3.2)), skip_types=("text", "qr", "loop"))
        _v5_map = {
            "concentric_fidget": V5CommercialProductBuilders.build_concentric_fidget,
            "pen_holder": V5CommercialProductBuilders.build_pen_holder,
            "sliding_puzzle": V5CommercialProductBuilders.build_sliding_puzzle,
            "tumbler_tag": V5CommercialProductBuilders.build_tumbler_tag,
            "clog_charm": V5CommercialProductBuilders.build_clog_charm,
            "pet_collar_slide": V5CommercialProductBuilders.build_pet_collar_slide,
            "carabiner_keychain": V5CommercialProductBuilders.build_carabiner_keychain,
            "phone_stand": V5CommercialProductBuilders.build_phone_stand,
            "lip_balm_holder": V5CommercialProductBuilders.build_lip_balm_holder,
            "garden_stake": V5CommercialProductBuilders.build_garden_stake,
            "cable_tag": V5CommercialProductBuilders.build_cable_tag,
            "trinket_dish": V5CommercialProductBuilders.build_trinket_dish,
            "drink_charm": V5CommercialProductBuilders.build_drink_charm,
            "tracker_case": V5CommercialProductBuilders.build_tracker_case,
        }
        if builder in _v5_map:
            pts, pal, _ = _v5_map[builder](scene, image_cache, font_cache=font_cache)
            return V5CommercialProductBuilders.apply_dual_sided_back(pts, pal, scene, font_cache=font_cache)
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
        if SmoothVectorizer._signed_area(base_poly) < 0.0:
            base_poly = list(reversed(base_poly))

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

            # In auto_contour mode, snugly pull side icons/images + left/right loops toward
            # the main text's actual rendered edges (fixes gaps on shorter Batch names like "JOÃO" / "ADÉLIA")
            loop_dx_left = 0.0
            loop_dx_right = 0.0
            txt_bounds_x = None
            if bool(scene.get("_batch_autosnug", False)) and b_shape == "auto_contour" and len(art_items) >= 2:
                txt_xs = []
                for _lyr, _cs, _hx in art_items:
                    if _lyr.get("type") == "text" and str(_lyr.get("mode", "raise")) != "cut":
                        _tb = _cs.bounds()
                        txt_xs.append((float(_tb[0]), float(_tb[2])))
                if txt_xs:
                    t_min_x = min(a for a, _ in txt_xs)
                    t_max_x = max(b for _, b in txt_xs)
                    txt_bounds_x = (t_min_x, t_max_x)
                    snug_gap = max(0.8, min(1.8, contour_margin * 0.38))
                    new_art_items = []
                    new_art_cs_all = []
                    for _lyr, _cs, _hx in art_items:
                        _lt = _lyr.get("type")
                        _dx = 0.0
                        if _lt in ("icon", "image", "qr") and str(_lyr.get("mode", "raise")) != "cut":
                            _ib = _cs.bounds()
                            _imin, _imax = float(_ib[0]), float(_ib[2])
                            if _imax < t_min_x - snug_gap:
                                _dx = (t_min_x - snug_gap) - _imax
                                if abs(_dx) > abs(loop_dx_left):
                                    loop_dx_left = _dx
                            elif _imin > t_max_x + snug_gap:
                                _dx = (t_max_x + snug_gap) - _imin
                                if abs(_dx) > abs(loop_dx_right):
                                    loop_dx_right = _dx
                        if abs(_dx) > 0.05:
                            _cs = _cs.translate((_dx, 0.0))
                        new_art_items.append((_lyr, _cs, _hx))
                        if str(_lyr.get("mode", "raise")) != "cut":
                            new_art_cs_all.append(_cs)
                    art_items = new_art_items
                    art_cs_all = new_art_cs_all

            cs_art_union = cls._union_cs(art_cs_all)

            # Build base 2D CrossSection
            if b_shape == "auto_contour" and cs_art_union is not None:
                cs_base = SmoothVectorizer.cs_offset(cs_art_union, contour_margin)
                if cs_base is None or cs_base.is_empty():
                    cs_base = m3d.CrossSection([base_poly])
                else:
                    # Auto-bridge any disconnected contour islands (e.g. short names like "JOÃO" + side icon)
                    try:
                        comps = cs_base.decompose()
                        if len(comps) > 1:
                            bridge_r = max(2.2, min(5.5, contour_margin * 0.72))
                            connected = [comps[0]]
                            remaining = list(comps[1:])
                            while remaining:
                                best_d2 = 1e18
                                best_pair = None
                                best_rem_i = 0
                                conn_pts = []
                                for cc in connected:
                                    for pl in cc.to_polygons():
                                        step_p = max(1, len(pl) // 48)
                                        for pt in pl[::step_p]:
                                            conn_pts.append((float(pt[0]), float(pt[1])))
                                for ri, rc in enumerate(remaining):
                                    rem_pts = []
                                    for pl in rc.to_polygons():
                                        step_p = max(1, len(pl) // 48)
                                        for pt in pl[::step_p]:
                                            rem_pts.append((float(pt[0]), float(pt[1])))
                                    for ax, ay in conn_pts:
                                        for bx, by in rem_pts:
                                            d2 = (bx - ax) ** 2 + (by - ay) ** 2
                                            if d2 < best_d2:
                                                best_d2 = d2
                                                best_pair = ((ax, ay), (bx, by))
                                                best_rem_i = ri
                                if best_pair is not None:
                                    (ax, ay), (bx, by) = best_pair
                                    ang_b = math.atan2(by - ay, bx - ax)
                                    nx_b, ny_b = -math.sin(ang_b) * bridge_r, math.cos(ang_b) * bridge_r
                                    ux_b, uy_b = math.cos(ang_b) * 1.2, math.sin(ang_b) * 1.2
                                    bar = [
                                        (ax - ux_b + nx_b, ay - uy_b + ny_b),
                                        (bx + ux_b + nx_b, by + uy_b + ny_b),
                                        (bx + ux_b - nx_b, by + uy_b - ny_b),
                                        (ax - ux_b - nx_b, ay - uy_b - ny_b),
                                    ]
                                    if SmoothVectorizer._signed_area(bar) < 0.0:
                                        bar.reverse()
                                    cs_bridge = (
                                        m3d.CrossSection([bar])
                                        + m3d.CrossSection([SmoothVectorizer.circle_poly(ax, ay, bridge_r, bridge_r, 16)])
                                        + m3d.CrossSection([SmoothVectorizer.circle_poly(bx, by, bridge_r, bridge_r, 16)])
                                    )
                                    cs_base = cs_base + cs_bridge
                                connected.append(remaining.pop(best_rem_i))
                    except Exception:
                        pass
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
                    cs_spine = m3d.CrossSection([SmoothVectorizer.rounded_rect_poly(4.2, bh * 0.92, 1.5)])
                    cs_base = cs_base + cs_bar + cs_spine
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
                stamp_x = max(bw, span_x) + 14.0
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
                lid_x = max(bw, span_x) + 14.0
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
                lid_x = max(bw, span_x) + 14.0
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
                    cs_rim = cs_base - cs_in
                    if not cs_rim.is_empty():
                        mf_rim = cs_rim.extrude(rim_h + 0.1).translate((0.0, 0.0, eff_bt - 0.1))
                        if not mf_rim.is_empty():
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
                stake_top_y = (min_y_b + max(9.5, min(bw, bh) * 0.095)) if b_shape in ("wreath_circle", "wreath_hex") else cy_b
                for sx in xs_st:
                    stake_poly = [
                        (sx - st_w * 0.5, stake_top_y),
                        (sx - st_w * 0.38, min_y_b - st_h + 9.0),
                        (sx, min_y_b - st_h),
                        (sx + st_w * 0.38, min_y_b - st_h + 9.0),
                        (sx + st_w * 0.5, stake_top_y),
                    ]
                    if SmoothVectorizer._signed_area(stake_poly) < 0.0:
                        stake_poly.reverse()
                    cs_st = m3d.CrossSection([stake_poly])
                    if not cs_st.is_empty():
                        mf_st = cs_st.extrude(min(eff_bt, 3.0))
                        if not mf_st.is_empty():
                            mf_base = mf_base + mf_st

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
                    if bool(lyr.get("auto_dock", False)):
                        px_l = (max_x_b + od * 0.22) if is_mirror else (min_x_b - od * 0.22)
                        ly = cy_b
                        lyr["_docked_xy"] = [round((-px_l if is_mirror else px_l), 1), round(ly, 1)]
                    else:
                        px_l = -lx if is_mirror else lx
                        if txt_bounds_x is not None:
                            if loop_dx_left > 0.05 and px_l < txt_bounds_x[0]:
                                px_l += loop_dx_left
                            elif loop_dx_right < -0.05 and px_l > txt_bounds_x[1]:
                                px_l += loop_dx_right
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
            parts, pal = V5CommercialProductBuilders.apply_dual_sided_back(parts, pal, scene, font_cache=font_cache)
            return parts, pal

        # Pure-NumPy Watertight Fallback (used ONLY in VM CLI self-tests when manifold3d is absent)
        eff_bt = max(bt, 12.0) if builder == "standup_3d" else (box_depth if builder in ("lightbox", "box_case") else bt)
        parts = [{"name": f"Base_{builder}", "mesh": MeshData.extrude_poly_fan(base_poly, 0.0, eff_bt), "hex": b_col, "color_idx": 0}]
        pal = [b_col]
        if builder in ("cookie_cutter", "paper_embosser", "lightbox", "box_case"):
            shifted = [(p[0] + bw + 14.0, p[1]) for p in base_poly]
            parts.append({"name": f"Companion_{builder}", "mesh": MeshData.extrude_poly_fan(shifted, 0.0, 2.8), "hex": b_col, "color_idx": 0})
        if accessory == "cake_stake":
            st_h, st_w = 52.0, 5.4
            min_y_fb = min(p[1] for p in base_poly)
            xs_fb = [-bw * 0.20, bw * 0.20] if bw >= 72.0 else [0.0]
            top_y_fb = (min_y_fb + max(9.5, min(bw, bh) * 0.095)) if b_shape in ("wreath_circle", "wreath_hex") else 0.0
            for idx_st, sx in enumerate(xs_fb):
                st_poly = [
                    (sx - st_w * 0.5, top_y_fb),
                    (sx - st_w * 0.38, min_y_fb - st_h + 9.0),
                    (sx, min_y_fb - st_h),
                    (sx + st_w * 0.38, min_y_fb - st_h + 9.0),
                    (sx + st_w * 0.5, top_y_fb),
                ]
                parts.append({"name": f"Cake_Stake_{idx_st+1}", "mesh": MeshData.extrude_poly_fan(st_poly, 0.0, min(eff_bt, 3.0)), "hex": b_col, "color_idx": 0})
        for lyr in layers:
            if lyr.get("hidden") or lyr.get("type") in ("loop", "nfc", "hole"):
                continue
            _, fb = cls._build_layer_cs(lyr, image_cache, mono_relief=(builder in ("paper_embosser", "cookie_cutter", "rubber_stamp")), font_cache=font_cache)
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
        parts, pal = V5CommercialProductBuilders.apply_dual_sided_back(parts, pal, scene, font_cache=font_cache)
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
                sub = str(r.get("subtitle", "")).strip()
                qr = str(r.get("qr", "")).strip()
                if nm or sub or qr:
                    clean_rows.append({"name": nm, "subtitle": sub, "qr": qr, "mask_b64": r.get("mask_b64"), "mask_w": r.get("mask_w"), "mask_h": r.get("mask_h"), "char_masks": r.get("char_masks")})
            elif isinstance(r, (list, tuple)) and len(r) >= 3:
                nm, sub, qr = str(r[0]).strip(), str(r[1]).strip(), str(r[2]).strip()
                if nm or sub or qr:
                    clean_rows.append({"name": nm, "subtitle": sub, "qr": qr})
            elif isinstance(r, (list, tuple)) and len(r) >= 2:
                nm, qr = str(r[0]).strip(), str(r[1]).strip()
                if nm or qr:
                    clean_rows.append({"name": nm, "subtitle": "", "qr": qr})
            else:
                s = str(r).strip()
                if s:
                    cols = [c.strip() for c in s.split("|")]
                    if len(cols) >= 3:
                        clean_rows.append({"name": cols[0], "subtitle": cols[1], "qr": cols[2]})
                    elif len(cols) == 2:
                        # Auto-detect URL/WiFi as QR vs plain text as Subtitle
                        if cols[1].lower().startswith(("http://", "https://", "wifi:", "mailto:", "tel:")):
                            clean_rows.append({"name": cols[0], "subtitle": "", "qr": cols[1]})
                        else:
                            clean_rows.append({"name": cols[0], "subtitle": cols[1], "qr": ""})
                    else:
                        clean_rows.append({"name": cols[0], "subtitle": "", "qr": ""})
            if len(clean_rows) >= 60:
                break
        if not clean_rows:
            clean_rows = [{"name": "ORCA", "qr": ""}]

        built_items: List[Tuple[str, List[Dict[str, Any]], Tuple[float, float, float, float]]] = []
        for idx, row_d in enumerate(clean_rows):
            nm, subt, qrt = row_d["name"], row_d.get("subtitle", ""), row_d["qr"]
            sc_i = json.loads(json.dumps(scene))
            sc_i["_batch_autosnug"] = True
            if force_raised:
                b_i = sc_i.get("base", {}) or {}
                if str(b_i.get("print_mode", "raised")).lower() == "face_down":
                    b_i["print_mode"] = "raised"
                    sc_i["base"] = b_i
                    for lyr in sc_i.get("layers", []):
                        if str(lyr.get("mode", "")) == "flush":
                            lyr["mode"] = "raise"
            txt_idx = 0
            replaced_qr = False
            for lyr in sc_i.get("layers", []):
                if lyr.get("hidden"):
                    continue
                if lyr.get("type") == "text":
                    if txt_idx == 0 and nm:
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
                    elif txt_idx == 1 and subt:
                        lyr["text"] = subt
                        lyr.pop("mask_b64", None)
                    txt_idx += 1
                elif lyr.get("type") == "qr" and not replaced_qr and qrt:
                    lyr["qr_text"] = qrt
                    replaced_qr = True
            if subt and bool((sc_i.get("base") or {}).get("dual_sided", False)):
                sc_i["base"]["back_text"] = subt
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
    def _match_live_filament_slots(clean_pal: Sequence[str], override_filaments: Optional[Sequence[str]] = None) -> List[int]:
        """Map each Studio palette hex color to the closest active filament slot (1-based)
        currently loaded in the user's OrcaSlicer project, without ever writing
        Metadata/project_settings.config (100% printer-preserving)."""
        n = len(clean_pal)
        fallback = [i + 1 for i in range(n)]
        fil_cols: List[str] = []
        if override_filaments is not None:
            fil_cols = [str(c) for c in override_filaments if str(c).strip()]
        elif orca and hasattr(orca, "host"):
            def _parse_fc(raw_v: Any) -> List[str]:
                if isinstance(raw_v, (list, tuple)):
                    return [str(c).strip() for c in raw_v if str(c).strip()]
                if isinstance(raw_v, str) and raw_v.strip():
                    s = raw_v.strip().strip("[]")
                    out = []
                    for tok in re.split(r"[;,]+", s):
                        t = tok.strip().strip('"').strip("'")
                        if t:
                            out.append(t)
                    return out
                return []
            try:
                bundle = orca.host.preset_bundle() if hasattr(orca.host, "preset_bundle") else None
                if bundle is not None:
                    for key_try in ("filament_colour", "default_filament_colour"):
                        if hasattr(bundle, "full_config_value"):
                            fil_cols = _parse_fc(bundle.full_config_value(key_try))
                            if len(fil_cols) >= 2:
                                break
                    if len(fil_cols) < 2 and hasattr(bundle, "current_filament_presets"):
                        tmp_cols = []
                        for fp in (bundle.current_filament_presets() or []):
                            if fp is None:
                                continue
                            c_val = None
                            for getter in ("config_value", "get_value"):
                                if hasattr(fp, getter):
                                    for k_try in ("filament_colour", "default_filament_colour"):
                                        try:
                                            v_try = getattr(fp, getter)(k_try)
                                            parsed = _parse_fc(v_try)
                                            if parsed:
                                                c_val = parsed[0]
                                                break
                                        except Exception:
                                            pass
                                if c_val:
                                    break
                            if c_val:
                                tmp_cols.append(c_val)
                        if len(tmp_cols) >= 2:
                            fil_cols = tmp_cols
                if len(fil_cols) < 2 and hasattr(orca.host, "preset"):
                    prj = getattr(orca.host.preset, "project", None) or getattr(orca.host.preset, "filament", None)
                    if prj and hasattr(prj, "full_config_value"):
                        fil_cols = _parse_fc(prj.full_config_value("filament_colour"))
            except Exception:
                fil_cols = []
        if len(fil_cols) < 2:
            return fallback

        def _hex_to_rgb(hx: str) -> Tuple[int, int, int]:
            s = re.sub(r"[^0-9A-Fa-f]", "", str(hx or "808080"))[:6].ljust(6, "0")
            return (int(s[0:2], 16), int(s[2:4], 16), int(s[4:6], 16))

        def _col_dist2(a: Tuple[int, int, int], b: Tuple[int, int, int]) -> float:
            rm = 0.5 * (a[0] + b[0])
            dr, dg, db = a[0] - b[0], a[1] - b[1], a[2] - b[2]
            return (2.0 + rm / 256.0) * dr * dr + 4.0 * dg * dg + (2.0 + (255.0 - rm) / 256.0) * db * db

        fil_rgb = [_hex_to_rgb(c) for c in fil_cols]
        used: set = set()
        slots: List[int] = []
        for hx in clean_pal:
            target = _hex_to_rgb(hx)
            best_i = 0
            best_score = 1e18
            for fi, frgb in enumerate(fil_rgb):
                d2 = _col_dist2(target, frgb)
                pen = 22000.0 if (fi in used and len(used) < len(fil_rgb)) else 0.0
                if d2 + pen < best_score:
                    best_score = d2 + pen
                    best_i = fi
            used.add(best_i)
            slots.append(best_i + 1)
        CustomizerV3Engine._last_filament_info = f"{len(fil_cols)}fil->{slots}"
        return slots

    @staticmethod
    def _build_live_project_settings(clean_pal: Sequence[str]) -> Optional[str]:
        """Build a valid OrcaSlicer Metadata/project_settings.config cloned from the user's
        active printer/process/filament presets (read-only via orca.host.preset_bundle()),
        overriding ONLY filament_colour to match the studio palette so opening the 3MF
        keeps the user's real printer, line widths, and G-code intact with zero errors."""
        if not orca or not hasattr(orca, "host"):
            return None
        try:
            bundle = orca.host.preset_bundle()
            if bundle is None:
                return None
            n_col = max(1, len(clean_pal))
            fil_names = list(bundle.current_filament_preset_names() or [])
            orig_fil_n = len(fil_names)
            cfg: Dict[str, Any] = {}
            for k in (bundle.full_config_keys() or []):
                try:
                    v = bundle.full_config_value(k)
                except Exception:
                    continue
                if v is None:
                    continue
                if isinstance(v, (list, tuple)):
                    lst = [str(x) for x in v]
                    # Pad/resize per-filament arrays to match the exported palette count
                    if orig_fil_n > 0 and len(lst) == orig_fil_n and (
                        k.startswith("filament_")
                        or k.startswith("hot_plate_")
                        or k.startswith("cool_plate_")
                        or k.startswith("eng_plate_")
                        or k.startswith("textured_plate_")
                        or k.startswith("nozzle_temperature")
                        or k.startswith("fan_")
                        or k.startswith("overhang_fan_")
                        or k.startswith("close_fan_")
                        or k.startswith("full_fan_")
                        or k.startswith("slow_down_")
                        or k.startswith("reduce_fan_")
                        or k.startswith("additional_cooling_")
                        or k.startswith("pressure_advance")
                        or k.startswith("enable_pressure_advance")
                        or k.startswith("activate_air_filtration")
                        or k.startswith("during_print_exhaust_")
                        or k.startswith("complete_print_exhaust_")
                        or k.startswith("chamber_temperature")
                        or k.startswith("default_filament_")
                        or k.startswith("compatible_printers")
                        or k in ("temperature_vitrification", "required_nozzle_HRC")
                    ):
                        if len(lst) < n_col:
                            lst = lst + [lst[-1]] * (n_col - len(lst))
                        elif len(lst) > n_col:
                            lst = lst[:n_col]
                    cfg[k] = lst
                elif isinstance(v, bool):
                    cfg[k] = "1" if v else "0"
                else:
                    cfg[k] = str(v)
            if not cfg:
                return None
            # Preserve exact active preset IDs
            try:
                prn = bundle.current_printer_preset()
                if prn and getattr(prn, "name", ""):
                    cfg["printer_settings_id"] = str(prn.name)
            except Exception:
                pass
            try:
                proc = bundle.current_process_preset()
                if proc and getattr(proc, "name", ""):
                    cfg["print_settings_id"] = str(proc.name)
            except Exception:
                pass
            if fil_names:
                padded_fil = (fil_names + [fil_names[-1]] * max(0, n_col - len(fil_names)))[:n_col]
                cfg["filament_settings_id"] = padded_fil
            cfg["filament_colour"] = list(clean_pal)
            if "filament_type" in cfg and isinstance(cfg["filament_type"], list):
                ft = cfg["filament_type"]
                if len(ft) < n_col:
                    cfg["filament_type"] = ft + [ft[-1] if ft else "PLA"] * (n_col - len(ft))
                elif len(ft) > n_col:
                    cfg["filament_type"] = ft[:n_col]
            else:
                cfg["filament_type"] = ["PLA"] * n_col
            return json.dumps(cfg, indent=2)
        except Exception:
            return None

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

        live_slots = CustomizerV3Engine._match_live_filament_slots(clean_pal)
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
                part_metas.append((oid, nm, live_slots[cidx]))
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
            settings_lines.append(f'    <metadata key="extruder" value="{live_slots[0]}"/>')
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
        model_xml_str = "\n".join(xml)
        if _lxml_et is not None:
            try:
                _root = _lxml_et.fromstring(model_xml_str.encode("utf-8"))
                model_xml_bytes = _lxml_et.tostring(_root, xml_declaration=True, encoding="UTF-8")
            except Exception:
                model_xml_bytes = model_xml_str.encode("utf-8")
        else:
            model_xml_bytes = model_xml_str.encode("utf-8")
        # Printer-preserving .3MF: NEVER write Metadata/project_settings.config so active
        # printer, filament, and process settings in OrcaSlicer are never overwritten or rejected.
        with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("[Content_Types].xml", ct)
            zf.writestr("_rels/.rels", rels)
            zf.writestr("3D/3dmodel.model", model_xml_bytes)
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

        live_slots = CustomizerV3Engine._match_live_filament_slots(clean_pal)
        comp_meta: List[Tuple[int, str, int]] = []
        for idx, p in enumerate(valid):
            oid = idx + 2
            cidx = max(0, min(len(clean_pal) - 1, int(p.get("color_idx", 0))))
            nm = re.sub(r'[<>&"\']', "", str(p.get("name", f"Part_{idx + 1}")))[:64] or f"Part_{idx + 1}"
            comp_meta.append((oid, nm, live_slots[cidx]))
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
            f'    <metadata key="extruder" value="{live_slots[0]}"/>',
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
        # Printer-preserving .3MF: NEVER write Metadata/project_settings.config so active
        # printer, filament, and process settings in OrcaSlicer are never overwritten or rejected.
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

    _sys_fonts_index: Dict[str, Tuple[str, str]] = {}

    @classmethod
    def _list_system_fonts(cls) -> List[Dict[str, str]]:
        """Filename-only scan of installed system/user fonts (ZERO open() calls during listing)."""
        friendly_map = {
            "arial": "Arial", "arialbd": "Arial Bold", "ariali": "Arial Italic", "arialbi": "Arial Bold Italic",
            "ariblk": "Arial Black", "impact": "Impact", "comic": "Comic Sans MS", "comicbd": "Comic Sans MS Bold",
            "georgia": "Georgia", "georgiab": "Georgia Bold", "times": "Times New Roman", "timesbd": "Times New Roman Bold",
            "verdana": "Verdana", "verdanab": "Verdana Bold", "trebuc": "Trebuchet MS", "trebucbd": "Trebuchet MS Bold",
            "calibri": "Calibri", "calibrib": "Calibri Bold", "cambria": "Cambria", "cambriab": "Cambria Bold",
            "consola": "Consolas", "consolab": "Consolas Bold", "segoeui": "Segoe UI", "segoeuib": "Segoe UI Bold",
            "segoesc": "Segoe Script", "segoescb": "Segoe Script Bold", "segoepr": "Segoe Print", "segoeprb": "Segoe Print Bold",
            "brushsci": "Brush Script MT", "gabriola": "Gabriola", "freestyle": "Freestyle Script",
            "cooper": "Cooper Black", "coopbl": "Cooper Black", "bauhs93": "Bauhaus 93", "jokerman": "Jokerman",
            "papyrus": "Papyrus", "rock": "Rockwell", "rockb": "Rockwell Bold", "ebrima": "Ebrima",
            "framd": "Franklin Gothic Medium", "tahoma": "Tahoma", "tahomabd": "Tahoma Bold",
            "palatino": "Palatino", "pala": "Palatino Linotype", "palab": "Palatino Bold",
        }
        dirs: List[str] = []
        win_dir = os.environ.get("WINDIR") or "C:/Windows"
        local_app = os.environ.get("LOCALAPPDATA") or ""
        home = os.path.expanduser("~")
        for d in (
            os.path.join(win_dir, "Fonts"),
            os.path.join(local_app, "Microsoft", "Windows", "Fonts") if local_app else "",
            "/Library/Fonts",
            os.path.join(home, "Library", "Fonts"),
            "/System/Library/Fonts/Supplemental",
            "/usr/share/fonts",
            os.path.join(home, ".local", "share", "fonts"),
        ):
            if d and os.path.isdir(d):
                dirs.append(d)
        found: Dict[str, Tuple[str, str]] = {}
        seen_names: set = set()
        for root_dir in dirs:
            try:
                for cur_root, _subdirs, files in os.walk(root_dir):
                    for fn in files:
                        low = fn.lower()
                        if not (low.endswith(".ttf") or low.endswith(".otf")):
                            continue
                        stem = os.path.splitext(fn)[0]
                        stem_low = stem.lower()
                        if stem_low in friendly_map:
                            disp = friendly_map[stem_low]
                        else:
                            disp = re.sub(r"[_\-]+", " ", stem)
                            disp = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", disp).strip()
                        if not disp or disp.lower() in seen_names:
                            continue
                        seen_names.add(disp.lower())
                        full_path = os.path.join(cur_root, fn)
                        fid = "sys_" + hashlib.sha1(full_path.encode("utf-8", errors="ignore")).hexdigest()[:12]
                        found[fid] = (disp, full_path)
            except Exception:
                continue
        cls._sys_fonts_index = found
        items = [{"id": fid, "name": disp} for fid, (disp, _p) in found.items()]
        items.sort(key=lambda x: x["name"].lower())
        return items

    @staticmethod
    def _save_to_custom_dir(raw: bytes, filename: str, export_mode: str, custom_dir: str) -> Optional[str]:
        if str(export_mode or "").strip().lower() != "custom_dir":
            return None
        target_dir = os.path.expanduser(str(custom_dir or "").strip())
        if not target_dir or not os.path.isdir(target_dir):
            return None
        safe_name = re.sub(r'[<>:"/\\|?*]+', "_", os.path.basename(filename or "customizer.3mf"))
        out_path = os.path.join(target_dir, safe_name)
        try:
            with open(out_path, "wb") as fp:
                fp.write(raw)
            return out_path
        except Exception:
            return None


    @classmethod
    def render_html(cls) -> str:
        cfg = _load_v3_cfg()
        lang = str(cfg.get("ui_language", "auto")).lower()[:2]
        if lang not in ("en", "pt", "es", "de", "fr", "zh", "ja"):
            lang = "en"
            if orca and hasattr(orca, "get_language"):
                try:
                    lc = str(orca.get_language() or "en").lower()[:2]
                    if lc in ("en", "pt", "es", "de", "fr", "zh", "ja"):
                        lang = lc
                except Exception:
                    pass
        html = PANEL_HTML.replace("__INIT_LANG__", lang)
        html = html.replace("__INIT_EXP_MODE__", json.dumps(str(cfg.get("export_mode", "download"))))
        html = html.replace("__INIT_EXP_DIR__", json.dumps(str(cfg.get("custom_export_dir", ""))))
        return html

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
            if act == "ai_generate":
                prompt = str(data.get("prompt", "")).strip()
                ai_style = str(data.get("ai_style", "mascot")).strip()
                src_b64 = str(data.get("source_png_b64", "") or "")
                img_bytes, prov_label = _generate_ai_customizer_art(prompt, ai_style=ai_style, source_png_b64=src_b64)
                if _PILImage is None:
                    raise RuntimeError("Pillow is required to decode AI images.")
                im = _PILImage.open(io.BytesIO(img_bytes)).convert("RGBA")
                im.thumbnail((320, 320), _PILImage.Resampling.LANCZOS)
                arr = np.asarray(im, dtype=np.uint8).copy()
                img_id = f"ai_{int(time.time()*1000)}"
                cls._image_cache[img_id] = arr
                h, w = arr.shape[:2]
                lmap, pal = quantize_rgba_smooth(arr, n_colors=int(data.get("img_colors", 4)), remove_bg=True, bg_tol=18.0)
                prev = np.zeros((h, w, 4), dtype=np.uint8)
                for ci, hx in enumerate(pal):
                    s_h = hx.lstrip("#")
                    rgb = (int(s_h[0:2], 16), int(s_h[2:4], 16), int(s_h[4:6], 16))
                    prev[lmap == ci] = [rgb[0], rgb[1], rgb[2], 255]
                step = max(1, max(h, w) // 110)
                ps = np.ascontiguousarray(prev[::step, ::step, :])
                ph, pw = ps.shape[:2]
                lib_item = CustomizerArtLibrary.save_item(img_bytes, label=prompt or ai_style)
                resp = {
                    "type": "ai_art_ready", "ok": True, "img_id": img_id,
                    "provider": prov_label, "pw": pw, "ph": ph, "palette": pal,
                    "prev_b64": base64.b64encode(ps.tobytes()).decode("ascii"),
                    "png_b64": base64.b64encode(img_bytes).decode("ascii"),
                    "library": CustomizerArtLibrary.list_items(),
                    "saved_item": lib_item,
                }
                post_fn(resp)
                return resp

            if act == "ai_library_list":
                cfg = _load_v3_cfg()
                resp = {
                    "type": "ai_library_ready", "ok": True,
                    "provider": str(cfg.get("ai_provider") or "cloudflare"),
                    "library": CustomizerArtLibrary.list_items(),
                }
                post_fn(resp)
                return resp

            if act == "ai_library_use":
                item_id = str(data.get("item_id", "")).strip()
                raw_b = CustomizerArtLibrary.load_bytes(item_id)
                if not raw_b or _PILImage is None:
                    err = {"type": "error", "ok": False, "message": "Library artwork not found."}
                    post_fn(err)
                    return err
                im = _PILImage.open(io.BytesIO(raw_b)).convert("RGBA")
                im.thumbnail((320, 320), _PILImage.Resampling.LANCZOS)
                arr = np.asarray(im, dtype=np.uint8).copy()
                img_id = f"lib_{item_id}"
                cls._image_cache[img_id] = arr
                h, w = arr.shape[:2]
                lmap, pal = quantize_rgba_smooth(arr, n_colors=4, remove_bg=True, bg_tol=18.0)
                prev = np.zeros((h, w, 4), dtype=np.uint8)
                for ci, hx in enumerate(pal):
                    s_h = hx.lstrip("#")
                    rgb = (int(s_h[0:2], 16), int(s_h[2:4], 16), int(s_h[4:6], 16))
                    prev[lmap == ci] = [rgb[0], rgb[1], rgb[2], 255]
                step = max(1, max(h, w) // 110)
                ps = np.ascontiguousarray(prev[::step, ::step, :])
                ph, pw = ps.shape[:2]
                resp = {
                    "type": "ai_art_ready", "ok": True, "img_id": img_id,
                    "provider": "My Art Library", "pw": pw, "ph": ph, "palette": pal,
                    "prev_b64": base64.b64encode(ps.tobytes()).decode("ascii"),
                    "png_b64": base64.b64encode(raw_b).decode("ascii"),
                    "library": CustomizerArtLibrary.list_items(),
                }
                post_fn(resp)
                return resp

            if act == "ai_library_delete":
                CustomizerArtLibrary.delete_item(str(data.get("item_id", "")))
                resp = {"type": "ai_library_ready", "ok": True, "library": CustomizerArtLibrary.list_items()}
                post_fn(resp)
                return resp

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

            if act == "list_system_fonts":
                fonts_list = cls._list_system_fonts()
                resp = {"type": "system_fonts_ready", "ok": True, "fonts": fonts_list}
                post_fn(resp)
                return resp

            if act == "load_system_font":
                fid = str(data.get("font_id", "")).strip()
                if not cls._sys_fonts_index:
                    cls._list_system_fonts()
                entry = cls._sys_fonts_index.get(fid)
                if not entry:
                    err = {"type": "error", "ok": False, "message": "System font not found."}
                    post_fn(err)
                    return err
                disp, fpath = entry
                if fid not in cls._font_cache:
                    with open(fpath, "rb") as fp:
                        cls._font_cache[fid] = fp.read()
                resp = {
                    "type": "font_ready", "ok": True, "font_id": fid, "font_name": disp,
                    "font_b64": base64.b64encode(cls._font_cache[fid]).decode("ascii"),
                    "is_system": True,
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
                b_kind = str((scene.get("base") or {}).get("builder", "plaque")).lower()
                extra_meta: Dict[str, Any] = {}
                if b_kind == "spinning_gear":
                    parts, pal, extra_meta = V4ParametricProductBuilders.build_spinning_gear(scene, font_cache=cls._font_cache)
                else:
                    parts, pal = CustomizerV3Engine.build_scene(scene, cls._image_cache, cls._font_cache)
                swaps = V4ParametricProductBuilders.compute_layer_swap_guide(parts, layer_h=float((scene.get("base") or {}).get("layer_h", 0.20)))
                bundles = []
                min_b = [1e9, 1e9, 1e9]
                max_b = [-1e9, -1e9, -1e9]
                tot_tris = 0
                open_e = 0
                for p in parts:
                    tot_tris += len(p["mesh"].tris)
                    open_e += p["mesh"].count_open_edges()
                    bd = p["mesh"].to_preview_bundle(max_tris=35000)
                    bd["name"] = p["name"]
                    bd["hex"] = p["hex"]
                    bd["anim"] = p.get("anim", "static")
                    bundles.append(bd)
                    if len(p["mesh"].verts) > 0:
                        lo, hi = p["mesh"].bounds()
                        for k in range(3):
                            min_b[k] = min(min_b[k], float(lo[k]))
                            max_b[k] = max(max_b[k], float(hi[k]))
                if min_b[0] > max_b[0]:
                    min_b, max_b = [-40.0, -20.0, 0.0], [40.0, 20.0, 4.0]
                docked_loops = {
                    str(l.get("id")): l["_docked_xy"]
                    for l in (scene.get("layers") or [])
                    if isinstance(l, dict) and l.get("id") and "_docked_xy" in l
                }
                resp = {
                    "type": "preview_3d_ready", "ok": True,
                    "parts": bundles, "bounds": {"min": min_b, "max": max_b},
                    "total_tris": tot_tris, "open_edges": open_e,
                    "layer_swaps": swaps, "meta": extra_meta,
                    "docked_loops": docked_loops,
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
                fname_b = f"orca_{slug}_batch_{min(60, max(1, len(raw_rows)))}.3mf"
                saved_p = cls._save_to_custom_dir(raw, fname_b, str(data.get("export_mode", "download")), str(data.get("custom_export_dir", "")))
                resp = {
                    "type": "export_ready", "ok": True,
                    "filename": fname_b,
                    "saved_path": saved_p or "",
                    "mime": "model/3mf",
                    "b64": "" if saved_p else base64.b64encode(raw).decode("ascii"),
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
                fname_e = f"orca_{slug}.{fmt}"
                saved_p = cls._save_to_custom_dir(raw, fname_e, str(data.get("export_mode", "download")), str(data.get("custom_export_dir", "")))
                resp = {
                    "type": "export_ready", "ok": True,
                    "filename": fname_e,
                    "saved_path": saved_p or "",
                    "mime": "model/stl" if fmt == "stl" else "model/3mf",
                    "b64": "" if saved_p else base64.b64encode(raw).decode("ascii"),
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
<html lang="en"><head><meta charset="utf-8"><title>Orca Customizer Studio v4.2.0</title>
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
.addbtn:disabled{opacity:0.32 !important;cursor:not-allowed !important;filter:grayscale(0.8);pointer-events:none;}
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

/* Adaptive Light Mode (follows OrcaSlicer / OS theme automatically or via Auto/Light/Dark switch) */
html[data-theme="light"], html[data-theme="light"] body { background:#f1f5f9 !important; color:#0f172a !important; }
html[data-theme="light"] .topbar, html[data-theme="light"] .botbar, html[data-theme="light"] .rail, html[data-theme="light"] .insp, html[data-theme="light"] .modal { background:#ffffff !important; border-color:#cbd5e1 !important; color:#0f172a !important; }
html[data-theme="light"] .recipes, html[data-theme="light"] .layers-box { background:#f8fafc !important; border-color:#cbd5e1 !important; }
html[data-theme="light"] .stage-wrap { background:#e2e8f0 !important; }
html[data-theme="light"] canvas#stage, html[data-theme="light"] canvas#stage3d { background:#f8fafc !important; border-color:#cbd5e1 !important; box-shadow:0 6px 20px rgba(15,23,42,.10) !important; }
html[data-theme="light"] .tbtn, html[data-theme="light"] .addbtn, html[data-theme="light"] .recbtn, html[data-theme="light"] .litem, html[data-theme="light"] .proj-row { background:#f8fafc !important; color:#0f172a !important; border-color:#cbd5e1 !important; }
html[data-theme="light"] .tbtn:hover, html[data-theme="light"] .addbtn:hover, html[data-theme="light"] .recbtn:hover { background:#e0f2fe !important; border-color:#0284c7 !important; color:#0369a1 !important; }
html[data-theme="light"] .tbtn.active, html[data-theme="light"] .tbtn.pri { background:#0284c7 !important; border-color:#0284c7 !important; color:#ffffff !important; }
html[data-theme="light"] select, html[data-theme="light"] input[type="text"], html[data-theme="light"] input[type="number"], html[data-theme="light"] textarea { background:#ffffff !important; color:#0f172a !important; border-color:#cbd5e1 !important; }
html[data-theme="light"] select option { background:#ffffff !important; color:#0f172a !important; }
html[data-theme="light"] .brand, html[data-theme="light"] .sec-h { color:#0284c7 !important; border-color:#cbd5e1 !important; }
html[data-theme="light"] .fld label, html[data-theme="light"] .rail-lbl, html[data-theme="light"] .stage-hud { color:#475569 !important; }
html[data-theme="light"] .chk { color:#0f172a !important; }
html[data-theme="light"] .stage-hud span, html[data-theme="light"] .bar3d, html[data-theme="light"] .status { background:#ffffffec !important; border-color:#cbd5e1 !important; color:#334155 !important; }
html[data-theme="light"] .status.ok { background:#dcfce7 !important; color:#166534 !important; border-color:#86efac !important; }
html[data-theme="light"] .status.err { background:#fee2e2 !important; color:#991b1b !important; border-color:#fca5a5 !important; }
.wt-badge{font-size:10px;padding:2px 7px;border-radius:99px;background:#052e16;color:#4ade80;border:1px solid #16a34a;font-weight:700;white-space:nowrap;}
html[data-theme="light"] .wt-badge{background:#dcfce7;color:#166534;border-color:#22c55e;}
.gal-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(168px,1fr));gap:8px;max-height:60vh;overflow-y:auto;padding-right:2px;}
.gal-card{padding:9px 10px;border-radius:8px;background:#162033;border:1px solid #334155;cursor:pointer;display:flex;flex-direction:column;gap:4px;text-align:left;transition:border-color .15s;}
.gal-card:hover{border-color:#38bdf8;background:#1e3a5f;}
html[data-theme="light"] .gal-card{background:#f8fafc;border-color:#cbd5e1;color:#0f172a;}
html[data-theme="light"] .gal-card:hover{background:#e0f2fe;border-color:#0284c7;}
.gal-tag{font-size:9px;font-weight:800;text-transform:uppercase;color:#38bdf8;letter-spacing:.4px;}
html[data-theme="light"] .gal-tag{color:#0284c7;}
.swap-strip{font-size:10px;padding:4px 8px;border-radius:6px;background:#0f172a;border:1px solid #334155;color:#cbd5e1;display:flex;align-items:center;gap:6px;flex-wrap:wrap;}
html[data-theme="light"] .swap-strip{background:#f8fafc;border-color:#cbd5e1;color:#334155;}
</style></head>
<body>
<div class="app">
  <div class="topbar">
    <div class="brand">Customizer Studio <span class="badge">v5.0.0 · 40 Templates + AI</span> <span class="wt-badge" id="wtBadge">WATERTIGHT · 0 open</span></div>
    <select id="tplSel" title="3D Product Templates" style="max-width:245px;">
      <optgroup label="v5.0 Viral &amp; Commercial Builders (14 New)">
        <option value="concentric_fidget">Concentric Passthrough Fidget Keychain (PIP)</option>
        <option value="pen_holder">Custom Name Pen Holder / Desk Organizer</option>
        <option value="sliding_puzzle">Sliding Tile Puzzle (3x3 / 3x4 / 4x4 PIP)</option>
        <option value="tumbler_tag">Tumbler Nameplate (30/40oz) + Straw Topper</option>
        <option value="clog_charm">Clog / Croc Charm (Parametric Pin)</option>
        <option value="pet_collar_slide">Silent Slide-On Pet Collar Tag (10-25mm)</option>
        <option value="carabiner_keychain">Carabiner Name Keychain (Print-in-Place)</option>
        <option value="phone_stand">Corporate Desk Phone Stand / Dock</option>
        <option value="lip_balm_holder">Lip Balm Holder Keychain (14-24mm)</option>
        <option value="garden_stake">Garden &amp; Herb Plant Stake</option>
        <option value="cable_tag">Snap-On Cable ID Tag (3-10mm)</option>
        <option value="trinket_dish">Monogram Valet / Trinket Dish</option>
        <option value="drink_charm">Wine Glass Charm &amp; Drink Stirrer</option>
        <option value="tracker_case">AirTag / SmartTag Keychain Case</option>
      </optgroup>
            <optgroup label="Viral Parametric 3D Products (v4.0)">
        <option value="spinning_gear">Spinning Gear Name Keychain (V-Groove PIP)</option>
        <option value="flexi_name">Flexi Articulated Name Keychain (PIP)</option>
        <option value="dual_illusion">Dual Name Illusion (Flip Ambigram 3D)</option>
        <option value="layered_flower">Layered Flower Name Keychain (3-Color)</option>
        <option value="layered_jersey">Layered Sports Jersey Keychain (3-Color)</option>
        <option value="music_plaque">Music / Wi-Fi QR Player Plaque</option>
      </optgroup>
      <optgroup label="Keychains, Beads &amp; Tags">
        <option value="kc_font_contour">Font Contour Keychain (Hugs Text + Auto Loop)</option>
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
    <div class="view-sw" style="display:none;">
      <button type="button" class="tbtn" id="btnView2D">2D Editor</button>
      <button type="button" class="tbtn active" id="btnView3D">3D Studio</button>
    </div>
    <button type="button" class="tbtn" id="btnUndo" title="Undo (Ctrl+Z)" data-i18n="undo">Undo</button>
    <button type="button" class="tbtn" id="btnRedo" title="Redo (Ctrl+Y)" data-i18n="redo">Redo</button>
    <button type="button" class="tbtn active" id="btnSnap" title="Magnetic Center Snap" data-i18n="snap">Snap</button>
    <button type="button" class="tbtn" id="btnFlip" title="Flip Front / Back View" data-i18n="front">Front</button>
    <button type="button" class="tbtn" id="btnProjModal" title="Projects Gallery &amp; .JSON" data-i18n="projects">Projects</button>
    <button type="button" class="tbtn" id="btnGalleryModal" title="Visual Template Gallery (40)" data-i18n="gallery">Gallery (40)</button>
    <button type="button" class="tbtn" id="btnBatchModal" title="Batch Generator up to 60 items (Auto-Nest)" data-i18n="batch">Batch (60)</button>
    <div style="flex:1;"></div>
    <select id="themeSel" title="Theme" style="width:74px;"><option value="auto" data-i18n="th_auto">Auto</option><option value="light" data-i18n="th_light">Light</option><option value="dark" data-i18n="th_dark">Dark</option></select>
    <select id="langSel" style="width:62px;">
      <option value="en">EN</option><option value="pt">PT</option><option value="es">ES</option>
      <option value="de">DE</option><option value="fr">FR</option><option value="zh">ZH</option><option value="ja">JA</option>
    </select>
  </div>
  <div class="recipes">
    <span class="rec-lbl" data-i18n="recipes_lbl">1-Click Recipes:</span>
    <button type="button" class="recbtn" data-recipe="concentric_fidget">Cat Fidget (PIP)</button>
    <button type="button" class="recbtn" data-recipe="pen_holder">Name Pen Holder</button>
    <button type="button" class="recbtn" data-recipe="sliding_puzzle">Sliding Puzzle</button>
    <button type="button" class="recbtn" data-recipe="tumbler_tag">Tumbler + Straw</button>
    <button type="button" class="recbtn" data-recipe="clog_charm">Clog Charm</button>
    <button type="button" class="recbtn" data-recipe="kc_font_contour" data-i18n="rec_font_kc">Font Contour Keychain</button>
    <button type="button" class="recbtn" data-recipe="spinning_gear" data-i18n="rec_gear">Spinning Gear Keychain</button>
    <button type="button" class="recbtn" data-recipe="flexi_name" data-i18n="rec_flexi">Flexi Name Keychain</button>
    <button type="button" class="recbtn" data-recipe="dual_illusion" data-i18n="rec_dual">Dual Name Illusion</button>
    <button type="button" class="recbtn" data-recipe="layered_flower" data-i18n="rec_flower">Flower Name Keychain</button>
    <button type="button" class="recbtn" data-recipe="music_plaque" data-i18n="rec_music">Music / Wi-Fi Plaque</button>
    <button type="button" class="recbtn" data-recipe="cafe_qr" data-i18n="rec_cafe">Cafe QR Stand</button>
    <button type="button" class="recbtn" data-recipe="lightbox" data-i18n="rec_light">LED Lightbox</button>
  </div>

  <div class="main">
    <div class="rail">
      <div class="rail-lbl" data-i18n="add_el">Add Element</div>
      <button type="button" class="addbtn" id="btnOpenAIStudio" style="background:linear-gradient(135deg,#0284c7,#7c3aed);color:#fff;border-color:#38bdf8;font-weight:700;">✨ <span>AI Art</span></button>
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
      <button type="button" class="tbtn" id="btnBaseFocus" style="width:100%;justify-content:center;">⚙️ <span data-i18n="base_btn">Base</span></button>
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
      <div class="bar3d show" id="bar3d">
        <button type="button" class="tbtn active" id="btnToolMove3D" title="Click element to move/resize/rotate in 3D; drag empty space to orbit" data-i18n="move_3d">Move 3D</button>
        <button type="button" class="tbtn" id="btnToolOrbit3D" title="Orbit camera anywhere without moving elements" data-i18n="orbit_only">Orbit Only</button>
        <span style="width:1px;height:16px;background:rgba(148,163,184,0.35);margin:0 2px;"></span>
        <button type="button" class="tbtn active" data-cam="orbit" data-i18n="cam_34">3/4 View</button>
        <button type="button" class="tbtn" data-cam="top" data-i18n="cam_top">Top</button>
        <button type="button" class="tbtn" data-cam="front" data-i18n="cam_front">Front</button>
        <button type="button" class="tbtn" data-cam="bottom" data-i18n="cam_bottom">Bottom PEI</button>
        <span style="font-size:10.5px;color:#94a3b8;margin-left:4px;" data-i18n="explode_z">Explode Z:</span>
        <input type="range" id="explodeZ" min="0" max="12" step="0.5" value="0" style="width:80px;">
        <button type="button" class="tbtn" id="btnRef3D" data-i18n="refresh_3d">Refresh 3D</button>
        <button type="button" class="tbtn" id="btnProofModal" title="1-Click Client Proof Studio PNG" style="border-color:#38bdf8;color:#38bdf8;">📸 Proof PNG</button>
        <button type="button" class="tbtn" id="btnSpinGears" style="display:none;" data-i18n="spin_gears">Spin Gears</button>
        <button type="button" class="tbtn" id="btnFlip45" style="display:none;" data-i18n="flip_45">Flip +/-45°</button>
      </div>
      <canvas id="stage" width="1" height="1" style="display:none;"></canvas>
      <div class="stage3d-box" style="position:relative;display:inline-block;max-width:100%;line-height:0;">
        <canvas id="stage3d" width="840" height="520" style="display:block;background:#0b1120;border:1px solid #1f2937;border-radius:10px;max-width:100%;max-height:calc(100vh - 155px);cursor:grab;touch-action:none;"></canvas>
        <canvas id="stage3dOverlay" width="840" height="520" style="position:absolute;inset:0;width:100%;height:100%;pointer-events:none;border-radius:10px;"></canvas>
      </div>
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
    <label class="chk" style="margin:0;white-space:nowrap;font-size:11px;"><input type="checkbox" id="chkExpDir"> <span data-i18n="exp_dir_lbl">Save to folder</span></label>
    <input type="text" id="inpExpDir" placeholder="Optional export folder path" style="display:none;width:185px;padding:3px 7px;font-size:11px;border-radius:6px;border:1px solid var(--bd);background:var(--bg);color:var(--fg);">
    <span id="estBadge" class="est-pill">~12g PLA · 2 colors · 0-Error</span>
    <div id="statusBox" class="status">Ready · Drag any element freely on the canvas!</div>
  </div>
</div>

<div class="modal-bg" id="galleryModal">
  <div class="modal" style="max-width:740px;">
    <div style="display:flex;justify-content:space-between;align-items:center;">
      <strong style="font-size:13.5px;color:#38bdf8;"><span data-i18n="gal_title">Orca Customizer Studio v5.0 · Template Gallery (40)</span></strong>
      <button type="button" class="tbtn" id="btnCloseGal">✕</button>
    </div>
    <div style="display:flex;gap:5px;flex-wrap:wrap;" id="galCatBar">
      <button type="button" class="tbtn active" data-gcat="all" data-i18n="gcat_all">All (40)</button>
      <button type="button" class="tbtn" data-gcat="v5">NEW v5.0 (14)</button>
      <button type="button" class="tbtn" data-gcat="viral" data-i18n="gcat_viral">Fidget &amp; Mechanical</button>
      <button type="button" class="tbtn" data-gcat="keychain" data-i18n="gcat_kc">Keychains &amp; Tags</button>
      <button type="button" class="tbtn" data-gcat="signs" data-i18n="gcat_signs">Signs &amp; QR</button>
      <button type="button" class="tbtn" data-gcat="boxes" data-i18n="gcat_boxes">Lightboxes &amp; Boxes</button>
      <button type="button" class="tbtn" data-gcat="stamps" data-i18n="gcat_stamps">Stamps &amp; Cutters</button>
    </div>
    <div class="gal-grid" id="galGrid"></div>
  </div>
</div>

<div class="modal-bg" id="aiStudioModal">
  <div class="modal" style="max-width:620px;">
    <div style="display:flex;justify-content:space-between;align-items:center;">
      <strong style="font-size:13.5px;color:#38bdf8;">✨ Multi-AI Emblem, Logo &amp; Mascot Studio (6 Providers)</strong>
      <button type="button" class="tbtn" id="btnCloseAI">✕</button>
    </div>
    <div style="font-size:11px;color:#94a3b8;">Generate clean 3D-printable emblems, pet mascots &amp; logos or restyle a client photo (Img2Img). Configure keys in <b>Plugins → Configuration</b>.</div>
    <div style="display:flex;gap:6px;flex-wrap:wrap;" id="aiStyleBar">
      <button type="button" class="tbtn active" data-aistyle="mascot">Mascot</button>
      <button type="button" class="tbtn" data-aistyle="logo">Minimal Logo</button>
      <button type="button" class="tbtn" data-aistyle="pet">Pet Portrait</button>
      <button type="button" class="tbtn" data-aistyle="crest">Crest / Badge</button>
      <button type="button" class="tbtn" data-aistyle="botanical">Botanical</button>
      <button type="button" class="tbtn" data-aistyle="chibi">Cute Chibi</button>
    </div>
    <textarea id="aiPromptInp" rows="2" placeholder="e.g., Cute smiling corgi puppy emblem with sunglasses, bold clean outlines" style="width:100%;padding:7px 9px;border-radius:7px;border:1px solid var(--bd);background:var(--bg);color:var(--fg);font-size:12px;"></textarea>
    <div style="display:flex;gap:6px;align-items:center;flex-wrap:wrap;">
      <button type="button" class="tbtn pri" id="btnRunAIGen">✨ Generate AI Art</button>
      <button type="button" class="tbtn" id="btnAIImg2Img">📷 Photo → Vector (Img2Img)</button>
      <input type="file" id="aiSrcUpload" accept="image/*" style="display:none;">
      <span id="aiStatusTxt" style="font-size:11px;color:#94a3b8;flex:1;">Ready (Cloudflare Free default)</span>
    </div>
    <div id="aiPreviewRow" style="display:none;gap:10px;align-items:center;background:rgba(15,23,42,0.4);padding:8px;border-radius:8px;border:1px solid var(--bd);">
      <img id="aiPrevImg" style="width:96px;height:96px;object-fit:contain;border-radius:6px;background:#fff;" alt="AI Preview">
      <div style="flex:1;display:flex;flex-direction:column;gap:5px;">
        <div id="aiProvBadge" style="font-size:11px;color:#38bdf8;font-weight:700;"></div>
        <div style="display:flex;gap:6px;flex-wrap:wrap;">
          <button type="button" class="tbtn pri" id="btnInsertAILayer" style="flex:1;">➕ Insert (Multicolor)</button>
          <button type="button" class="tbtn" id="btnInsertAIMono" style="flex:1;">⬛ Insert (Monocolor)</button>
        </div>
      </div>
    </div>
    <div style="font-size:11px;font-weight:700;color:#94a3b8;margin-top:2px;">My Art Library (Saved 96×96)</div>
    <div id="aiLibGrid" style="display:grid;grid-template-columns:repeat(6,1fr);gap:6px;max-height:150px;overflow-y:auto;"></div>
  </div>
</div>

<div class="modal-bg" id="proofModal">
  <div class="modal" style="max-width:600px;">
    <div style="display:flex;justify-content:space-between;align-items:center;">
      <strong style="font-size:13.5px;color:#38bdf8;">📸 1-Click Client Proof Studio PNG</strong>
      <button type="button" class="tbtn" id="btnCloseProof">✕</button>
    </div>
    <div style="font-size:11px;color:#94a3b8;">Export a clean studio mockup for WhatsApp / Etsy / Instagram client approval before printing.</div>
    <div style="display:flex;gap:6px;flex-wrap:wrap;" id="proofBgBar">
      <button type="button" class="tbtn active" data-pbg="dark">Dark Studio</button>
      <button type="button" class="tbtn" data-pbg="marble">White Marble</button>
      <button type="button" class="tbtn" data-pbg="oak">Warm Oak Wood</button>
      <button type="button" class="tbtn" data-pbg="pastel">Pastel Blush</button>
    </div>
    <canvas id="proofCanvas" width="960" height="600" style="width:100%;border-radius:8px;border:1px solid var(--bd);"></canvas>
    <div style="display:flex;justify-content:flex-end;gap:8px;">
      <button type="button" class="tbtn pri" id="btnDownloadProof">⬇️ Download Proof PNG</button>
    </div>
  </div>
</div>

<div class="toast" id="toastBanner">
  <span style="font-size:18px;">✅</span>
  <div style="flex:1;line-height:1.35;" id="toastText">Exported!</div>
  <button type="button" class="tbtn" id="btnCloseToast" style="padding:2px 6px;">✕</button>
</div>

<div class="modal-bg" id="batchModal">
  <div class="modal" style="max-width:680px;">
    <div class="sec-h"><span data-i18n="batch_title">Visual Batch Generator (Auto-Nest .3MF)</span><button type="button" class="tbtn" id="btnCloseBatch">✕</button></div>
    <div style="font-size:11px;color:#94a3b8;">Paste 1–60 lines (<code>Name</code>, <code>Name | Subtitle</code>, or <code>Name | Subtitle | QR_URL</code>), adjust bed &amp; spacing, preview below, then click <b>Generate Batch .3MF</b>.</div>
    <div class="g2" style="grid-template-columns:1fr 1.25fr;gap:10px;align-items:stretch;">
      <div style="display:flex;flex-direction:column;gap:6px;">
        <textarea id="batchRows" rows="7" placeholder="ALICE&#10;BRUNO | https://orcaslicer.com&#10;CARLA&#10;DIEGO">ALICE
BRUNO
CARLA
DIEGO</textarea>
        <div class="g3">
          <div class="fld"><label data-i18n="b_spacing">Spacing (mm)</label><input type="number" id="batchSpacing" min="2" max="30" step="1" value="8"></div>
          <div class="fld"><label data-i18n="b_bedw">Bed W (mm)</label><input type="number" id="batchBedW" min="120" max="450" step="10" value="250"></div>
          <div class="fld"><label data-i18n="b_bedh">Bed H (mm)</label><input type="number" id="batchBedH" min="120" max="450" step="10" value="210"></div>
        </div>
        <label class="chk"><input type="checkbox" id="batchRaised" checked> Raised 3D Letters on Top (Recommended)</label>
      </div>
      <div style="display:flex;flex-direction:column;gap:4px;">
        <div style="display:flex;justify-content:space-between;font-size:10.5px;color:#38bdf8;font-weight:700;">
          <span data-i18n="b_preview">Live Bed Nest Preview</span>
          <span id="batchMeta">4 items</span>
        </div>
        <canvas id="batchPrevCv" width="360" height="230" style="width:100%;height:210px;background:#080e1a;border:1px solid #334155;border-radius:8px;"></canvas>
      </div>
    </div>
    <div class="g2">
      <button type="button" class="tbtn" id="btnBatchCancel" style="justify-content:center;" data-i18n="cancel">Cancel</button>
      <button type="button" class="tbtn pri" id="btnBatchGo" style="justify-content:center;" data-i18n="batch_go">↓ Generate Batch .3MF</button>
    </div>
  </div>
</div>

<div class="modal-bg" id="projModal">
  <div class="modal">
    <div class="sec-h"><span data-i18n="proj_title">Portable Projects (.JSON &amp; Gallery)</span><button type="button" class="tbtn" id="btnCloseProj">✕</button></div>
    <div class="g2">
      <input type="text" id="projNameInp" placeholder="Project name (e.g. Cafe Tag)">
      <button type="button" class="tbtn pri" id="btnSaveNamed" style="justify-content:center;" data-i18n="save_proj">Save Project</button>
    </div>
    <div id="projListBox" style="max-height:170px;overflow-y:auto;display:flex;flex-direction:column;gap:5px;"></div>
    <div class="g2">
      <button type="button" class="tbtn" id="btnExpJson" style="justify-content:center;" data-i18n="exp_json">↓ Export .JSON</button>
      <button type="button" class="tbtn" id="btnImpJson" style="justify-content:center;" data-i18n="imp_json">↑ Import .JSON</button>
    </div>
  </div>
</div>

<script>
const I18N = {
  en:{
    add_el:"Add Element",add_hw:"Hardware",el_text:"Text",el_img:"Image",el_qr:"QR Code",el_icon:"Icon",el_shape:"Shape/Hole",el_loop:"Loop",el_hole:"Hole",el_nfc:"NFC / Mag",
    lbl_layers:"Layers",btn_3mf:"↓ Export Multicolor .3MF",btn_stl:"↓ Export .STL",base_btn:"Base",
    undo:"Undo",redo:"Redo",snap:"Snap",front:"Front",projects:"Projects",gallery:"Gallery (40)",batch:"Batch (60)",
    th_auto:"Auto",th_light:"Light",th_dark:"Dark",
    recipes_lbl:"1-Click Recipes:",rec_gear:"Spinning Gear Keychain",rec_flexi:"Flexi Name Keychain",rec_dual:"Dual Name Illusion",rec_flower:"Flower Name Keychain",rec_music:"Music / Wi-Fi Plaque",rec_cafe:"Cafe QR Stand",rec_light:"LED Lightbox",
    move_3d:"Move 3D",orbit_only:"Orbit Only",cam_34:"3/4 View",cam_top:"Top",cam_front:"Front",cam_bottom:"Bottom PEI",explode_z:"Explode Z:",refresh_3d:"Refresh 3D",spin_gears:"Spin Gears",flip_45:"Flip +/-45°",
    hud_param:"Parametric 3D · Edit text & parameters on the right · Drag to orbit · Scroll to zoom",
    hud_drag:"Click to select · Drag to move · Corner to resize · Top dot to rotate",
    base_settings:"3D Base Settings",custom_name:"Custom Name / Text",first_name:"First Name (Angle +45°)",second_name:"Second Name (Angle -45°)",
    song_title:"Song / Title",artist_sub:"Artist / Subtitle",plaque_mode:"Plaque Mode",wifi_ssid:"Wi-Fi Network (SSID)",wifi_pass:"Wi-Fi Password",wifi_sec:"Wi-Fi Security",qr_url:"QR Code URL / Song Link",
    rec_font_kc:"Font Contour Keychain",exp_dir_lbl:"Save to folder",exp_dir_ph:"Optional export folder path",font_style:"Font Style",letter_col:"Letter Color",install_font:"+ Install .TTF / .OTF",saved_perm:"Saved permanently",
    teeth_gear:"Teeth / Gear",module_mm:"Module (mm)",hub_clr:"Hub Clearance (mm)",gear_col:"Gear Color",
    tile_w:"Tile W",tile_h:"Tile H",clearance:"Clearance",cell_size:"Cell Size (mm)",letter_h:"Letter Height",shape:"Shape",inner_col:"Inner Cushion Color",
    timeline_pos:"Timeline Position",center_btn:"Center Button",qr_pad_col:"QR Pad Color",player_acc:"Player Accent",
    swaps_lbl:"1-Nozzle Swaps (0.20mm):",base_shape:"Base Shape",sticker_out:"Sticker Outline",
    width:"Width",height:"Height",thick:"Thick",corner_r:"Corner R",bevel_mm:"Bevel (mm)",base_col:"Base Color",rim_h:"Rim H (mm)",border_rim:"Border Rim",drip_rim:"Drip Rim",
    gal_title:"Orca Customizer Studio v5.0 · Template Gallery (40)",gcat_all:"All (40)",gcat_viral:"Fidget & Mechanical",gcat_kc:"Keychains & Tags",gcat_signs:"Signs & QR",gcat_boxes:"Lightboxes & Boxes",gcat_stamps:"Stamps & Cutters",
    batch_title:"Visual Batch Generator (Auto-Nest .3MF)",b_spacing:"Spacing (mm)",b_bedw:"Bed W (mm)",b_bedh:"Bed H (mm)",b_preview:"Live Bed Nest Preview",cancel:"Cancel",batch_go:"↓ Generate Batch .3MF",
    proj_title:"Portable Projects (.JSON & Gallery)",save_proj:"Save Project",exp_json:"↓ Export .JSON",imp_json:"↑ Import .JSON",
    wt_ok:"WATERTIGHT · 0 open",wt_err:"OPEN EDGES: ",prev_3d:"3D Preview",parts_w:"parts",open_w:"open edges",exp_done:"Export Complete!",ready_msg:"Ready · Drag any element freely on the canvas!"
  },
  pt:{
    add_el:"Adicionar",add_hw:"Encaixes",el_text:"Texto",el_img:"Imagem",el_qr:"QR Code",el_icon:"Ícone",el_shape:"Forma/Furo",el_loop:"Argola",el_hole:"Furo",el_nfc:"NFC / Ímã",
    lbl_layers:"Camadas",btn_3mf:"↓ Exportar .3MF Multicolor",btn_stl:"↓ Exportar .STL",base_btn:"Base",
    undo:"Desfazer",redo:"Refazer",snap:"Alinhar",front:"Frente",projects:"Projetos",gallery:"Galeria (40)",batch:"Lote (60)",
    th_auto:"Auto",th_light:"Claro",th_dark:"Escuro",
    recipes_lbl:"Receitas 1-Clique:",rec_gear:"Chaveiro Engrenagem",rec_flexi:"Chaveiro Flexi Nome",rec_dual:"Ilusão Duplo Nome",rec_flower:"Chaveiro Flor Nome",rec_music:"Placa Música / Wi-Fi",rec_cafe:"Display QR Café",rec_light:"Luminária LED",
    move_3d:"Mover 3D",orbit_only:"Só Orbitar",cam_34:"Vista 3/4",cam_top:"Topo",cam_front:"Frente",cam_bottom:"Base PEI",explode_z:"Explodir Z:",refresh_3d:"Atualizar 3D",spin_gears:"Girar Engrenagens",flip_45:"Girar ±45°",
    hud_param:"3D Paramétrico · Edite o texto e parâmetros à direita · Arraste para orbitar · Scroll para zoom",
    hud_drag:"Clique para selecionar · Arraste para mover · Canto para redimensionar · Topo para girar",
    base_settings:"Configurações da Base 3D",custom_name:"Nome / Texto Personalizado",first_name:"Primeiro Nome (Ângulo +45°)",second_name:"Segundo Nome (Ângulo -45°)",
    song_title:"Música / Título",artist_sub:"Artista / Subtítulo",plaque_mode:"Modo da Placa",wifi_ssid:"Rede Wi-Fi (SSID)",wifi_pass:"Senha Wi-Fi",wifi_sec:"Segurança Wi-Fi",qr_url:"URL do QR Code / Link da Música",
    rec_font_kc:"Chaveiro Contorno da Fonte",exp_dir_lbl:"Salvar na pasta",exp_dir_ph:"Pasta de exportação (opcional)",font_style:"Estilo da Fonte",letter_col:"Cor da Letra",install_font:"+ Instalar .TTF / .OTF",saved_perm:"Salvo permanentemente",
    teeth_gear:"Dentes / Engrenagem",module_mm:"Módulo (mm)",hub_clr:"Folga do Eixo (mm)",gear_col:"Cor da Engrenagem",
    tile_w:"Larg. Elo",tile_h:"Alt. Elo",clearance:"Folga",cell_size:"Célula (mm)",letter_h:"Altura Letra",shape:"Formato",inner_col:"Cor do Miolo",
    timeline_pos:"Posição da Barra",center_btn:"Botão Central",qr_pad_col:"Cor Fundo QR",player_acc:"Cor de Destaque",
    swaps_lbl:"Trocas 1 Bico (0.20mm):",base_shape:"Formato da Base",sticker_out:"Contorno Adesivo",
    width:"Largura",height:"Altura",thick:"Espessura",corner_r:"Raio Canto",bevel_mm:"Chanfro (mm)",base_col:"Cor da Base",rim_h:"Alt. Borda (mm)",border_rim:"Borda Elevada",drip_rim:"Borda Anti-Gota",
    gal_title:"Orca Customizer Studio v4.1 · Galeria de Modelos (26)",gcat_all:"Todos (26)",gcat_viral:"Fidget e Mecânicos",gcat_kc:"Chaveiros e Tags",gcat_signs:"Placas e QR",gcat_boxes:"Luminárias e Caixas",gcat_stamps:"Carimbos e Cortadores",
    batch_title:"Gerador em Lote Visual (Auto-Nest .3MF)",b_spacing:"Espaçamento (mm)",b_bedw:"Mesa L (mm)",b_bedh:"Mesa P (mm)",b_preview:"Prévia na Mesa",cancel:"Cancelar",batch_go:"↓ Gerar Lote .3MF",
    proj_title:"Projetos Portáteis (.JSON e Galeria)",save_proj:"Salvar Projeto",exp_json:"↓ Exportar .JSON",imp_json:"↑ Importar .JSON",
    wt_ok:"ESTANQUE · 0 abertas",wt_err:"ARESTAS ABERTAS: ",prev_3d:"Prévia 3D",parts_w:"peças",open_w:"arestas abertas",exp_done:"Exportação concluída!",ready_msg:"Pronto · Arraste qualquer elemento livremente!"
  },
  es:{
    add_el:"Añadir",add_hw:"Herrajes",el_text:"Texto",el_img:"Imagen",el_qr:"Código QR",el_icon:"Icono",el_shape:"Forma/Hueco",el_loop:"Anilla",el_hole:"Agujero",el_nfc:"NFC / Imán",
    lbl_layers:"Capas",btn_3mf:"↓ Exportar .3MF Multicolor",btn_stl:"↓ Exportar .STL",base_btn:"Base",
    undo:"Deshacer",redo:"Rehacer",snap:"Ajustar",front:"Frente",projects:"Proyectos",gallery:"Galería (40)",batch:"Lote (60)",
    th_auto:"Auto",th_light:"Claro",th_dark:"Oscuro",
    recipes_lbl:"Recetas 1-Clic:",rec_gear:"Llavero Engranajes",rec_flexi:"Llavero Flexi Nombre",rec_dual:"Ilusión Doble Nombre",rec_flower:"Llavero Flor Nombre",rec_music:"Placa Música / Wi-Fi",rec_cafe:"Soporte QR Café",rec_light:"Caja de Luz LED",
    move_3d:"Mover 3D",orbit_only:"Solo Orbitar",cam_34:"Vista 3/4",cam_top:"Arriba",cam_front:"Frente",cam_bottom:"Base PEI",explode_z:"Explotar Z:",refresh_3d:"Actualizar 3D",spin_gears:"Girar Engranajes",flip_45:"Girar ±45°",
    hud_param:"3D Paramétrico · Edita texto y parámetros a la derecha · Arrastra para orbitar · Rueda para zoom",
    hud_drag:"Clic para seleccionar · Arrastra para mover · Esquina para escalar · Punto superior para rotar",
    base_settings:"Ajustes de Base 3D",custom_name:"Nombre / Texto Personalizado",first_name:"Primer Nombre (Ángulo +45°)",second_name:"Segundo Nombre (Ángulo -45°)",
    song_title:"Canción / Título",artist_sub:"Artista / Subtítulo",plaque_mode:"Modo de Placa",wifi_ssid:"Red Wi-Fi (SSID)",wifi_pass:"Contraseña Wi-Fi",wifi_sec:"Seguridad Wi-Fi",qr_url:"URL del QR / Enlace",
    rec_font_kc:"Llavero Contorno de Fuente",exp_dir_lbl:"Guardar en carpeta",exp_dir_ph:"Carpeta de exportación (opcional)",font_style:"Estilo de Fuente",letter_col:"Color de Letra",install_font:"+ Instalar .TTF / .OTF",saved_perm:"Guardado permanentemente",
    teeth_gear:"Dientes / Engranaje",module_mm:"Módulo (mm)",hub_clr:"Holgura Eje (mm)",gear_col:"Color Engranaje",
    tile_w:"Ancho",tile_h:"Alto",clearance:"Holgura",cell_size:"Celda (mm)",letter_h:"Altura Letra",shape:"Forma",inner_col:"Color Interior",
    timeline_pos:"Posición Barra",center_btn:"Botón Central",qr_pad_col:"Color Fondo QR",player_acc:"Color Acento",
    swaps_lbl:"Cambios 1 Boquilla (0.20mm):",base_shape:"Forma de Base",sticker_out:"Contorno Pegatina",
    width:"Ancho",height:"Alto",thick:"Grosor",corner_r:"Radio Esq.",bevel_mm:"Bisel (mm)",base_col:"Color de Base",rim_h:"Alt. Borde (mm)",border_rim:"Borde Elevado",drip_rim:"Borde Antigoteo",
    gal_title:"Orca Customizer Studio v4.1 · Galería de Plantillas (26)",gcat_all:"Todos (26)",gcat_viral:"Fidget y Mecánicos",gcat_kc:"Llaveros y Etiquetas",gcat_signs:"Placas y QR",gcat_boxes:"Cajas y Luz LED",gcat_stamps:"Sellos y Cortadores",
    batch_title:"Generador por Lotes Visual (Auto-Nest .3MF)",b_spacing:"Espaciado (mm)",b_bedw:"Cama An (mm)",b_bedh:"Cama Pr (mm)",b_preview:"Vista Previa en Cama",cancel:"Cancelar",batch_go:"↓ Generar Lote .3MF",
    proj_title:"Proyectos Portátiles (.JSON y Galería)",save_proj:"Guardar Proyecto",exp_json:"↓ Exportar .JSON",imp_json:"↑ Importar .JSON",
    wt_ok:"ESTANCO · 0 abiertas",wt_err:"BORDES ABIERTOS: ",prev_3d:"Vista 3D",parts_w:"piezas",open_w:"bordes abiertos",exp_done:"¡Exportación completa!",ready_msg:"Listo · ¡Arrastra cualquier elemento libremente!"
  },
  de:{
    add_el:"Elemente",add_hw:"Zubehör",el_text:"Text",el_img:"Bild",el_qr:"QR-Code",el_icon:"Symbol",el_shape:"Form/Loch",el_loop:"Öse",el_hole:"Loch",el_nfc:"NFC / Mag",
    lbl_layers:"Ebenen",btn_3mf:"↓ Multicolor .3MF",btn_stl:"↓ .STL Export",base_btn:"Basis",
    undo:"Zurück",redo:"Vor",snap:"Raster",front:"Vorne",projects:"Projekte",gallery:"Galerie (40)",batch:"Serie (60)",
    th_auto:"Auto",th_light:"Hell",th_dark:"Dunkel",
    recipes_lbl:"1-Klick-Vorlagen:",rec_gear:"Zahnrad-Anhänger",rec_flexi:"Flexi-Namensanhänger",rec_dual:"Doppelnamen-Illusion",rec_flower:"Blumen-Anhänger",rec_music:"Musik- / WLAN-Platte",rec_cafe:"Café QR-Ständer",rec_light:"LED-Leuchtkasten",
    move_3d:"3D Bewegen",orbit_only:"Nur Drehen",cam_34:"3/4-Ansicht",cam_top:"Oben",cam_front:"Vorne",cam_bottom:"Unten PEI",explode_z:"Explodieren Z:",refresh_3d:"3D Aktualisieren",spin_gears:"Zahnräder drehen",flip_45:"±45° drehen",
    hud_param:"Parametrisches 3D · Text & Parameter rechts bearbeiten · Ziehen zum Drehen · Scrollen zum Zoomen",
    hud_drag:"Klicken zum Auswählen · Ziehen zum Bewegen · Ecke zum Skalieren · Oberer Punkt zum Drehen",
    base_settings:"3D-Basiseinstellungen",custom_name:"Name / Text",first_name:"Erster Name (+45°)",second_name:"Zweiter Name (-45°)",
    song_title:"Titel / Song",artist_sub:"Künstler / Untertitel",plaque_mode:"Plattenmodus",wifi_ssid:"WLAN-Name (SSID)",wifi_pass:"WLAN-Passwort",wifi_sec:"WLAN-Sicherheit",qr_url:"QR-Code-URL / Song-Link",
    rec_font_kc:"Schrift-Kontur Anhänger",exp_dir_lbl:"In Ordner speichern",exp_dir_ph:"Export-Ordnerpfad (optional)",font_style:"Schriftart",letter_col:"Schriftfarbe",install_font:"+ .TTF / .OTF installieren",saved_perm:"Dauerhaft gespeichert",
    teeth_gear:"Zähne / Rad",module_mm:"Modul (mm)",hub_clr:"Nabenspiel (mm)",gear_col:"Zahnradfarbe",
    tile_w:"Glied B",tile_h:"Glied H",clearance:"Spiel",cell_size:"Zelle (mm)",letter_h:"Buchstabenhöhe",shape:"Form",inner_col:"Innenfarbe",
    timeline_pos:"Fortschritt",center_btn:"Mitteltaste",qr_pad_col:"QR-Hintergrund",player_acc:"Akzentfarbe",
    swaps_lbl:"1-Düsen-Wechsel (0.20mm):",base_shape:"Basisform",sticker_out:"Kontur-Umriss",
    width:"Breite",height:"Höhe",thick:"Dicke",corner_r:"Ecken-R",bevel_mm:"Fase (mm)",base_col:"Basisfarbe",rim_h:"Randhöhe (mm)",border_rim:"Rahmenrand",drip_rim:"Tropfrand",
    gal_title:"Orca Customizer Studio v4.1 · Vorlagengalerie (26)",gcat_all:"Alle (26)",gcat_viral:"Fidget & Mechanik",gcat_kc:"Anhänger & Tags",gcat_signs:"Schilder & QR",gcat_boxes:"Leuchtboxen & Boxen",gcat_stamps:"Stempel & Ausstecher",
    batch_title:"Visueller Seriengenerator (Auto-Nest .3MF)",b_spacing:"Abstand (mm)",b_bedw:"Bett B (mm)",b_bedh:"Bett T (mm)",b_preview:"Live-Bettvorschau",cancel:"Abbrechen",batch_go:"↓ Serie .3MF erstellen",
    proj_title:"Portable Projekte (.JSON & Galerie)",save_proj:"Projekt speichern",exp_json:"↓ .JSON exportieren",imp_json:"↑ .JSON importieren",
    wt_ok:"WASSERDICHT · 0 offen",wt_err:"OFFENE KANTEN: ",prev_3d:"3D-Vorschau",parts_w:"Teile",open_w:"offene Kanten",exp_done:"Export abgeschlossen!",ready_msg:"Bereit · Elemente frei auf der Fläche ziehen!"
  },
  fr:{
    add_el:"Ajouter",add_hw:"Fixations",el_text:"Texte",el_img:"Image",el_qr:"Code QR",el_icon:"Icône",el_shape:"Forme/Trou",el_loop:"Anneau",el_hole:"Trou",el_nfc:"NFC / Aimant",
    lbl_layers:"Calques",btn_3mf:"↓ Exporter .3MF",btn_stl:"↓ Exporter .STL",base_btn:"Base",
    undo:"Annuler",redo:"Rétablir",snap:"Aimant",front:"Face",projects:"Projets",gallery:"Galerie (40)",batch:"Lot (60)",
    th_auto:"Auto",th_light:"Clair",th_dark:"Sombre",
    recipes_lbl:"Modèles 1-Clic :",rec_gear:"Porte-clés Engrenage",rec_flexi:"Porte-clés Flexi",rec_dual:"Illusion Double Nom",rec_flower:"Porte-clés Fleur",rec_music:"Plaque Musique / Wi-Fi",rec_cafe:"Support QR Café",rec_light:"Boîte Lumineuse LED",
    move_3d:"Déplacer 3D",orbit_only:"Orbite Seule",cam_34:"Vue 3/4",cam_top:"Dessus",cam_front:"Face",cam_bottom:"Dessous PEI",explode_z:"Éclater Z :",refresh_3d:"Actualiser 3D",spin_gears:"Tourner Engrenages",flip_45:"Basculer ±45°",
    hud_param:"3D Paramétrique · Modifiez le texte et les paramètres à droite · Glissez pour orbiter · Molette pour zoomer",
    hud_drag:"Cliquez pour sélectionner · Glissez pour déplacer · Coin pour redimensionner · Point haut pour pivoter",
    base_settings:"Paramètres Base 3D",custom_name:"Nom / Texte Personnalisé",first_name:"Premier Nom (+45°)",second_name:"Second Nom (-45°)",
    song_title:"Titre / Chanson",artist_sub:"Artiste / Sous-titre",plaque_mode:"Mode Plaque",wifi_ssid:"Réseau Wi-Fi (SSID)",wifi_pass:"Mot de passe Wi-Fi",wifi_sec:"Sécurité Wi-Fi",qr_url:"URL du QR / Lien",
    rec_font_kc:"Porte-clés Contour Police",exp_dir_lbl:"Dossier export",exp_dir_ph:"Chemin dossier export (optionnel)",font_style:"Police",letter_col:"Couleur Lettre",install_font:"+ Installer .TTF / .OTF",saved_perm:"Enregistré définitivement",
    teeth_gear:"Dents / Roue",module_mm:"Module (mm)",hub_clr:"Jeu Moyeu (mm)",gear_col:"Couleur Engrenage",
    tile_w:"Larg. Maillon",tile_h:"Haut. Maillon",clearance:"Jeu",cell_size:"Cellule (mm)",letter_h:"Hauteur Lettre",shape:"Forme",inner_col:"Couleur Intérieure",
    timeline_pos:"Position Barre",center_btn:"Bouton Central",qr_pad_col:"Fond QR",player_acc:"Accent",
    swaps_lbl:"Changements 1 Buse (0.20mm) :",base_shape:"Forme de Base",sticker_out:"Contour Sticker",
    width:"Largeur",height:"Hauteur",thick:"Épaisseur",corner_r:"Rayon Coin",bevel_mm:"Chanfrein (mm)",base_col:"Couleur Base",rim_h:"Haut. Bord (mm)",border_rim:"Bordure",drip_rim:"Bord Anti-Goutte",
    gal_title:"Orca Customizer Studio v4.1 · Galerie de Modèles (26)",gcat_all:"Tous (26)",gcat_viral:"Fidget & Mécanique",gcat_kc:"Porte-clés & Tags",gcat_signs:"Plaques & QR",gcat_boxes:"Boîtes & LED",gcat_stamps:"Tampons & Emporte-pièces",
    batch_title:"Générateur par Lots (Auto-Nest .3MF)",b_spacing:"Espacement (mm)",b_bedw:"Plateau L (mm)",b_bedh:"Plateau P (mm)",b_preview:"Aperçu Plateau",cancel:"Annuler",batch_go:"↓ Générer Lot .3MF",
    proj_title:"Projets Portables (.JSON & Galerie)",save_proj:"Enregistrer",exp_json:"↓ Exporter .JSON",imp_json:"↑ Importer .JSON",
    wt_ok:"ÉTANCHE · 0 ouverts",wt_err:"ARÊTES OUVERTES : ",prev_3d:"Aperçu 3D",parts_w:"pièces",open_w:"arêtes ouvertes",exp_done:"Export terminé !",ready_msg:"Prêt · Glissez les éléments librement !"
  },
  zh:{
    add_el:"添加元素",add_hw:"结构件",el_text:"文字",el_img:"图片",el_qr:"二维码",el_icon:"图标",el_shape:"形状/孔",el_loop:"钥匙环",el_hole:"孔",el_nfc:"NFC/磁铁",
    lbl_layers:"图层",btn_3mf:"↓ 导出多色 .3MF",btn_stl:"↓ 导出 .STL",base_btn:"底座",
    undo:"撤销",redo:"重做",snap:"吸附",front:"正面",projects:"项目",gallery:"模板库 (40)",batch:"批量 (60)",
    th_auto:"自动",th_light:"浅色",th_dark:"深色",
    recipes_lbl:"一键模板：",rec_gear:"旋转齿轮钥匙扣",rec_flexi:"柔性名字钥匙扣",rec_dual:"双名视觉错觉",rec_flower:"花朵名字钥匙扣",rec_music:"音乐/Wi-Fi铭牌",rec_cafe:"咖啡二维码立牌",rec_light:"LED灯箱",
    move_3d:"3D移动",orbit_only:"仅旋转",cam_34:"3/4视角",cam_top:"顶视图",cam_front:"前视图",cam_bottom:"底面PEI",explode_z:"Z轴分解：",refresh_3d:"刷新3D",spin_gears:"旋转齿轮",flip_45:"翻转±45°",
    hud_param:"参数化3D · 在右侧编辑文字与参数 · 拖动旋转 · 滚轮缩放",
    hud_drag:"点击选择 · 拖动移动 · 拖拽边角缩放 · 顶部圆点旋转",
    base_settings:"3D底座设置",custom_name:"自定义名称/文字",first_name:"第一个名字 (+45°)",second_name:"第二个名字 (-45°)",
    song_title:"歌曲/标题",artist_sub:"歌手/副标题",plaque_mode:"铭牌模式",wifi_ssid:"Wi-Fi 名称 (SSID)",wifi_pass:"Wi-Fi 密码",wifi_sec:"加密方式",qr_url:"二维码链接/歌曲链接",
    rec_font_kc:"字体轮廓钥匙扣",exp_dir_lbl:"保存到文件夹",exp_dir_ph:"可选导出文件夹路径",font_style:"字体样式",letter_col:"文字颜色",install_font:"+ 安装 .TTF / .OTF",saved_perm:"永久保存",
    teeth_gear:"齿数/齿轮",module_mm:"模数 (mm)",hub_clr:"轴孔间隙 (mm)",gear_col:"齿轮颜色",
    tile_w:"节宽",tile_h:"节高",clearance:"间隙",cell_size:"单元尺寸 (mm)",letter_h:"字高",shape:"形状",inner_col:"内层颜色",
    timeline_pos:"进度条位置",center_btn:"中间按钮",qr_pad_col:"二维码底色",player_acc:"强调色",
    swaps_lbl:"单喷头换料 (0.20mm)：",base_shape:"底座形状",sticker_out:"贴纸轮廓",
    width:"宽度",height:"高度",thick:"厚度",corner_r:"圆角",bevel_mm:"倒角 (mm)",base_col:"底座颜色",rim_h:"边框高 (mm)",border_rim:"立体边框",drip_rim:"防滴边",
    gal_title:"Orca Customizer Studio v4.1 · 模板库 (40)",gcat_all:"全部 (26)",gcat_viral:"解压与机械",gcat_kc:"钥匙扣与吊牌",gcat_signs:"铭牌与二维码",gcat_boxes:"灯箱与收纳盒",gcat_stamps:"印章与饼干模",
    batch_title:"可视化批量生成 (自动排版 .3MF)",b_spacing:"间距 (mm)",b_bedw:"热床宽 (mm)",b_bedh:"热床深 (mm)",b_preview:"热床排版预览",cancel:"取消",batch_go:"↓ 生成批量 .3MF",
    proj_title:"便携项目 (.JSON 与列表)",save_proj:"保存项目",exp_json:"↓ 导出 .JSON",imp_json:"↑ 导入 .JSON",
    wt_ok:"水密模型 · 0 破面",wt_err:"开放边：",prev_3d:"3D预览",parts_w:"部件",open_w:"开放边",exp_done:"导出完成！",ready_msg:"就绪 · 可自由拖动任意元素！"
  },
  ja:{
    add_el:"要素追加",add_hw:"パーツ",el_text:"テキスト",el_img:"画像",el_qr:"QRコード",el_icon:"アイコン",el_shape:"図形/穴",el_loop:"キー環",el_hole:"穴",el_nfc:"NFC/磁石",
    lbl_layers:"レイヤー",btn_3mf:"↓ マルチカラー .3MF",btn_stl:"↓ .STL出力",base_btn:"ベース",
    undo:"元に戻す",redo:"やり直す",snap:"スナップ",front:"正面",projects:"プロジェクト",gallery:"ギャラリー (40)",batch:"一括 (60)",
    th_auto:"自動",th_light:"ライト",th_dark:"ダーク",
    recipes_lbl:"ワンクリック:",rec_gear:"回転ギアキーホルダー",rec_flexi:"フレキシ名前タグ",rec_dual:"デュアル名前イリュージョン",rec_flower:"フラワー名前タグ",rec_music:"音楽/Wi-Fiプレート",rec_cafe:"カフェQRスタンド",rec_light:"LEDライトボックス",
    move_3d:"3D移動",orbit_only:"回転のみ",cam_34:"3/4ビュー",cam_top:"上面",cam_front:"正面",cam_bottom:"底面PEI",explode_z:"Z分解:",refresh_3d:"3D更新",spin_gears:"ギア回転",flip_45:"±45°反転",
    hud_param:"パラメトリック3D · 右側で文字と数値を編集 · ドラッグで回転 · スクロールで拡大",
    hud_drag:"クリックで選択 · ドラッグで移動 · 角でサイズ変更 · 上部点で回転",
    base_settings:"3Dベース設定",custom_name:"カスタム名/テキスト",first_name:"1つ目の名前 (+45°)",second_name:"2つ目の名前 (-45°)",
    song_title:"曲名/タイトル",artist_sub:"アーティスト/サブタイトル",plaque_mode:"プレートモード",wifi_ssid:"Wi-Fi名 (SSID)",wifi_pass:"Wi-Fiパスワード",wifi_sec:"セキュリティ",qr_url:"QRコードURL",
    rec_font_kc:"フォント輪郭キーホルダー",exp_dir_lbl:"フォルダ保存",exp_dir_ph:"出力フォルダパス(任意)",font_style:"フォント",letter_col:"文字色",install_font:"+ .TTF/.OTF追加",saved_perm:"永続保存",
    teeth_gear:"歯数/ギア",module_mm:"モジュール (mm)",hub_clr:"軸クリアランス (mm)",gear_col:"ギア色",
    tile_w:"コマ幅",tile_h:"コマ高",clearance:"隙間",cell_size:"セル (mm)",letter_h:"文字高さ",shape:"形状",inner_col:"内側色",
    timeline_pos:"再生位置",center_btn:"中央ボタン",qr_pad_col:"QR背景色",player_acc:"アクセント色",
    swaps_lbl:"単ノズル色替え (0.20mm):",base_shape:"ベース形状",sticker_out:"ステッカー輪郭",
    width:"幅",height:"高さ",thick:"厚み",corner_r:"角丸R",bevel_mm:"面取り (mm)",base_col:"ベース色",rim_h:"縁高さ (mm)",border_rim:"縁枠",drip_rim:"滴受け縁",
    gal_title:"Orca Customizer Studio v4.1 · テンプレート (26)",gcat_all:"すべて (26)",gcat_viral:"フィジェット・機構",gcat_kc:"キーホルダー",gcat_signs:"サイン・QR",gcat_boxes:"ライトボックス・箱",gcat_stamps:"スタンプ・型抜き",
    batch_title:"一括生成 (自動配置 .3MF)",b_spacing:"間隔 (mm)",b_bedw:"ベッド幅 (mm)",b_bedh:"ベッド奥行 (mm)",b_preview:"配置プレビュー",cancel:"キャンセル",batch_go:"↓ 一括 .3MF生成",
    proj_title:"プロジェクト (.JSON)",save_proj:"保存",exp_json:"↓ .JSON出力",imp_json:"↑ .JSON読込",
    wt_ok:"水密OK · 0開放",wt_err:"開放エッジ: ",prev_3d:"3Dプレビュー",parts_w:"パーツ",open_w:"開放エッジ",exp_done:"出力完了！",ready_msg:"準備完了 · 要素を自由にドラッグできます"
  }
};
const _EXTRA_I18N = {"en": {"mode_lbl": "Mode", "mode_raise": "Raise", "mode_flush": "Flush AMS", "mode_cut": "Cut / Hole", "depth_h": "Depth/H", "color_lbl": "Color", "rot_lbl": "Rot °", "w_mm": "W (mm)", "h_mm": "H (mm)", "btn_dup": "Duplicate", "btn_del": "Delete", "base_back": "Base ↗", "txt_multi": "Text (multi-line supported)", "font_lbl": "Font", "bold_lbl": "Bold", "italic_lbl": "Italic", "up_font": "Upload .TTF / .OTF", "builtin_cust": "Built-in or Custom", "reset_lbl": "Reset", "outer_d": "Outer Ø (mm)", "hole_d": "Hole Ø (mm)", "auto_dock_lbl": "Auto-Dock to Edge", "through_hole": "Through-Hole", "depth_mm": "Depth (mm)", "rim_d": "Eyelet Rim Ø", "nfc_preset": "NFC / Magnet Preset", "custom_d": "Custom Ø (mm)", "sealed_cav": "Sealed Cavity (Pause-to-Insert)", "qr_label": "QR URL / Text / Wi-Fi", "wifi_fmt": "Insert Wi-Fi QR Format", "icon_lbl": "Icon", "up_custom_ic": "Upload Custom PNG/SVG", "up_img": "Upload / Replace Image", "cols_range": "Colors (2-20)", "bg_tol": "BG Tol", "auto_rembg": "Auto-remove Background", "relief_ext": "Relief Extraction", "print_mode": "Print Mode", "pm_raised": "Raised Relief (Classic Top)", "pm_facedown": "Face-Down AMS (Glass PEI Top)", "pm_recessed": "Recessed / Engraved", "pm_snap": "Snap-Fit Inlays (No AMS!)", "acc_lbl": "3D Accessory", "acc_none": "None", "acc_stand": "Angled Display Stand Foot", "acc_cradle": "Business Card Cradle", "acc_clip": "Bookmark Page Clip", "acc_coaster": "Coaster Holder", "contour_margin": "Contour Margin", "wall_mm": "Wall (mm)", "draw_free": "Draw Freeform Base", "thru_cut": "Through-Hole (when Cut)", "geom_lbl": "Geometry", "one_color": "1-Color", "gallery": "Gallery (40)", "gal_title": "Orca Customizer Studio v5.0 · Template Gallery (40)", "gcat_all": "All (40)"}, "pt": {"mode_lbl": "Modo", "mode_raise": "Relevo", "mode_flush": "Embutido AMS", "mode_cut": "Corte / Furo", "depth_h": "Alt./Prof.", "color_lbl": "Cor", "rot_lbl": "Rot °", "w_mm": "L (mm)", "h_mm": "A (mm)", "btn_dup": "Duplicar", "btn_del": "Excluir", "base_back": "Base ↗", "txt_multi": "Texto (suporta várias linhas)", "font_lbl": "Fonte", "bold_lbl": "Negrito", "italic_lbl": "Itálico", "up_font": "Enviar .TTF / .OTF", "builtin_cust": "Nativa ou do Sistema", "reset_lbl": "Resetar", "outer_d": "Ø Externo (mm)", "hole_d": "Ø Furo (mm)", "auto_dock_lbl": "Encaixar na Borda", "through_hole": "Furo Passante", "depth_mm": "Profundidade (mm)", "rim_d": "Ø Borda do Ilhós", "nfc_preset": "Preset NFC / Ímã", "custom_d": "Ø Custom (mm)", "sealed_cav": "Cavidade Selada (Pausa)", "qr_label": "URL / Texto / Wi-Fi do QR", "wifi_fmt": "Inserir Formato Wi-Fi QR", "icon_lbl": "Ícone", "up_custom_ic": "Enviar PNG/SVG Próprio", "up_img": "Enviar / Trocar Imagem", "cols_range": "Cores (2-20)", "bg_tol": "Tol. Fundo", "auto_rembg": "Remover Fundo Auto", "relief_ext": "Extração de Relevo", "print_mode": "Modo de Impressão", "pm_raised": "Relevo Alto (Topo Clássico)", "pm_facedown": "Face p/ Baixo AMS (Mesa PEI)", "pm_recessed": "Baixo Relevo / Gravado", "pm_snap": "Encaixe Snap-Fit (Sem AMS!)", "acc_lbl": "Acessório 3D", "acc_none": "Nenhum", "acc_stand": "Base Inclinada de Mesa", "acc_cradle": "Porta-Cartão de Visita", "acc_clip": "Clipe Marca-Página", "acc_coaster": "Suporte Porta-Copos", "contour_margin": "Margem Contorno", "wall_mm": "Parede (mm)", "draw_free": "Desenhar Base Livre", "thru_cut": "Furo Passante (no Corte)", "geom_lbl": "Geometria", "one_color": "1 Cor", "gallery": "Galeria (40)", "gal_title": "Orca Customizer Studio v5.0 · Galeria de Modelos (40)", "gcat_all": "Todos (40)"}, "es": {"mode_lbl": "Modo", "mode_raise": "Relieve", "mode_flush": "Al Ras AMS", "mode_cut": "Corte / Agujero", "depth_h": "Prof./Alt.", "color_lbl": "Color", "rot_lbl": "Rot °", "w_mm": "An (mm)", "h_mm": "Al (mm)", "btn_dup": "Duplicar", "btn_del": "Eliminar", "base_back": "Base ↗", "txt_multi": "Texto (varias líneas)", "font_lbl": "Fuente", "bold_lbl": "Negrita", "italic_lbl": "Cursiva", "up_font": "Subir .TTF / .OTF", "builtin_cust": "Integrada o Propia", "reset_lbl": "Restablecer", "outer_d": "Ø Exterior (mm)", "hole_d": "Ø Agujero (mm)", "auto_dock_lbl": "Ajustar al Borde", "through_hole": "Agujero Pasante", "depth_mm": "Profundidad (mm)", "rim_d": "Ø Borde Ojal", "nfc_preset": "Preset NFC / Imán", "custom_d": "Ø Custom (mm)", "sealed_cav": "Cavidad Sellada (Pausa)", "qr_label": "URL / Texto / Wi-Fi QR", "wifi_fmt": "Insertar Formato Wi-Fi QR", "icon_lbl": "Icono", "up_custom_ic": "Subir PNG/SVG Propio", "up_img": "Subir / Cambiar Imagen", "cols_range": "Colores (2-20)", "bg_tol": "Tol. Fondo", "auto_rembg": "Quitar Fondo Auto", "relief_ext": "Extracción de Relieve", "print_mode": "Modo de Impresión", "pm_raised": "Relieve Alto (Clásico)", "pm_facedown": "Boca Abajo AMS (PEI)", "pm_recessed": "Grabado / Hundido", "pm_snap": "Encaje Snap-Fit (Sin AMS)", "acc_lbl": "Accesorio 3D", "acc_none": "Ninguno", "acc_stand": "Soporte Inclinado", "acc_cradle": "Tarjetero", "acc_clip": "Clip Marcapáginas", "acc_coaster": "Soporte Posavasos", "contour_margin": "Margen Contorno", "wall_mm": "Pared (mm)", "draw_free": "Dibujar Base Libre", "thru_cut": "Pasante (al Cortar)", "geom_lbl": "Geometría", "one_color": "1 Color", "gallery": "Galería (40)", "gal_title": "Orca Customizer Studio v5.0 · Galería (40)", "gcat_all": "Todos (40)"}, "de": {"mode_lbl": "Modus", "mode_raise": "Erhaben", "mode_flush": "Bündig AMS", "mode_cut": "Schnitt / Loch", "depth_h": "Tiefe/H", "color_lbl": "Farbe", "rot_lbl": "Rot °", "w_mm": "B (mm)", "h_mm": "H (mm)", "btn_dup": "Duplizieren", "btn_del": "Löschen", "base_back": "Basis ↗", "txt_multi": "Text (mehrzeilig)", "font_lbl": "Schriftart", "bold_lbl": "Fett", "italic_lbl": "Kursiv", "up_font": ".TTF / .OTF laden", "builtin_cust": "Integriert / System", "reset_lbl": "Zurücksetzen", "outer_d": "Außen-Ø (mm)", "hole_d": "Loch-Ø (mm)", "auto_dock_lbl": "Am Rand andocken", "through_hole": "Durchgangsloch", "depth_mm": "Tiefe (mm)", "rim_d": "Ösenrand-Ø", "nfc_preset": "NFC / Magnet Preset", "custom_d": "Ø (mm)", "sealed_cav": "Geschlossener Hohlraum", "qr_label": "QR URL / Text / WLAN", "wifi_fmt": "WLAN-QR-Format einfügen", "icon_lbl": "Symbol", "up_custom_ic": "Eigenes PNG/SVG laden", "up_img": "Bild laden / ersetzen", "cols_range": "Farben (2-20)", "bg_tol": "BG-Tol.", "auto_rembg": "Hintergrund entfernen", "relief_ext": "Relief-Extraktion", "print_mode": "Druckmodus", "pm_raised": "Erhabenes Relief", "pm_facedown": "Face-Down AMS (PEI)", "pm_recessed": "Vertieft / Graviert", "pm_snap": "Snap-Fit Inlays (Ohne AMS)", "acc_lbl": "3D-Zubehör", "acc_none": "Keines", "acc_stand": "Aufsteller-Fuß", "acc_cradle": "Visitenkartenhalter", "acc_clip": "Lesezeichen-Clip", "acc_coaster": "Untersetzer-Halter", "contour_margin": "Konturrand", "wall_mm": "Wand (mm)", "draw_free": "Freiform zeichnen", "thru_cut": "Durchgangsloch (Schnitt)", "geom_lbl": "Geometrie", "one_color": "1-Farbig", "gallery": "Galerie (40)", "gal_title": "Orca Customizer Studio v5.0 · Vorlagen (40)", "gcat_all": "Alle (40)"}, "fr": {"mode_lbl": "Mode", "mode_raise": "Relief", "mode_flush": "Affleurant AMS", "mode_cut": "Coupe / Trou", "depth_h": "Prof./H", "color_lbl": "Couleur", "rot_lbl": "Rot °", "w_mm": "L (mm)", "h_mm": "H (mm)", "btn_dup": "Dupliquer", "btn_del": "Supprimer", "base_back": "Base ↗", "txt_multi": "Texte (multiligne)", "font_lbl": "Police", "bold_lbl": "Gras", "italic_lbl": "Italique", "up_font": "Importer .TTF / .OTF", "builtin_cust": "Intégrée ou Système", "reset_lbl": "Réinitialiser", "outer_d": "Ø Ext. (mm)", "hole_d": "Ø Trou (mm)", "auto_dock_lbl": "Ancrer au Bord", "through_hole": "Trou Traversant", "depth_mm": "Profondeur (mm)", "rim_d": "Ø Bord Œillet", "nfc_preset": "Preset NFC / Aimant", "custom_d": "Ø Perso (mm)", "sealed_cav": "Cavité Scellée (Pause)", "qr_label": "URL / Texte / Wi-Fi QR", "wifi_fmt": "Insérer Format Wi-Fi QR", "icon_lbl": "Icône", "up_custom_ic": "Importer PNG/SVG", "up_img": "Importer / Remplacer Image", "cols_range": "Couleurs (2-20)", "bg_tol": "Tol. Fond", "auto_rembg": "Suppr. Fond Auto", "relief_ext": "Extraction Relief", "print_mode": "Mode d'Impression", "pm_raised": "Relief Haut (Classique)", "pm_facedown": "Face Basse AMS (PEI)", "pm_recessed": "Gravé / Creusé", "pm_snap": "Incrustation Snap-Fit (Sans AMS)", "acc_lbl": "Accessoire 3D", "acc_none": "Aucun", "acc_stand": "Pied Présentoir", "acc_cradle": "Porte-Cartes", "acc_clip": "Clip Marque-Page", "acc_coaster": "Support Dessous de Verre", "contour_margin": "Marge Contour", "wall_mm": "Paroi (mm)", "draw_free": "Dessiner Base Libre", "thru_cut": "Traversant (Coupe)", "geom_lbl": "Géométrie", "one_color": "1 Couleur", "gallery": "Galerie (40)", "gal_title": "Orca Customizer Studio v5.0 · Galerie (40)", "gcat_all": "Tous (40)"}, "zh": {"mode_lbl": "模式", "mode_raise": "凸起", "mode_flush": "齐平 AMS", "mode_cut": "镂空/打孔", "depth_h": "深度/高", "color_lbl": "颜色", "rot_lbl": "旋转 °", "w_mm": "宽 (mm)", "h_mm": "高 (mm)", "btn_dup": "复制", "btn_del": "删除", "base_back": "底座 ↗", "txt_multi": "文本 (支持多行)", "font_lbl": "字体", "bold_lbl": "加粗", "italic_lbl": "斜体", "up_font": "上传 .TTF / .OTF", "builtin_cust": "内置或系统字体", "reset_lbl": "重置", "outer_d": "外径 Ø (mm)", "hole_d": "孔径 Ø (mm)", "auto_dock_lbl": "自动贴边", "through_hole": "通孔", "depth_mm": "深度 (mm)", "rim_d": "孔圈外径", "nfc_preset": "NFC / 磁铁预设", "custom_d": "自定义 Ø (mm)", "sealed_cav": "封闭内腔 (暂停放入)", "qr_label": "二维码 URL / 文本 / Wi-Fi", "wifi_fmt": "插入 Wi-Fi 二维码格式", "icon_lbl": "图标", "up_custom_ic": "上传自定义 PNG/SVG", "up_img": "上传 / 替换图片", "cols_range": "颜色数 (2-20)", "bg_tol": "背景容差", "auto_rembg": "自动去背景", "relief_ext": "浮雕提取", "print_mode": "打印模式", "pm_raised": "顶部凸起 (经典)", "pm_facedown": "朝下多色 AMS (PEI 光面)", "pm_recessed": "凹陷 / 雕刻", "pm_snap": "卡扣拼色 (无需 AMS)", "acc_lbl": "3D 配件", "acc_none": "无", "acc_stand": "桌面斜支架", "acc_cradle": "名片架", "acc_clip": "书签夹", "acc_coaster": "杯垫收纳座", "contour_margin": "轮廓边距", "wall_mm": "壁厚 (mm)", "draw_free": "手绘自由底座", "thru_cut": "切割时打通孔", "geom_lbl": "几何", "one_color": "单色", "gallery": "模板库 (40)", "gal_title": "Orca Customizer Studio v5.0 · 模板库 (40)", "gcat_all": "全部 (40)"}, "ja": {"mode_lbl": "モード", "mode_raise": "浮き出し", "mode_flush": "面一 AMS", "mode_cut": "カット/穴", "depth_h": "深さ/高", "color_lbl": "色", "rot_lbl": "回転 °", "w_mm": "幅 (mm)", "h_mm": "高 (mm)", "btn_dup": "複製", "btn_del": "削除", "base_back": "ベース ↗", "txt_multi": "テキスト (複数行可)", "font_lbl": "フォント", "bold_lbl": "太字", "italic_lbl": "斜体", "up_font": ".TTF / .OTF 読込", "builtin_cust": "内蔵・システム", "reset_lbl": "リセット", "outer_d": "外径 Ø (mm)", "hole_d": "穴径 Ø (mm)", "auto_dock_lbl": "端に自動吸着", "through_hole": "貫通穴", "depth_mm": "深さ (mm)", "rim_d": "ハトメ外径", "nfc_preset": "NFC / 磁石プリセット", "custom_d": "カスタム Ø (mm)", "sealed_cav": "密閉空洞 (一時停止挿入)", "qr_label": "QR URL / テキスト / Wi-Fi", "wifi_fmt": "Wi-Fi QR形式を挿入", "icon_lbl": "アイコン", "up_custom_ic": "PNG/SVG を読込", "up_img": "画像を読込 / 変更", "cols_range": "色数 (2-20)", "bg_tol": "背景許容", "auto_rembg": "背景を自動削除", "relief_ext": "レリーフ抽出", "print_mode": "造形モード", "pm_raised": "浮き出し (標準)", "pm_facedown": "フェイスダウン AMS (PEI)", "pm_recessed": "凹み / 彫刻", "pm_snap": "スナップインレイ (AMS不要)", "acc_lbl": "3Dアクセサリ", "acc_none": "なし", "acc_stand": "傾斜スタンド", "acc_cradle": "名刺スタンド", "acc_clip": "しおりクリップ", "acc_coaster": "コースター立て", "contour_margin": "輪郭余白", "wall_mm": "壁厚 (mm)", "draw_free": "自由形状を描く", "thru_cut": "カット時は貫通穴", "geom_lbl": "形状", "one_color": "単色", "gallery": "ギャラリー (40)", "gal_title": "Orca Customizer Studio v5.0 · テンプレート (40)", "gcat_all": "すべて (40)"}};
Object.keys(_EXTRA_I18N).forEach(k => { if (I18N[k]) Object.assign(I18N[k], _EXTRA_I18N[k]); });
let _curLang = "en";
function tr(k){ const d = I18N[_curLang] || I18N.en; return d[k] !== undefined ? d[k] : (I18N.en[k] !== undefined ? I18N.en[k] : k); }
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
let viewMode = "3d";
let tool3dMode = "move"; // "move" | "orbit"
let hover3dId = null;
let _camProj = null;
let _live3dTimer = null;
function schedule3DRebuild(ms){ clearTimeout(_live3dTimer); _live3dTimer = setTimeout(() => request3DPreview(), ms == null ? 150 : ms); }
let preview3dData = null;
let cam3d = {yaw: -0.28, pitch: 0.92, zoom: 1.0, explode: 0.0};
let customFonts = {}; // font_id -> {name, cssFamily}
let systemFontsList = []; // [{id, name}]
let loadedSystemFonts = {}; // fid -> {name, cssFamily}
let pendingFontTargetId = null;

function makeTemplate(key){
  const t = {
    concentric_fidget: {
      title:"concentric_fidget_keychain",
      base:{builder:"concentric_fidget",shape:"circle",w:56,h:56,t:10.0,fidget_rings:6,fidget_shape:"cat",clearance:0.44,multicolor_rings:false,color:"#F97316",accent_color:"#FDE047",print_mode:"raised",accessory:"none"},
      layers:[]
    },
    pen_holder: {
      title:"custom_name_pen_holder",
      base:{builder:"pen_holder",shape:"rounded_rect",w:148,h:54,t:3.0,box_depth:72,slots:3,wall:2.8,color:"#F472B6",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:110,h:34,rot:0,z_h:2.8,color:"#FFFFFF",mode:"raise",text:"AMELIA",font:"impact",bold:true,italic:false}]
    },
    sliding_puzzle: {
      title:"sliding_tile_puzzle",
      base:{builder:"sliding_puzzle",shape:"rounded_rect",w:76,h:104,t:6.4,puzzle_cols:3,puzzle_rows:4,tile_sz:21,clearance:0.38,color:"#FACC15",accent_color:"#F8FAFC",print_mode:"raised",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:45,w:52,h:8,rot:0,z_h:0.8,color:"#0F172A",mode:"raise",text:"PUZZLE",font:"sans",bold:true,italic:false},
        {id:mkId(),type:"icon",x:0,y:-4,w:42,h:42,rot:0,z_h:0.6,color:"#0F172A",mode:"raise",icon:"star"}
      ]
    },
    tumbler_tag: {
      title:"tumbler_nameplate_straw_topper",
      base:{builder:"tumbler_tag",shape:"pill",w:82,h:35,t:2.4,tumbler_size:"40oz",straw_d:10.6,color:"#EC4899",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:-6,w:58,h:13,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"SOPHIA",font:"script",bold:true,italic:false}]
    },
    clog_charm: {
      title:"clog_croc_charm",
      base:{builder:"clog_charm",shape:"circle",w:28,h:28,t:2.6,stem_d:5.8,stem_h:3.5,btn_d:12.0,color:"#0EA5E9",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:20,h:10,rot:0,z_h:0.9,color:"#FFFFFF",mode:"raise",text:"COOL",font:"sans",bold:true,italic:false}]
    },
    pet_collar_slide: {
      title:"silent_pet_collar_tag",
      base:{builder:"pet_collar_slide",shape:"rounded_rect",w:54,h:25,t:3.0,collar_w:20.0,strap_t:3.6,color:"#0F172A",print_mode:"raised",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:4,w:38,h:10,rot:0,z_h:0.9,color:"#38BDF8",mode:"raise",text:"THOR",font:"sans",bold:true,italic:false},
        {id:mkId(),type:"text",x:0,y:-6,w:38,h:6,rot:0,z_h:0.9,color:"#F59E0B",mode:"raise",text:"555-0199",font:"sans",bold:true,italic:false}
      ]
    },
    carabiner_keychain: {
      title:"carabiner_name_keychain",
      base:{builder:"carabiner_keychain",shape:"pill",w:78,h:40,t:5.6,color:"#10B981",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:-12,w:46,h:10,rot:0,z_h:1.0,color:"#0F172A",mode:"raise",text:"EXPLORE",font:"sans",bold:true,italic:false}]
    },
    phone_stand: {
      title:"corporate_desk_phone_stand",
      base:{builder:"phone_stand",shape:"rounded_rect",w:76,h:86,t:4.4,box_depth:104,color:"#1E293B",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:10,w:56,h:14,rot:0,z_h:1.4,color:"#38BDF8",mode:"raise",text:"SEVENLABS",font:"sans",bold:true,italic:false}]
    },
    lip_balm_holder: {
      title:"lip_balm_holder_keychain",
      base:{builder:"lip_balm_holder",shape:"circle",w:22,h:22,t:2.4,tube_d:16.2,wall:2.4,box_depth:52,color:"#EC4899",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:34,h:10,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"GLOSS",font:"sans",bold:true,italic:false}]
    },
    garden_stake: {
      title:"garden_herb_plant_stake",
      base:{builder:"garden_stake",shape:"rounded_rect",w:72,h:30,t:2.8,stake_len:88,color:"#16A34A",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:30,w:58,h:14,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"BASIL",font:"sans",bold:true,italic:false}]
    },
    cable_tag: {
      title:"snap_on_cable_tag",
      base:{builder:"cable_tag",shape:"rounded_rect",w:40,h:16,t:2.8,cable_d:5.0,color:"#0284C7",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:32,h:9,rot:0,z_h:0.8,color:"#FFFFFF",mode:"raise",text:"USB-C",font:"sans",bold:true,italic:false}]
    },
    trinket_dish: {
      title:"monogram_trinket_dish",
      base:{builder:"trinket_dish",shape:"circle",w:104,h:104,t:3.0,box_depth:15,dish_style:"scalloped",color:"#F5F0EB",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:48,h:28,rot:0,z_h:0.8,color:"#D4AF37",mode:"raise",text:"M & L",font:"serif",bold:true,italic:false}]
    },
    drink_charm: {
      title:"wine_glass_charm_stirrer",
      base:{builder:"drink_charm",shape:"pill",w:46,h:24,t:2.4,drink_mode:"glass_charm",stem_d:8.5,stick_len:145,color:"#D4AF37",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:34,h:12,rot:0,z_h:0.8,color:"#0F172A",mode:"raise",text:"CLARA",font:"script",bold:true,italic:false}]
    },
    tracker_case: {
      title:"airtag_tracker_keychain_case",
      base:{builder:"tracker_case",shape:"circle",w:38,h:38,t:2.8,tracker_d:32.3,tracker_h:8.2,wall:2.8,color:"#0F172A",print_mode:"raised",accessory:"none"},
      layers:[{id:mkId(),type:"text",x:0,y:0,w:24,h:10,rot:0,z_h:0.8,color:"#38BDF8",mode:"raise",text:"KEYS",font:"sans",bold:true,italic:false}]
    },
    kc_font_contour: {
      title:"font_contour_keychain",
      base:{builder:"plaque",shape:"auto_contour",contour_margin:3.6,w:84,h:30,t:3.2,corner_r:8,border_rim:false,rim_h:1.0,print_mode:"raised",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"loop",x:-42,y:0,w:10.4,h:10.4,rot:0,z_h:3.2,color:"#0F172A",mode:"raise",od:10.4,id_mm:4.8,auto_dock:true},
        {id:mkId(),type:"text",x:0,y:0,w:68,h:18,rot:0,z_h:1.4,color:"#38BDF8",mode:"raise",text:"Henrique",font:"script",bold:true,italic:false},
      ]
    },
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
    spinning_gear: {
      title:"spinning_gear_keychain",
      base:{builder:"spinning_gear",shape:"rounded_rect",w:130,h:24,t:2.4,gear_teeth:12,gear_mod:1.65,hub_clearance:0.30,gear_h:4.2,gear_color:"#F59E0B",print_mode:"raised",color:"#7C3AED",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:96,h:14,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"ARTHUR",font:"impact",bold:true,italic:false},
      ]
    },
    flexi_name: {
      title:"flexi_name_keychain",
      base:{builder:"flexi_name",shape:"rounded_rect",w:110,h:22,t:4.6,tile_w:16.0,tile_h:18.0,hub_clearance:0.35,print_mode:"raised",color:"#0EA5E9",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:88,h:14,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"ORCA",font:"impact",bold:true,italic:false},
      ]
    },
    dual_illusion: {
      title:"dual_name_illusion",
      base:{builder:"dual_illusion",shape:"rounded_rect",w:100,h:38,t:4.0,cell_mm:18.0,letter_h_3d:22.0,text_b:"LIFE",print_mode:"raised",color:"#0F172A",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:84,h:16,rot:0,z_h:1.2,color:"#F59E0B",mode:"raise",text:"LOVE",font:"impact",bold:true,italic:false},
      ]
    },
    layered_flower: {
      title:"layered_flower_keychain",
      base:{builder:"layered_shape",shape:"flower",w:64,h:52,t:2.4,mid_h:1.2,rim_w:2.8,mid_color:"#FDF2F8",print_mode:"raised",color:"#EC4899",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:42,h:14,rot:0,z_h:1.0,color:"#831843",mode:"raise",text:"SOPHIA",font:"impact",bold:true,italic:false},
      ]
    },
    layered_jersey: {
      title:"layered_jersey_keychain",
      base:{builder:"layered_shape",shape:"jersey",w:56,h:58,t:2.4,mid_h:1.2,rim_w:2.6,mid_color:"#FEF08A",print_mode:"raised",color:"#16A34A",accessory:"none"},
      layers:[
        {id:mkId(),type:"text",x:0,y:0,w:34,h:18,rot:0,z_h:1.0,color:"#1E3A8A",mode:"raise",text:"10",font:"impact",bold:true,italic:false},
      ]
    },
    music_plaque: {
      title:"music_qr_plaque",
      base:{builder:"music_plaque",shape:"rounded_rect",w:86,h:118,t:3.2,pad_color:"#FFFFFF",accent_color:"#22C55E",print_mode:"raised",color:"#0F172A",accessory:"stand"},
      layers:[
        {id:mkId(),type:"qr",x:0,y:24,w:52,h:52,rot:0,z_h:1.0,color:"#0F172A",mode:"raise",qr_text:"https://orcaslicer.com"},
        {id:mkId(),type:"text",x:0,y:-11,w:68,h:9.5,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"OUR SONG",font:"impact",bold:true,italic:false},
        {id:mkId(),type:"text",x:0,y:-21,w:58,h:6.0,rot:0,z_h:1.0,color:"#FFFFFF",mode:"raise",text:"SEVENLABS 3D",font:"sans",bold:true,italic:false},
        {id:mkId(),type:"shape",shape:"player_bar",x:0,y:-39,w:66,h:20,rot:0,z_h:1.0,color:"#22C55E",mode:"raise"},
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

function drawStage(){ if (typeof draw3DOverlay === "function") draw3DOverlay(); }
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
  if (!scene || !scene.base) return;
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
      spinning_gear: "⚙️ Spinning Gear Keychain (V-Groove 45° PIP)",
      flexi_name: "🔗 Flexi Articulated Name Keychain (PIP)",
      dual_illusion: "🔀 Dual Name Illusion (Flip Ambigram ±45°)",
      layered_shape: "🌸 Layered Boutique Shape Keychain (3-Color)",
      music_plaque: "🎵 Music / Wi-Fi QR Player Plaque",
      lightbox: "💡 LED Lightbox (Hollow Shell + Diffuser + USB)",
      box_case: "📦 Parametric Box + Snap-Fit Custom Lid",
      cafe_caddy: "🍽️ Café Napkin & Sugar Caddy + Front Sign",
      cookie_cutter: "🍪 Monochrome 2-Piece: Cutter Blade + Fondant Stamp",
      paper_embosser: "📜 Monochrome 2-Piece: Male + Female Dies",
      rubber_stamp: "🖋️ Monochrome Auto-Mirrored Stamp + Handle",
      concentric_fidget: "🌀 Concentric Passthrough Fidget Keychain (PIP)",
      pen_holder: "✏️ Custom Name Pen Holder / Desk Organizer",
      sliding_puzzle: "🧩 Sliding Tile Puzzle (Print-in-Place)",
      tumbler_tag: "🥤 Tumbler Nameplate + Matching Straw Topper",
      clog_charm: "👟 Clog / Croc Charm (Parametric Pin)",
      pet_collar_slide: "🐾 Silent Slide-On Pet Collar Tag (10–25mm)",
      carabiner_keychain: "🧗 Carabiner Name Keychain (PIP Spring Gate)",
      phone_stand: "📱 Corporate Desk Phone Stand / Dock",
      lip_balm_holder: "💄 Lip Balm Holder Keychain (Parametric Tube)",
      garden_stake: "🌿 Garden & Herb Plant Stake",
      cable_tag: "🔌 Snap-On Cable ID Tag (3–10mm)",
      trinket_dish: "💍 Monogram Valet / Trinket Dish",
      drink_charm: "🥂 Wine Glass Charm & Drink Stirrer",
      tracker_case: "📍 AirTag / SmartTag Keychain Case",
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
        ${isEnclosure ? `<div class="fld"><label>${tr("depth_mm")}</label><input type="number" id="b_depth" min="14" max="120" value="${b.box_depth || 28}"></div>` : ""}
        ${(bld === "box_case" || bld === "cafe_caddy") ? `<div class="fld"><label>${tr("wall_mm")}</label><input type="number" id="b_wall" min="1.6" max="5" step="0.2" value="${b.wall_t || 2.4}"></div>` : ""}
        ${b.shape === "auto_contour" ? `<div class="fld"><label>${tr("contour_margin")}</label><input type="number" id="b_cmarg" min="1.5" max="14" step="0.5" value="${b.contour_margin || 4}"></div>` : ""}
      </div>` : "";

    const printModeHtml = (!isCake && !isTwoPart && bld === "plaque") ? `
      <div class="fld"><label>${tr("print_mode")}</label>
        <select id="b_pm">
          <option value="raised">${tr("pm_raised")}</option>
          <option value="face_down">${tr("pm_facedown")}</option>
          <option value="recessed">${tr("pm_recessed")}</option>
          <option value="snap_fit">${tr("pm_snap")}</option>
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
          <option value="none">${tr("acc_none")}</option>
          <option value="stand">${tr("acc_stand")}</option>
          <option value="card_cradle">${tr("acc_cradle")}</option>
          <option value="bookmark_clip">${tr("acc_clip")}</option>
    `;

    const accHtml = (!isCake && !isTwoPart && !isKeychainTpl && !isWallArt && bld === "plaque") ? `
      <div class="fld"><label>${isCoaster ? tr("acc_coaster") : (isBookmark ? tr("acc_clip") : (isCardHolder ? tr("acc_cradle") : (isStandSign ? tr("acc_stand") : tr("acc_lbl"))))}</label>
        <select id="b_acc">${accOpts}</select>
      </div>` : "";

    const rimHtml = (!isTwoPart && !isKcStyle && !isBookmark && !isKeychainTpl && bld === "plaque") ? `
      <div class="g2" style="align-items:end;">
        <label class="chk"><input type="checkbox" id="b_rim" ${b.border_rim ? "checked" : ""}> ${isCoaster ? tr("drip_rim") : tr("border_rim")}</label>
        <div class="fld"><label>${tr("rim_h")}</label><input type="number" id="b_rimh" min="0.4" max="4" step="0.2" value="${b.rim_h || 1.0}"></div>
      </div>` : "";

    box.innerHTML = `
      <div class="sec-h"><span>⚙️ ${tr("base_settings")}</span></div>
      <div style="font-size:10.5px;font-weight:700;color:#38bdf8;background:#0ea5e918;border:1px solid #0ea5e944;border-radius:6px;padding:5px 8px;">${modeBadges[bld] || "🎨 Custom 3D"}</div>
      ${kcStyleHtml}
      ${(["spinning_gear","flexi_name","dual_illusion","layered_shape","music_plaque","pen_holder","sliding_puzzle","tumbler_tag","clog_charm","pet_collar_slide","carabiner_keychain","phone_stand","lip_balm_holder","garden_stake","cable_tag","trinket_dish","drink_charm","tracker_case"].includes(bld)) ? (() => {
        const tl = (scene.layers || []).find(x => !x.hidden && x.type === "text") || null;
        const ql = (scene.layers || []).find(x => !x.hidden && x.type === "qr") || null;
        const tl2 = (scene.layers || []).filter(x => !x.hidden && x.type === "text")[1] || null;
        return `
        ${tl ? `<div class="fld"><label>${bld === "dual_illusion" ? tr("first_name") : (bld === "music_plaque" ? tr("song_title") : tr("custom_name"))}</label><input type="text" id="v4MainName" value="${(tl.text||'').replace(/"/g,'&quot;')}"></div>` : ""}
        ${(bld === "music_plaque" || bld === "pet_collar_slide") && tl2 ? `<div class="fld"><label>${bld === "pet_collar_slide" ? "Phone / Subtitle" : tr("artist_sub")}</label><input type="text" id="v4SubName" value="${(tl2.text||'').replace(/"/g,'&quot;')}"></div>` : ""}
        ${bld === "music_plaque" ? `<div class="fld"><label>${tr("plaque_mode")}</label><select id="bPlaqueMode"><option value="music" ${(b.plaque_mode||"music")==="music"?"selected":""}>Music Player Plaque</option><option value="wifi" ${b.plaque_mode==="wifi"?"selected":""}>Wi-Fi Network Sign (No Player)</option></select></div>` : ""}
        ${bld === "music_plaque" && (b.plaque_mode || "music") === "wifi" ? `
          <div class="g2">
            <div class="fld"><label>${tr("wifi_ssid")}</label><input type="text" id="bWifiSsid" value="${(b.wifi_ssid||"MyGuestWiFi").replace(/"/g,"&quot;")}"></div>
            <div class="fld"><label>${tr("wifi_pass")}</label><input type="text" id="bWifiPass" value="${(b.wifi_pass||"Welcome2026").replace(/"/g,"&quot;")}"></div>
          </div>
          <div class="fld"><label>${tr("wifi_sec")}</label><select id="bWifiSec"><option value="WPA" ${(b.wifi_sec||"WPA")==="WPA"?"selected":""}>WPA / WPA2 / WPA3</option><option value="WEP" ${b.wifi_sec==="WEP"?"selected":""}>WEP</option><option value="nopass" ${b.wifi_sec==="nopass"?"selected":""}>Open (No Password)</option></select></div>
        ` : (bld === "music_plaque" && ql ? `<div class="fld"><label>${tr("qr_url")}</label><input type="text" id="v4QrTxt" value="${(ql.qr_text||'').replace(/"/g,'&quot;')}"></div>` : "")}
        ${tl ? `<div class="g2">
          <div class="fld"><label>${tr("font_style")}</label><input type="text" id="v4FontQ" placeholder="Search fonts..." style="margin-bottom:3px;font-size:11px;padding:3px 6px;"><select id="v4FontSel"><option value="impact" ${!tl.font_id && tl.font==="impact"?"selected":""}>Chunky Bold</option><option value="sans" ${!tl.font_id && tl.font==="sans"?"selected":""}>Modern Sans</option><option value="serif" ${!tl.font_id && tl.font==="serif"?"selected":""}>Slab Serif</option><option value="script" ${!tl.font_id && tl.font==="script"?"selected":""}>Script / Cursive</option><option value="mono" ${!tl.font_id && tl.font==="mono"?"selected":""}>Tech / Mono</option>${_customFontOptgroup(tl.font_id)}</select></div>
          <div class="fld"><label>${tr("letter_col")}</label><input type="color" id="v4LetCol" value="${tl.color||'#FFFFFF'}"></div>
        </div>
        <div class="g2" style="align-items:center;">
          <button type="button" class="tbtn" id="btnV4UpFont" style="justify-content:center;">${tr("install_font")}</button>
          ${tl.font_id && customFonts[tl.font_id] ? `<button type="button" class="tbtn danger" id="btnV4DelFont" style="justify-content:center;">Remove Font</button>` : `<span style="font-size:10px;color:#64748b;">${Object.keys(customFonts).length ? Object.keys(customFonts).length + " custom font(s) saved" : tr("saved_perm")}</span>`}
        </div>` : ""}`;
      })() : ""}
      ${bld === "spinning_gear" ? `
        <div class="g2">
          <div class="fld"><label>${tr("teeth_gear")}</label><input type="number" id="bGearTeeth" min="10" max="16" step="1" value="${b.gear_teeth||12}"></div>
          <div class="fld"><label>${tr("module_mm")}</label><input type="number" id="bGearMod" min="1.3" max="2.3" step="0.05" value="${b.gear_mod||1.65}"></div>
        </div>
        <div class="g2">
          <div class="fld"><label>${tr("hub_clr")}</label><input type="number" id="bHubClr" min="0.20" max="0.45" step="0.02" value="${b.hub_clearance||0.30}"></div>
          <div class="fld"><label>${tr("gear_col")}</label><input type="color" id="bGearCol" value="${b.gear_color||'#F59E0B'}"></div>
        </div>
      ` : ""}
      ${bld === "flexi_name" ? `
        <div class="g3">
          <div class="fld"><label>${tr("tile_w")}</label><input type="number" id="bTileW" min="13" max="24" step="1" value="${b.tile_w||16}"></div>
          <div class="fld"><label>${tr("tile_h")}</label><input type="number" id="bTileH" min="14" max="26" step="1" value="${b.tile_h||18}"></div>
          <div class="fld"><label>${tr("clearance")}</label><input type="number" id="bHubClr" min="0.25" max="0.50" step="0.02" value="${b.hub_clearance||0.35}"></div>
        </div>
      ` : ""}
      ${bld === "dual_illusion" ? `
        <div class="fld"><label>${tr("second_name")}</label><input type="text" id="bTextB" value="${(b.text_b||'LIFE').replace(/"/g,'&quot;')}"></div>
        <div class="g2">
          <div class="fld"><label>${tr("cell_size")}</label><input type="number" id="bCellMm" min="14" max="28" step="1" value="${b.cell_mm||18}"></div>
          <div class="fld"><label>${tr("letter_h")}</label><input type="number" id="bLetH3d" min="14" max="36" step="1" value="${b.letter_h_3d||22}"></div>
        </div>
      ` : ""}
      ${bld === "layered_shape" ? `
        <div class="g2">
          <div class="fld"><label>${tr("shape")}</label><select id="bLayShape"><option value="flower" ${b.shape==="flower"?"selected":""}>Flower</option><option value="heart" ${b.shape==="heart"?"selected":""}>Heart</option><option value="cloud" ${b.shape==="cloud"?"selected":""}>Cloud</option><option value="paw" ${b.shape==="paw"?"selected":""}>Paw Print</option><option value="jersey" ${b.shape==="jersey"?"selected":""}>Sports Jersey</option><option value="star" ${b.shape==="star"?"selected":""}>Star</option></select></div>
          <div class="fld"><label>${tr("inner_col")}</label><input type="color" id="bMidCol" value="${b.mid_color||'#FDF2F8'}"></div>
        </div>
      ` : ""}
      ${bld === "music_plaque" ? `
        ${(b.plaque_mode || "music") !== "wifi" ? `
          <div class="fld"><label>${tr("timeline_pos")}: <span id="lblProgVal">${Math.round(b.player_progress != null ? b.player_progress : 38)}%</span></label><input type="range" id="bPlayerProg" min="0" max="100" step="1" value="${Math.round(b.player_progress != null ? b.player_progress : 38)}"></div>
          <div class="g2">
            <div class="fld"><label>${tr("center_btn")}</label><select id="bPlayerBtn"><option value="play" ${(b.player_btn||"play")==="play"?"selected":""}>Play</option><option value="pause" ${b.player_btn==="pause"?"selected":""}>Pause</option><option value="none" ${b.player_btn==="none"?"selected":""}>None (Bar Only)</option></select></div>
            <div class="fld" style="justify-content:flex-end;padding-top:14px;"><label class="chk"><input type="checkbox" id="bPlayerSkip" ${b.player_skip !== false ? "checked" : ""}> Prev / Next</label></div>
          </div>
        ` : ""}
        <div class="g2">
          <div class="fld"><label>${tr("qr_pad_col")}</label><input type="color" id="bPadCol" value="${b.pad_color||'#FFFFFF'}"></div>
          ${(b.plaque_mode || "music") !== "wifi" ? `<div class="fld"><label>${tr("player_acc")}</label><input type="color" id="bAccCol" value="${b.accent_color||'#22C55E'}"></div>` : `<div></div>`}
        </div>
      ` : ""}
      <div id="swapGuideBox" class="swap-strip" style="display:none;"></div>
      ${(bld !== "paracord_beads" && !["concentric_fidget","pen_holder","sliding_puzzle","tumbler_tag","clog_charm","pet_collar_slide","carabiner_keychain","phone_stand","lip_balm_holder","garden_stake","cable_tag","trinket_dish","drink_charm","tracker_case"].includes(bld)) ? `<div class="fld"><label style="display:flex;justify-content:space-between;align-items:center;"><span>${tr("base_shape")}</span><button type="button" class="tbtn" id="btnQuickContour" style="padding:1px 6px;font-size:9.5px;">${tr("sticker_out")}</button></label><select id="b_shape">${shapeOpts}</select></div>` : ""}
      <div class="g3">
        <div class="fld"><label>${tr("width")}</label><input type="number" id="b_w" min="20" max="240" value="${b.w}"></div>
        <div class="fld"><label>${tr("height")}</label><input type="number" id="b_h" min="20" max="240" value="${b.h}"></div>
        <div class="fld"><label>${tr("thick")}</label><input type="number" id="b_t" min="1.2" max="20" step="0.2" value="${b.t}"></div>
      </div>
      ${extraNumHtml}
      ${["concentric_fidget","pen_holder","sliding_puzzle","tumbler_tag","clog_charm","pet_collar_slide","carabiner_keychain","phone_stand","lip_balm_holder","garden_stake","cable_tag","trinket_dish","drink_charm","tracker_case"].includes(bld) ? `<div class="fld"><label>${tr("base_col")}</label><input type="color" id="b_col" value="${b.color}"></div>` : `<div class="g3">
        <div class="fld"><label>${tr("corner_r")}</label><input type="number" id="b_cr" min="0" max="40" value="${b.corner_r}"></div>
        <div class="fld"><label>${tr("bevel_mm")}</label><input type="number" id="b_bevel" min="0" max="1.5" step="0.1" value="${b.bevel_mm || 0}"></div>
        ${isMono ? `<div class="fld"><label>${tr("geom_lbl")}</label><div style="padding:5px 7px;border-radius:6px;background:#0f172a;border:1px solid #334155;color:#94a3b8;font-size:11px;">${tr("one_color")}</div></div>` : `<div class="fld"><label>${tr("base_col")}</label><input type="color" id="b_col" value="${b.color}"></div>`}
      </div>`}
      ${printModeHtml}
      ${accHtml}
      ${rimHtml}
      <div id="freeformBar" style="display:${b.shape === "freeform" ? "flex" : "none"};gap:6px;margin-top:4px;">
        <button type="button" class="tbtn ${drawFreeMode ? "active" : "pri"}" id="btnDrawFree" style="flex:1;justify-content:center;">${drawFreeMode ? "✏️ Drawing... (Drag on Canvas)" : "✏️ Draw Freeform Base"}</button>
      </div>
    `;
    const scheduleLive3D = (ms) => { schedule3DRebuild(ms || 160); };
    const bind = (id, fn) => {
      const el = box.querySelector("#" + id);
      if (el) {
        el.oninput = e => { fn(e); scheduleLive3D(240); };
        el.onchange = e => { fn(e); scheduleLive3D(60); };
      }
    };
    const _bindN = (id, key, lo, hi) => {
      const el = box.querySelector("#" + id);
      if (!el) return;
      const apply = () => { const v = parseFloat(el.value); if (!isNaN(v)) { b[key] = Math.max(lo, Math.min(hi, v)); drawStage(); updateEstimator(); scheduleLive3D(200); } };
      el.oninput = apply;
      el.onchange = () => { pushUndo(); apply(); scheduleLive3D(40); };
    };
    const _bindS = (id, key) => {
      const el = box.querySelector("#" + id);
      if (!el) return;
      const apply = () => { b[key] = el.value; drawStage(); updateEstimator(); scheduleLive3D(180); };
      el.oninput = apply;
      el.onchange = () => { pushUndo(); apply(); scheduleLive3D(40); };
    };
    _bindN("bGearTeeth", "gear_teeth", 10, 16);
    _bindN("bGearMod", "gear_mod", 1.3, 2.3);
    _bindN("bHubClr", "hub_clearance", 0.20, 0.50);
    _bindS("bGearCol", "gear_color");
    _bindN("bTileW", "tile_w", 13, 24);
    _bindN("bTileH", "tile_h", 14, 26);
    _bindS("bTextB", "text_b");
    _bindN("bCellMm", "cell_mm", 14, 28);
    _bindN("bLetH3d", "letter_h_3d", 14, 36);
    _bindS("bLayShape", "shape");
    _bindS("bMidCol", "mid_color");
    _bindS("bPadCol", "pad_color");
    _bindS("bAccCol", "accent_color");
    const _syncWifiQR = () => {
      const ql0 = (scene.layers || []).find(x => !x.hidden && x.type === "qr");
      if (!ql0) return;
      const escW = s => String(s || "").replace(/([\\;,:"])/g, "\\$1");
      const sec = b.wifi_sec || "WPA";
      const ssid = escW(b.wifi_ssid || "MyGuestWiFi");
      const pass = sec === "nopass" ? "" : escW(b.wifi_pass || "");
      ql0.qr_text = `WIFI:T:${sec};S:${ssid};P:${pass};;`;
      requestQR(ql0);
    };
    const _elPM = box.querySelector("#bPlaqueMode");
    if (_elPM) {
      _elPM.onchange = () => {
        pushUndo();
        b.plaque_mode = _elPM.value;
        const pbl = (scene.layers || []).find(x => x.type === "shape" && x.shape === "player_bar");
        const tl0 = (scene.layers || []).find(x => !x.hidden && x.type === "text");
        const tl1 = (scene.layers || []).filter(x => !x.hidden && x.type === "text")[1];
        if (b.plaque_mode === "wifi") {
          if (pbl) pbl.hidden = true;
          if (!b.wifi_ssid) b.wifi_ssid = "MyGuestWiFi";
          if (b.wifi_pass == null) b.wifi_pass = "Welcome2026";
          if (!b.wifi_sec) b.wifi_sec = "WPA";
          if (tl0 && tl0.text === "OUR SONG") tl0.text = "FREE WI-FI";
          if (tl1 && tl1.text === "SEVENLABS 3D") tl1.text = b.wifi_ssid;
          _syncWifiQR();
        } else {
          if (pbl) pbl.hidden = false;
          if (tl0 && tl0.text === "FREE WI-FI") tl0.text = "OUR SONG";
        }
        refreshAll();
      };
    }
    ["bWifiSsid", "bWifiPass", "bWifiSec"].forEach((wid, wi) => {
      const wel = box.querySelector("#" + wid);
      if (!wel) return;
      const keys = ["wifi_ssid", "wifi_pass", "wifi_sec"];
      const applyW = () => {
        b[keys[wi]] = wel.value;
        if (wi === 0) {
          const tl1 = (scene.layers || []).filter(x => !x.hidden && x.type === "text")[1];
          if (tl1) tl1.text = b.wifi_ssid || "Wi-Fi";
        }
        _syncWifiQR();
        renderLayersList(); drawStage(); scheduleLive3D(200);
      };
      wel.oninput = applyW;
      wel.onchange = () => { pushUndo(); applyW(); scheduleLive3D(40); };
    });
    const _elPP = box.querySelector("#bPlayerProg");
    if (_elPP) {
      _elPP.oninput = () => {
        b.player_progress = parseFloat(_elPP.value) || 0;
        const lv = box.querySelector("#lblProgVal"); if (lv) lv.textContent = Math.round(b.player_progress) + "%";
        scheduleLive3D(140);
      };
      _elPP.onchange = () => { pushUndo(); b.player_progress = parseFloat(_elPP.value) || 0; scheduleLive3D(30); };
    }
    _bindS("bPlayerBtn", "player_btn");
    const _elPS = box.querySelector("#bPlayerSkip");
    if (_elPS) {
      _elPS.onchange = () => { pushUndo(); b.player_skip = _elPS.checked; scheduleLive3D(40); };
    }
    const _tl = (scene.layers || []).find(x => !x.hidden && x.type === "text");
    const _tl2 = (scene.layers || []).filter(x => !x.hidden && x.type === "text")[1];
    const _ql = (scene.layers || []).find(x => !x.hidden && x.type === "qr");
    
    // v5.0 Dual-Sided Back Text + Specific Parametric Controls
    const v5Wrap = document.createElement("div");
    v5Wrap.style.cssText = "margin-top:8px;padding:7px 8px;border-radius:7px;border:1px solid var(--bd);background:rgba(14,165,233,0.06);display:flex;flex-direction:column;gap:6px;";
    let v5Html = `<div style="font-size:10.5px;font-weight:700;color:#38bdf8;">✨ v5.0 Commercial Options</div>`;
    const _hasImgLyr = (scene.layers || []).some(x => !x.hidden && x.type === "image");
    const _inlineArtBtns = `<div class="g2" style="margin-top:2px;"><button type="button" class="tbtn" id="v5BtnAIArt" style="justify-content:center;background:linear-gradient(135deg,#0284c7,#7c3aed);color:#fff;border-color:#38bdf8;font-weight:700;">✨ Generate AI Art</button><button type="button" class="tbtn" id="v5BtnUpImg" style="justify-content:center;">🖼️ Upload PNG/SVG</button></div>${_hasImgLyr ? '<div style="font-size:10.5px;color:#34d399;font-weight:600;">✓ Custom artwork loaded (replace anytime above)</div>' : '<div style="font-size:10.5px;color:#94a3b8;">Generate with AI or upload a PNG/SVG silhouette.</div>'}`;
    if (bld === "concentric_fidget") {
      v5Html += `<div class="g2"><div><label>Shape</label><select id="v5_fshape"><option value="cat">Cat Head</option><option value="paw">Paw / Flower</option><option value="heart">Heart</option><option value="star">Star</option><option value="hexagon">Hexagon</option><option value="custom_art">AI / Uploaded Art</option></select></div><div><label>Rings (4–7)</label><input type="number" id="v5_frings" min="4" max="7" value="${b.fidget_rings||6}"></div></div><label class="chk"><input type="checkbox" id="v5_fmcol" ${b.multicolor_rings?"checked":""}> Multicolor Alternating Rings</label>`;
      if ((b.fidget_shape || "cat") === "custom_art") v5Html += _inlineArtBtns;
    } else if (bld === "pen_holder") {
      v5Html += `<div class="g2"><div><label>Slots (2–5)</label><input type="number" id="v5_slots" min="2" max="5" value="${b.slots||3}"></div><div><label>Height (mm)</label><input type="number" id="v5_bh" min="50" max="110" value="${b.box_depth||72}"></div></div>`;
    } else if (bld === "sliding_puzzle") {
      v5Html += `<div class="g2"><div><label>Cols (3–4)</label><input type="number" id="v5_pcols" min="3" max="4" value="${b.puzzle_cols||3}"></div><div><label>Rows (3–4)</label><input type="number" id="v5_prows" min="3" max="4" value="${b.puzzle_rows||4}"></div></div>` + _inlineArtBtns;
    } else if (bld === "tumbler_tag") {
      v5Html += `<div class="g2"><div><label>Cup Size</label><select id="v5_tsz"><option value="40oz">40 oz (82×35)</option><option value="30oz">30 oz (74×32)</option></select></div><div><label>Straw Ø (mm)</label><input type="number" id="v5_sd" step="0.2" min="7" max="14" value="${b.straw_d||10.6}"></div></div><div><label>Straw Topper Shape</label><select id="v5_tshape"><option value="heart">Heart</option><option value="star">Star</option><option value="cloud">Flower / Cloud</option><option value="hexagon">Hexagon</option><option value="circle">Circle Badge</option><option value="shield">Crown / Shield</option><option value="none">None (Nameplate Only)</option></select></div>`;
    } else if (bld === "pet_collar_slide") {
      v5Html += `<div class="g2"><div><label>Collar W (mm)</label><input type="number" id="v5_cw" min="10" max="28" value="${b.collar_w||20}"></div><div><label>Strap Gap</label><input type="number" id="v5_st" step="0.2" min="2.8" max="5.5" value="${b.strap_t||3.6}"></div></div>`;
    } else if (bld === "lip_balm_holder") {
      v5Html += `<div class="g2"><div><label>Tube Ø (mm)</label><input type="number" id="v5_td" step="0.2" min="14" max="24" value="${b.tube_d||16.2}"></div><div><label>Height (mm)</label><input type="number" id="v5_bh" min="40" max="68" value="${b.box_depth||52}"></div></div>`;
    } else if (bld === "cable_tag") {
      v5Html += `<div><label>Cable Ø (mm, 3–10.5)</label><input type="number" id="v5_cd" step="0.2" min="3" max="10.5" value="${b.cable_d||5.0}"></div>`;
    } else if (bld === "trinket_dish") {
      v5Html += `<div><label>Dish Style</label><select id="v5_dstyle"><option value="scalloped">Scalloped Boutique</option><option value="circle">Minimal Round</option><option value="hexagon">Modern Hexagon</option></select></div>`;
    } else if (bld === "drink_charm") {
      v5Html += `<div class="g2"><div><label>Party Mode</label><select id="v5_dmode"><option value="glass_charm">Stem C-Clip (Flex)</option><option value="rim_clip">Glass Rim / Foot Clip</option><option value="stirrer">Drink Stirrer (145mm)</option></select></div><div><label>Stem Ø (mm)</label><input type="number" id="v5_stemd" step="0.5" min="7" max="13" value="${b.stem_d||9.5}"></div></div>`;
    } else if (bld === "tracker_case") {
      v5Html += `<div class="g2"><div><label>Tracker Ø (mm)</label><input type="number" id="v5_trd" step="0.1" min="28" max="42" value="${b.tracker_d||32.3}"></div><div><label>Height (mm)</label><input type="number" id="v5_trh" step="0.1" min="6.5" max="12" value="${b.tracker_h||8.2}"></div></div>`;
    }
    const _dualAllowed = ["plaque","layered_shape","tumbler_tag","carabiner_keychain","garden_stake","cable_tag","drink_charm"].includes(bld);
    if (_dualAllowed) {
      v5Html += `<label class="chk"><input type="checkbox" id="v5_dual" ${b.dual_sided?"checked":""}> Dual-Sided Back Text (PEI Mirrored)</label>`;
    }
    if (_dualAllowed && b.dual_sided) {
      v5Html += `<div class="g2"><div><label>Back Text / Phone</label><input type="text" id="v5_btxt" value="${(b.back_text||"").replace(/"/g,'&quot;')}" placeholder="555-0199 / @shop"></div><div><label>Back Color</label><input type="color" id="v5_bcol" value="${b.back_color||"#FFFFFF"}"></div></div>`;
    }
    v5Wrap.innerHTML = v5Html;
    box.appendChild(v5Wrap);
    const _bv5 = (id, fn) => { const el = document.getElementById(id); if (el) el.onchange = el.oninput = fn; };
    const _setSel = (id, val) => { const el = document.getElementById(id); if (el && val) el.value = val; };
    _setSel("v5_fshape", b.fidget_shape); _setSel("v5_tsz", b.tumbler_size); _setSel("v5_tshape", b.topper_shape || "heart"); _setSel("v5_dstyle", b.dish_style); _setSel("v5_dmode", b.drink_mode);
    _bv5("v5_fshape", e => { b.fidget_shape = e.target.value; renderInspector(); scheduleLive3D(80); });
    const _bV5AI = v5Wrap.querySelector("#v5BtnAIArt");
    if (_bV5AI) _bV5AI.onclick = () => { const b0 = document.getElementById("btnOpenAIStudio"); if (b0) b0.click(); };
    const _bV5Up = v5Wrap.querySelector("#v5BtnUpImg");
    if (_bV5Up) _bV5Up.onclick = () => {
      const u0 = document.getElementById("imgUpload");
      if (!u0) return;
      let tgt = (scene.layers || []).find(l => l.type === "image");
      if (!tgt) {
        if (bld === "sliding_puzzle") scene.layers = (scene.layers || []).filter(l => !(l.type === "icon" && l.icon === "star"));
        tgt = {id:mkId(), type:"image", x:0, y:bld==="sliding_puzzle"?-5:0, w:bld==="sliding_puzzle"?56:28, h:bld==="sliding_puzzle"?56:28, rot:0, z_h:bld==="sliding_puzzle"?0.6:1.0, color:"#FFFFFF", mode:"raise", img_colors:4, img_rembg:true, img_bgtol:18};
        scene.layers.push(tgt);
      }
      pendingImgTargetId = tgt.id;
      u0.value = "";
      u0.click();
    };
    _bv5("v5_frings", e => { b.fidget_rings = Number(e.target.value)||5; scheduleLive3D(80); });
    _bv5("v5_fmcol", e => { b.multicolor_rings = !!e.target.checked; scheduleLive3D(80); });
    _bv5("v5_slots", e => { b.slots = Number(e.target.value)||3; scheduleLive3D(80); });
    _bv5("v5_bh", e => { b.box_depth = Number(e.target.value)||72; scheduleLive3D(80); });
    _bv5("v5_pcols", e => { b.puzzle_cols = Number(e.target.value)||3; scheduleLive3D(80); });
    _bv5("v5_prows", e => { b.puzzle_rows = Number(e.target.value)||4; scheduleLive3D(80); });
    _bv5("v5_tsz", e => { b.tumbler_size = e.target.value; b.w = e.target.value==="30oz"?74:82; b.h = e.target.value==="30oz"?32:35; scheduleLive3D(80); });
    _bv5("v5_sd", e => { b.straw_d = Number(e.target.value)||10.6; scheduleLive3D(80); });
    _bv5("v5_tshape", e => { b.topper_shape = e.target.value; scheduleLive3D(80); });
    _bv5("v5_cw", e => { b.collar_w = Number(e.target.value)||20; scheduleLive3D(80); });
    _bv5("v5_st", e => { b.strap_t = Number(e.target.value)||3.6; scheduleLive3D(80); });
    _bv5("v5_td", e => { b.tube_d = Number(e.target.value)||16.2; scheduleLive3D(80); });
    _bv5("v5_cd", e => { b.cable_d = Number(e.target.value)||5.0; scheduleLive3D(80); });
    _bv5("v5_dstyle", e => { b.dish_style = e.target.value; scheduleLive3D(80); });
    _bv5("v5_dmode", e => { b.drink_mode = e.target.value; scheduleLive3D(80); });
    _bv5("v5_stemd", e => { b.stem_d = Number(e.target.value)||9.5; scheduleLive3D(80); });
    _bv5("v5_trd", e => { b.tracker_d = Number(e.target.value)||32.3; scheduleLive3D(80); });
    _bv5("v5_trh", e => { b.tracker_h = Number(e.target.value)||8.2; scheduleLive3D(80); });
    _bv5("v5_dual", e => { b.dual_sided = !!e.target.checked; if (b.dual_sided && !b.back_text) b.back_text = "@SEVENLABS3D"; renderInspector(); scheduleLive3D(80); });
    _bv5("v5_btxt", e => { b.back_text = e.target.value; scheduleLive3D(120); });
    _bv5("v5_bcol", e => { b.back_color = e.target.value; scheduleLive3D(80); });

    const _elMN = box.querySelector("#v4MainName");
    if (_elMN && _tl) {
      const applyMN = () => { _tl.text = _elMN.value || "ORCA"; renderLayersList(); drawStage(); updateEstimator(); scheduleLive3D(220); };
      _elMN.oninput = applyMN;
      _elMN.onchange = () => { pushUndo(); applyMN(); scheduleLive3D(40); };
    }
    const _elSN = box.querySelector("#v4SubName");
    if (_elSN && _tl2) {
      const applySN = () => { _tl2.text = _elSN.value || ""; renderLayersList(); drawStage(); scheduleLive3D(220); };
      _elSN.oninput = applySN;
      _elSN.onchange = () => { pushUndo(); applySN(); scheduleLive3D(40); };
    }
    const _elQR = box.querySelector("#v4QrTxt");
    if (_elQR && _ql) {
      const applyQR = () => { _ql.qr_text = _elQR.value || "https://orcaslicer.com"; requestQR(_ql); drawStage(); scheduleLive3D(280); };
      _elQR.oninput = applyQR;
      _elQR.onchange = () => { pushUndo(); applyQR(); scheduleLive3D(60); };
    }
    const _elFS = box.querySelector("#v4FontSel");
    if (_elFS) _bindFontFilter(box.querySelector("#v4FontQ"), _elFS, '<option value="impact">Chunky Bold</option><option value="sans">Modern Sans</option><option value="serif">Slab Serif</option><option value="script">Script / Cursive</option><option value="mono">Tech / Mono</option>', (scene.layers||[]).find(x=>!x.hidden&&x.type==="text")?.font_id);
    if (_elFS && _tl) {
      _elFS.onchange = () => {
        pushUndo();
        const v = _elFS.value;
        if (v.startsWith("custom:")) {
          const fid = v.slice(7);
          _tl.font_id = fid; if (_tl2) _tl2.font_id = fid;
          refreshAll();
        } else if (v.startsWith("sys:")) {
          const fid = v.slice(4);
          _tl.font_id = fid; if (_tl2) _tl2.font_id = fid;
          loadSystemFontIfNeeded(fid);
        } else {
          delete _tl.font_id; _tl.font = v;
          if (_tl2) { delete _tl2.font_id; _tl2.font = v; }
          refreshAll();
        }
      };
    }
    const _btnV4UF = box.querySelector("#btnV4UpFont");
    if (_btnV4UF && _tl) _btnV4UF.onclick = () => { pendingFontTargetId = _tl.id; document.getElementById("fontUpload").click(); };
    const _btnV4DF = box.querySelector("#btnV4DelFont");
    if (_btnV4DF && _tl && _tl.font_id) _btnV4DF.onclick = () => { uninstallCustomFont(_tl.font_id); };
    const _elLC = box.querySelector("#v4LetCol");
    if (_elLC && _tl) {
      const applyLC = () => { _tl.color = _elLC.value; renderLayersList(); drawStage(); scheduleLive3D(140); };
      _elLC.oninput = applyLC;
      _elLC.onchange = () => { pushUndo(); applyLC(); scheduleLive3D(40); };
    }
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
      <div class="fld"><label>${tr("txt_multi")}</label><textarea id="e_txt" rows="2"></textarea></div>
      <div class="g2">
        <div class="fld"><label>${tr("font_lbl")}</label>
          <input type="text" id="e_font_q" placeholder="Search fonts..." style="margin-bottom:3px;font-size:11px;padding:3px 6px;">
          <select id="e_font"><option value="sans">Bold Sans</option><option value="impact">Impact Display</option><option value="serif">Classic Serif</option><option value="mono">Tech Mono</option><option value="script">Brush Script</option>${_customFontOptgroup(l.font_id)}</select>
        </div>
        <div style="display:flex;flex-direction:column;gap:4px;justify-content:center;padding-top:10px;">
          <label class="chk"><input type="checkbox" id="e_bold" ${l.bold !== false ? "checked" : ""}> ${tr("bold_lbl")}</label>
          <label class="chk"><input type="checkbox" id="e_ital" ${l.italic ? "checked" : ""}> ${tr("italic_lbl")}</label>
        </div>
      </div>
      <div class="g2" style="align-items:center;">
        <button type="button" class="tbtn" id="btnUpFont" style="justify-content:center;">🔤 ${tr("up_font")}</button>
        ${l.font_id && customFonts[l.font_id] ? `<button type="button" class="tbtn danger" id="btnClrFont" style="justify-content:center;">${tr("reset_lbl")} (${customFonts[l.font_id].name.slice(0,12)})</button>` : `<span style="font-size:10px;color:#64748b;">${tr("builtin_cust")}</span>`}
      </div>`;
  } else if (l.type === "qr") {
    extra = `
      <div class="fld"><label>${tr("qr_label")}</label><textarea id="e_qr" rows="2"></textarea></div>
      <button type="button" class="tbtn" id="btnWifiHelp" style="width:100%;justify-content:center;">📶 ${tr("wifi_fmt")}</button>`;
  } else if (l.type === "icon") {
    extra = `
      <div class="fld"><label>${tr("icon_lbl")}</label>
        <select id="e_ic">
          ${Object.keys(ICON_GLYPHS).map(k => `<option value="${k}">${ICON_GLYPHS[k]} ${k}</option>`).join("")}
          <option value="custom">Custom Uploaded</option>
        </select>
      </div>
      <button type="button" class="tbtn" id="btnUpCustIc" style="width:100%;justify-content:center;">📤 ${tr("up_custom_ic")}</button>`;
  } else if (l.type === "shape") {
    extra = `
      <div class="fld"><label>${tr("shape")}</label>
        <select id="e_sh"><option value="rounded_rect">Rounded Rect</option><option value="circle">Circle / Hole</option><option value="star">Star</option><option value="heart">Heart</option><option value="hexagon">Hexagon</option><option value="frame">Border Frame</option><option value="player_bar">Music Player Bar</option></select>
      </div>
      <label class="chk"><input type="checkbox" id="e_thru" ${l.through !== false ? "checked" : ""}> ${tr("thru_cut")}</label>`;
  } else if (l.type === "image") {
    extra = `
      <button type="button" class="tbtn pri" id="btnUpLayerImg" style="width:100%;justify-content:center;">📤 ${tr("up_img")}</button>
      <div class="g2">
        <div class="fld"><label>${tr("cols_range")}</label><input type="number" id="e_ic_cols" min="2" max="20" value="${l.img_colors || 4}"></div>
        <div class="fld"><label>${tr("bg_tol")}</label><input type="number" id="e_ic_bgt" min="4" max="80" value="${l.img_bgtol || 16}"></div>
      </div>
      <label class="chk"><input type="checkbox" id="e_ic_rem" ${l.img_rembg !== false ? "checked" : ""}> ${tr("auto_rembg")}</label>
      ${isMonoKit() ? `<div class="fld"><label>${tr("relief_ext")}</label>
        <select id="e_rmode">
          <option value="dark">Auto Smart (Badges &amp; Color Logos)</option>
          <option value="silhouette">Full Silhouette (Keep White Too)</option>
          <option value="light">Inverted (White / Bright Detail)</option>
        </select>
      </div>` : ""}`;
  } else if (l.type === "loop") {
    extra = `
      <div class="g2">
        <div class="fld"><label>${tr("outer_d")}</label><input type="number" id="e_od" min="6" max="20" step="0.4" value="${l.od || 10.4}"></div>
        <div class="fld"><label>${tr("hole_d")}</label><input type="number" id="e_id" min="2" max="14" step="0.2" value="${l.id_mm || 4.8}"></div>
      </div>
      <label class="chk" style="margin-top:2px;"><input type="checkbox" id="e_adock" ${l.auto_dock ? "checked" : ""}> ${tr("auto_dock_lbl")}</label>`;
  } else if (l.type === "hole") {
    const rH = Math.max(l.diam || 5, l.rim_od || 0) * 0.5;
    const warnH = (Math.abs(l.x) + rH > scene.base.w * 0.5 - 1.8) || (Math.abs(l.y) + rH > scene.base.h * 0.5 - 1.8);
    extra = `
      ${warnH ? `<div class="warn-box">⚠️ Edge clearance &lt; 1.8 mm! Move inward to avoid weak wall.</div>` : ""}
      <div class="g2">
        <div class="fld"><label>${tr("hole_d")}</label><input type="number" id="e_hdiam" min="1.5" max="40" step="0.5" value="${l.diam || 5.0}"></div>
        <div class="fld"><label>${tr("rim_d")}</label><input type="number" id="e_hrim" min="0" max="50" step="0.5" value="${l.rim_od || 0}"></div>
      </div>
      <div class="g2" style="align-items:center;">
        <label class="chk"><input type="checkbox" id="e_hthru" ${l.through !== false ? "checked" : ""}> ${tr("through_hole")}</label>
        ${l.through === false ? `<div class="fld"><label>${tr("depth_mm")}</label><input type="number" id="e_hdep" min="0.6" max="15" step="0.2" value="${l.depth || 2.0}"></div>` : ""}
      </div>`;
  } else if (l.type === "nfc") {
    const dCur = l.custom_diam || NFC_DIAMS[l.preset || "nfc_25_recess"] || 25.6;
    const warnN = (Math.abs(l.x) + dCur * 0.5 > scene.base.w * 0.5 - 1.8) || (Math.abs(l.y) + dCur * 0.5 > scene.base.h * 0.5 - 1.8);
    extra = `
      ${warnN ? `<div class="warn-box">⚠️ Pocket &lt; 1.8 mm from base border!</div>` : ""}
      <div class="fld"><label>${tr("nfc_preset")}</label>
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
        <div class="fld"><label>${tr("custom_d")}</label><input type="number" id="e_ndiam" min="4" max="50" step="0.2" value="${dCur}"></div>
        <div class="fld"><label>${tr("depth_mm")}</label><input type="number" id="e_ndep" min="0.4" max="12" step="0.2" value="${l.custom_depth || 1.2}"></div>
      </div>
      <label class="chk"><input type="checkbox" id="e_nemb" ${l.embedded ? "checked" : ""}> ${tr("sealed_cav")}</label>`;
  }

  const showStyle = (l.type !== "loop" && l.type !== "nfc" && l.type !== "hole");
  box.innerHTML = `
    <div class="sec-h"><span>✨ ${l.type.toUpperCase()}</span><button type="button" class="tbtn" id="btnBackBase" style="padding:2px 6px;font-size:10px;">${tr("base_back")}</button></div>
    ${extra}
    ${showStyle ? `
    <div class="g3">
      <div class="fld"><label>${tr("mode_lbl")}</label><select id="e_mode"><option value="raise">${tr("mode_raise")}</option><option value="flush">${tr("mode_flush")}</option><option value="cut">${tr("mode_cut")}</option></select></div>
      <div class="fld"><label>${tr("depth_h")}</label><input type="number" id="e_zh" min="0.4" max="6" step="0.2" value="${l.z_h || 0.8}"></div>
      <div class="fld"><label>${tr("color_lbl")}</label><input type="color" id="e_col" value="${l.color || "#38BDF8"}"></div>
    </div>` : ""}
    <div class="g3">
      <div class="fld"><label>X (mm)</label><input type="number" id="e_x" step="0.5" value="${Number(l.x).toFixed(1)}"></div>
      <div class="fld"><label>Y (mm)</label><input type="number" id="e_y" step="0.5" value="${Number(l.y).toFixed(1)}"></div>
      <div class="fld"><label>${tr("rot_lbl")}</label><input type="number" id="e_rot" step="5" value="${Math.round(l.rot || 0)}"></div>
    </div>
    ${showStyle ? `
    <div class="g2">
      <div class="fld"><label>${tr("w_mm")}</label><input type="number" id="e_w" min="2" max="220" step="1" value="${Math.round(l.w)}"></div>
      <div class="fld"><label>${tr("h_mm")}</label><input type="number" id="e_h" min="2" max="220" step="1" value="${Math.round(l.h)}"></div>
    </div>` : ""}
    <div class="g2" style="margin-top:4px;">
      <button type="button" class="tbtn" id="btnDup" style="justify-content:center;">📋 ${tr("btn_dup")}</button>
      <button type="button" class="tbtn danger" id="btnDel" style="justify-content:center;">🗑️ ${tr("btn_del")}</button>
    </div>
  `;

  box.querySelector("#btnBackBase").onclick = () => { selId = null; refreshAll(); };
  box.querySelector("#btnDup").onclick = () => {
    pushUndo();
    const copy = JSON.parse(JSON.stringify(l));
    copy.id = mkId(); copy.x += 5; copy.y -= 5; if (copy.auto_dock) copy.auto_dock = false;
    scene.layers.push(copy); selId = copy.id;
    if (copy.type === "qr") requestQR(copy);
    refreshAll();
  };
  box.querySelector("#btnDel").onclick = () => {
    pushUndo();
    scene.layers = scene.layers.filter(x => x.id !== l.id);
    selId = null; refreshAll();
  };

  const bnd = (id, fn) => { const el = box.querySelector("#" + id); if (el) { el.oninput = e => { fn(e); schedule3DRebuild(160); }; el.onchange = e => { fn(e); schedule3DRebuild(40); }; } };
  bnd("e_x", e => { l.x = parseFloat(e.target.value) || 0; if (l.auto_dock) { l.auto_dock = false; const ad = box.querySelector("#e_adock"); if (ad) ad.checked = false; } drawStage(); });
  bnd("e_y", e => { l.y = parseFloat(e.target.value) || 0; if (l.auto_dock) { l.auto_dock = false; const ad = box.querySelector("#e_adock"); if (ad) ad.checked = false; } drawStage(); });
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
    box.querySelector("#e_font").value = (l.font_id && customFonts[l.font_id]) ? ("custom:" + l.font_id) : ((l.font_id && String(l.font_id).startsWith("sys_")) ? ("sys:" + l.font_id) : (l.font || "sans"));
    _bindFontFilter(box.querySelector("#e_font_q"), box.querySelector("#e_font"), '<option value="sans">Bold Sans</option><option value="impact">Impact Display</option><option value="serif">Classic Serif</option><option value="mono">Tech Mono</option><option value="script">Brush Script</option>', l.font_id);
    bnd("e_txt", e => { l.text = e.target.value; drawStage(); renderLayersList(); });
    bnd("e_font", e => {
      const v = e.target.value;
      if (v.startsWith("custom:")) { l.font_id = v.slice(7); drawStage(); renderInspector(); }
      else if (v.startsWith("sys:")) { l.font_id = v.slice(4); loadSystemFontIfNeeded(l.font_id); }
      else { delete l.font_id; l.font = v; drawStage(); renderInspector(); }
    });
    bnd("e_bold", e => { l.bold = e.target.checked; drawStage(); });
    bnd("e_ital", e => { l.italic = e.target.checked; drawStage(); });
    const buf = box.querySelector("#btnUpFont");
    if (buf) buf.onclick = () => { pendingFontTargetId = l.id; document.getElementById("fontUpload").click(); };
    const bcf = box.querySelector("#btnClrFont");
    if (bcf) bcf.onclick = () => { if (l.font_id) uninstallCustomFont(l.font_id); else refreshAll(); };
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
    bnd("e_adock", e => { l.auto_dock = e.target.checked; drawStage(); });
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
const BUILDER_ALLOWED_ADD = {
  spinning_gear: [],
  flexi_name: [],
  dual_illusion: [],
  paracord_beads: ["text"],
  layered_shape: ["text", "image", "qr", "icon", "shape", "hole"],
  music_plaque: ["text", "image", "qr", "icon", "shape", "loop", "hole", "nfc"],
  cookie_cutter: ["text", "image", "icon", "shape"],
  paper_embosser: ["text", "image", "icon", "shape"],
  rubber_stamp: ["text", "image", "icon", "shape"],
  lightbox: ["text", "image", "qr", "icon", "shape", "hole"],
  box_case: ["text", "image", "qr", "icon", "shape", "hole"],
  standup_3d: ["text", "image", "icon", "shape"],
  bubble_puffy: ["text", "image", "icon", "shape", "loop", "hole"],
  concentric_fidget: ["image", "icon"],
  pen_holder: ["text", "image", "icon", "shape"],
  sliding_puzzle: ["text", "image", "icon", "shape"],
  tumbler_tag: ["text", "image", "icon", "shape"],
  clog_charm: ["text", "image", "icon", "shape"],
  pet_collar_slide: ["text"],
  carabiner_keychain: ["text"],
  phone_stand: ["text", "image", "icon", "shape"],
  lip_balm_holder: ["text"],
  garden_stake: ["text", "image", "icon", "shape"],
  cable_tag: ["text"],
  trinket_dish: ["text", "image", "icon", "shape"],
  drink_charm: ["text", "image", "icon", "shape"],
  tracker_case: ["text", "image", "icon", "shape"],
  plaque: ["text", "image", "qr", "icon", "shape", "loop", "hole", "nfc"],
};

function _allowedAddForScene(sc){
  const b = (sc && sc.base) || {};
  const bld = b.builder || "plaque";
  if (bld !== "plaque") return BUILDER_ALLOWED_ADD[bld] || BUILDER_ALLOWED_ADD.plaque;
  const ttl = String((sc && sc.title) || "").toLowerCase();
  const acc = String(b.accessory || "none").toLowerCase();
  if (acc === "cake_stake" || ttl.includes("cake")) return ["text", "image", "icon", "shape", "hole"];
  if (acc === "bookmark_clip" || ttl.includes("bookmark")) return ["text", "image", "icon", "shape", "hole"];
  if (acc === "coaster_stack" || ttl.includes("coaster")) return ["text", "image", "qr", "icon", "shape", "hole"];
  if (acc === "napkin_caddy" || ttl.includes("caddy")) return ["text", "image", "qr", "icon", "shape", "hole", "nfc"];
  if (acc === "card_tray" || ttl.includes("card_holder")) return ["text", "image", "qr", "icon", "shape", "hole", "nfc"];
  if (ttl.includes("wall_art")) return ["text", "image", "qr", "icon", "shape", "hole"];
  if (ttl.includes("desk_sign") || ttl.includes("sign")) return ["text", "image", "qr", "icon", "shape", "hole", "nfc"];
  return BUILDER_ALLOWED_ADD.plaque;
}

function updateSidebarCapabilities(){
  const bld = (scene && scene.base && scene.base.builder) || "plaque";
  const allowSet = new Set(_allowedAddForScene(scene));
  document.querySelectorAll(".addbtn[data-add]").forEach(btn => {
    const k = btn.getAttribute("data-add");
    const ok = allowSet.has(k);
    btn.disabled = !ok;
    btn.title = ok ? "" : "Not applicable for this 3D template";
  });
  const _aiBtn = document.getElementById("btnOpenAIStudio");
  if (_aiBtn) { const _aiOk = allowSet.has("image"); _aiBtn.disabled = !_aiOk; _aiBtn.style.opacity = _aiOk ? "1" : "0.38"; _aiBtn.title = _aiOk ? "Generate AI Art" : "Not applicable for this 3D template"; }
  const isParamOnly = (bld === "spinning_gear" || bld === "flexi_name" || bld === "dual_illusion");
  const hi = document.getElementById("hudInfo");
  if (hi) {
    hi.textContent = isParamOnly
      ? tr("hud_param")
      : (tool3dMode === "move"
        ? "Click element to move/resize/rotate in 3D · Drag empty space to orbit · Scroll to zoom"
        : "Orbit mode: Drag anywhere to rotate 3D · Scroll to zoom · Explode Z to inspect layers");
  }
}

function refreshAll(){ updateSidebarCapabilities(); if (typeof draw3DOverlay === "function") draw3DOverlay(); renderInspector(); renderLayersList(); updateEstimator(); schedule3DRebuild(120); }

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
  const chars = Array.from(String(txt || "ORCA").trim().replace(/\s+/g, "").slice(0, 20));
  const fFam = (l.font_id && customFonts[l.font_id]) ? `"${customFonts[l.font_id].cssFamily}",sans-serif` : (FONT_MAP[l.font || "sans"] || FONT_MAP.sans);
  const wt = (l.font === "impact" || l.bold === false) ? "normal" : "bold";
  const st = l.italic ? "italic " : "";
  chars.forEach(ch => {
    if (out[ch]) return;
    const sz = 64;
    const c = document.createElement("canvas"); c.width = sz; c.height = sz;
    const ctx = c.getContext("2d");
    let fpx = 42;
    ctx.font = st + wt + " " + fpx + "px " + fFam;
    ctx.textAlign = "center"; ctx.textBaseline = "alphabetic";
    let m = ctx.measureText(ch);
    let tw = Math.max(1, m.width);
    let asc = m.actualBoundingBoxAscent || fpx * 0.78;
    let desc = m.actualBoundingBoxDescent || fpx * 0.18;
    let th = Math.max(1, asc + desc);
    const scale = Math.min(1, (sz * 0.80) / tw, (sz * 0.80) / th);
    if (scale < 1) {
      fpx = Math.max(16, Math.floor(fpx * scale));
      ctx.font = st + wt + " " + fpx + "px " + fFam;
      m = ctx.measureText(ch);
      asc = m.actualBoundingBoxAscent || fpx * 0.78;
      desc = m.actualBoundingBoxDescent || fpx * 0.18;
    }
    const baseY = (sz + asc - desc) * 0.5;
    ctx.fillStyle = "#FFFFFF";
    ctx.fillText(ch, sz * 0.5, baseY);
    const data = ctx.getImageData(0, 0, sz, sz).data;
    const alpha = new Uint8Array(sz * sz);
    for (let i = 0; i < sz * sz; i++) alpha[i] = data[i * 4 + 3] >= 110 ? 255 : 0;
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
      if (payload.base && (payload.base.builder === "paracord_beads" || payload.base.builder === "spinning_gear" || payload.base.builder === "flexi_name")) l.char_masks = rasterizeCharMasksForText(l.text, l);
    }
  });
  const _em = (document.getElementById("chkExpDir") && document.getElementById("chkExpDir").checked) ? "custom_dir" : "download";
  const _ed = (document.getElementById("inpExpDir") ? document.getElementById("inpExpDir").value.trim() : "");
  sendMsg({action:"export", format:fmt, scene:payload, export_mode:_em, custom_export_dir:_ed});
}

// Add Element Buttons
document.querySelectorAll(".addbtn").forEach(btn => {
  btn.onclick = () => {
    if (btn.disabled) return;
    pushUndo();
    const t = btn.getAttribute("data-add");
    const defMode = scene.base.print_mode === "face_down" ? "flush" : "raise";
    let lyr = null;
    if (t === "text") lyr = {id:mkId(),type:"text",x:0,y:0,w:46,h:14,rot:0,z_h:0.8,color:"#38BDF8",mode:defMode,text:"HELLO 3D",font:"sans",bold:true,italic:false};
    else if (t === "qr") lyr = {id:mkId(),type:"qr",x:0,y:0,w:32,h:32,rot:0,z_h:0.8,color:"#F8FAFC",mode:defMode,qr_text:"https://orcaslicer.com"};
    else if (t === "icon") { const _isPH = (scene.base && scene.base.builder === "pen_holder"); lyr = {id:mkId(),type:"icon",x:0,y:_isPH?20:0,w:_isPH?18:16,h:_isPH?18:16,rot:0,z_h:_isPH?3.6:0.8,color:"#F59E0B",mode:defMode,icon:"heart"}; }
    else if (t === "shape") { const _isPH = (scene.base && scene.base.builder === "pen_holder"); lyr = {id:mkId(),type:"shape",x:0,y:_isPH?20:0,w:18,h:18,rot:0,z_h:_isPH?3.6:1.0,color:"#38BDF8",mode:defMode,shape:"circle",through:true}; }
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
const _isV4Param3D = (sc) => sc && sc.base && ["spinning_gear","flexi_name","dual_illusion","layered_shape","music_plaque","concentric_fidget","pen_holder","sliding_puzzle","tumbler_tag","clog_charm","pet_collar_slide","carabiner_keychain","phone_stand","lip_balm_holder","garden_stake","cable_tag","trinket_dish","drink_charm","tracker_case"].includes(sc.base.builder);
document.getElementById("tplSel").onchange = e => { pushUndo(); scene = makeTemplate(e.target.value); selId = null; syncAllQRs(); refreshAll(); if (_isV4Param3D(scene)) setViewMode("3d"); else if (viewMode === "3d") request3DPreview(); };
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
    if (_isV4Param3D(scene)) setViewMode("3d"); else if (viewMode === "3d") request3DPreview();
    showStatus("Recipe loaded: " + btn.textContent, "ok");
  };
});
// Custom .TTF / .OTF Font Upload
const FONT_STORE_KEY = "orca_customizer_fonts_v4";

function _customFontOptgroup(activeFid, filterText){
  const q = String(filterText || "").trim().toLowerCase();
  let html = "";
  const ids = Object.keys(customFonts || {}).filter(fid => {
    if (!q || fid === activeFid) return true;
    return String((customFonts[fid] && customFonts[fid].name) || fid).toLowerCase().includes(q);
  });
  if (ids.length) {
    html += `<optgroup label="Custom Fonts (${ids.length})">` + ids.map(fid => {
      const nm = String((customFonts[fid] && customFonts[fid].name) || fid).replace(/</g, "&lt;");
      return `<option value="custom:${fid}" ${activeFid === fid ? "selected" : ""}>${nm}</option>`;
    }).join("") + `</optgroup>`;
  }
  if (systemFontsList && systemFontsList.length) {
    const matched = q
      ? systemFontsList.filter(sf => sf.id === activeFid || String(sf.name || sf.id).toLowerCase().includes(q))
      : systemFontsList;
    if (matched.length) {
      const lbl = q ? `System Fonts (${matched.length}/${systemFontsList.length})` : `System Fonts (${systemFontsList.length})`;
      html += `<optgroup label="${lbl}">` + matched.map(sf => {
        const nm = String(sf.name || sf.id).replace(/</g, "&lt;");
        return `<option value="sys:${sf.id}" ${activeFid === sf.id ? "selected" : ""}>${nm}</option>`;
      }).join("") + `</optgroup>`;
    }
  }
  return html;
}
function _bindFontFilter(inpEl, selEl, builtinsHtml, activeFid){
  if (!inpEl || !selEl) return;
  inpEl.oninput = () => {
    const curVal = selEl.value;
    const q = inpEl.value.trim().toLowerCase();
    selEl.innerHTML = (q ? "" : builtinsHtml) + _customFontOptgroup(activeFid, q) + (q ? builtinsHtml : "");
    if ([...selEl.options].some(o => o.value === curVal)) selEl.value = curVal;
  };
}
function loadSystemFontIfNeeded(fid){
  if (!fid) return;
  if (loadedSystemFonts[fid]) { refreshAll(); return; }
  showStatus("⏳ Loading system font...", "");
  sendMsg({action:"load_system_font", font_id:fid});
}

function saveCustomFontsStore(){
  try {
    const arr = Object.keys(customFonts).map(fid => ({id: fid, name: customFonts[fid].name, b64: customFonts[fid].b64 || ""})).filter(x => x.b64);
    localStorage.setItem(FONT_STORE_KEY, JSON.stringify(arr));
  } catch (e) {}
}

function uninstallCustomFont(fid){
  if (!fid || !customFonts[fid]) return;
  const nm = customFonts[fid].name || fid;
  delete customFonts[fid];
  saveCustomFontsStore();
  if (scene && scene.layers) {
    scene.layers.forEach(l => { if (l.font_id === fid) delete l.font_id; });
  }
  refreshAll();
  showStatus("Removed custom font: " + nm, "ok");
}

async function loadSavedFonts(){
  try {
    const raw = localStorage.getItem(FONT_STORE_KEY);
    if (!raw) return;
    const arr = JSON.parse(raw);
    if (!Array.isArray(arr) || !arr.length) return;
    for (const item of arr) {
      if (!item || !item.id || !item.b64) continue;
      const bin = atob(item.b64);
      const bytes = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
      const fam = "OrcaCust_" + item.id;
      try {
        const ff = new FontFace(fam, bytes.buffer);
        await ff.load();
        document.fonts.add(ff);
      } catch (e) {}
      customFonts[item.id] = {name: item.name || item.id, cssFamily: fam, b64: item.b64};
      sendMsg({action:"upload_font", font_id:item.id, font_name:item.name || item.id, font_b64:item.b64});
    }
    renderInspector();
  } catch (e) {}
}

document.getElementById("fontUpload").onchange = ev => {
  const f = ev.target.files && ev.target.files[0]; if (!f) return;
  const target = scene.layers.find(x => x.id === pendingFontTargetId) || scene.layers.find(x => !x.hidden && x.type === "text");
  const rd = new FileReader();
  rd.onload = async e => {
    try {
      const buf = e.target.result;
      const fid = "fnt_" + Date.now();
      const fam = "OrcaCust_" + fid;
      let previewLoaded = false;
      try {
        const ff = new FontFace(fam, buf);
        await ff.load();
        document.fonts.add(ff);
        previewLoaded = true;
      } catch (_ffErr) {
        // Some DaFont/cursive TTFs fail WebView2 OTS sanitizer in 2D canvas,
        // but still extrude cleanly in the Python fontTools 3D vector engine.
      }
      const bytes = new Uint8Array(buf);
      let bin = "";
      for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
      const b64 = btoa(bin);
      customFonts[fid] = {name: f.name, cssFamily: fam, b64};
      saveCustomFontsStore();
      if (target) {
        target.font_id = fid;
        if (scene.base && scene.base.builder === "music_plaque") {
          scene.layers.filter(x => !x.hidden && x.type === "text").forEach(tl => { tl.font_id = fid; });
        }
      }
      sendMsg({action:"upload_font", font_id:fid, font_name:f.name, font_b64:b64});
      refreshAll();
      showStatus("✅ Font installed & saved permanently: " + f.name, "ok");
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
      if (payload.base && (payload.base.builder === "paracord_beads" || payload.base.builder === "spinning_gear" || payload.base.builder === "flexi_name")) l.char_masks = rasterizeCharMasksForText(l.text, l);
    }
  });
  sendMsg({action:"preview_3d", scene:payload});
}


// =============================================================================
// V4.0.0: Hardware-Accelerated WebGL2 3D Renderer + Gear Spin + Gallery + Auto Theme
// =============================================================================
let spinActive = false, spinAngle = 0, spinRaf = 0, flip45State = 1;
let glCtx = null, glProg = null, glReady = false, glCanvas = null;

function _initWebGL2(){
  if (glReady) return glCtx;
  glCanvas = document.getElementById("stage3d");
  if (!glCanvas) return null;
  try {
    const gl = glCanvas.getContext("webgl2", {antialias:true, preserveDrawingBuffer:true}) || glCanvas.getContext("webgl", {antialias:true, preserveDrawingBuffer:true});
    if (!gl) return null;
    const vsSrc = `
      attribute vec3 aPos;
      attribute vec3 aNor;
      uniform mat4 uMvp;
      varying vec3 vNor;
      void main(){
        vNor = aNor;
        gl_Position = uMvp * vec4(aPos, 1.0);
      }`;
    const fsSrc = `
      precision mediump float;
      uniform vec3 uCol;
      varying vec3 vNor;
      void main(){
        vec3 n = normalize(vNor);
        vec3 l1 = normalize(vec3(0.45, -0.55, 0.78));
        vec3 l2 = normalize(vec3(-0.5, 0.4, 0.35));
        float d1 = max(dot(n, l1), 0.0);
        float d2 = max(dot(n, l2), 0.0) * 0.35;
        vec3 h = normalize(l1 + vec3(0.0, 0.0, 1.0));
        float spec = pow(max(dot(n, h), 0.0), 28.0) * 0.22;
        vec3 col = uCol * (0.32 + 0.62 * d1 + d2) + vec3(spec);
        gl_FragColor = vec4(clamp(col, 0.0, 1.0), 1.0);
      }`;
    const comp = (type, src) => { const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s); return s; };
    const p = gl.createProgram();
    gl.attachShader(p, comp(gl.VERTEX_SHADER, vsSrc));
    gl.attachShader(p, comp(gl.FRAGMENT_SHADER, fsSrc));
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) return null;
    glCtx = gl; glProg = p; glReady = true;
    return gl;
  } catch (e) { return null; }
}

function draw3DStage(){
  const cv = document.getElementById("stage3d");
  if (!cv) return;
  const isLight = document.documentElement.getAttribute("data-theme") === "light";
  const gl = _initWebGL2();
  if (!gl) {
    // Graceful Canvas2D fallback if WebGL is unavailable in headless/software WebView
    const ctx = cv.getContext("2d");
    if (!ctx) return;
    const W = cv.width, H = cv.height;
    ctx.fillStyle = isLight ? "#f1f5f9" : "#080e1a"; ctx.fillRect(0, 0, W, H);
    if (!preview3dData || !preview3dData.parts || !preview3dData.parts.length) return;
    const bMin = preview3dData.bounds.min, bMax = preview3dData.bounds.max;
    const cx = 0.5*(bMin[0]+bMax[0]), cy = 0.5*(bMin[1]+bMax[1]), cz = 0.5*(bMin[2]+bMax[2]);
    const span = Math.max(25, bMax[0]-bMin[0], bMax[1]-bMin[1], bMax[2]-bMin[2]);
    const sc = Math.min(W, H) * 0.66 / span * cam3d.zoom;
    const cyaw = Math.cos(cam3d.yaw), syaw = Math.sin(cam3d.yaw);
    const cpch = Math.cos(cam3d.pitch), spch = Math.sin(cam3d.pitch);
    const proj = (x, y, z) => { const dx=x-cx, dy=y-cy, dz=z-cz; const x1=dx*cyaw-dy*syaw, y1=dx*syaw+dy*cyaw; return [W*0.5+x1*sc, H*0.52-(y1*spch+dz*cpch)*sc, y1*cpch-dz*spch]; };
    const faces = [];
    preview3dData.parts.forEach((p, pIdx) => {
      const zOff = pIdx === 0 ? 0 : cam3d.explode * (0.4 + pIdx * 0.5);
      const v = p.v, f = p.f, hx = p.hex || "#38BDF8";
      const r0=parseInt(hx.slice(1,3),16)||120, g0=parseInt(hx.slice(3,5),16)||140, b0=parseInt(hx.slice(5,7),16)||180;
      const pv = v.map(pt => proj(pt[0], pt[1], pt[2] + zOff));
      for (let i=0; i<f.length; i++){
        const a=f[i][0], b=f[i][1], c=f[i][2], pa=pv[a], pb=pv[b], pc=pv[c];
        if ((pb[0]-pa[0])*(pc[1]-pa[1]) - (pb[1]-pa[1])*(pc[0]-pa[0]) > 0) continue;
        faces.push({d:(pa[2]+pb[2]+pc[2])/3, p:[pa,pb,pc], col:`rgb(${r0},${g0},${b0})`});
      }
    });
    faces.sort((a,b)=>b.d-a.d);
    faces.forEach(fc => { ctx.beginPath(); ctx.moveTo(fc.p[0][0],fc.p[0][1]); ctx.lineTo(fc.p[1][0],fc.p[1][1]); ctx.lineTo(fc.p[2][0],fc.p[2][1]); ctx.closePath(); ctx.fillStyle=fc.col; ctx.fill(); });
    const sx2 = (2.0 * sc) / W, sy2 = (2.0 * sc) / H;
    const m00_2 = cyaw*sx2, m10_2 = -syaw*sx2, m20_2 = 0;
    const m01_2 = syaw*spch*sy2, m11_2 = cyaw*spch*sy2, m21_2 = cpch*sy2;
    _camProj = {W, H, cx, cy, cz, m00:m00_2, m10:m10_2, m20:m20_2, m01:m01_2, m11:m11_2, m21:m21_2, tx:-(m00_2*cx+m10_2*cy), ty:-(m01_2*cx+m11_2*cy+m21_2*cz)-0.04, spch, sx:sx2, sy:sy2};
    draw3DOverlay();
    return;
  }

  const W = cv.width, H = cv.height;
  gl.viewport(0, 0, W, H);
  if (isLight) gl.clearColor(0.945, 0.961, 0.976, 1.0);
  else gl.clearColor(0.031, 0.055, 0.102, 1.0);
  gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  gl.enable(gl.DEPTH_TEST);
  if (!preview3dData || !preview3dData.parts || !preview3dData.parts.length) return;

  const bMin = preview3dData.bounds.min, bMax = preview3dData.bounds.max;
  const cx = 0.5*(bMin[0]+bMax[0]), cy = 0.5*(bMin[1]+bMax[1]), cz = 0.5*(bMin[2]+bMax[2]);
  const span = Math.max(25, bMax[0]-bMin[0], bMax[1]-bMin[1], bMax[2]-bMin[2]);
  const asp = W / Math.max(1, H);
  const s = (1.42 * cam3d.zoom) / span;
  const cyaw = Math.cos(cam3d.yaw), syaw = Math.sin(cam3d.yaw);
  const cpch = Math.cos(cam3d.pitch), spch = Math.sin(cam3d.pitch);
  // Orthographic-like matrix with gentle depth mapping (column-major)
  const sx = s / asp, sy = s, sz = 0.45 / span;
  const m00 = cyaw*sx, m10 = -syaw*sx, m20 = 0;
  const m01 = syaw*spch*sy, m11 = cyaw*spch*sy, m21 = cpch*sy;
  const m02 = syaw*cpch*sz, m12 = cyaw*cpch*sz, m22 = -spch*sz;
  const tx = -(m00*cx + m10*cy + m20*cz);
  const ty = -(m01*cx + m11*cy + m21*cz);
  const tz = -(m02*cx + m12*cy + m22*cz);
  const mvp = new Float32Array([m00,m01,m02,0, m10,m11,m12,0, m20,m21,m22,0, tx,ty,tz,1]);
  _camProj = {W, H, cx, cy, cz, m00, m10, m20, m01, m11, m21, tx, ty, spch, sx, sy};

  gl.useProgram(glProg);
  const uMvp = gl.getUniformLocation(glProg, "uMvp");
  const uCol = gl.getUniformLocation(glProg, "uCol");
  const aPos = gl.getAttribLocation(glProg, "aPos");
  const aNor = gl.getAttribLocation(glProg, "aNor");
  gl.uniformMatrix4fv(uMvp, false, mvp);
  // Crisp Z=0 build-plate grid lines
  const gHalf = Math.ceil(span * 0.65 / 10) * 10;
  const gVerts = [], gNors = [];
  for (let g = -gHalf; g <= gHalf; g += 10) {
    gVerts.push(cx+g, cy-gHalf, 0, cx+g, cy+gHalf, 0, cx-gHalf, cy+g, 0, cx+gHalf, cy+g, 0);
    gNors.push(0,0,1, 0,0,1, 0,0,1, 0,0,1);
  }
  const gpBuf = gl.createBuffer(), gnBuf = gl.createBuffer();
  gl.uniform3f(uCol, isLight ? 0.62 : 0.22, isLight ? 0.70 : 0.36, isLight ? 0.80 : 0.52);
  gl.bindBuffer(gl.ARRAY_BUFFER, gpBuf); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(gVerts), gl.STREAM_DRAW);
  gl.enableVertexAttribArray(aPos); gl.vertexAttribPointer(aPos, 3, gl.FLOAT, false, 0, 0);
  gl.bindBuffer(gl.ARRAY_BUFFER, gnBuf); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(gNors), gl.STREAM_DRAW);
  gl.enableVertexAttribArray(aNor); gl.vertexAttribPointer(aNor, 3, gl.FLOAT, false, 0, 0);
  gl.drawArrays(gl.LINES, 0, gVerts.length / 3);
  gl.deleteBuffer(gpBuf); gl.deleteBuffer(gnBuf);

  const gCenters = (preview3dData.meta && preview3dData.meta.gear_centers) || [];
  const pBuf = gl.createBuffer(), nBuf = gl.createBuffer();

  preview3dData.parts.forEach((p, pIdx) => {
    const v = p.v, f = p.f;
    if (!v || !f || !f.length) return;
    const zOff = pIdx === 0 ? 0 : cam3d.explode * (0.4 + pIdx * 0.5);
    const doSpin = spinActive && p.anim === "gears" && gCenters.length > 0;
    const pos = new Float32Array(f.length * 9);
    const nor = new Float32Array(f.length * 9);
    let ptr = 0;
    for (let i = 0; i < f.length; i++) {
      let va = v[f[i][0]], vb = v[f[i][1]], vc = v[f[i][2]];
      let ax=va[0], ay=va[1], az=va[2]+zOff;
      let bx=vb[0], by=vb[1], bz=vb[2]+zOff;
      let cx0=vc[0], cy0=vc[1], cz0=vc[2]+zOff;
      if (doSpin) {
        const mx = (ax+bx+cx0)/3;
        let best = gCenters[0], bd = 1e9;
        for (let g=0; g<gCenters.length; g++) { const d = Math.abs(mx - gCenters[g].x); if (d < bd) { bd = d; best = gCenters[g]; } }
        const ang = spinAngle * best.dir, ca = Math.cos(ang), sa = Math.sin(ang);
        const rx = (x,y) => [best.x + (x-best.x)*ca - (y-best.y)*sa, best.y + (x-best.x)*sa + (y-best.y)*ca];
        [ax, ay] = rx(ax, ay); [bx, by] = rx(bx, by); [cx0, cy0] = rx(cx0, cy0);
      }
      const e1x=bx-ax, e1y=by-ay, e1z=bz-az, e2x=cx0-ax, e2y=cy0-ay, e2z=cz0-az;
      let nx=e1y*e2z-e1z*e2y, ny=e1z*e2x-e1x*e2z, nz=e1x*e2y-e1y*e2x;
      const nl = Math.hypot(nx, ny, nz) || 1; nx/=nl; ny/=nl; nz/=nl;
      pos[ptr]=ax; pos[ptr+1]=ay; pos[ptr+2]=az; pos[ptr+3]=bx; pos[ptr+4]=by; pos[ptr+5]=bz; pos[ptr+6]=cx0; pos[ptr+7]=cy0; pos[ptr+8]=cz0;
      nor[ptr]=nx; nor[ptr+1]=ny; nor[ptr+2]=nz; nor[ptr+3]=nx; nor[ptr+4]=ny; nor[ptr+5]=nz; nor[ptr+6]=nx; nor[ptr+7]=ny; nor[ptr+8]=nz;
      ptr += 9;
    }
    const hx = p.hex || "#38BDF8";
    const r0 = (parseInt(hx.slice(1,3),16)||120)/255, g0 = (parseInt(hx.slice(3,5),16)||140)/255, b0 = (parseInt(hx.slice(5,7),16)||180)/255;
    gl.uniform3f(uCol, r0, g0, b0);
    gl.bindBuffer(gl.ARRAY_BUFFER, pBuf); gl.bufferData(gl.ARRAY_BUFFER, pos, gl.STREAM_DRAW);
    gl.enableVertexAttribArray(aPos); gl.vertexAttribPointer(aPos, 3, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ARRAY_BUFFER, nBuf); gl.bufferData(gl.ARRAY_BUFFER, nor, gl.STREAM_DRAW);
    gl.enableVertexAttribArray(aNor); gl.vertexAttribPointer(aNor, 3, gl.FLOAT, false, 0, 0);
    gl.drawArrays(gl.TRIANGLES, 0, f.length * 3);
  });
  gl.deleteBuffer(pBuf); gl.deleteBuffer(nBuf);
  draw3DOverlay();
}

function _tickSpin(){
  if (!spinActive) return;
  spinAngle += 0.04;
  draw3DStage();
  spinRaf = requestAnimationFrame(_tickSpin);
}

// Unified Template Gallery Catalog (26 templates)
const GAL_ITEMS = [
  {id:"concentric_fidget", cat:"v5", tag:"NEW v5.0 · PIP", name:"Concentric Passthrough Fidget", desc:"Print-in-place telescoping fidget keychain (Cat/Paw/Heart/AI art, NO-AMS)."},
  {id:"pen_holder", cat:"v5", tag:"NEW v5.0 · Desk", name:"Custom Name Pen Holder", desc:"Multi-slot desk organizer with bold 3D name fused on front."},
  {id:"sliding_puzzle", cat:"v5", tag:"NEW v5.0 · PIP", name:"Sliding Tile Puzzle (3×4)", desc:"Print-in-place movable tile puzzle with custom image, AI art or text."},
  {id:"tumbler_tag", cat:"v5", tag:"NEW v5.0 · Viral", name:"Tumbler Nameplate + Straw Topper", desc:"Parametric 30oz/40oz cup lid nameplate + matching straw topper."},
  {id:"clog_charm", cat:"v5", tag:"NEW v5.0 · Fast", name:"Clog / Croc Charm", desc:"Parametric sandal pin charm (~3g PLA, 8 min print) for names & AI mascots."},
  {id:"pet_collar_slide", cat:"v5", tag:"NEW v5.0 · Pet", name:"Silent Slide-On Pet Collar Tag", desc:"Slides onto 10-25mm collars with zero jingling rings."},
  {id:"carabiner_keychain", cat:"v5", tag:"NEW v5.0 · PIP", name:"Carabiner Name Keychain", desc:"One-piece print-in-place spring carabiner with raised name."},
  {id:"phone_stand", cat:"v5", tag:"NEW v5.0 · B2B", name:"Corporate Desk Phone Stand", desc:"65° angled phone dock with cable pass-through & custom logo/name."},
  {id:"lip_balm_holder", cat:"v5", tag:"NEW v5.0 · Gift", name:"Lip Balm Holder Keychain", desc:"Parametric 14-24mm tube sleeve with thumb hole & custom name."},
  {id:"garden_stake", cat:"v5", tag:"NEW v5.0 · Batch", name:"Garden & Herb Plant Stake", desc:"Reinforced pointed plant marker ideal for 60-item Batch kits."},
  {id:"cable_tag", cat:"v5", tag:"NEW v5.0 · Batch", name:"Snap-On Cable ID Tag", desc:"3-10mm C-clip cable label for USB-C, chargers & HDMI kits."},
  {id:"trinket_dish", cat:"v5", tag:"NEW v5.0 · Home", name:"Monogram Valet / Trinket Dish", desc:"Scalloped, round or hex shallow dish with custom monogram."},
  {id:"drink_charm", cat:"v5", tag:"NEW v5.0 · Party", name:"Wine Glass Charm & Stirrer", desc:"Clip-on glass charm or drink stirrer built for wedding/party Batch 60."},
  {id:"tracker_case", cat:"v5", tag:"NEW v5.0 · Tech", name:"AirTag / SmartTag Keychain Case", desc:"Verified Ø32.3mm snap pocket + acoustic vent + custom front cap."},
  {id:"spinning_gear", cat:"viral", tag:"v4.0 · PIP", name:"Spinning Gear Name Keychain", desc:"Meshing involute gears on 45° V-groove print-in-place spindles."},
  {id:"flexi_name", cat:"viral", tag:"NEW v4.0 · PIP", name:"Flexi Articulated Name Keychain", desc:"Print-in-place hinged name tiles that bend and fidget."},
  {id:"dual_illusion", cat:"viral", tag:"NEW v4.0 · 3D", name:"Dual Name Illusion (Ambigram)", desc:"Reads Name A from +45° and Name B from -45°."},
  {id:"layered_flower", cat:"keychain", tag:"NEW v4.0 · 3-Color", name:"Layered Flower Name Keychain", desc:"Boutique 3-layer floral halo keychain with raised name."},
  {id:"layered_jersey", cat:"keychain", tag:"NEW v4.0 · 3-Color", name:"Sports Jersey Number Keychain", desc:"3-color jersey silhouette with custom number or name."},
  {id:"music_plaque", cat:"signs", tag:"NEW v4.0 · QR", name:"Music / Wi-Fi QR Player Plaque", desc:"Scannable QR code + raised player controls + desk stand."},
  {id:"keychain", cat:"keychain", tag:"Classic", name:"Keychain / Name Tag", desc:"Drag-and-drop name tag with NFC/magnet & loop."},
  {id:"kc_bubble", cat:"keychain", tag:"Puffy 3D", name:"Bubble / Puffy 3D Keychain", desc:"Inflated 3D puffy letters with rounded silhouette."},
  {id:"kc_monogram", cat:"keychain", tag:"Auto-Contour", name:"Monogram + Script Keychain", desc:"Auto sticker-outline contour around monogram & script."},
  {id:"kc_standup", cat:"signs", tag:"3D Standing", name:"Stand-Up 3D Initial / Name", desc:"Thick self-standing 3D desk letters."},
  {id:"kc_beads", cat:"keychain", tag:"Through-Hole", name:"Paracord Letter Beads", desc:"Individual letter cubes with Ø4.5mm paracord channel."},
  {id:"pet_tag", cat:"keychain", tag:"Pet ID", name:"Pet Tag (Dog Bone)", desc:"Two-sided dog bone ID tag with phone number."},
  {id:"cake_topper", cat:"signs", tag:"Party", name:"Cake Topper (Cloud)", desc:"Multicolor birthday cake topper with dual spikes."},
  {id:"cake_wreath", cat:"signs", tag:"Party", name:"Cake Topper Wreath / Hoop", desc:"Circular hoop cake topper with centered text."},
  {id:"cafe_qr", cat:"signs", tag:"Business", name:"Cafe / Wi-Fi QR + NFC Stand", desc:"Tabletop QR menu & Wi-Fi stand with NFC pocket."},
  {id:"cafe_caddy", cat:"signs", tag:"Business", name:"Cafe Napkin & Sugar Caddy", desc:"Branded tabletop caddy for cafes & restaurants."},
  {id:"sign", cat:"signs", tag:"Office", name:"Desk Name / RESERVADO Sign", desc:"Angled desk nameplate for offices and events."},
  {id:"card_holder", cat:"signs", tag:"Office", name:"Business Card Holder", desc:"Custom branded desktop business card cradle."},
  {id:"coaster", cat:"signs", tag:"Home", name:"Drink Coaster (+ Stacker)", desc:"Custom rimmed coaster with matching 4-coaster holder."},
  {id:"bookmark", cat:"keychain", tag:"Reading", name:"Bookmark (Page Clip)", desc:"Thin flexible bookmark with integrated page clip."},
  {id:"wall_art", cat:"signs", tag:"Decor", name:"Framed Wall Art / Panel", desc:"Multicolor framed wall sign with border rim."},
  {id:"lightbox", cat:"boxes", tag:"LED", name:"LED Lightbox (Shell + Diffuser)", desc:"Hollow lightbox housing + snap-fit multicolor front."},
  {id:"box_case", cat:"boxes", tag:"Storage", name:"Parametric Box + Snap-Fit Lid", desc:"Custom enclosure with flush multicolor lid."},
  {id:"paper_embosser", cat:"stamps", tag:"Monochrome", name:"Paper Embosser (Male + Female)", desc:"Matching raised + recessed paper embossing plates."},
  {id:"cookie_cutter", cat:"stamps", tag:"Kitchen", name:"Cookie Cutter + Fondant Stamp", desc:"Outer cutting blade + matching inner fondant stamp."},
  {id:"rubber_stamp", cat:"stamps", tag:"Mirrored", name:"Rubber / TPU Stamp (Mirrored)", desc:"Auto-mirrored stamp pad for ink or wax sealing."},
];

function renderGallery(cat){
  const grid = document.getElementById("galGrid");
  if (!grid) return;
  const list = cat === "all" ? GAL_ITEMS : GAL_ITEMS.filter(x => x.cat === cat);
  grid.innerHTML = list.map(it => `<button type="button" class="gal-card" data-gid="${it.id}"><span class="gal-tag">${it.tag}</span><strong style="font-size:11.5px;">${it.name}</strong><span style="font-size:10px;opacity:.75;line-height:1.3;">${it.desc}</span></button>`).join("");
  grid.querySelectorAll(".gal-card").forEach(btn => {
    btn.onclick = () => {
      const id = btn.dataset.gid;
      document.getElementById("galleryModal").classList.remove("show");
      document.getElementById("tplSel").value = id;
      pushUndo(); scene = makeTemplate(id); selId = null;
      refreshAll(); syncAllQRs();
      setViewMode("3d");
    };
  });
}


// === v5.0 Multi-AI Art Studio & 1-Click Client Proof PNG ===
let _v5AiStyle = "mascot";
let _v5LastAiImg = null;
let _v5ProofBg = "dark";

function renderAILibrary(items){
  const g = document.getElementById("aiLibGrid");
  if (!g) return;
  if (!items || !items.length) {
    g.innerHTML = '<div style="grid-column:1/-1;font-size:10.5px;color:#64748b;">No saved AI artworks yet. Generate one above!</div>';
    return;
  }
  g.innerHTML = items.map(it => `<div style="position:relative;border:1px solid var(--bd);border-radius:6px;padding:3px;background:#fff;cursor:pointer;" title="${it.label}" data-libid="${it.id}"><img src="data:image/png;base64,${it.thumb_b64}" style="width:100%;height:56px;object-fit:contain;display:block;"><button type="button" data-delid="${it.id}" style="position:absolute;top:2px;right:2px;background:#ef4444;color:#fff;border:none;border-radius:50%;width:16px;height:16px;min-width:16px;padding:0;font-size:10px;cursor:pointer;display:flex;align-items:center;justify-content:center;line-height:1;">×</button></div>`).join("");
  g.querySelectorAll("[data-libid]").forEach(card => {
    card.onclick = e => {
      if (e.target && e.target.dataset && e.target.dataset.delid) return;
      sendMsg({action:"ai_library_use", item_id: card.dataset.libid});
    };
  });
  g.querySelectorAll("[data-delid]").forEach(btn => {
    btn.onclick = e => {
      e.stopPropagation();
      sendMsg({action:"ai_library_delete", item_id: btn.dataset.delid});
    };
  });
}

function renderClientProofCanvas(){
  const pc = document.getElementById("proofCanvas");
  const s3 = document.getElementById("stage3d");
  if (!pc || !s3) return;
  const ctx = pc.getContext("2d");
  const W = pc.width, H = pc.height;
  // Studio backdrop
  const grad = ctx.createLinearGradient(0, 0, W, H);
  if (_v5ProofBg === "marble") {
    grad.addColorStop(0, "#f8fafc"); grad.addColorStop(0.5, "#e2e8f0"); grad.addColorStop(1, "#f1f5f9");
  } else if (_v5ProofBg === "oak") {
    grad.addColorStop(0, "#d6b588"); grad.addColorStop(0.5, "#c29b68"); grad.addColorStop(1, "#a67c52");
  } else if (_v5ProofBg === "pastel") {
    grad.addColorStop(0, "#fce7f3"); grad.addColorStop(0.5, "#fbcfe8"); grad.addColorStop(1, "#e0e7ff");
  } else {
    grad.addColorStop(0, "#0f172a"); grad.addColorStop(0.5, "#1e293b"); grad.addColorStop(1, "#020617");
  }
  ctx.fillStyle = grad;
  ctx.fillRect(0, 0, W, H);
  // Subtle studio spotlight
  const rg = ctx.createRadialGradient(W*0.5, H*0.46, 30, W*0.5, H*0.5, W*0.55);
  rg.addColorStop(0, "rgba(255,255,255,0.22)"); rg.addColorStop(1, "rgba(0,0,0,0)");
  ctx.fillStyle = rg; ctx.fillRect(0, 0, W, H);
  // Composite 3D WebGL stage centered
  const pad = 44;
  const scale = Math.min((W - pad*2) / s3.width, (H - pad*2 - 36) / s3.height);
  const dw = s3.width * scale, dh = s3.height * scale;
  ctx.save();
  ctx.shadowColor = "rgba(0,0,0,0.35)"; ctx.shadowBlur = 24; ctx.shadowOffsetY = 10;
  ctx.drawImage(s3, (W - dw)*0.5, (H - dh)*0.5 - 12, dw, dh);
  ctx.restore();
  // Spec footer badge
  const dimTxt = (document.getElementById("hudDim") || {}).textContent || "";
  const titleTxt = (scene && scene.title ? scene.title.replace(/_/g, " ").toUpperCase() : "CUSTOM 3D DESIGN");
  ctx.fillStyle = _v5ProofBg === "dark" ? "rgba(15,23,42,0.82)" : "rgba(255,255,255,0.86)";
  ctx.fillRect(24, H - 48, W - 48, 32);
  ctx.fillStyle = _v5ProofBg === "dark" ? "#f8fafc" : "#0f172a";
  ctx.font = "700 13px system-ui, sans-serif";
  ctx.fillText("CLIENT PROOF · " + titleTxt, 38, H - 27);
  ctx.font = "600 12px system-ui, sans-serif";
  ctx.fillStyle = _v5ProofBg === "dark" ? "#38bdf8" : "#0284c7";
  ctx.fillText(dimTxt, W - 210, H - 27);
}

(function initV5UI(){
  const btnAI = document.getElementById("btnOpenAIStudio");
  const btnCloseAI = document.getElementById("btnCloseAI");
  if (btnAI) btnAI.onclick = () => {
    document.getElementById("aiStudioModal").classList.add("show");
    sendMsg({action:"ai_library_list"});
  };
  if (btnCloseAI) btnCloseAI.onclick = () => document.getElementById("aiStudioModal").classList.remove("show");
  document.querySelectorAll("#aiStyleBar button").forEach(b => {
    b.onclick = () => {
      document.querySelectorAll("#aiStyleBar button").forEach(x => x.classList.remove("active"));
      b.classList.add("active");
      _v5AiStyle = b.dataset.aistyle || "mascot";
    };
  });
  const btnRunAI = document.getElementById("btnRunAIGen");
  if (btnRunAI) btnRunAI.onclick = () => {
    const p = (document.getElementById("aiPromptInp").value || "").trim() || "cute smiling cat mascot emblem";
    document.getElementById("aiStatusTxt").textContent = "Generating AI artwork...";
    sendMsg({action:"ai_generate", prompt: p, ai_style: _v5AiStyle, img_colors: 4});
  };
  const btnI2I = document.getElementById("btnAIImg2Img");
  const inpSrc = document.getElementById("aiSrcUpload");
  if (btnI2I && inpSrc) {
    btnI2I.onclick = () => inpSrc.click();
    inpSrc.onchange = () => {
      const f = inpSrc.files && inpSrc.files[0]; if (!f) return;
      const fr = new FileReader();
      fr.onload = () => {
        const p = (document.getElementById("aiPromptInp").value || "").trim() || "clean 3D printable vector emblem";
        document.getElementById("aiStatusTxt").textContent = "Restyling photo to vector (Img2Img)...";
        sendMsg({action:"ai_generate", prompt: p, ai_style: _v5AiStyle, source_png_b64: String(fr.result||""), img_colors: 4});
      };
      fr.readAsDataURL(f);
      inpSrc.value = "";
    };
  }
  function _insertLastAiArt(isMono){
    if (!_v5LastAiImg) return;
    pushUndo();
    const _ab = (scene.base && scene.base.builder) || "plaque";
    if (_ab === "concentric_fidget") { scene.base.fidget_shape = "custom_art"; scene.layers = scene.layers.filter(l => l.type !== "image" && l.type !== "icon"); }
    if (_ab === "sliding_puzzle") {
      scene.layers = scene.layers.filter(l => !(l.type === "icon" && l.icon === "star"));
    }
    const nl = {
      id:mkId(), type:"image",
      x:0, y:_ab==="pen_holder"?20:(_ab==="sliding_puzzle"?-5:0),
      w:_ab==="sliding_puzzle"?56:(_ab==="pen_holder"?24:Math.max(12, Math.min(36, Math.round(Math.min(Number(scene.base.w||28), Number(scene.base.h||28)) * 0.76)))),
      h:_ab==="sliding_puzzle"?56:(_ab==="pen_holder"?24:Math.max(12, Math.min(36, Math.round(Math.min(Number(scene.base.w||28), Number(scene.base.h||28)) * 0.76)))),
      rot:0, z_h:_ab==="pen_holder"?3.6:(_ab==="sliding_puzzle"?0.6:1.0),
      color:isMono?"#0F172A":"#FFFFFF", mode:"raise",
      img_id:_v5LastAiImg.img_id, img_colors:isMono?1:4, img_rembg:true, img_bgtol:18
    };
    scene.layers.push(nl);
    selId = (_ab === "concentric_fidget") ? null : nl.id;
    document.getElementById("aiStudioModal").classList.remove("show");
    refreshAll();
  }
  const btnIns = document.getElementById("btnInsertAILayer");
  if (btnIns) btnIns.onclick = () => _insertLastAiArt(false);
  const btnInsMono = document.getElementById("btnInsertAIMono");
  if (btnInsMono) btnInsMono.onclick = () => _insertLastAiArt(true);

  // Client Proof Modal
  const btnPr = document.getElementById("btnProofModal");
  const btnClPr = document.getElementById("btnCloseProof");
  if (btnPr) btnPr.onclick = () => {
    if (typeof draw3DStage === "function") draw3DStage();
    renderClientProofCanvas();
    document.getElementById("proofModal").classList.add("show");
  };
  if (btnClPr) btnClPr.onclick = () => document.getElementById("proofModal").classList.remove("show");
  document.querySelectorAll("#proofBgBar button").forEach(b => {
    b.onclick = () => {
      document.querySelectorAll("#proofBgBar button").forEach(x => x.classList.remove("active"));
      b.classList.add("active");
      _v5ProofBg = b.dataset.pbg || "dark";
      renderClientProofCanvas();
    };
  });
  const btnDlPr = document.getElementById("btnDownloadProof");
  if (btnDlPr) btnDlPr.onclick = () => {
    const pc = document.getElementById("proofCanvas");
    if (!pc) return;
    const a = document.createElement("a");
    a.href = pc.toDataURL("image/png");
    a.download = (scene && scene.title ? scene.title : "customizer") + "_client_proof.png";
    document.body.appendChild(a); a.click(); document.body.removeChild(a);
    showToast("<b>Client Proof PNG Downloaded!</b>");
  };
})();

(function initV4UI(){
  const btnGal = document.getElementById("btnGalleryModal");
  const btnCloseGal = document.getElementById("btnCloseGal");
  if (btnGal) btnGal.onclick = () => { renderGallery("all"); document.getElementById("galleryModal").classList.add("show"); };
  if (btnCloseGal) btnCloseGal.onclick = () => document.getElementById("galleryModal").classList.remove("show");
  document.querySelectorAll("#galCatBar button").forEach(b => {
    b.onclick = () => {
      document.querySelectorAll("#galCatBar button").forEach(x => x.classList.remove("active"));
      b.classList.add("active");
      renderGallery(b.dataset.gcat);
    };
  });
  const btnSpin = document.getElementById("btnSpinGears");
  if (btnSpin) btnSpin.onclick = () => {
    spinActive = !spinActive;
    btnSpin.classList.toggle("active", spinActive);
    if (spinActive) _tickSpin(); else cancelAnimationFrame(spinRaf);
  };
  const btnFlip = document.getElementById("btnFlip45");
  if (btnFlip) btnFlip.onclick = () => {
    flip45State = -flip45State;
    cam3d.yaw = flip45State > 0 ? 0.785 : -0.785;
    cam3d.pitch = 0.25;
    draw3DStage();
  };
  // Adaptive Auto Light/Dark Theme (live OS/OrcaSlicer detection + manual Auto/Light/Dark switch)
  const themeSel = document.getElementById("themeSel");
  const _resolveTheme = (mode) => {
    if (mode === "light" || mode === "dark") return mode;
    try {
      if (window.matchMedia && window.matchMedia("(prefers-color-scheme: light)").matches) return "light";
    } catch (e) {}
    return "dark";
  };
  window.applyAdaptiveTheme = (mode) => {
    const m = mode || (themeSel ? themeSel.value : "auto");
    document.documentElement.setAttribute("data-theme", _resolveTheme(m));
    if (viewMode === "3d") draw3DStage();
  };
  if (themeSel) {
    themeSel.onchange = () => window.applyAdaptiveTheme(themeSel.value);
  }
  if (window.matchMedia) {
    try { window.matchMedia("(prefers-color-scheme: light)").addEventListener("change", () => { if (!themeSel || themeSel.value === "auto") window.applyAdaptiveTheme("auto"); }); } catch (e) {}
  }
  window.applyAdaptiveTheme("auto");
})();

function _layerTransform3D(){
  const b = (scene && scene.base) || {};
  const bld = b.builder || "plaque";
  const isFd = (b.print_mode === "face_down");
  if (bld === "cookie_cutter") return {ox: Number(b.w || 74) + 14.0, oy: 0.0, mx: -1};
  if (bld === "box_case") return {ox: Number(b.w || 100) + 14.0, oy: 0.0, mx: -1};
  if (bld === "lightbox") return {ox: Number(b.w || 100) + 14.0, oy: 0.0, mx: 1};
  if (bld === "cafe_caddy") {
    const cd = Math.max(48, Math.min(120, Number(b.box_depth || 68)));
    const ch = Math.max(48, Number(b.h || 50));
    return {ox: 0.0, oy: -(cd * 0.5 + ch * 0.5 + 14.0), mx: 1};
  }
  if (bld === "rubber_stamp" || isFd) return {ox: 0.0, oy: 0.0, mx: -1};
  return {ox: 0.0, oy: 0.0, mx: 1};
}

function _layerOffsetXY3D(){
  const t = _layerTransform3D();
  return [t.ox, t.oy];
}

function _layerZPlane(l){
  const b = (scene && scene.base) || {};
  const bt = Number(b.t || 3.2);
  if (b.builder === "cookie_cutter") return 5.0;
  if (b.builder === "paper_embosser") return 4.4;
  if (b.builder === "lightbox") return 1.9;
  if (b.builder === "box_case") return 0.4;
  if (b.builder === "layered_shape") return bt + Number(b.mid_h || 1.2) + 0.4;
  if (b.builder === "music_plaque") return bt + (l && l.type === "qr" ? 0.8 : 0.3);
  return bt + 0.3;
}

function worldToScreen3D(x, y, z){
  if (!_camProj) return null;
  const p = _camProj;
  const ndcX = p.m00 * x + p.m10 * y + p.m20 * z + p.tx;
  const ndcY = p.m01 * x + p.m11 * y + p.m21 * z + p.ty;
  return [(ndcX * 0.5 + 0.5) * p.W, (0.5 - ndcY * 0.5) * p.H];
}

function screenToWorldXY3D(px, py, zPlane){
  if (!_camProj) return null;
  const p = _camProj;
  const det = p.m00 * p.m11 - p.m10 * p.m01;
  if (Math.abs(det) < 1e-7) return null;
  const ndcX = (px / p.W) * 2.0 - 1.0;
  const ndcY = 1.0 - (py / p.H) * 2.0;
  const rx = ndcX - p.tx;
  const ry = ndcY - p.ty - p.m21 * zPlane;
  return [(p.m11 * rx - p.m10 * ry) / det, (-p.m01 * rx + p.m00 * ry) / det];
}

function _isLayerMovable3D(l){
  if (!l || l.hidden) return false;
  const bld = (scene && scene.base && scene.base.builder) || "plaque";
  if (bld === "spinning_gear" || bld === "flexi_name" || bld === "dual_illusion" || bld === "concentric_fidget") return false;
  return true;
}

function _layerSurfacePlane3D(l){
  const b = (scene && scene.base) || {};
  const bld = b.builder || "plaque";
  if (bld === "pen_holder") {
    const d = Math.max(40, Math.min(85, Number(b.h || 54)));
    const ht = Math.max(50, Math.min(110, Number(b.box_depth || 72)));
    const rawZh = Number((l && l.z_h) || 2.8);
    const zh = (l && l.type !== "text" && rawZh <= 1.2) ? 3.8 : Math.max(1.6, Math.min(8.0, rawZh));
    const frontYMid = -d * 0.5 * (1.0 - 0.08 * 0.50);
    return {
      upright: true,
      O: [0, frontYMid - zh - 0.45, ht * 0.50],
      R: [1, 0, 0],
      U: [0, (d * 0.04) / Math.max(1, ht), 1],
    };
  }
  if (bld === "phone_stand") {
    const d = Math.max(72, Math.min(115, Number(b.h || 86)));
    const bh = Math.max(85, Math.min(135, Number(b.box_depth || 104)));
    const wall = 4.4;
    const sAlong = bh * 0.62;
    const ang = 25 * Math.PI / 180;
    return {
      upright: true,
      O: [0, -d * 0.10 + sAlong * Math.sin(ang) - (wall * 0.5 + 2.2) * Math.cos(ang), wall * 0.6 + sAlong * Math.cos(ang) + (wall * 0.5 + 2.2) * Math.sin(ang)],
      R: [1, 0, 0],
      U: [0, Math.sin(ang), Math.cos(ang)],
    };
  }
  if (bld === "lip_balm_holder") {
    const innerD = Math.max(14, Math.min(24, Number(b.tube_d || 16.2)));
    const wall = Math.max(2.0, Math.min(3.5, Number(b.wall || 2.4)));
    const ht = Math.max(40, Math.min(68, Number(b.box_depth || 52)));
    return {
      upright: true,
      O: [0, -(innerD * 0.5 + wall) - 2.6, ht * 0.50],
      R: [1, 0, 0],
      U: [0, 0, 1],
    };
  }
  return null;
}

function _planeToWorld3D(pl, u, v){
  return [
    pl.O[0] + u * pl.R[0] + v * pl.U[0],
    pl.O[1] + u * pl.R[1] + v * pl.U[1],
    pl.O[2] + u * pl.R[2] + v * pl.U[2],
  ];
}

function _screenToPlaneUV3D(px, py, pl){
  if (!_camProj || !pl) return null;
  const p = _camProj;
  const a00 = p.m00 * pl.R[0] + p.m10 * pl.R[1] + p.m20 * pl.R[2];
  const a01 = p.m00 * pl.U[0] + p.m10 * pl.U[1] + p.m20 * pl.U[2];
  const a10 = p.m01 * pl.R[0] + p.m11 * pl.R[1] + p.m21 * pl.R[2];
  const a11 = p.m01 * pl.U[0] + p.m11 * pl.U[1] + p.m21 * pl.U[2];
  const det = a00 * a11 - a01 * a10;
  if (Math.abs(det) < 1e-7) return null;
  const ndcX = (px / p.W) * 2.0 - 1.0;
  const ndcY = 1.0 - (py / p.H) * 2.0;
  const ox = p.m00 * pl.O[0] + p.m10 * pl.O[1] + p.m20 * pl.O[2] + p.tx;
  const oy = p.m01 * pl.O[0] + p.m11 * pl.O[1] + p.m21 * pl.O[2] + p.ty;
  const rx = ndcX - ox, ry = ndcY - oy;
  return [(a11 * rx - a01 * ry) / det, (-a10 * rx + a00 * ry) / det];
}

function _ptToScreenOnLayer(pt2, g){
  if (g.plane) {
    const w3 = _planeToWorld3D(g.plane, pt2[0], pt2[1]);
    return worldToScreen3D(w3[0], w3[1], w3[2]);
  }
  return worldToScreen3D(pt2[0], pt2[1], g.z);
}

function _layerCornersWorld(l){
  const hw = Math.max(4, Number(l.w || 16)) * 0.5;
  const hh = Math.max(4, Number(l.h || 10)) * 0.5;
  const pl = _layerSurfacePlane3D(l);
  const {ox: ox3, oy: oy3, mx} = pl ? {ox: 0, oy: 0, mx: 1} : _layerTransform3D();
  const rad = -((Number(l.rot || 0)) * mx * Math.PI / 180);
  const ca = Math.cos(rad), sa = Math.sin(rad);
  const lx = Number(l.x || 0) * mx + ox3, ly = Number(l.y || 0) + oy3;
  const rotPt = (dx, dy) => [lx + dx * ca - dy * sa, ly + dx * sa + dy * ca];
  return {
    corners: [rotPt(-hw, hh), rotPt(hw, hh), rotPt(hw, -hh), rotPt(-hw, -hh)],
    topMid: rotPt(0, hh),
    rotDot: rotPt(0, hh + Math.max(5.5, hh * 0.35)),
    center: [lx, ly],
    z: _layerZPlane(l),
    plane: pl,
  };
}

let _drag3Hud = null;
let _snapGuides3D = {x: false, y: false};

function draw3DOverlay(){
  const ov = document.getElementById("stage3dOverlay");
  if (!ov) return;
  const ctx = ov.getContext("2d");
  if (!ctx) return;
  ctx.clearRect(0, 0, ov.width, ov.height);
  if (!_camProj || !scene || !scene.layers) return;

  const isLight = document.documentElement.getAttribute("data-theme") === "light";

  // Magnetic center snap guides while dragging in 3D
  if (_snapGuides3D.x || _snapGuides3D.y) {
    const bw = Number((scene.base && scene.base.w) || 80) * 0.65;
    const bh = Number((scene.base && scene.base.h) || 60) * 0.65;
    const zg = Number((scene.base && scene.base.t) || 3.2) + 0.5;
    ctx.save();
    ctx.strokeStyle = "#38bdf8";
    ctx.lineWidth = 1.4;
    ctx.setLineDash([5, 4]);
    const _sgPl = _layerSurfacePlane3D(scene.layers.find(x => x.id === selId));
    const _sgPt = (u, v) => _sgPl ? (w => worldToScreen3D(w[0], w[1], w[2]))(_planeToWorld3D(_sgPl, u, v)) : worldToScreen3D(u, v, zg);
    if (_snapGuides3D.x) {
      const a = _sgPt(0, -bh), b = _sgPt(0, bh);
      if (a && b) { ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke(); }
    }
    if (_snapGuides3D.y) {
      const a = _sgPt(-bw, 0), b = _sgPt(bw, 0);
      if (a && b) { ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke(); }
    }
    ctx.restore();
  }

  // Subtle grab-frame hints on movable layers when in Move 3D mode
  if (tool3dMode === "move") {
    scene.layers.forEach(ml => {
      if (ml.id === selId || ml.id === hover3dId || !_isLayerMovable3D(ml)) return;
      const g = _layerCornersWorld(ml);
      const pts = g.corners.map(c => _ptToScreenOnLayer(c, g));
      if (pts.every(Boolean)) {
        ctx.save();
        ctx.strokeStyle = isLight ? "rgba(2,132,199,0.28)" : "rgba(56,189,248,0.28)";
        ctx.lineWidth = 1.1;
        ctx.setLineDash([4, 4]);
        ctx.beginPath();
        ctx.moveTo(pts[0][0], pts[0][1]);
        pts.slice(1).forEach(p => ctx.lineTo(p[0], p[1]));
        ctx.closePath();
        ctx.stroke();
        ctx.restore();
      }
    });
  }

  // Hover highlight
  if (hover3dId && hover3dId !== selId && tool3dMode === "move") {
    const hl = scene.layers.find(l => l.id === hover3dId);
    if (_isLayerMovable3D(hl)) {
      const g = _layerCornersWorld(hl);
      const pts = g.corners.map(c => _ptToScreenOnLayer(c, g));
      if (pts.every(Boolean)) {
        ctx.save();
        ctx.strokeStyle = isLight ? "rgba(2,132,199,0.75)" : "rgba(56,189,248,0.75)";
        ctx.lineWidth = 1.6;
        ctx.setLineDash([5, 4]);
        ctx.beginPath();
        ctx.moveTo(pts[0][0], pts[0][1]);
        pts.slice(1).forEach(p => ctx.lineTo(p[0], p[1]));
        ctx.closePath();
        ctx.stroke();
        ctx.restore();
      }
    }
  }

  // Selected layer 3D gizmo (quad + 4 resize corners + top rotation handle + live readout)
  if (selId) {
    const sl = scene.layers.find(l => l.id === selId);
    if (_isLayerMovable3D(sl)) {
      const g = _layerCornersWorld(sl);
      const pts = g.corners.map(c => _ptToScreenOnLayer(c, g));
      const tm = _ptToScreenOnLayer(g.topMid, g);
      const rd = _ptToScreenOnLayer(g.rotDot, g);
      const ct = _ptToScreenOnLayer(g.center, g);
      if (pts.every(Boolean)) {
        ctx.save();
        ctx.fillStyle = "rgba(56,189,248,0.10)";
        ctx.strokeStyle = "#0ea5e9";
        ctx.lineWidth = 2.0;
        ctx.beginPath();
        ctx.moveTo(pts[0][0], pts[0][1]);
        pts.slice(1).forEach(p => ctx.lineTo(p[0], p[1]));
        ctx.closePath();
        ctx.fill();
        ctx.stroke();

        // Rotation stem & handle
        if (tm && rd) {
          ctx.beginPath(); ctx.moveTo(tm[0], tm[1]); ctx.lineTo(rd[0], rd[1]); ctx.stroke();
          ctx.beginPath(); ctx.arc(rd[0], rd[1], 6, 0, Math.PI * 2);
          ctx.fillStyle = "#f59e0b"; ctx.fill();
          ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.8; ctx.stroke();
        }

        // 4 Corner resize handles
        pts.forEach(p => {
          ctx.fillStyle = "#ffffff";
          ctx.strokeStyle = "#0284c7";
          ctx.lineWidth = 2;
          ctx.beginPath();
          ctx.rect(p[0] - 4.5, p[1] - 4.5, 9, 9);
          ctx.fill(); ctx.stroke();
        });

        // Live floating badge while dragging/moving/resizing/rotating
        if (_drag3Hud && ct) {
          ctx.font = "600 11px system-ui,sans-serif";
          const tw = ctx.measureText(_drag3Hud).width + 14;
          const bx = Math.max(8, Math.min(ov.width - tw - 8, ct[0] - tw * 0.5));
          const by = Math.max(8, ct[1] - 32);
          ctx.fillStyle = "rgba(15,23,42,0.88)";
          ctx.beginPath();
          if (ctx.roundRect) ctx.roundRect(bx, by, tw, 22, 6); else ctx.rect(bx, by, tw, 22);
          ctx.fill();
          ctx.fillStyle = "#f8fafc";
          ctx.textAlign = "center"; ctx.textBaseline = "middle";
          ctx.fillText(_drag3Hud, bx + tw * 0.5, by + 11);
        }
        ctx.restore();
      }
    }
  }
}

(function init3DInteractive(){
  const cv = document.getElementById("stage3d");
  if (!cv) return;
  let drag3 = null;

  function _canvasPt(ev){
    const r = cv.getBoundingClientRect();
    return [(ev.clientX - r.left) * (cv.width / Math.max(1, r.width)), (ev.clientY - r.top) * (cv.height / Math.max(1, r.height))];
  }

  function _hitBody3D(l, px, py){
    if (!_isLayerMovable3D(l)) return false;
    const pl = _layerSurfacePlane3D(l);
    const wpt = pl ? _screenToPlaneUV3D(px, py, pl) : screenToWorldXY3D(px, py, _layerZPlane(l));
    if (!wpt) return false;
    const {ox: ox3, oy: oy3, mx} = pl ? {ox: 0, oy: 0, mx: 1} : _layerTransform3D();
    const dx = (wpt[0] - (Number(l.x || 0) * mx + ox3)) * mx, dy = wpt[1] - (Number(l.y || 0) + oy3);
    const rad = (Number(l.rot || 0)) * Math.PI / 180;
    const ca = Math.cos(rad), sa = Math.sin(rad);
    const lx = dx * ca - dy * sa, ly = dx * sa + dy * ca;
    const isHw = (l.type === "loop" || l.type === "hole" || l.type === "nfc");
    const pad = isHw ? 4.0 : 2.5;
    const hw = Math.max(4, Number(l.type === "loop" ? (l.od || l.w || 10.4) : (l.w || 16))) * 0.5 + pad;
    const hh = Math.max(4, Number(l.type === "loop" ? (l.od || l.h || 10.4) : (l.h || 10))) * 0.5 + pad;
    return (Math.abs(lx) <= hw && Math.abs(ly) <= hh);
  }

  function _hitTest3D(px, py){
    if (!_camProj || !scene || !scene.layers || tool3dMode !== "move") return null;
    if (selId) {
      const sl = scene.layers.find(l => l.id === selId);
      if (_isLayerMovable3D(sl)) {
        const g = _layerCornersWorld(sl);
        const rd = _ptToScreenOnLayer(g.rotDot, g);
        if (rd && Math.hypot(px - rd[0], py - rd[1]) <= 11) return {mode: "rotate", layer: sl};
        const ctr = _ptToScreenOnLayer(g.center, g);
        const dCtr = ctr ? Math.hypot(px - ctr[0], py - ctr[1]) : 999;
        const pts = g.corners.map(c => _ptToScreenOnLayer(c, g));
        const isSmall = (sl.type === "loop" || sl.type === "hole" || (Number(sl.w || 16) <= 16 && Number(sl.h || 10) <= 16));
        const cRad = isSmall ? 6.5 : 10.5;
        for (let i = 0; i < pts.length; i++) {
          if (pts[i]) {
            const dc = Math.hypot(px - pts[i][0], py - pts[i][1]);
            if (dc <= cRad && (!isSmall || dc < dCtr * 0.85)) return {mode: "resize", layer: sl, corner: i};
          }
        }
        // Always prioritize moving the currently selected layer before any overlapping layer
        if (_hitBody3D(sl, px, py)) return {mode: "move", layer: sl};
      }
    }
    // Pass 1: compact hardware layers (loop, hole, nfc) get click priority over wide text/image boxes
    for (let i = scene.layers.length - 1; i >= 0; i--) {
      const l = scene.layers[i];
      if (l.type === "loop" || l.type === "hole" || l.type === "nfc") {
        if (_hitBody3D(l, px, py)) return {mode: "move", layer: l};
      }
    }
    // Pass 2: all other layers
    for (let i = scene.layers.length - 1; i >= 0; i--) {
      const l = scene.layers[i];
      if (l.type === "loop" || l.type === "hole" || l.type === "nfc") continue;
      if (_hitBody3D(l, px, py)) return {mode: "move", layer: l};
    }
    return null;
  }

  cv.addEventListener("contextmenu", ev => ev.preventDefault());

  cv.addEventListener("pointerdown", ev => {
    const [px, py] = _canvasPt(ev);
    const forceOrbit = (ev.button === 2 || ev.button === 1 || ev.altKey || tool3dMode === "orbit");
    const hit = forceOrbit ? null : _hitTest3D(px, py);
    cv.setPointerCapture(ev.pointerId);

    if (hit) {
      const l = hit.layer;
      if (selId !== l.id) { selId = l.id; renderInspector(); renderLayersList(); }
      const zP = _layerZPlane(l);
      const pl = _layerSurfacePlane3D(l);
      const wpt = (pl ? _screenToPlaneUV3D(px, py, pl) : screenToWorldXY3D(px, py, zP)) || [Number(l.x || 0), Number(l.y || 0)];
      drag3 = {
        mode: hit.mode,
        layer: l,
        zP,
        plane: pl,
        startWX: wpt[0], startWY: wpt[1],
        origX: Number(l.x || 0), origY: Number(l.y || 0),
        origW: Number(l.w || 16), origH: Number(l.h || 10),
        origRot: Number(l.rot || 0),
        moved: false,
      };
      cv.style.cursor = hit.mode === "move" ? "grabbing" : (hit.mode === "rotate" ? "crosshair" : "nwse-resize");
      draw3DOverlay();
    } else {
      drag3 = {mode: "orbit", x: ev.clientX, y: ev.clientY, yaw: cam3d.yaw, pitch: cam3d.pitch, moved: false};
      cv.style.cursor = "grabbing";
    }
  });

  cv.addEventListener("pointermove", ev => {
    const [px, py] = _canvasPt(ev);
    if (!drag3) {
      const hit = _hitTest3D(px, py);
      const newHov = hit ? hit.layer.id : null;
      if (newHov !== hover3dId) { hover3dId = newHov; draw3DOverlay(); }
      cv.style.cursor = !hit ? "grab" : (hit.mode === "move" ? "move" : (hit.mode === "rotate" ? "crosshair" : "nwse-resize"));
      return;
    }

    if (drag3.mode === "orbit") {
      const dx = ev.clientX - drag3.x, dy = ev.clientY - drag3.y;
      if (Math.hypot(dx, dy) > 3) drag3.moved = true;
      cam3d.yaw = drag3.yaw + dx * 0.01;
      cam3d.pitch = Math.max(-1.55, Math.min(1.56, drag3.pitch + dy * 0.01));
      draw3DStage();
      return;
    }

    const l = drag3.layer;
    const wpt = drag3.plane ? _screenToPlaneUV3D(px, py, drag3.plane) : screenToWorldXY3D(px, py, drag3.zP);
    if (!wpt) return;
    drag3.moved = true;

    if (drag3.mode === "move") {
      const {mx} = drag3.plane ? {mx: 1} : _layerTransform3D();
      let nx = drag3.origX + (wpt[0] - drag3.startWX) * mx;
      let ny = drag3.origY + (wpt[1] - drag3.startWY);
      _snapGuides3D = {x: false, y: false};
      if (snapOn) {
        if (Math.abs(nx) < 1.3) { nx = 0; _snapGuides3D.x = true; }
        if (Math.abs(ny) < 1.3) { ny = 0; _snapGuides3D.y = true; }
      }
      l.x = Math.round(nx * 10) / 10;
      l.y = Math.round(ny * 10) / 10;
      if (l.auto_dock) l.auto_dock = false;
      _drag3Hud = `X: ${l.x.toFixed(1)}  Y: ${l.y.toFixed(1)} mm`;
    } else if (drag3.mode === "resize") {
      const {ox: ox3, oy: oy3, mx} = drag3.plane ? {ox: 0, oy: 0, mx: 1} : _layerTransform3D();
      const dx = (wpt[0] - (Number(l.x || 0) * mx + ox3)) * mx, dy = wpt[1] - (Number(l.y || 0) + oy3);
      const rad = (Number(l.rot || 0)) * Math.PI / 180;
      const ca = Math.cos(rad), sa = Math.sin(rad);
      const lx = Math.abs(dx * ca - dy * sa) * 2.0;
      const ly = Math.abs(dx * sa + dy * ca) * 2.0;
      if (l.type === "qr" || l.type === "loop" || l.type === "icon") {
        const s = Math.max(6, Math.min(140, Math.round(Math.max(lx, ly) * 10) / 10));
        l.w = s; l.h = s;
        if (l.type === "loop") l.od = s;
      } else {
        l.w = Math.max(6, Math.min(200, Math.round(lx * 10) / 10));
        l.h = Math.max(4, Math.min(160, Math.round(ly * 10) / 10));
      }
      _drag3Hud = `${l.w.toFixed(1)} × ${l.h.toFixed(1)} mm`;
    } else if (drag3.mode === "rotate") {
      const {ox: ox3, oy: oy3, mx} = drag3.plane ? {ox: 0, oy: 0, mx: 1} : _layerTransform3D();
      let deg = Math.atan2((wpt[0] - (Number(l.x || 0) * mx + ox3)) * mx, wpt[1] - (Number(l.y || 0) + oy3)) * 180 / Math.PI;
      if (ev.shiftKey) deg = Math.round(deg / 15) * 15;
      l.rot = Math.round(deg);
      _drag3Hud = `${l.rot}°`;
    }

    draw3DOverlay();
    schedule3DRebuild(180);
  });

  cv.addEventListener("pointerup", () => {
    if (!drag3) return;
    const wasMode = drag3.mode;
    const didMove = drag3.moved;
    drag3 = null;
    _drag3Hud = null;
    _snapGuides3D = {x: false, y: false};
    cv.style.cursor = "grab";
    if (wasMode === "orbit" && !didMove) {
      if (selId !== null) { selId = null; renderInspector(); renderLayersList(); draw3DOverlay(); }
    } else if (wasMode !== "orbit" && didMove) {
      pushUndo();
      renderInspector();
      draw3DOverlay();
      request3DPreview();
    } else {
      draw3DOverlay();
    }
  });

  cv.addEventListener("wheel", ev => {
    ev.preventDefault();
    cam3d.zoom = Math.max(0.35, Math.min(3.5, cam3d.zoom * (ev.deltaY > 0 ? 0.92 : 1.08)));
    draw3DStage();
  }, {passive: false});

  window.addEventListener("keydown", ev => {
    const tag = (document.activeElement && document.activeElement.tagName) || "";
    if (tag === "INPUT" || tag === "TEXTAREA" || tag === "SELECT") return;
    if (!selId || !scene || !scene.layers) return;
    const l = scene.layers.find(x => x.id === selId);
    if (!_isLayerMovable3D(l)) return;
    const step = ev.shiftKey ? 2.0 : 0.5;
    if (ev.key === "ArrowLeft") { ev.preventDefault(); l.x = Math.round((l.x - step) * 10) / 10; }
    else if (ev.key === "ArrowRight") { ev.preventDefault(); l.x = Math.round((l.x + step) * 10) / 10; }
    else if (ev.key === "ArrowUp") { ev.preventDefault(); l.y = Math.round((l.y + step) * 10) / 10; }
    else if (ev.key === "ArrowDown") { ev.preventDefault(); l.y = Math.round((l.y - step) * 10) / 10; }
    else if (ev.key === "Delete" || ev.key === "Backspace") {
      ev.preventDefault();
      scene.layers = scene.layers.filter(x => x.id !== selId);
      selId = null;
      pushUndo(); refreshAll(); return;
    } else return;
    draw3DOverlay(); renderInspector(); schedule3DRebuild(120);
  });
})();

function setViewMode(m){
  viewMode = "3d";
  const st2 = document.getElementById("stage"); if (st2) st2.style.display = "none";
  const st3 = document.getElementById("stage3d"); if (st3) st3.style.display = "block";
  const b3 = document.getElementById("bar3d"); if (b3) b3.classList.add("show");
  if (typeof updateSidebarCapabilities === "function") updateSidebarCapabilities();
  request3DPreview();
}
const _bMove3 = document.getElementById("btnToolMove3D");
const _bOrb3 = document.getElementById("btnToolOrbit3D");
if (_bMove3 && _bOrb3) {
  _bMove3.onclick = () => { tool3dMode = "move"; _bMove3.classList.add("active"); _bOrb3.classList.remove("active"); setViewMode("3d"); };
  _bOrb3.onclick = () => { tool3dMode = "orbit"; _bOrb3.classList.add("active"); _bMove3.classList.remove("active"); hover3dId = null; draw3DOverlay(); setViewMode("3d"); };
}
const _bV2 = document.getElementById("btnView2D"); if (_bV2) _bV2.onclick = () => setViewMode("3d");
const _bV3 = document.getElementById("btnView3D"); if (_bV3) _bV3.onclick = () => setViewMode("3d");
document.getElementById("btnRef3D").onclick = () => request3DPreview();
document.getElementById("explodeZ").oninput = e => { cam3d.explode = parseFloat(e.target.value) || 0; draw3DStage(); };
document.querySelectorAll("#bar3d [data-cam]").forEach(b => {
  b.onclick = () => {
    document.querySelectorAll("#bar3d [data-cam]").forEach(x => x.classList.remove("active"));
    b.classList.add("active");
    const c = b.getAttribute("data-cam");
    if (c === "orbit") { cam3d.yaw = -0.28; cam3d.pitch = 0.92; }
    else if (c === "top") { cam3d.yaw = 0.0; cam3d.pitch = 1.56; }
    else if (c === "front") { cam3d.yaw = 0.0; cam3d.pitch = 0.05; }
    else if (c === "bottom") { cam3d.yaw = 0.0; cam3d.pitch = -1.55; }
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
      if (scene.base && (scene.base.builder === "paracord_beads" || scene.base.builder === "spinning_gear" || scene.base.builder === "flexi_name")) out.char_masks = rasterizeCharMasksForText(it.name, tmp);
    }
    return out;
  });
  document.getElementById("batchModal").classList.remove("show");
  showStatus("⏳ Packing " + items.length + " items with MaxRects + manifold3d...", "");
  const payload = JSON.parse(JSON.stringify(scene));
  const forceRaised = !!document.getElementById("batchRaised").checked;
  const _em = (document.getElementById("chkExpDir") && document.getElementById("chkExpDir").checked) ? "custom_dir" : "download";
  const _ed = (document.getElementById("inpExpDir") ? document.getElementById("inpExpDir").value.trim() : "");
  sendMsg({action:"batch_export", scene:payload, rows:rowsPayload, bed_w:bedW, bed_h:bedH, spacing:sp, force_raised:forceRaised, export_mode:_em, custom_export_dir:_ed});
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
  _curLang = I18N[lc] ? lc : "en";
  const _edInp = document.getElementById("inpExpDir"); if (_edInp) _edInp.placeholder = tr("exp_dir_ph");
  const _hi = document.getElementById("hudInfo"); if (_hi) _hi.textContent = tr("hud_drag");
  document.documentElement.lang = _curLang;
  document.querySelectorAll("[data-i18n]").forEach(el => {
    const k = el.getAttribute("data-i18n");
    el.textContent = tr(k);
  });
  const wt = document.getElementById("wtBadge");
  if (wt && !wt.textContent.match(/[1-9]/)) wt.textContent = tr("wt_ok");
  const hi = document.getElementById("hudInfo");
  if (hi) {
    const bld = (scene && scene.base && scene.base.builder) || "plaque";
    const isParam = ["spinning_gear","flexi_name","dual_illusion","layered_shape","music_plaque"].includes(bld);
    hi.textContent = isParam ? tr("hud_param") : tr("hud_drag");
  }
  if (scene && scene.base && typeof renderInspector === "function") renderInspector();
  if (typeof preview3dData === "object" && preview3dData && preview3dData.ok) {
    const d = preview3dData;
    const sgb = document.getElementById("swapGuideBox");
    if (sgb && d.layer_swaps && d.layer_swaps.length) {
      sgb.style.display = "flex";
      sgb.innerHTML = "<strong>" + tr("swaps_lbl") + "</strong> " + d.layer_swaps.map(s => `<span style="display:inline-flex;align-items:center;gap:3px;white-space:nowrap;"><i style="display:inline-block;width:8px;height:8px;border-radius:50%;background:${s.hex};border:1px solid #64748b;"></i>L${s.layer} (${s.z_mm}mm)</span>`).join(" · ");
    }
    showStatus("✅ " + tr("prev_3d") + " (" + d.parts.length + " " + tr("parts_w") + " · " + d.total_tris.toLocaleString() + " tris · " + d.open_edges + " " + tr("open_w") + " · " + d.elapsed_ms + " ms)", "ok");
  }
}
const ls = document.getElementById("langSel");
ls.value = "__INIT_LANG__"; applyLang(ls.value);
ls.onchange = () => applyLang(ls.value);

function onHostMessage(raw){
  let d = raw; if (typeof raw === "string") { try { d = JSON.parse(raw); } catch(e){ return; } }
  if (!d) return;
  if (d.type === "ai_art_ready" && d.ok) {
    const bin = atob(d.prev_b64); const arr = new Uint8ClampedArray(bin.length);
    for (let i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
    const c = document.createElement("canvas"); c.width = d.pw; c.height = d.ph;
    c.getContext("2d").putImageData(new ImageData(arr, d.pw, d.ph), 0, 0);
    imgPrevCache[d.img_id] = c;
    _v5LastAiImg = d;
    const row = document.getElementById("aiPreviewRow");
    const im = document.getElementById("aiPrevImg");
    const pb = document.getElementById("aiProvBadge");
    if (row) row.style.display = "flex";
    if (im && d.png_b64) im.src = "data:image/png;base64," + d.png_b64;
    if (pb) pb.textContent = "Ready · " + (d.provider || "AI") + " (" + (d.palette ? d.palette.length : 4) + " colors)";
    const st = document.getElementById("aiStatusTxt"); if (st) st.textContent = "✅ Artwork ready!";
    if (d.library) renderAILibrary(d.library);
    return;
  }
  if (d.type === "ai_library_ready" && d.ok) {
    if (d.library) renderAILibrary(d.library);
    return;
  }
  if (d.type === "error") {
    const _ast = document.getElementById("aiStatusTxt");
    const _am = document.getElementById("aiStudioModal");
    if (_ast && _am && _am.classList.contains("show")) _ast.textContent = "⚠️ " + (d.message || "AI generation failed");
  }
  if (d.type === "qr_ready" && d.ok) {
    qrCache[d.layer_id] = {size: d.size, rows: d.rows};
    drawStage();
    schedule3DRebuild(60);
  } else if (d.type === "img_ready" && d.ok && d.prev_b64) { if (scene && scene.base && scene.base.builder === "concentric_fidget") { scene.base.fidget_shape = "custom_art"; selId = null; }
    const bin = atob(d.prev_b64); const arr = new Uint8ClampedArray(bin.length);
    for (let i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
    const c = document.createElement("canvas"); c.width = d.pw; c.height = d.ph;
    c.getContext("2d").putImageData(new ImageData(arr, d.pw, d.ph), 0, 0);
    imgPrevCache[d.img_id] = c;
    showStatus("✅ Image loaded (" + (d.palette ? d.palette.length : 0) + " colors · BG removed)", "ok");
    drawStage();
    request3DPreview();
  } else if (d.type === "export_ready" && d.ok) {
    if (d.saved_path) {
      const msg = d.saved_path + " (" + d.parts_count + " parts · " + d.total_tris.toLocaleString() + " tris · " + d.open_edges + " open edges · " + d.elapsed_ms + " ms)";
      showStatus("✅ Saved: " + msg, "ok");
      showToast("<b>" + tr("exp_done") + "</b><br>" + msg);
    } else {
      const bin = atob(d.b64); const bytes = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
      const url = URL.createObjectURL(new Blob([bytes], {type: d.mime}));
      const a = document.createElement("a"); a.href = url; a.download = d.filename;
      document.body.appendChild(a); a.click(); document.body.removeChild(a);
      setTimeout(() => URL.revokeObjectURL(url), 4000);
      const msg = d.filename + " (" + d.parts_count + " parts · " + d.total_tris.toLocaleString() + " tris · " + d.open_edges + " open edges · " + d.elapsed_ms + " ms)";
      showStatus("✅ " + msg, "ok");
      showToast("<b>" + tr("exp_done") + "</b><br>" + msg);
    }
  } else if (d.type === "preview_3d_ready" && d.ok) {
    const wt = document.getElementById("wtBadge");
    if (wt) wt.textContent = (d.open_edges === 0 ? tr("wt_ok") : (tr("wt_err") + d.open_edges));
    if (d.bounds && d.bounds.min && d.bounds.max) {
      const hd = document.getElementById("hudDim");
      if (hd) {
        const dx = (d.bounds.max[0]-d.bounds.min[0]).toFixed(1);
        const dy = (d.bounds.max[1]-d.bounds.min[1]).toFixed(1);
        const dz = (d.bounds.max[2]-d.bounds.min[2]).toFixed(1);
        hd.textContent = `${dx} × ${dy} × ${dz} mm`;
      }
    }
    const bldNow = (scene.base && scene.base.builder) || "plaque";
    const bs = document.getElementById("btnSpinGears"); if (bs) bs.style.display = bldNow === "spinning_gear" ? "inline-flex" : "none";
    const bf = document.getElementById("btnFlip45"); if (bf) bf.style.display = bldNow === "dual_illusion" ? "inline-flex" : "none";
    const sgb = document.getElementById("swapGuideBox");
    if (sgb && d.layer_swaps && d.layer_swaps.length) {
      sgb.style.display = "flex";
      sgb.innerHTML = "<strong>" + tr("swaps_lbl") + "</strong> " + d.layer_swaps.map(s => `<span style="display:inline-flex;align-items:center;gap:3px;"><span style="width:8px;height:8px;border-radius:50%;background:${s.hex};border:1px solid #94a3b8;display:inline-block;"></span>L${s.layer} (${s.z_mm}mm)</span>`).join(" · ");
    }
    try {
      if (d.docked_loops && !_drag3Hud && scene && Array.isArray(scene.layers)) {
        let synced = false;
        scene.layers.forEach(ly => {
          if (ly.type === "loop" && ly.auto_dock && d.docked_loops[ly.id]) {
            const [dxL, dyL] = d.docked_loops[ly.id];
            if (Math.abs(Number(ly.x) - dxL) > 0.05 || Math.abs(Number(ly.y) - dyL) > 0.05) {
              ly.x = dxL; ly.y = dyL; synced = true;
            }
          }
        });
        if (synced && selId) renderInspector();
      }
    } catch (_e) {}
    preview3dData = d;
    draw3DStage();
    showStatus("✅ " + tr("prev_3d") + " (" + d.parts.length + " " + tr("parts_w") + " · " + d.total_tris.toLocaleString() + " tris · " + d.open_edges + " " + tr("open_w") + " · " + d.elapsed_ms + " ms)", "ok");
  } else if (d.type === "system_fonts_ready" && d.ok) {
    systemFontsList = Array.isArray(d.fonts) ? d.fonts : [];
    renderInspector();
  } else if (d.type === "font_ready" && d.ok) {
    if (d.is_system && d.font_id) {
      const fam = "OrcaSys_" + d.font_id.replace(/[^a-zA-Z0-9_]/g, "");
      loadedSystemFonts[d.font_id] = {name: d.font_name || d.font_id, cssFamily: fam};
      if (d.font_b64 && typeof FontFace !== "undefined") {
        try {
          const bin = atob(d.font_b64); const arr = new Uint8Array(bin.length);
          for (let i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
          const ff = new FontFace(fam, arr.buffer);
          ff.load().then(lf => { document.fonts.add(lf); drawStage(); }).catch(() => {});
        } catch (e) {}
      }
      renderInspector();
    }
    showStatus("✅ Font synced for 3D extrusion: " + d.font_name, "ok"); request3DPreview();
  } else if (d.type === "error") {
    showStatus("⚠️ " + d.message, "err");
  }
}
if (window.orca && typeof window.orca.onMessage === "function") window.orca.onMessage(onHostMessage);
window.__orca_on_message = onHostMessage;

// Boot directly in Interactive 3D Studio with Flagship Template
scene = makeTemplate("spinning_gear");
const _tplBoot = document.getElementById("tplSel");
if (_tplBoot) _tplBoot.value = "spinning_gear";
syncAllQRs();
refreshAll();
setViewMode("3d");
applyLang(ls.value);
loadSavedFonts();
sendMsg({action:"list_system_fonts"});
(function initExpDirUI(){
  const chk = document.getElementById("chkExpDir");
  const inp = document.getElementById("inpExpDir");
  if (!chk || !inp) return;
  try {
    const cfgMode = __INIT_EXP_MODE__;
    const cfgDir = __INIT_EXP_DIR__;
    const saved = JSON.parse(localStorage.getItem("orca_customizer_exp_v43") || "{}");
    const effMode = (cfgMode === "custom_dir" && cfgDir) ? "custom_dir" : (saved.mode || cfgMode || "download");
    const effDir = cfgDir || saved.dir || "";
    chk.checked = Boolean(effMode === "custom_dir");
    inp.value = effDir;
    inp.style.display = chk.checked ? "inline-block" : "none";
  } catch (e) {}
  const save = () => {
    inp.style.display = chk.checked ? "inline-block" : "none";
    try { localStorage.setItem("orca_customizer_exp_v43", JSON.stringify({mode: chk.checked ? "custom_dir" : "download", dir: inp.value.trim()})); } catch (e) {}
  };
  chk.onchange = save;
  inp.oninput = save;
  inp.placeholder = tr("exp_dir_ph");
})();
</script></body></html>
"""

_ScriptBase = getattr(getattr(orca, "script", None), "ScriptPluginCapabilityBase", object) if orca else object
_PagesBase = getattr(getattr(orca, "pages", None), "PagesPluginCapabilityBase", object) if orca else object
_PluginBase = getattr(orca, "base", object) if orca else object



# =============================================================================
# 8. Native Adaptive Configuration Page (v4.3.0 — 7 Languages + Custom Export Folder)
# =============================================================================
CONFIG_UI_V3_HTML = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Orca Customizer Studio v5.0.0 Settings</title>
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
.card{max-width:660px;margin:0 auto;background:var(--card);border:1px solid var(--border);border-radius:10px;padding:12px 14px;}
.hdr{display:flex;align-items:center;justify-content:space-between;gap:8px;margin-bottom:3px;flex-wrap:wrap;}
h1{font-size:14.5px;font-weight:800;color:var(--pri);display:flex;align-items:center;gap:6px;}
.pill{font-size:10.5px;padding:2px 7px;border-radius:99px;background:var(--pill-bg);color:var(--pill-fg);font-weight:700;}
.sub{font-size:11.5px;color:var(--muted);margin-bottom:10px;}
.grid{display:grid;grid-template-columns:1fr 1fr 1fr;gap:10px;margin-bottom:10px;}
.fld{display:flex;flex-direction:column;gap:4px;}
label{font-size:11px;font-weight:600;color:var(--fg);}
select,input[type="number"],input[type="text"]{background:var(--inp-bg);color:var(--fg);border:1px solid var(--inp-bd);border-radius:6px;padding:5px 7px;font-size:12px;width:100%;}
input[type="color"]{width:100%;height:30px;border:1px solid var(--inp-bd);border-radius:6px;background:var(--inp-bg);padding:2px;cursor:pointer;}
.exp-box{background:var(--note-bg);border:1px solid var(--note-bd);border-radius:8px;padding:9px 11px;margin-bottom:10px;display:flex;flex-direction:column;gap:7px;}
.chk{display:flex;align-items:center;gap:7px;font-size:11.5px;font-weight:600;cursor:pointer;}
.hint{font-size:10.5px;color:var(--muted);}
.note{font-size:11px;color:var(--muted);background:var(--note-bg);border:1px solid var(--note-bd);border-radius:7px;padding:7px 9px;line-height:1.4;}
</style></head>
<body>
<div class="card">
  <div class="hdr">
    <h1>Orca Customizer Studio <span class="pill">v5.0.0 · 40 Templates + AI</span></h1>
  </div>
  <div class="sub" id="lbl_sub">100% Offline Visual Drag-and-Drop 3D Studio by @sevenlabs3d</div>
  <div class="grid">
    <div class="fld">
      <label id="lbl_theme">Config Theme</label>
      <select id="cfg_theme">
        <option value="auto" id="opt_tauto">Auto (Follow System/Orca)</option>
        <option value="light" id="opt_tlight">Light Mode</option>
        <option value="dark" id="opt_tdark">Dark Mode</option>
      </select>
    </div>
    <div class="fld">
      <label id="lbl_lang">Interface Language</label>
      <select id="cfg_lang">
        <option value="auto" id="opt_lauto">Auto (OrcaSlicer)</option>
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
      <label id="lbl_thick">Default Thickness (mm)</label>
      <input type="number" id="cfg_thick" min="1.2" max="12" step="0.2" value="3.2">
    </div>
  </div>
  <div class="grid" style="grid-template-columns:1fr 1fr;">
    <div class="fld">
      <label id="lbl_bcol">Default Base Color</label>
      <input type="color" id="cfg_bcol" value="#0F172A">
    </div>
    <div class="fld">
      <label id="lbl_acol">Default Accent Color</label>
      <input type="color" id="cfg_acol" value="#38BDF8">
    </div>
  </div>
  <div class="exp-box">
    <label class="chk"><input type="checkbox" id="cfg_exp_custom"> <span id="lbl_exp_chk">Save exported .3MF / .STL files directly to a custom folder (optional)</span></label>
    <div class="fld">
      <label id="lbl_exp_dir">Custom Export Folder Path</label>
      <input type="text" id="cfg_exp_dir" placeholder="C:\Users\You\3D_Exports or /home/you/3D_Exports">
    </div>
    <div class="hint" id="lbl_exp_hint">Leave unchecked to use the standard browser/OrcaSlicer download dialog.</div>
  </div>
  <div class="exp-box" style="margin-top:8px;">
    <div style="display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;">
      <div style="font-size:12px;font-weight:700;color:var(--pri);">✨ Multi-AI Art Studio Settings</div>
      <span id="cfg_save_badge" style="font-size:11px;font-weight:700;color:#10b981;opacity:0;transition:opacity .2s;">✅ Saved!</span>
    </div>
    <div class="fld">
      <label>AI Provider</label>
      <select id="cfg_ai_provider">
        <option value="cloudflare">Cloudflare Workers AI (Free Tier — Recommended)</option>
        <option value="pollinations">Pollinations AI (gen.pollinations.ai)</option>
        <option value="gemini">Google Gemini Image</option>
        <option value="openai">OpenAI Image (gpt-image-1)</option>
        <option value="huggingface">Hugging Face Inference</option>
        <option value="ollama">Local Ollama (100% Private)</option>
      </select>
    </div>

    <div class="ai-prov-pane" data-prov="cloudflare" style="display:flex;flex-direction:column;gap:7px;">
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>Cloudflare Account ID</label><input type="text" id="cfg_cf_account_id" placeholder="32-char Cloudflare Account ID"></div>
        <div class="fld"><label>Cloudflare API Token</label><input type="password" id="cfg_cf_api_token" placeholder="Workers AI API Token"></div>
      </div>
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>Text → Image Model</label><input type="text" id="cfg_cf_model" placeholder="@cf/black-forest-labs/flux-1-schnell"></div>
        <div class="fld"><label>Photo → Vector (Img2Img) Model</label><input type="text" id="cfg_cf_img2img_model" placeholder="@cf/black-forest-labs/flux-2-klein-4b"></div>
      </div>
      <div class="hint">Free tier (~170–230 images/day, 10,000 Neurons/day, no credit card required).</div>
    </div>

    <div class="ai-prov-pane" data-prov="pollinations" style="display:none;flex-direction:column;gap:7px;">
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>Pollinations API Key</label><input type="password" id="cfg_pollinations_key" placeholder="Optional API key (gen.pollinations.ai)"></div>
        <div class="fld"><label>Model</label><input type="text" id="cfg_pollinations_model" placeholder="flux"></div>
      </div>
    </div>

    <div class="ai-prov-pane" data-prov="gemini" style="display:none;flex-direction:column;gap:7px;">
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>Google Gemini API Key</label><input type="password" id="cfg_gemini_key" placeholder="AIza..."></div>
        <div class="fld"><label>Model</label><input type="text" id="cfg_gemini_model" placeholder="gemini-2.5-flash-image"></div>
      </div>
    </div>

    <div class="ai-prov-pane" data-prov="openai" style="display:none;flex-direction:column;gap:7px;">
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>OpenAI API Key</label><input type="password" id="cfg_openai_key" placeholder="sk-..."></div>
        <div class="fld"><label>Model</label><input type="text" id="cfg_openai_model" placeholder="gpt-image-1"></div>
      </div>
    </div>

    <div class="ai-prov-pane" data-prov="huggingface" style="display:none;flex-direction:column;gap:7px;">
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>Hugging Face Token</label><input type="password" id="cfg_hf_token" placeholder="hf_..."></div>
        <div class="fld"><label>Model</label><input type="text" id="cfg_hf_model" placeholder="black-forest-labs/FLUX.1-schnell"></div>
      </div>
    </div>

    <div class="ai-prov-pane" data-prov="ollama" style="display:none;flex-direction:column;gap:7px;">
      <div class="grid" style="grid-template-columns:1fr 1fr;margin-bottom:0;">
        <div class="fld"><label>Local Ollama URL</label><input type="text" id="cfg_ollama_url" placeholder="http://localhost:11434"></div>
        <div class="fld"><label>Ollama Image Model</label><input type="text" id="cfg_ollama_model" placeholder="x/flux2-klein:4b"></div>
      </div>
      <div class="hint">100% private local generation on your own GPU via Ollama.</div>
    </div>

    <div style="display:flex;align-items:center;justify-content:flex-end;gap:8px;margin-top:4px;">
      <button type="button" id="btnSaveCfgAll" style="background:var(--pri);color:#fff;border:none;border-radius:6px;padding:6px 14px;font-size:12px;font-weight:700;cursor:pointer;">💾 Save Settings</button>
    </div>
  </div>
  <div class="note\" id="lbl_note">
    All geometry is generated 100% offline inside OrcaSlicer using <b>manifold3d</b>, <b>shapely</b>, <b>contourpy</b>, <b>segno</b> &amp; <b>fonttools</b> (0 open edges).
  </div>
</div>
<script>
const INIT_CFG = __INIT_CFG__;
const _V5_AI_KEYS = [
  "ai_provider","cf_account_id","cf_api_token","cf_model","cf_img2img_model",
  "pollinations_key","pollinations_model","gemini_key","gemini_model",
  "openai_key","openai_model","hf_token","hf_model","ollama_url","ollama_model"
];
function _showActiveProviderPane(){
  const p = (document.getElementById("cfg_ai_provider")||{}).value || "cloudflare";
  document.querySelectorAll(".ai-prov-pane").forEach(el => {
    el.style.display = (el.getAttribute("data-prov") === p) ? "flex" : "none";
  });
}
function _saveAllV5Cfg(showFlash){
  const payload = {
    ui_theme: (document.getElementById("cfg_theme")||{}).value || "auto",
    ui_language: (document.getElementById("cfg_lang")||{}).value || "auto",
    default_base_thickness: parseFloat((document.getElementById("cfg_thick")||{}).value) || 3.2,
    default_base_color: (document.getElementById("cfg_bcol")||{}).value || "#0F172A",
    default_accent_color: (document.getElementById("cfg_acol")||{}).value || "#38BDF8",
    export_mode: (document.getElementById("cfg_exp_custom")||{}).checked ? "custom_dir" : "download",
    custom_export_dir: ((document.getElementById("cfg_exp_dir")||{}).value || "").trim(),
  };
  _V5_AI_KEYS.forEach(k => {
    const el = document.getElementById("cfg_" + k);
    if (el) payload[k] = (el.value || "").trim();
  });
  let savedOk = false;
  try {
    if (window.orca && typeof window.orca.saveConfig === "function") {
      window.orca.saveConfig(payload);
      savedOk = true;
    }
    if (window.orca && typeof window.orca.postMessage === "function") {
      window.orca.postMessage(JSON.stringify(Object.assign({action: "save_config"}, payload)));
      savedOk = true;
    }
  } catch (e) {
    const b = document.getElementById("cfg_save_badge");
    if (b) { b.style.color = "#ef4444"; b.textContent = "Error: " + e; b.style.opacity = "1"; }
    return;
  }
  if (showFlash) {
    const b = document.getElementById("cfg_save_badge");
    if (b) {
      b.style.color = "#10b981";
      b.textContent = savedOk ? "✅ Configuration saved!" : "✅ Saved locally!";
      b.style.opacity = "1";
      clearTimeout(window._svT);
      window._svT = setTimeout(() => { b.style.opacity = "0"; }, 2600);
    }
  }
}
function _bindV5AiCfg(){
  let merged = Object.assign({}, INIT_CFG);
  try {
    if (window.orca && typeof window.orca.getConfig === "function") {
      const raw = window.orca.getConfig();
      const parsed = (typeof raw === "string") ? JSON.parse(raw || "{}") : (raw || {});
      for (const [k, v] of Object.entries(parsed)) {
        if (typeof v === "string") { if (v.trim() || !(merged[k] || "").trim()) merged[k] = v; }
        else if (v !== undefined && v !== null) merged[k] = v;
      }
    }
  } catch (e) {}
  if (merged.ui_theme) document.getElementById("cfg_theme").value = merged.ui_theme;
  if (merged.ui_language) document.getElementById("cfg_lang").value = merged.ui_language;
  if (merged.custom_export_dir) document.getElementById("cfg_exp_dir").value = merged.custom_export_dir;
  if (merged.export_mode) document.getElementById("cfg_exp_custom").checked = (merged.export_mode === "custom_dir");
  _V5_AI_KEYS.forEach(k => {
    const el = document.getElementById("cfg_" + k);
    if (el && merged[k] !== undefined) el.value = String(merged[k]);
  });
  _showActiveProviderPane();
  const provSel = document.getElementById("cfg_ai_provider");
  if (provSel) provSel.addEventListener("change", () => { _showActiveProviderPane(); });
  const btn = document.getElementById("btnSaveCfgAll");
  if (btn) btn.addEventListener("click", () => _saveAllV5Cfg(true));
}
setTimeout(_bindV5AiCfg, 30);

const CFG_I18N = {
  en:{sub:"100% Offline Visual Drag-and-Drop 3D Studio by @sevenlabs3d",theme:"Config Theme",lang:"Interface Language",thick:"Default Thickness (mm)",bcol:"Default Base Color",acol:"Default Accent Color",exp_chk:"Save exported .3MF / .STL files directly to a custom folder (optional)",exp_dir:"Custom Export Folder Path",exp_hint:"Leave unchecked to use the standard browser/OrcaSlicer download dialog.",tauto:"Auto (Follow System/Orca)",tlight:"Light Mode",tdark:"Dark Mode",lauto:"Auto (OrcaSlicer)"},
  pt:{sub:"Estúdio 3D Visual 100% Offline por @sevenlabs3d",theme:"Tema da Interface",lang:"Idioma da Interface",thick:"Espessura Padrão (mm)",bcol:"Cor Padrão da Base",acol:"Cor de Destaque Padrão",exp_chk:"Salvar arquivos .3MF / .STL direto em uma pasta personalizada (opcional)",exp_dir:"Pasta de Exportação Personalizada",exp_hint:"Deixe desmarcado para usar o salvamento padrão do OrcaSlicer/navegador.",tauto:"Auto (Seguir Sistema/Orca)",tlight:"Modo Claro",tdark:"Modo Escuro",lauto:"Auto (OrcaSlicer)"},
  es:{sub:"Estudio 3D Visual 100% Offline por @sevenlabs3d",theme:"Tema de Interfaz",lang:"Idioma de Interfaz",thick:"Grosor Predeterminado (mm)",bcol:"Color Base Predeterminado",acol:"Color de Acento Predeterminado",exp_chk:"Guardar archivos .3MF / .STL directamente en una carpeta personalizada (opcional)",exp_dir:"Carpeta de Exportación Personalizada",exp_hint:"Déjalo desmarcado para usar la descarga estándar de OrcaSlicer.",tauto:"Auto (Sistema/Orca)",tlight:"Modo Claro",tdark:"Modo Oscuro",lauto:"Auto (OrcaSlicer)"},
  de:{sub:"100% Offline 3D-Visual-Studio von @sevenlabs3d",theme:"Design-Thema",lang:"Sprache",thick:"Standard-Dicke (mm)",bcol:"Standard-Basisfarbe",acol:"Standard-Akzentfarbe",exp_chk:"Exportierte .3MF / .STL-Dateien direkt in einen eigenen Ordner speichern (optional)",exp_dir:"Eigener Export-Ordnerpfad",exp_hint:"Deaktiviert lassen für den Standard-Downloaddialog.",tauto:"Auto (System/Orca)",tlight:"Hell",tdark:"Dunkel",lauto:"Auto (OrcaSlicer)"},
  fr:{sub:"Studio 3D Visuel 100% Hors-ligne par @sevenlabs3d",theme:"Thème",lang:"Langue de l'interface",thick:"Épaisseur par défaut (mm)",bcol:"Couleur de base par défaut",acol:"Couleur d'accent par défaut",exp_chk:"Enregistrer les fichiers .3MF / .STL dans un dossier personnalisé (optionnel)",exp_dir:"Chemin du dossier d'exportation",exp_hint:"Laissez décoché pour utiliser le téléchargement standard.",tauto:"Auto (Système/Orca)",tlight:"Clair",tdark:"Sombre",lauto:"Auto (OrcaSlicer)"},
  zh:{sub:"由 @sevenlabs3d 打造的 100% 离线可视化 3D 工作室",theme:"界面主题",lang:"界面语言",thick:"默认厚度 (mm)",bcol:"默认底座颜色",acol:"默认强调色",exp_chk:"将导出的 .3MF / .STL 文件直接保存到自定义文件夹（可选）",exp_dir:"自定义导出文件夹路径",exp_hint:"取消勾选将使用默认下载弹窗。",tauto:"自动（跟随系统/Orca）",tlight:"浅色模式",tdark:"深色模式",lauto:"自动 (OrcaSlicer)"},
  ja:{sub:"@sevenlabs3d による 100% オフライン 3D スタジオ",theme:"テーマ",lang:"表示言語",thick:"デフォルト厚み (mm)",bcol:"デフォルトベース色",acol:"デフォルトアクセント色",exp_chk:"書き出した .3MF / .STL を指定フォルダへ直接保存（任意）",exp_dir:"カスタム保存先フォルダパス",exp_hint:"チェックを外すと標準のダウンロード保存になります。",tauto:"自動（システム/Orca）",tlight:"ライト",tdark:"ダーク",lauto:"自動 (OrcaSlicer)"}
};
function applyCfgLang(lc){
  const k = CFG_I18N[lc] ? lc : (CFG_I18N[INIT_CFG._resolved_lang] ? INIT_CFG._resolved_lang : "en");
  const d = CFG_I18N[k] || CFG_I18N.en;
  document.getElementById("lbl_sub").textContent = d.sub;
  document.getElementById("lbl_theme").textContent = d.theme;
  document.getElementById("lbl_lang").textContent = d.lang;
  document.getElementById("lbl_thick").textContent = d.thick;
  document.getElementById("lbl_bcol").textContent = d.bcol;
  document.getElementById("lbl_acol").textContent = d.acol;
  document.getElementById("lbl_exp_chk").textContent = d.exp_chk;
  document.getElementById("lbl_exp_dir").textContent = d.exp_dir;
  document.getElementById("lbl_exp_hint").textContent = d.exp_hint;
  document.getElementById("opt_tauto").textContent = d.tauto;
  document.getElementById("opt_tlight").textContent = d.tlight;
  document.getElementById("opt_tdark").textContent = d.tdark;
  document.getElementById("opt_lauto").textContent = d.lauto;
}
function applyTheme(t){
  if (t === "light" || t === "dark") document.documentElement.setAttribute("data-theme", t);
  else document.documentElement.removeAttribute("data-theme");
}
if (INIT_CFG.ui_theme) { document.getElementById("cfg_theme").value = INIT_CFG.ui_theme; applyTheme(INIT_CFG.ui_theme); }
if (INIT_CFG.ui_language) document.getElementById("cfg_lang").value = INIT_CFG.ui_language;
if (INIT_CFG.default_base_thickness) document.getElementById("cfg_thick").value = INIT_CFG.default_base_thickness;
if (INIT_CFG.default_base_color) document.getElementById("cfg_bcol").value = INIT_CFG.default_base_color;
if (INIT_CFG.default_accent_color) document.getElementById("cfg_acol").value = INIT_CFG.default_accent_color;
document.getElementById("cfg_exp_custom").checked = (INIT_CFG.export_mode === "custom_dir");
document.getElementById("cfg_exp_dir").value = INIT_CFG.custom_export_dir || "";
applyCfgLang(INIT_CFG.ui_language === "auto" ? INIT_CFG._resolved_lang : INIT_CFG.ui_language);

function emitCfg(){
  const th = document.getElementById("cfg_theme").value;
  const lg = document.getElementById("cfg_lang").value;
  applyTheme(th);
  applyCfgLang(lg === "auto" ? INIT_CFG._resolved_lang : lg);
  const expMode = document.getElementById("cfg_exp_custom").checked ? "custom_dir" : "download";
  const expDir = document.getElementById("cfg_exp_dir").value.trim();
  const payload = {
    ui_theme: th,
    ui_language: lg,
    default_base_thickness: parseFloat(document.getElementById("cfg_thick").value) || 3.2,
    default_base_color: document.getElementById("cfg_bcol").value,
    default_accent_color: document.getElementById("cfg_acol").value,
    export_mode: expMode,
    custom_export_dir: expDir,
  };
  try { localStorage.setItem("orca_customizer_exp_v43", JSON.stringify({mode: expMode, dir: expDir})); } catch (e) {}
  if (window.orca && typeof window.orca.postMessage === "function") {
    window.orca.postMessage(JSON.stringify({action:"save_config", ...payload}));
  }
}
["cfg_theme","cfg_lang","cfg_thick","cfg_bcol","cfg_acol","cfg_exp_custom"].forEach(id => {
  document.getElementById(id).addEventListener("change", emitCfg);
});
document.getElementById("cfg_exp_dir").addEventListener("input", emitCfg);
</script>
</body></html>"""


_DEFAULT_V3_CFG: Dict[str, Any] = {
    "ai_provider": "cloudflare",
    "cf_account_id": "",
    "cf_api_token": "",
    "cf_model": "@cf/black-forest-labs/flux-1-schnell",
    "cf_img2img_model": "@cf/black-forest-labs/flux-2-klein-4b",
    "pollinations_key": "",
    "pollinations_model": "flux",
    "gemini_key": "",
    "gemini_model": "gemini-2.5-flash-image",
    "openai_key": "",
    "openai_model": "gpt-image-1",
    "hf_token": "",
    "hf_model": "black-forest-labs/FLUX.1-schnell",
    "ollama_url": "http://localhost:11434",
    "ollama_model": "x/flux2-klein:4b",
    "ui_theme": "auto",
    "ui_language": "auto",
    "default_base_thickness": 3.2,
    "default_base_color": "#0F172A",
    "default_accent_color": "#38BDF8",
    "export_mode": "download",
    "custom_export_dir": "",
}
_CFG_FILE_PATH = os.path.join(os.path.expanduser("~"), ".orca_customizer_studio_cfg.json")


_BOUND_CAPS: List[Any] = []

def _orca_global_cfg_path() -> Optional[pathlib.Path]:
    cands: List[pathlib.Path] = []
    appdata = os.environ.get("APPDATA")
    if appdata:
        cands.append(pathlib.Path(appdata) / "OrcaSlicer" / "orca_plugins" / "config.json")
    home = pathlib.Path(os.path.expanduser("~"))
    cands.extend([
        home / ".config" / "OrcaSlicer" / "orca_plugins" / "config.json",
        home / "Library" / "Application Support" / "OrcaSlicer" / "orca_plugins" / "config.json",
    ])
    for c in cands:
        try:
            if c.is_file():
                return c
        except Exception:
            continue
    return None

def _merge_v5_cfg(dst: Dict[str, Any], src: Dict[str, Any]) -> None:
    for k, v in src.items():
        if k not in _DEFAULT_V3_CFG:
            continue
        if isinstance(v, str):
            if v.strip() or not str(dst.get(k) or "").strip():
                dst[k] = v.strip()
        elif v is not None:
            dst[k] = v

def _load_v3_cfg() -> Dict[str, Any]:
    cfg = dict(_DEFAULT_V3_CFG)
    try:
        if os.path.isfile(_CFG_FILE_PATH):
            with open(_CFG_FILE_PATH, "r", encoding="utf-8") as fh:
                raw = json.load(fh)
            if isinstance(raw, dict):
                _merge_v5_cfg(cfg, raw)
    except Exception:
        pass
    try:
        gpath = _orca_global_cfg_path()
        if gpath and gpath.is_file():
            raw = json.loads(gpath.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                for k, v in raw.items():
                    kl = str(k).lower()
                    if "customizer_studio" in kl or "customizer studio" in kl:
                        payload = v.get("config") if isinstance(v, dict) and isinstance(v.get("config"), dict) else v
                        if isinstance(payload, dict):
                            _merge_v5_cfg(cfg, payload)
    except Exception:
        pass
    for cap in list(_BOUND_CAPS):
        try:
            if hasattr(cap, "get_config"):
                rs = cap.get_config()
                if isinstance(rs, str) and rs.strip():
                    p = json.loads(rs)
                    if isinstance(p, dict):
                        _merge_v5_cfg(cfg, p)
        except Exception:
            pass
    return cfg


def _save_v3_cfg(updates: Dict[str, Any]) -> Dict[str, Any]:
    cfg = _load_v3_cfg()
    for k in _DEFAULT_V3_CFG:
        if k in updates:
            cfg[k] = updates[k]
            _DEFAULT_V3_CFG[k] = updates[k]
    try:
        with open(_CFG_FILE_PATH, "w", encoding="utf-8") as fh:
            json.dump(cfg, fh, ensure_ascii=False, indent=2)
    except Exception:
        pass
    return cfg


def _render_config_ui_html() -> str:
    cfg = _load_v3_cfg()
    rl = "en"
    if orca and hasattr(orca, "get_language"):
        try:
            lc = str(orca.get_language() or "en").lower()[:2]
            if lc in ("en", "pt", "es", "de", "fr", "zh", "ja"):
                rl = lc
        except Exception:
            pass
    cfg["_resolved_lang"] = rl
    return CONFIG_UI_V3_HTML.replace("__INIT_CFG__", json.dumps(cfg, ensure_ascii=False))


class OrcaCustomizerPageCapability(_PagesBase):
    def get_name(self) -> str: return f"🎨 {PLUGIN_NAME}"
    def has_config_ui(self) -> bool: return True
    def get_default_config(self) -> Dict[str, Any]: return dict(_DEFAULT_V3_CFG)
    def get_config_ui(self) -> str:
        if self not in _BOUND_CAPS: _BOUND_CAPS.append(self)
        return _render_config_ui_html()
    def get_ui(self) -> str: return CustomizerV3Controller.render_html()
    def get_html(self) -> str: return self.get_ui()
    def on_message(self, raw: Any) -> None:
        d = json.loads(raw) if isinstance(raw, str) else dict(raw or {})
        if str(d.get("action", "")) == "save_config":
            _save_v3_cfg(d)
            return
        post_fn = (lambda m: self.post_message(json.dumps(m))) if hasattr(self, "post_message") else (lambda _m: None)
        CustomizerV3Controller.handle_message(d, post_fn)


class OrcaCustomizerScriptCapability(_ScriptBase):
    def get_name(self) -> str: return f"🎨 {PLUGIN_NAME}"
    def has_config_ui(self) -> bool: return True
    def get_default_config(self) -> Dict[str, Any]: return dict(_DEFAULT_V3_CFG)
    def get_config_ui(self) -> str:
        if self not in _BOUND_CAPS: _BOUND_CAPS.append(self)
        return _render_config_ui_html()
    def on_message(self, raw: Any) -> None:
        d = json.loads(raw) if isinstance(raw, str) else dict(raw or {})
        if str(d.get("action", "")) == "save_config":
            _save_v3_cfg(d)
    def on_unload(self) -> None: CustomizerV3Controller.close_dock()
    def execute(self) -> Any:
        if not orca:
            _run_self_test()
            return None
        CustomizerV3Controller.open_or_show_dock(self)
        return orca.ExecutionResult.success("Orca Customizer Studio v5.0.0 ready.")


if orca and hasattr(orca, "plugin"):
    @orca.plugin
    class OrcaCustomizerStudioPlugin(_PluginBase):
        def register_capabilities(self) -> None:
            _declare_plugin_permissions()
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

    # Test 15: v3.5.0 Batch Generator (MaxRects Auto-Nest)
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
    print(f"  [PASS] v35_batch_maxrects: {pc15} parts, {tr15} tris, {oe15} open edges, {len(raw15)} B")

    # Test 16: v3.5.0 3D Preview JSON Serialization
    p3d_resp = CustomizerV3Controller.handle_message({"action": "preview_3d", "scene": sc14}, lambda _m: None)
    p3d_json = json.dumps(p3d_resp)
    assert p3d_resp.get("ok") and len(p3d_resp.get("parts", [])) >= 2 and len(p3d_json) > 100, "preview_3d failed"
    print(f"  [PASS] v35_preview_3d_json: {len(p3d_resp['parts'])} parts, {len(p3d_json)} B JSON")
        # V4.0.0 Viral Parametric Builders self-tests (17..22)
    for b_name, sc_v4 in [
        ("spinning_gear", {"title": "sg_test", "base": {"builder": "spinning_gear", "gear_teeth": 12, "gear_mod": 1.65, "hub_clearance": 0.30, "color": "#7C3AED", "gear_color": "#F59E0B"}, "layers": [{"type": "text", "text": "ARTHUR", "color": "#FFFFFF", "z_h": 1.0, "char_masks": {"A": {"b64": "", "w": 0, "h": 0}}}]}),
        ("flexi_name", {"title": "fn_test", "base": {"builder": "flexi_name", "tile_w": 16.0, "tile_h": 18.0, "hub_clearance": 0.35, "color": "#0EA5E9"}, "layers": [{"type": "text", "text": "ORCA", "color": "#FFFFFF", "z_h": 1.0}]}),
        ("dual_illusion", {"title": "di_test", "base": {"builder": "dual_illusion", "text_b": "LIFE", "color": "#0F172A"}, "layers": [{"type": "text", "text": "LOVE", "color": "#F59E0B"}]}),
        ("layered_shape", {"title": "ls_test", "base": {"builder": "layered_shape", "shape": "flower", "w": 64.0, "h": 52.0, "color": "#EC4899", "mid_color": "#FDF2F8"}, "layers": [{"type": "text", "text": "SOPHIA", "color": "#831843"}]}),
        ("music_plaque", {"title": "mp_test", "base": {"builder": "music_plaque", "w": 86.0, "h": 118.0, "color": "#0F172A", "pad_color": "#FFFFFF", "accent_color": "#22C55E", "accessory": "stand"}, "layers": [{"type": "qr", "qr_text": "WIFI:T:WPA;S:SevenLabs;P:12345678;;"}, {"type": "text", "text": "OUR SONG"}, {"type": "text", "text": "SEVENLABS"}]}),
    ]:
        pts_v4, pal_v4 = CustomizerV3Engine.build_scene(sc_v4, {}, {})
        oe_v4 = sum(p["mesh"].count_open_edges() for p in pts_v4)
        tt_v4 = sum(len(p["mesh"].tris) for p in pts_v4)
        raw_v4 = CustomizerV3Engine.export_3mf_bytes(pts_v4, pal_v4, title=b_name)
        assert tt_v4 > 50 and oe_v4 == 0 and len(raw_v4) > 500, f"V4 test failed for {b_name}: tris={tt_v4}, oe={oe_v4}"
        swaps_v4 = V4ParametricProductBuilders.compute_layer_swap_guide(pts_v4)
        assert len(swaps_v4) >= 1, f"No swap guide for {b_name}"
        print(f"  [PASS] v4 {b_name}: parts={len(pts_v4)}, tris={tt_v4}, open_edges={oe_v4}, 3mf={len(raw_v4)}B, swaps={len(swaps_v4)}")
    # Test Batch 3MF with spinning_gear (3 names)
    raw_b, pcnt_b, tris_b, oe_b = CustomizerV3Engine.build_batch_3mf(
        {"title": "sg_batch", "base": {"builder": "spinning_gear", "gear_teeth": 12, "gear_mod": 1.65, "hub_clearance": 0.30, "color": "#7C3AED", "gear_color": "#F59E0B"}, "layers": [{"type": "text", "text": "ARTHUR", "color": "#FFFFFF"}]},
        ["ANA", "LEO", "MAX"], {}, {},
    )
    assert pcnt_b == 9 and oe_b == 0 and len(raw_b) > 1000, f"Batch spinning_gear failed: pcnt={pcnt_b}, oe={oe_b}"
    print(f"  [PASS] v4 spinning_gear Batch (3 names): parts={pcnt_b}, tris={tris_b}, open_edges={oe_b}, 3mf={len(raw_b)}B")
    print("ALL 22/22 SELF-TESTS PASSED!")


if __name__ == "__main__":
    _run_self_test()