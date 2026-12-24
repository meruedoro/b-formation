"""The 24 dots as a self-checking codebook at r = 1/5. Exact fractions throughout.

  encode   any point -> a depth-k code: pick the nearest dot, subtract it, repeat one level smaller
           (nearest dot shrunk by 1/5 per level). Ties, possible only for points off the structure, go to
           the lowest position index.
  rebuild  code -> its exact point (decode.point_of).
  verify   a code checks itself two ways: the mod-5 decoder gives the code back from its point, and
           encoding the point again gives the same code.

Why encoding a code's own point always gives the code back (every finite depth, proven):
  for any two dots a != b, the farthest a tail of deeper levels can push a point toward b is
  max_q q.(b - a) x (r + r^2 + ...) = exactly half the squared gap |b - a|^2 / 2 at r = 1/5 (worst pair).
  A finite tail stays strictly short of that, so the nearest dot is always the true one. Only infinite tails
  reach the halfway line: those are the meeting limits of decode.py.
Checked exhaustively as well: all 7,962,624 codes of depth 5.

What this is not: a better compressor or similarity measure. On one set of 62 loops it kept similarity
as well as random or learned codebooks of the same size, rebuilt far worse than learned ones, and was the only
one whose every code checks itself (100% against 77% random and 88-90% learned)."""
from fractions import Fraction as F
from .decode import POINTS, R_DECODE, point_of, decode

MAX_DEPTH = 8


def _d2(u, v):
    return sum((a - b) ** 2 for a, b in zip(u, v))


def encode(point, depth):
    """Depth-`depth` code (position indices, outermost first) of any 3D point, by nearest dot per level."""
    if not 1 <= depth <= MAX_DEPTH:
        raise ValueError(f"depth must be 1 to {MAX_DEPTH}")
    x = [F(c) for c in point]
    code = []
    for lvl in range(depth):
        s = R_DECODE ** lvl
        best = min(range(24), key=lambda i: (_d2(x, [s * c for c in POINTS[i]]), i))
        code.append(best)
        x = [a - s * c for a, c in zip(x, POINTS[best])]
    return code


def rebuild(code):
    return point_of(code)


def error(point, code):
    """Distance between a point and the rebuilt point of its code."""
    return float(_d2([F(c) for c in point], rebuild(code))) ** 0.5


def verify(code):
    """Does the code check itself? Returns the exact point and both checks."""
    p = rebuild(code)
    return {"point": p, "decoder": decode(p, len(code)) == list(code), "re_encode": encode(p, len(code)) == list(code)}


def greedy_margin():
    """Worst ratio (farthest tail push toward another dot) / (half the squared gap), over all pairs of dots.
    Exactly 1 at r = 1/5: reached only by infinite tails, so every finite code decodes by nearest dot."""
    worst = F(0)
    t = R_DECODE / (1 - R_DECODE)
    for a in range(24):
        for b in range(24):
            if a != b:
                d = [y - x for x, y in zip(POINTS[a], POINTS[b])]
                push = max(sum(q[i] * d[i] for i in range(3)) for q in POINTS) * t
                worst = max(worst, push / (sum(c * c for c in d) / 2))
    return worst
