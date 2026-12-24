"""Trail analyses: where the path meets its own earlier trail, and which directions it leaves empty."""
import math
from collections import defaultdict
import numpy as np
from bformation import bend_point
from bformation.geometry import _rot_angle

ARC_SAMPLES = 48


def _arc(start, turn, frac, n):
    a, s = turn
    return [_rot_angle(start, a, s * j / n * frac * math.pi / 2) for j in range(n + 1)]


def trail(states, turns, samples=ARC_SAMPLES):
    """Points along the bend-point trail (ending where the last turn ends: the start, for a closed tour),
    and the step (0-based arc index) each point belongs to."""
    pts, step = [], []
    for i, t in enumerate(turns):
        arc = _arc(bend_point(states[i]), t, 1, samples)[:-1]
        pts += arc
        step += [i] * len(arc)
    pts.append(_arc(bend_point(states[len(turns) - 1]), turns[-1], 1, samples)[-1])
    step.append(len(turns) - 1)
    return np.array(pts), np.array(step)


def _segment_distance(p1, q1, p2, q2):
    d1, d2, r = q1 - p1, q2 - p2, p1 - p2
    a, e = (d1 * d1).sum(1), (d2 * d2).sum(1)
    b, c, f = (d1 * d2).sum(1), (d1 * r).sum(1), (d2 * r).sum(1)
    den = a * e - b * b
    s = np.clip(np.where(den > 1e-12, (b * f - c * e) / np.where(den > 1e-12, den, 1), 0), 0, 1)
    t = np.clip((b * s + f) / np.where(e > 1e-12, e, 1), 0, 1)
    s = np.clip((b * t - c) / np.where(a > 1e-12, a, 1), 0, 1)
    return np.linalg.norm(p1 + d1 * s[:, None] - p2 - d2 * t[:, None], axis=1), p1 + d1 * s[:, None]


def collisions(states, turns, closed, eps=5e-4):
    """Crossings (path crosses an earlier trail), retraces (path runs along an earlier trail),
    and the step at which the whole formation lands on an earlier shot."""
    pts, step = trail(states, turns)
    A, B = pts[:-1], pts[1:]
    n = len(A)
    i, j = np.triu_indices(n, k=2)
    keep = ~((i == 0) & (j == n - 1)) if closed else np.ones(len(i), bool)
    i, j = i[keep], j[keep]
    mid = (A + B) / 2
    near = np.linalg.norm(mid[i] - mid[j], axis=1) <= np.linalg.norm(B - A, axis=1).max() + eps
    i, j = i[near], j[near]
    d, loc = _segment_distance(A[i], B[i], A[j], B[j])
    hit = d < eps
    raw = sorted((int(max(step[a], step[b])), int(min(step[a], step[b])), tuple(np.round(l, 3)))
                 for a, b, l in zip(i[hit], j[hit], loc[hit]))
    merged = {}
    for s_late, s_early, l in raw:
        merged.setdefault(tuple(round(c, 2) for c in l), (s_late, s_early, l))
    by_pair = defaultdict(list)
    for s_late, s_early, l in merged.values():
        by_pair[(s_late, s_early)].append(l)
    cross = sorted(k for k, v in by_pair.items() if len(v) <= 2)
    retrace = sorted(k for k, v in by_pair.items() if len(v) > 2)
    return {"crossings": len(cross), "retraces": len(retrace),
            "first_crossing_step": cross[0][0] + 1 if cross else None,
            "first_retrace_step": min(k[0] for k in retrace) + 1 if retrace else None,
            "formation_collision_step": len(turns) + 1 if closed else None}


def special_directions():
    axes = [v for v in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))]
    edges = [v for v in ((a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1))
             if sum(map(abs, v)) == 2]
    corners = [(a, b, c) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
    return {"axes": axes, "edges": edges, "corners": corners}


def growth_trail(states, turns, r, depth, samples=16):
    """Trail of the growth to `depth` levels (24**depth steps); level 1 moves every step,
    level L moves when all lower levels complete their 24."""
    pts = []
    for n in range(24 ** depth):
        d = [(n // 24 ** L) % 24 for L in range(depth)]
        moving = [all(d[m] == 23 for m in range(L)) for L in range(depth)]
        for k in range(samples):
            f = k / samples
            v = np.zeros(3)
            for L in range(depth):
                a, s = turns[d[L]]
                v += r ** L * np.array(_rot_angle(bend_point(states[d[L]]), a, s * (f if moving[L] else 0) * math.pi / 2))
            pts.append(v)
    return np.array(pts)


def gaps(states, turns, r, depth):
    """Angle (degrees) from each of the 26 special directions to the nearest point of the trail."""
    pts = trail(states, turns)[0] if depth == 1 else growth_trail(states, turns, r, depth)
    u = pts / np.linalg.norm(pts, axis=1)[:, None]
    out = {}
    for name, dirs in special_directions().items():
        v = np.array(dirs, float)
        v /= np.linalg.norm(v, axis=1)[:, None]
        cos = np.clip((v @ u.T).max(axis=1), -1, 1)
        out[name] = [math.degrees(math.acos(c)) for c in cos]
    return out
