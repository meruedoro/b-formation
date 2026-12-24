"""Build viewer/B_formation_viewer.html from the bformation package. Standard library only.

The viewer draws; the core computes. Every tour, bend point, collision status, growth path, road,
time of day, decoding step and meeting path in the page comes from the core. The page recomputes a few sample points itself
and shows whether they match the core ("core check")."""
import hashlib, json, os, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CORE = Path(os.environ.get("BF_CORE", ROOT)).resolve()
sys.path.insert(0, str(CORE))
from bformation import build_tour, bend_point, address_to_point, overlap_check, capacity, turn  # noqa: E402
from bformation.geometry import START  # noqa: E402
from bformation.growth import growth_path, read_growth  # noqa: E402
from bformation import roads as core_roads  # noqa: E402
from bformation import day as core_day  # noqa: E402
from bformation import decode as core_decode  # noqa: E402

TEMPLATE = HERE / "template.html"
OUT = HERE / "B_formation_viewer.html"
PLACEHOLDER = "/*__BF_DATA__*/null"
SEEDS = (0, 1, 2)          # level 1, 2, 3 tours when each level uses its own turn order
CHECK_RATIO = 0.2
CHECK_ADDRESSES = ([0, 0, 0], [5, 17, 3], [23, 23, 23], [7, 1, 12])
GROWTH_RATIOS = (0.14, 0.19, 0.2)   # 0.14: the config test value; 0.19 and 0.2: inside the window 0.182676 < r <= 1/5
GROWTH_SEED = 0
DECODE_SHOTS = (7, 15, 3)           # address 24.7.15.3 in tour seed 0, decoded at r = 1/5
MEET_DEPTHS = 10


def r6(v):
    return [round(c, 6) for c in v]


def frac_text(x):
    return f"{x.numerator}/{x.denominator}" if x.denominator <= 1000 else f"{float(x):.4f}"


def export_growth():
    """Growth paths under the emerged settings (core growth_path, depth 2), for both turn-order choices."""
    paths = {}
    for r in GROWTH_RATIOS:
        for order in ("same", "own"):
            g = growth_path(2, r, seed=GROWTH_SEED, order=order)
            res = read_growth(g)
            paths[f"{r:g}|{order}"] = {"dots": [r6(d) for d in g.dots],
                                       "steps": [r6(c) + [a, sg, lvl] for _, c, a, sg, lvl in g.steps],
                                       "read": res}
    times = [core_day.clock_text([n // 24, n % 24]) for n in range(576)]
    return {"ratios": list(GROWTH_RATIOS), "seed": GROWTH_SEED, "paths": paths, "times": times}


def export_roads():
    out = []
    for r in slider_ratios():
        lay = core_roads.road_layout(core_roads.ratio(1 / 3) if abs(r - 1 / 3) < 1e-12 else r)
        out.append({"r": r, "entrance": float(lay["entrance"]), "entrance_text": frac_text(lay["entrance"]),
                    "gap": float(lay["gap"]), "gap_text": frac_text(abs(lay["gap"])), "in_window": lay["in_window"],
                    "looks_touching": lay["looks_touching"], "never_touch": lay["never_touch"],
                    "x_is_entrance": lay["x_is_entrance"], "reach": lay["reach"]})
    return {"crosspoint": float(core_roads.CROSS_FRACTION), "x_entrance_ratio": float(core_roads.R_X_ENTRANCE),
            "layout": out}


def rhythm_day(p):
    """First rhythm tour of block length p that uses all three axes (else the first one), as a tour."""
    blocks = core_day.rhythm_tours(p)
    pick = next((b for b in blocks if len({a for a, _ in b}) == 3), blocks[0])
    turns = list(pick) * (24 // p)
    states = [START]
    for t in turns[:23]:
        states.append(turn(states[-1], *t))
    return {"p": p, "count": len(blocks), "turns": [list(t) for t in turns],
            "bend_points": [list(bend_point(st)) for st in states]}


def export_day():
    return {"rhythms": [rhythm_day(8), rhythm_day(12)],
            "orders": {str(k): v for k, v in core_day.rotation_orders().items()},
            "examples": [{"address": a, "time": core_day.clock_text(a)} for a in ([12], [10, 12], [6, 6], [0, 1])]}


def export_decode():
    """The mod-5 decoder at r = 1/5 on one address, level by level, and the two addresses that meet in the limit."""
    D = core_decode
    ft = lambda x: str(x.numerator) if x.denominator == 1 else frac_text(x)
    states = build_tour(0)[0]
    idx = [D.POSITIONS.index(states[s]) for s in DECODE_SHOTS]
    target = D.point_of(idx)
    assert D.decode(target, len(idx)) == idx
    peel = []
    for lvl in range(len(idx), 0, -1):          # innermost level first
        p = D.point_of(idx[:lvl])
        scaled = [int(x * 2 * 5 ** (lvl - 1)) for x in p]
        world = [[float(c) for c in D.point_of(idx[:lvl - 1] + [q])] for q in range(24)]
        peel.append({"level": lvl, "point": [float(c) for c in p], "point_text": [ft(c) for c in p],
                     "scaled": scaled, "remainders": [c % 5 for c in scaled], "position": idx[lvl - 1],
                     "shot": DECODE_SHOTS[lvl - 1], "bend_point": [float(c) for c in D.POINTS[idx[lvl - 1]]],
                     "world": world})
    e = D.MEETING_EXAMPLE
    path = lambda head, tail: [[float(c) for c in D.point_of([e[head]] + [e[tail]] * (k - 1))] for k in range(1, MEET_DEPTHS + 1)]
    meet = {"A": e["A"], "B": e["B"], "C": e["C"], "D": e["D"],
            "limit": [float(c) for c in e["meet"]], "limit_text": [ft(c) for c in e["meet"]],
            "path_a": path("A", "C"), "path_b": path("B", "D"),
            "gaps": [D.depth_gap(k) for k in range(1, MEET_DEPTHS + 1)],
            "pairs": D.meeting_pairs(), "tail_bound": float(D.tail_bound(D.R_DECODE))}
    return {"ratio": 0.2, "shots": list(DECODE_SHOTS), "positions": idx,
            "target_text": [ft(c) for c in target], "rebuilt_equal": D.point_of(D.decode(target, 3)) == target,
            "peel": peel, "meet": meet}


def slider_ratios():
    """The viewer's slider values (0.12 to 0.345, step 0.005) plus exactly 1/3."""
    return [round(0.12 + i * 0.005, 3) for i in range(46)] + [1 / 3]


def default_ratio():
    """size_ratio from the core's config.toml; 0.14 (below 1/7) if it is missing or unset."""
    path = CORE / "config.toml"
    m = re.search(r"^size_ratio\s*=\s*([0-9.]+)", path.read_text(), re.M) if path.exists() else None
    return float(m.group(1)) if m else 0.14


def core_id():
    """Short fingerprint of the math core's source, so a page can be matched to the code that made it."""
    h = hashlib.sha256()
    for f in sorted((CORE / "bformation").glob("*.py")):
        h.update(f.read_text(encoding="utf-8").encode())
    return h.hexdigest()[:12]


def export_data():
    raw = [build_tour(seed) for seed in SEEDS]
    tours = [{"seed": seed,
              "states": [[list(d), list(b)] for d, b in states],
              "turns": [list(t) for t in turns],
              "bend_points": [list(bend_point(s)) for s in states]}
             for seed, (states, turns) in zip(SEEDS, raw)]
    ratios = []
    for r in slider_ratios():
        oc, cap = overlap_check(r, 3), capacity(r, 3)
        ratios.append({"r": r, "label": "1/3" if abs(r - 1 / 3) < 1e-12 else f"{r:g}",
                       "distinct": oc["distinct"], "collides": oc["collides"],
                       "guaranteed": oc["guaranteed_all_depths"],
                       "inner_spacing": cap["inner_spacing"], "outer_size": cap["outer_size"]})
    same = raw[0][0]
    own = [states for states, _ in raw]
    checks = [{"mode": mode, "r": CHECK_RATIO, "address": a,
               "point": list(address_to_point(a, CHECK_RATIO, same if mode == "same" else own))}
              for mode in ("same", "own") for a in CHECK_ADDRESSES]
    meta = {"core_id": core_id(), "default_ratio": default_ratio()}
    return {"meta": meta, "tours": tours, "ratios": ratios, "checks": checks,
            "growth": export_growth(), "roads": export_roads(), "day": export_day(),
            "decode": export_decode()}


def build(out=OUT):
    template = TEMPLATE.read_text(encoding="utf-8")
    if template.count(PLACEHOLDER) != 1:
        raise SystemExit("template must contain the data placeholder exactly once")
    data = export_data()
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(template.replace(PLACEHOLDER, json.dumps(data, separators=(",", ":"))), encoding="utf-8")
    return out, data


if __name__ == "__main__":
    path, data = build()
    print(f"wrote {path} ({path.stat().st_size // 1024} KB) · core {data['meta']['core_id']} · "
          f"{len(data['ratios'])} ratios · {len(data['checks'])} checks · "
          f"{len(data['growth']['paths'])} growth paths · {len(data['roads']['layout'])} road layouts · "
          f"rhythm days {[d['p'] for d in data['day']['rhythms']]} · "
          f"decode 24.{'.'.join(map(str, data['decode']['shots']))} · meet {data['decode']['meet']['pairs']} pairs")
