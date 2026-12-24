"""bf — command-line analyses of the B formation.

Reading commands:  ratio · address · rules · read · collisions · gaps · road · shortcut · decode · meet
                   encode · verify
Writing commands:  tour · picture
Every number comes from the bformation package; this tool only asks and reports."""
import argparse, json
from fractions import Fraction
from bformation import (address_to_point, build_tour, capacity, check_rule, first_divergence,
                        overlap_check, positions, reverse_read, turn)
from bformation.address import R_GUARANTEE, address_value
from bformation.reading import picture
from bformation import roads
from bformation import decode as dec
from bformation import codebook as cb
from . import files, trails

AXES = "xyz"


def parse_ratio(text):
    r = Fraction(text)
    if not 0 < r < 1:
        raise argparse.ArgumentTypeError("a size ratio must be between 0 and 1")
    return r


def parse_address(text):
    digits = [int(x) for x in text.split(".") if x != ""]
    if not digits or any(not 0 <= d <= 23 for d in digits):
        raise argparse.ArgumentTypeError("an address is digits 0-23 separated by dots, e.g. 7.15.3")
    return digits


def fmt_point(p):
    return "(" + ", ".join(f"{c:.6f}" for c in p) + ")"


# ---------- reading commands ----------
def cmd_ratio(args):
    r = args.r
    rf = float(r)
    label = f"{r.numerator}/{r.denominator}" if r.denominator <= 12 else f"{rf:g}"
    lines = [f"ratio        {label} = {rf:.6f}"]
    lines.append("guarantee    proven: no two addresses of equal length share a point, at any depth (r <= 1/5)"
                 if rf <= R_GUARANTEE else "guarantee    not covered (the proof covers r <= 1/5)")
    collides = False
    for k in range(1, args.depth + 1):
        oc = overlap_check(rf, k)
        collides |= oc["collides"]
        state = "collides" if oc["collides"] else "all distinct"
        lines.append(f"depth {k}      {oc['distinct']:,} / {oc['addresses']:,} points · {state}")
    table = files.research_table()
    if table:
        lines.append("smallest colliding ratio by depth: " +
                     " · ".join(f"{t['depth']}: {t['smallest']:.6f}" for t in table))
    cap = capacity(rf, args.depth)
    lines.append(f"capacity     depth {args.depth}: {cap['addresses']:,} addresses · {cap['bits']:.1f} bits · "
                 f"inner spacing {cap['inner_spacing']:.1e} · outer size x{cap['outer_size']:.2f}")
    return (1 if collides else 0), lines


def cmd_address(args):
    r = float(args.r) if args.r is not None else files.config_ratio()
    states = build_tour(args.seed)[0]
    lines = []
    for a in [args.a] + ([args.b] if args.b else []):
        v = address_value(a)
        lines.append(f"address      24.{'.'.join(map(str, a))}  ·  value {v:.12f}  ·  25 minus value {25 - v:.3e}")
        lines.append(f"point        {fmt_point(address_to_point(a, r, states))}  (r = {r:g}, tour seed {args.seed})")
    if args.b:
        fd = first_divergence(args.a, args.b)
        pa, pb = address_to_point(args.a, r, states), address_to_point(args.b, r, states)
        dist = sum((x - y) ** 2 for x, y in zip(pa, pb)) ** 0.5
        if fd is None:
            lines.append("difference   none in the shared digits (one address continues the other, or they are equal)")
        else:
            lines.append(f"difference   first at level {fd[0]} · step gap {fd[1]} · distance in space {dist:.6f}")
    return 0, lines


def cmd_rules(args):
    states, turns, closed = files.load_tour(args.tour)
    lines, ok = [], True
    valid_blades = set(positions())
    n_bad = sum(1 for s in states if s not in valid_blades)
    distinct = len(set(states))
    lines.append(f"positions    {len(states)} · distinct {distinct} · invalid {n_bad}")
    ok &= len(states) == 24 and distinct == 24 and n_bad == 0
    expected_turns = 24 if closed else 23
    steps_ok = all(turn(states[i], *turns[i]) == states[i + 1] for i in range(min(len(turns), len(states) - 1)))
    closes = closed and len(turns) == 24 and turn(states[23], *turns[23]) == states[0]
    lines.append(f"turns        {len(turns)} (expected {expected_turns}) · each turn leads to the next position: {'yes' if steps_ok else 'NO'}"
                 + (f" · closes on the start: {'yes' if closes else 'NO'}" if closed else ""))
    ok &= len(turns) == expected_turns and steps_ok and (closes or not closed)
    breaks = check_rule(turns, closed)
    if breaks:
        lines.append("rule         broken at turn(s) " + ", ".join(str(i + 1) for i in sorted(breaks)) +
                     " (same axis as the turn before)")
    else:
        lines.append("rule         kept: no turn uses the same axis as the one before")
    ok &= not breaks
    lines.append("verdict      valid tour that keeps the rule" if ok else "verdict      NOT a valid rule tour")
    return (0 if ok else 1), lines


def cmd_read(args):
    arcs, dots = files.load_picture(args.picture)
    count, fork = reverse_read(arcs, dots)
    lines = [f"picture      {len(arcs)} arcs · {len(dots)} dots (no order recorded)"]
    if count == len(dots):
        lines.append(f"read         {count} steps: one path from the start through every dot")
        return 0, lines
    if fork is not None:
        lines.append(f"read         stopped after {count} of {len(dots)} dots: fork at {fmt_point(fork)}")
    else:
        lines.append(f"read         stopped after {count} of {len(dots)} dots: no unread trail leads on")
    return 1, lines


def cmd_collisions(args):
    states, turns, closed = files.load_tour(args.tour)
    c = trails.collisions(states, turns, closed)
    lines = [f"crossings    {c['crossings']} (path crosses an earlier trail; first at step {c['first_crossing_step']})",
             f"retraces     {c['retraces']} (path runs along an earlier trail"
             + (f"; first at step {c['first_retrace_step']})" if c["first_retrace_step"] else ")"),
             "formation    " + (f"lands on its first shot at step {c['formation_collision_step']}"
                                if c["formation_collision_step"] else "no formation collision (open tour)")]
    return 0, lines


def cmd_gaps(args):
    states, turns, _ = files.load_tour(args.tour)
    r = float(args.r) if args.r is not None else files.config_ratio()
    g = trails.gaps(states, turns, r, args.depth)
    lines = [f"empty directions (angle to the nearest trail point), depth {args.depth}" + (f", r = {r:g}" if args.depth > 1 else "")]
    for name in ("axes", "edges", "corners"):
        v = g[name]
        lines.append(f"{name:<12} {len(v):>2} directions · mean {sum(v) / len(v):5.1f}° · range {min(v):.1f}°–{max(v):.1f}°")
    means = {k: sum(v) / len(v) for k, v in g.items()}
    lines.append(f"emptiest     {max(means, key=means.get)}")
    return 0, lines


def frac(x):
    """An exact fraction as p/q when short, else with its decimal value."""
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}" if x.denominator <= 1000 else f"{x.numerator}/{x.denominator} ({float(x):.6f})"


def cmd_road(args):
    lay = roads.road_layout(args.r)
    r, e = lay["r"], lay["entrance"]
    look = f"look touching: {'yes' if lay['looks_touching'] else 'no'} (r > 0.182676)"
    never = "equal-length addresses apart: proven (r <= 1/5)" if lay["never_touch"] else "equal-length addresses apart: NOT covered (proof needs r <= 1/5)"
    where = "inside the window" if lay["in_window"] else "outside the window 0.182676 < r <= 1/5"
    lines = [f"ratio        {frac(r)} = {float(r):.6f}",
             f"window       {look} · {never} · {where}",
             "road         fractions of the way from the center (0) to a dot (1):",
             f"             crosspoint X {frac(roads.CROSS_FRACTION)} · inner world's entrance {frac(e)} · dot 1"]
    if lay["gap"] > 0:
        lines.append(f"gap          X lies {frac(lay['gap'])} of the way before the entrance: empty space between them")
    elif lay["gap"] == 0:
        lines.append("gap          none: X is the entrance (r = 1/4, the first colliding ratio, depth 2)")
    else:
        lines.append(f"gap          none: the entrance lies {frac(-lay['gap'])} before X; X is inside the world's reach")
    steps = [frac(f) for f in (1 - sum(r ** i for i in range(1, k)) for k in range(1, 6))]
    lines.append("on the road  the dot, then its opposite dot again and again: " + " -> ".join(steps) + f" -> ... -> {frac(e)}")
    lines.append(f"reach        each inner world lies within {lay['reach']:.6f} of its dot (r/(1-r) x sqrt 2.5)")
    if not lay["x_is_entrance"]:
        lines.append("X            becomes the entrance only at r = 1/4 (the first colliding ratio, depth 2)")
    return (0 if lay["never_touch"] else 1), lines


def cmd_shortcut(args):
    try:
        spec = json.loads(open(args.drawing).read())
        ev = roads.evaluate(spec, args.r)
    except (OSError, ValueError, KeyError) as exc:
        return 2, [f"error        {exc}"]
    lines = [f"drawing      {args.drawing} · {len(ev['points'])} points · {len(spec.get('lines', []))} lines · "
             f"{len(ev['shapes'])} shapes",
             "points       (bulge, spine) in the B's own frame; Bo, M, T, L, U are named; U is the dot of the shot"]
    for name, p in ev["points"].items():
        road = [t for j, t, own in p["road"] if own]
        extra = f" · on its road at {frac(road[0])}" if road and 0 < road[0] < 1 else ""
        lines.append(f"  {name:<4} ({frac(p['local'][0])}, {frac(p['local'][1])})  {p['note']}{extra}")
    if ev["lines_in_one_B"]:
        lines.append("lines in one B")
        for a, b, res in ev["lines_in_one_B"]:
            lines.append(f"  {a} x {b}   {res}")
    if ev["shapes"]:
        lines.append("shapes")
        for name, ar, par in ev["shapes"]:
            ps = ", ".join(f"{x}||{y}" for x, y in par) or "none"
            lines.append(f"  {name:<6} area {frac(ar)} · parallel sides: {ps}")
    ap = ev["across_positions"]
    order = ["cross inside both", "meet at the center", "meet at an end", "same line", "pass by", "parallel apart"]
    kinds = " · ".join(f"{k} {ap['kinds'].get(k, 0):,}" for k in order if ap["kinds"].get(k, 0) or k == "cross inside both")
    lines.append(f"24 positions {ap['lines']} lines · {ap['pairs']:,} pairs: {kinds}")
    if ev["worlds"]:
        lay = ev["worlds"]["layout"]
        lines.append(f"worlds       r = {frac(lay['r'])} · entrance {frac(lay['entrance'])} · reach {lay['reach']:.6f}")
        for name, w in ev["worlds"]["points"].items():
            reach = ("outside every world's reach" if w["within_reach_of"] == 0
                     else f"within the reach of {w['within_reach_of']} world(s)")
            lines.append(f"  {name:<4} {reach} · {w['road']}")
    return 0, lines


def parse_point(text):
    parts = [x.strip() for x in text.strip().strip("()").split(",")]
    try:
        if len(parts) != 3:
            raise ValueError
        return tuple(Fraction(x) for x in parts)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError('a point is three numbers in brackets, e.g. "(-1/8, 1/8, -3/2)"')


def _blade(state):
    d, b = state
    name = lambda v: next(("+" if c > 0 else "-") + AXES[i] for i, c in enumerate(v) if c)
    return f"spine {name(d)} bulge {name(b)}"


def cmd_decode(args):
    snapped, err = dec.snap(args.point, args.depth)
    if err > Fraction(1, 10 ** 6):
        return 1, [f"no address   {fmt_point([float(x) for x in args.point])} is not a depth-{args.depth} point at r = 1/5 "
                   f"(nearest lattice point is {float(err):.2e} away)"]
    try:
        idx = dec.decode(snapped, args.depth)
    except ValueError as e:
        return 1, [f"no address   {e}"]
    lines = ["ratio        1/5 (the decoder works only here: remainders mod 5 name the bend points)",
             f"point        ({', '.join(frac(x) for x in snapped)})" + ("" if err == 0 else f"  (rounded by at most {float(err):.1e})"),
             "positions    outermost first:"]
    for lvl, i in enumerate(idx, 1):
        lines.append(f"  level {lvl}    position {i:2d} · {_blade(dec.POSITIONS[i])} · bend point ({', '.join(frac(c) for c in dec.POINTS[i])})")
    rebuilt = dec.point_of(idx)
    lines.append("witness      rebuilt point " + ("equals the input" if rebuilt == snapped else "DIFFERS"))
    if args.seed is not None:
        states = build_tour(args.seed)[0]
        shots = [states.index(dec.POSITIONS[i]) for i in idx]
        lines.append(f"address      24.{'.'.join(map(str, shots))}  (shot numbers in tour seed {args.seed}, same order at every level)")
    else:
        lines.append("address      shot numbers need a tour: add --seed (positions alone do not give the order in time)")
    return 0, lines


def cmd_meet(args):
    r = args.r
    tb = dec.tail_bound(r)
    lines = [f"ratio        {frac(r)} = {float(r):.6f}",
             f"tail bound   the whole tail moves a point by at most {frac(tb)} x the first difference (4r/(1-r))"]
    if tb < 1:
        lines.append("limits       separated: no two different infinite addresses meet (proven, r < 1/5)")
        return 0, lines
    e = dec.MEETING_EXAMPLE
    if r == dec.R_DECODE:
        lines.append(f"limits       can meet: A, C, C, ... and B, D, D, ... both converge to ({', '.join(frac(x) for x in e['meet'])})")
        lines.append("             A, B, C, D = positions " + ", ".join(str(e[k]) for k in "ABCD"))
        lines.append("finite depth always apart: " + " · ".join(f"{k}: {dec.depth_gap(k):.6f}" for k in (1, 2, 3, 4, 5)))
        lines.append(f"pairs        {dec.meeting_pairs():,} ordered pairs (a, c, c, ...) = (b, d, d, ...)")
        return 1, lines
    lines.append("limits       not covered: above 1/5 even finite addresses can collide (bf ratio)")
    return 1, lines



def parse_code(text):
    digits = [int(x) for x in text.split(".") if x != ""]
    if not digits or len(digits) > 8 or any(not 0 <= d <= 23 for d in digits):
        raise argparse.ArgumentTypeError("a code is 1-8 numbers 0-23 separated by dots, e.g. 12.20.18")
    return digits


def _code_lines(code, seed):
    lines = [f"code         positions {'.'.join(map(str, code))}  (outermost first)"]
    if seed is not None:
        states = build_tour(seed)[0]
        lines.append(f"address      24.{'.'.join(str(states.index(dec.POSITIONS[i])) for i in code)}  (shot numbers in tour seed {seed})")
    return lines


def cmd_encode(args):
    code = cb.encode(args.point, args.depth)
    v = cb.verify(code)
    lines = ["ratio        1/5 (nearest dot, subtract, repeat one level smaller)",
             f"point        ({', '.join(frac(x) for x in args.point)})"]
    lines += _code_lines(code, args.seed)
    lines.append(f"rebuilt      ({', '.join(frac(x) for x in v['point'])})")
    lines.append(f"error        {cb.error(args.point, code):.6f} (distance from the point to its rebuilt point)")
    lines.append(f"checks       decoder gives the code back: {'yes' if v['decoder'] else 'NO'} · "
                 f"encoding the rebuilt point gives the code back: {'yes' if v['re_encode'] else 'NO'}")
    return (0 if v["decoder"] and v["re_encode"] else 1), lines


def cmd_verify(args):
    code = args.code
    if args.seed is not None:
        states = build_tour(args.seed)[0]
        code = [dec.POSITIONS.index(states[d]) for d in code]
    v = cb.verify(code)
    lines = _code_lines(code, args.seed)
    lines.append(f"point        ({', '.join(frac(x) for x in v['point'])})")
    lines.append(f"decoder      gives the code back: {'yes' if v['decoder'] else 'NO'}")
    lines.append(f"re-encode    gives the code back: {'yes' if v['re_encode'] else 'NO'}")
    lines.append("why          every finite code checks itself at r = 1/5 (proven; codebook.greedy_margin() = 1)")
    return (0 if v["decoder"] and v["re_encode"] else 1), lines


# ---------- writing commands ----------
def cmd_tour(args):
    states, turns = build_tour(args.seed, rule=not args.no_rule, closed=not args.open)
    files.save_tour(args.out, states, turns, args.seed, not args.no_rule, not args.open)
    return 0, [f"wrote        {args.out} · seed {args.seed} · rule {'on' if not args.no_rule else 'off'} · "
               f"{'closed' if not args.open else 'open'} · {len(turns)} turns"]


def cmd_picture(args):
    states, turns, _ = files.load_tour(args.tour)
    if not 1 <= args.shots <= len(states):
        return 2, [f"error        --shots must be 1 to {len(states)}"]
    arcs, dots = picture(states, turns, args.shots)
    files.save_picture(args.out, arcs, dots)
    return 0, [f"wrote        {args.out} · {args.shots} shots · {len(arcs)} arcs · {len(dots)} dots (order removed)"]


def build_parser():
    p = argparse.ArgumentParser(prog="bf", description="Analyses of the B formation, built on the bformation package.")
    sub = p.add_subparsers(dest="command", required=True)
    s = sub.add_parser("ratio", help="collision status, guarantee and capacity of a size ratio")
    s.add_argument("r", type=parse_ratio, help="e.g. 0.2 or 1/3")
    s.add_argument("--depth", type=int, choices=(1, 2, 3), default=3)
    s.set_defaults(func=cmd_ratio)
    s = sub.add_parser("address", help="value and point of an address; with two, where they first differ")
    s.add_argument("a", type=parse_address, help="digits 0-23 separated by dots, e.g. 7.15.3")
    s.add_argument("b", type=parse_address, nargs="?")
    s.add_argument("--r", type=parse_ratio, default=None, help="size ratio (default: the core's config.toml)")
    s.add_argument("--seed", type=int, default=0, help="tour seed for the turn order (default 0)")
    s.set_defaults(func=cmd_address)
    s = sub.add_parser("rules", help="is a tour valid, and does it keep the rule?")
    s.add_argument("tour")
    s.set_defaults(func=cmd_rules)
    s = sub.add_parser("read", help="read the step count from a picture")
    s.add_argument("picture")
    s.set_defaults(func=cmd_read)
    s = sub.add_parser("collisions", help="crossings, retraces and the formation collision of a tour")
    s.add_argument("tour")
    s.set_defaults(func=cmd_collisions)
    s = sub.add_parser("gaps", help="how empty the 6 axis, 12 edge and 8 corner directions stay")
    s.add_argument("tour")
    s.add_argument("--depth", type=int, choices=(1, 2), default=1)
    s.add_argument("--r", type=parse_ratio, default=None, help="size ratio for depth 2 (default: config.toml)")
    s.set_defaults(func=cmd_gaps)
    s = sub.add_parser("road", help="the road from the center to a dot: crosspoint, entrance, gap, window")
    s.add_argument("r", type=parse_ratio, help="e.g. 0.2 or 1/5")
    s.set_defaults(func=cmd_road)
    s = sub.add_parser("shortcut", help="exact check of points and lines drawn inside one B (JSON drawing)")
    s.add_argument("drawing", help="JSON: points (mid / cross / at), lines, shapes; see examples/shortcut1.json")
    s.add_argument("--r", type=parse_ratio, default=None, help="also place the points against the inner worlds")
    s.set_defaults(func=cmd_shortcut)
    s = sub.add_parser("decode", help="exact point at r = 1/5 -> its positions (and shot numbers with --seed)")
    s.add_argument("point", type=parse_point, help='e.g. "(-1/8, 1/8, -3/2)" or decimals from bf address')
    s.add_argument("--depth", type=int, required=True, choices=range(1, 9), help="number of address digits (1-8)")
    s.add_argument("--seed", type=int, default=None, help="tour seed: also give the shot numbers")
    s.set_defaults(func=cmd_decode)
    s = sub.add_parser("meet", help="can two different infinite addresses meet at this ratio?")
    s.add_argument("r", type=parse_ratio, help="e.g. 1/5 or 0.19")
    s.set_defaults(func=cmd_meet)
    s = sub.add_parser("encode", help="any point -> its B code at r = 1/5, rebuilt point, error, self-check")
    s.add_argument("point", type=parse_point, help='e.g. "(0.3, -1.2, 0.8)" or exact "(1/3, 0, -3/2)"')
    s.add_argument("--depth", type=int, default=3, choices=range(1, 9), help="levels in the code (1-8, default 3)")
    s.add_argument("--seed", type=int, default=None, help="tour seed: also give the shot numbers")
    s.set_defaults(func=cmd_encode)
    s = sub.add_parser("verify", help="does a B code check itself? (decoder and re-encoding)")
    s.add_argument("code", type=parse_code, help="positions 0-23 separated by dots, e.g. 12.20.18")
    s.add_argument("--seed", type=int, default=None, help="read the code as shot numbers in this tour seed")
    s.set_defaults(func=cmd_verify)
    s = sub.add_parser("tour", help="write a tour file")
    s.add_argument("--seed", type=int, default=0)
    s.add_argument("--no-rule", action="store_true", help="allow the same axis twice in a row")
    s.add_argument("--open", action="store_true", help="do not close back on the start")
    s.add_argument("-o", "--out", required=True)
    s.set_defaults(func=cmd_tour)
    s = sub.add_parser("picture", help="write the long-exposure picture of a tour after k shots")
    s.add_argument("tour")
    s.add_argument("--shots", type=int, default=24)
    s.add_argument("-o", "--out", required=True)
    s.set_defaults(func=cmd_picture)
    return p


def run(argv):
    """(exit code, output lines) — used by main and by the tests."""
    args = build_parser().parse_args(argv)
    return args.func(args)


def main(argv=None):
    code, lines = run(argv)
    print("\n".join(lines))
    return code
