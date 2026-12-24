"""Reading and writing the tool's files. Tours use the core's format; pictures carry no order."""
import json, re
from pathlib import Path
from . import CORE, RESEARCH


def save_tour(path, states, turns, seed, rule, closed):
    data = {"seed": seed, "rule": rule, "closed": closed,
            "states": [[list(d), list(b)] for d, b in states], "turns": [list(t) for t in turns]}
    Path(path).write_text(json.dumps(data, indent=1))


def load_tour(path):
    """(states, turns, closed). A tour file holds 24 states as (spine, bulge) and its turns as (axis, sign)."""
    data = json.loads(Path(path).read_text())
    states = [(tuple(d), tuple(b)) for d, b in data["states"]]
    turns = [tuple(t) for t in data["turns"]]
    closed = data.get("closed", len(turns) == len(states))
    return states, turns, closed


def save_picture(path, arcs, dots):
    """Arcs and dots sorted, so the file records no order: the step count must come from the trails."""
    data = {"arcs": sorted([{"start": list(p), "turn": list(t)} for p, t in arcs], key=lambda a: (a["start"], a["turn"])),
            "dots": sorted(list(d) for d in dots)}
    Path(path).write_text(json.dumps(data, indent=1))


def load_picture(path):
    data = json.loads(Path(path).read_text())
    arcs = [(tuple(a["start"]), tuple(a["turn"])) for a in data["arcs"]]
    dots = {tuple(d) for d in data["dots"]}
    return arcs, dots


def config_ratio():
    """size_ratio from the core's config.toml (an example value); 0.14 if missing."""
    path = CORE / "config.toml"
    m = re.search(r"^size_ratio\s*=\s*([0-9.]+)", path.read_text(), re.M) if path.exists() else None
    return float(m.group(1)) if m else 0.14


def research_table():
    """Smallest colliding ratio per depth from checks/results, or [] if that file is absent."""
    path = RESEARCH / "results" / "collisions_by_depth.json"
    return json.loads(path.read_text()) if path.exists() else []
