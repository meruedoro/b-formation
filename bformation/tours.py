"""Tours of the 24 blades, the turn-order rule, and tour files."""
import json, random

from .geometry import TURNS, START, turn


def check_rule(turns, closed=True):
    """Indices i where turn i uses the same axis as turn i-1 (rule break). Closed tours wrap around."""
    bad = [i for i in range(1, len(turns)) if turns[i][0] == turns[i - 1][0]]
    if closed and len(turns) > 1 and turns[0][0] == turns[-1][0]:
        bad.append(0)
    return bad


def build_tour(seed=0, rule=True, closed=True):
    """24 distinct blades from START. Returns (states[24], turns[24 if closed else 23]);
    turns[i] takes states[i] to states[i+1] (the last wraps to START when closed)."""
    rng = random.Random(seed)
    while True:
        states, turns, seen = [START], [], {START}

        def dfs():
            if len(states) == 24:
                if not closed: return True
                for t in TURNS:
                    if turn(states[-1], *t) == START and (not rule or (t[0] != turns[-1][0] and t[0] != turns[0][0])):
                        turns.append(t); return True
                return False
            order = TURNS[:]; rng.shuffle(order)
            for t in order:
                if rule and turns and t[0] == turns[-1][0]: continue
                n = turn(states[-1], *t)
                if n not in seen:
                    seen.add(n); states.append(n); turns.append(t)
                    if dfs(): return True
                    seen.discard(n); states.pop(); turns.pop()
            return False

        if dfs(): return states, turns


def save_tour(states, turns, seed, path):
    """Write a tour to JSON with keys seed, rule, closed, states, turns."""
    closed = len(turns) == len(states)
    data = {"seed": seed, "rule": check_rule(turns, closed) == [], "closed": closed,
            "states": [[list(d), list(b)] for d, b in states],
            "turns": [list(t) for t in turns]}
    with open(path, "w") as f:
        json.dump(data, f, indent=1)
    return data


def load_tour(path):
    """Read a tour written by save_tour. Returns (states, turns) as tuples, same form build_tour returns."""
    with open(path) as f:
        data = json.load(f)
    states = [(tuple(d), tuple(b)) for d, b in data["states"]]
    turns = [tuple(t) for t in data["turns"]]
    return states, turns
