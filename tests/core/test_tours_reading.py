from bformation.geometry import START, turn
from bformation.tours import build_tour, check_rule, save_tour, load_tour
from bformation.reading import reverse_read, picture


def test_tours_closed_rule():
    for seed in range(50):
        st, tu = build_tour(seed)
        assert len(set(st)) == 24 and len(tu) == 24
        assert check_rule(tu) == []
        s = START
        for t in tu: s = turn(s, *t)
        assert s == START

def test_reverse_read_rule_exact():
    for seed in range(40):
        st, tu = build_tour(seed)
        for k in range(1, 25):
            assert reverse_read(*picture(st, tu, k))[0] == k

def test_reverse_read_no_rule_forks_exist():
    bad = 0
    for seed in range(40):
        st, tu = build_tour(seed, rule=False, closed=False)
        bad += sum(reverse_read(*picture(st, tu, k))[0] != k for k in range(1, 25))
    assert bad > 0

def test_limit_forged_trail_also_reads():
    """LIMIT, not a feature: any other valid tour also reads back cleanly. The reverse read proves a trail is
    well-formed; it does not prove who made it or that nothing was replaced (no secret key)."""
    a, ta = build_tour(0); b, tb = build_tour(1)
    assert a != b
    assert reverse_read(*picture(b, tb, 24))[0] == 24

def test_save_load_tour_roundtrip(tmp_path):
    st, tu = build_tour(0)
    path = tmp_path / "tour.json"
    save_tour(st, tu, 0, path)
    st2, tu2 = load_tour(path)
    assert st2 == st and tu2 == tu
