"""The independent recount (listing and weighted tally) reproduces the agreed numbers."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
import recount  # noqa: E402

FL, MW = recount.build()


def test_listing_totals_balance_and_join():
    shape, rt, seam = recount.listing(FL, jobs=2)
    B, Bm = sum(shape[0].values()), sum(shape[1].values())
    assert (B, B + Bm) == (8848512, 10311360)
    sorted_shapes = {}
    for (x, y, z), v in shape[0].items():
        k = tuple(sorted((x, y, z), reverse=True))
        sorted_shapes[k] = sorted_shapes.get(k, 0) + v
    assert sorted_shapes == {(8, 8, 8): 1300608, (9, 9, 6): 2664192, (10, 7, 7): 2317824, (10, 10, 4): 851328,
                             (11, 8, 5): 1410048, (11, 11, 2): 129024, (12, 6, 6): 84096, (12, 9, 3): 85248,
                             (12, 12, 0): 6144}
    assert sum(c[0] for c in rt[0].values()) == 567232            # retrace-free rule days
    assert all(set(c) == {4} for (x, y, z), c in rt[0].items() if sorted((x, y, z)) == [0, 12, 12])
    assert seam[0] == [4424256, 4424256] and seam[1] == [Bm, 0]   # exactly half; never in B' - B


def test_weighted_tally_at_one():
    (b, bp), = recount.weighted(MW, [(1, 1)]).values()
    assert (b, bp) == (8848512, 10311360)


def test_interpolation_reads_coefficients():
    want = {(0, 0): 5, (3, 7): 11, (12, 12): 2, (8, 8): 1300608}
    vals = {(x, y): sum(c * pow(x, i, recount.P) * pow(y, j, recount.P) for (i, j), c in want.items()) % recount.P
            for x in recount.NODES for y in recount.NODES}
    assert recount.table_from_values(vals) == want


def test_count_from_the_dots_alone(tmp_path):
    """A third count, sharing no turning formula with the package."""
    import subprocess
    src = Path(__file__).resolve().parents[2] / "checks" / "recount" / "dots_only.c"
    subprocess.run([recount.compiler(), "-O3", str(src), "-o", str(tmp_path / "dots")], check=True)
    assert subprocess.run([str(tmp_path / "dots")], capture_output=True, text=True, check=True).stdout.strip() == "8848512"
