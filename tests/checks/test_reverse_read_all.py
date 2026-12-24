"""A4: the core's reverse reader in C, against the core and on one sixth of the rule tours."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
import reverse_read_all as rr  # noqa: E402


def test_geometry_three_or_four_sample_patterns_per_arc():
    assert rr.geometry() == "distinct sample masks per arc: 3:96 4:48"


def test_c_reader_equals_core_reader_on_samples():
    total, agree, misreads = rr.samples(10, 30, seed=5)
    assert total == 960 and agree == total and misreads > 0


def test_one_sixth_of_the_rule_tours_reads_at_every_prefix():
    assert rr.job(0, 1) == [1474752, 35394048, 0, 0, 0, 1474752, 1474752]
