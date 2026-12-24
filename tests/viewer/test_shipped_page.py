"""The page in the repo is the one the current code builds."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "viewer"))
import build_viewer as bv


def test_shipped_page_is_current(tmp_path):
    fresh, _ = bv.build(tmp_path / "page.html")
    assert bv.OUT.read_bytes() == fresh.read_bytes(), "run: python viewer/build_viewer.py"
