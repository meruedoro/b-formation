"""bf: analyses of the B formation, built on the bformation package (which does all the geometry)."""
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CORE = Path(os.environ.get("BF_CORE", ROOT)).resolve()          # holds config.toml
RESEARCH = Path(os.environ.get("BF_RESEARCH", ROOT / "checks")).resolve()   # holds results/
