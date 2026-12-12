import tomllib
from pathlib import Path

ROOT = Path(__file__).parent.parent


def test_all_extra_lists_every_runtime_extra():
    project = tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]
    extras = project["optional-dependencies"]
    [dep] = extras["all"]
    assert dep.startswith(project["name"] + "[")
    listed = dep[dep.index("[") + 1 : dep.index("]")].split(",")
    assert set(listed) == set(extras) - {"all", "dev", "rust"}
