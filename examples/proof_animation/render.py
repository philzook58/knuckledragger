"""Render the Manim video and build its offline step player."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

EXAMPLE = Path(__file__).resolve().parent
VIDEO = "has-lim-at-id.mp4"


def render(output: Path) -> None:
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="kdrag-manim-") as media:
        subprocess.run(
            [
                sys.executable,
                "-m",
                "manim",
                "render",
                "-qm",
                "--format",
                "mp4",
                "--media_dir",
                media,
                "-o",
                str(output / VIDEO),
                str(EXAMPLE / "goal_state.py"),
                "GoalState",
            ],
            check=True,
        )
        chapters = json.loads(Path(media, "chapters.json").read_text(encoding="utf-8"))

    template = (EXAMPLE / "step-player.html").read_text(encoding="utf-8")
    # Escape '<' so a tactic containing '</script>' stays inside the JSON block.
    embedded = json.dumps(chapters).replace("<", r"\u003c")
    player = output / "step-player.html"
    player.write_text(template.replace("__CHAPTERS__", embedded), encoding="utf-8")
    print(f"Open {player} to step through the proof.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=EXAMPLE / "rendered")
    render(parser.parse_args().output)
