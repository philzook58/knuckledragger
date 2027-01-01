"""Animate a recorded Knuckledragger proof with Manim Community."""

import json
from functools import cache
from pathlib import Path
import re

import numpy as np
from manim import (
    LEFT,
    FadeIn,
    FadeOut,
    Line,
    Rectangle,
    Scene,
    Succession,
    Text,
    config,
)


BACKGROUND = "#111720"
FOREGROUND = "#EAF0FC"
MUTED = "#A5B2C8"
BLUE = "#9CCBFF"
GREEN = "#8FE1BE"
GOLD = "#FFD28C"
RULE = "#3B4B64"
CODE_LEFT = -6.5
BOARD_LEFT = -2.14
MONO = "DejaVu Sans Mono"
GOAL_ROW_HEIGHT = 0.36
GOAL_COLUMN_WIDTH = 0.151
DISPLAY_NAMES = {"p₀": "p", "ε₀": "ε", "x′1": "u"}
SOURCE_ROWS = (("folded", 0), ("folded", 1), ("unfolded", 0), ("unfolded", 1))


def display(text):
    """Use unambiguous display names for this recorded proof only."""
    return re.sub(
        r"(?:(?<!\w)|(?<=λ))(p₀|ε₀|x′1)(?!\w)",
        lambda match: DISPLAY_NAMES[match[1]],
        text,
    )


def at(x, y):
    return np.array([x, y, 0])


def text_at(value, x, y, *, size=22, color=FOREGROUND, font=MONO):
    return Text(
        value, font=font, font_size=size, color=color, disable_ligatures=True
    ).move_to(at(x, y), aligned_edge=LEFT)


@cache
def goal_word(value):
    # The same reference glyph aligns every word to the same vertical baseline.
    word = Text(
        "H" + value, font=MONO, font_size=18, color=FOREGROUND, disable_ligatures=True
    )
    word.shift(-at(word[1:].get_left()[0], word[0].get_y()))
    return word[1:]


def goal_layout(trace):
    """Reserve each line a slot before playback, including lines that disappear."""
    snapshots = [trace["initial"], *(step["after"] for step in trace["steps"])]
    unfolded = next(rows["goal"] for rows in snapshots if len(rows["goal"]) > 1)
    frames = []
    for snapshot in snapshots:
        rows = snapshot["goal"]
        if not rows:
            frames.append({})
            continue
        goal = [display(row.strip().removeprefix("⊢ ")) for row in rows]
        if len(goal) == 1:
            if goal[0].startswith("∀"):
                binder, body = goal[0].split(", ", 1)
                numbered = [(0, binder + ","), (1, body)]
            else:
                numbered = [(1, goal[0])]
            family = "folded"
        else:
            # The script removes leading binders and premises in order.
            numbered = enumerate(goal, start=len(unfolded) - len(goal))
            family = "unfolded"
        frames.append({(family, slot): row.split() for slot, row in numbered})

    # Reserve enough columns for all versions of each word.
    widths = {}
    for frame in frames:
        for row_key, words in frame.items():
            for index, word in enumerate(words):
                key = (*row_key, index)
                widths[key] = max(widths.get(key, 0), len(word))
    return snapshots, frames, widths


class GoalState(Scene):
    def construct(self):
        self.camera.background_color = BACKGROUND
        trace = json.loads(Path(__file__).with_name("trace.json").read_text())
        steps = trace["steps"]
        snapshots, goals, widths = goal_layout(trace)
        self.add(
            text_at(trace["theorem"], CODE_LEFT, 3.33, size=35),
            text_at("Proof script", CODE_LEFT, 2.62, size=18, color=MUTED),
            text_at("Goal state", BOARD_LEFT, 2.62, size=18, color=MUTED),
            Line(at(-2.55, 2.77), at(-2.55, -2.56), color=RULE, stroke_width=1.2),
            Line(at(BOARD_LEFT, 1.23), at(6.45, 1.23), color=RULE, stroke_width=1.2),
        )
        code = []
        for index, step in enumerate(steps):
            y = 2.04 - index * 0.55
            self.add(text_at(str(step["line"]), CODE_LEFT, y, size=17, color=MUTED))
            row = text_at(step["source"], CODE_LEFT + 0.65, y, size=18, color=MUTED)
            code.append(row)
            self.add(row)
        marker = Rectangle(
            width=0.055, height=0.32, color=BLUE, stroke_width=0, fill_opacity=1
        )

        displayed = self.board(snapshots[0], goals[0], widths)
        self.add(*(mobject for _, mobject in displayed.values()))
        chapters = [{"title": "Initial goal", "start": 0, "settled": 0}]
        self.wait(2)
        for index, step in enumerate(steps):
            chapter = {"title": step["source"], "start": self.renderer.time}
            chapters.append(chapter)
            if index:
                self.play(
                    marker.animate.set_y(code[index].get_y()),
                    code[index - 1].animate.set_color(MUTED),
                    code[index].animate.set_color(FOREGROUND),
                    run_time=0.24,
                )
            else:
                marker.move_to(at(CODE_LEFT - 0.24, code[index].get_y()))
                self.play(
                    FadeIn(marker),
                    code[index].animate.set_color(FOREGROUND),
                    run_time=0.24,
                )
            snapshot = snapshots[index + 1]
            self.cue(index, displayed)
            choosing_witness = step["source"] == "l.exists(eps)"
            if choosing_witness:
                witness = text_at("δ := ε", BOARD_LEFT, -2.02, size=24, color=GOLD)
                self.play(FadeIn(witness), run_time=0.32)
                displayed[("witness",)] = "δ := ε", witness
                self.wait(0.65)
            target = self.board(snapshot, goals[index + 1], widths)
            if choosing_witness:
                target[("witness",)] = displayed[("witness",)]
                for key, (value, glyph) in target.items():
                    if key in displayed and displayed[key][0] == "δ" and value == "ε":
                        glyph.set_color(GOLD)
            displayed = self.transition(displayed, target)
            chapter["settled"] = self.renderer.time
            self.wait((1.55, 3.4, 1.55, 1.75, 2.85, 2.2)[index])

        Path(config.media_dir, "chapters.json").write_text(
            json.dumps(chapters, indent=2)
        )

    def cue(self, index, board):
        if index < len(SOURCE_ROWS):
            row = SOURCE_ROWS[index]
            tokens = [
                glyph
                for key, (value, glyph) in board.items()
                if key[:2] == row and (index != 1 or value.startswith("has_lim_at"))
            ]
        elif index == 4:
            tokens = [
                glyph
                for key, (value, glyph) in board.items()
                if key[0] == "unfolded" and value in {"∃δ", "δ"}
            ]
        else:
            return
        if tokens:
            self.play(
                *(glyph.animate.set_color(GOLD) for glyph in tokens), run_time=0.26
            )
            self.wait(0.42)

    @staticmethod
    def board(snapshot, goals, widths):
        board = {}

        def add(key, value, x, y, *, color=FOREGROUND, size=20):
            board[key] = value, text_at(value, x, y, color=color, size=size)

        if not goals:
            add(("closed",), "No goals", BOARD_LEFT, 0.92, color=GREEN, size=25)
            return board

        add(("turnstile",), "⊢", BOARD_LEFT, 0.92)
        if snapshot["locals"]:
            names, sort = display(snapshot["locals"][0]).split(" : ")
            for index, name in enumerate(names.split()):
                add(
                    ("local", index),
                    f"{name} : {sort}",
                    BOARD_LEFT + 1.75 * index,
                    2.05,
                    color=BLUE,
                )
        for index, hypothesis in enumerate(snapshot["hypotheses"]):
            add(
                ("hypothesis", index),
                display(hypothesis),
                BOARD_LEFT,
                1.58 - index * 0.36,
            )
        for (family, slot), words in goals.items():
            column = 0
            y = 0.92 - slot * GOAL_ROW_HEIGHT
            for index, word in enumerate(words):
                key = family, slot, index
                x = BOARD_LEFT + 0.39 + column * GOAL_COLUMN_WIDTH
                board[key] = word, goal_word(word).copy().shift(at(x, y))
                column += widths[key] + 1
        return board

    def transition(self, before, target):
        animations = []
        for key, (value, current) in target.items():
            if key not in before:
                animations.append(FadeIn(current))
            elif before[key][0] == value:
                target[key] = before[key]
            else:
                animations.append(Succession(FadeOut(before[key][1]), FadeIn(current)))
        animations.extend(
            FadeOut(obj) for key, (_, obj) in before.items() if key not in target
        )
        self.play(*animations, run_time=0.78)
        return target
