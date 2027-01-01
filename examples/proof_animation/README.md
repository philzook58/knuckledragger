# Animated proof state

This Manim Community demo follows [`has_lim_at_id`](../../src/kdrag/contrib/analysis/cont.py#L103)
as it proves that the identity function has limit `p` at `p`. The proof script
stays on the left and the goal state stays on the right. Unchanged text holds
its position across tactics. The scene highlights the binder or formula being
changed and briefly shows the witness `δ := ε`.

The demo uses Manim’s Cairo renderer and DejaVu Sans Mono. On Debian or
Ubuntu, install the system dependencies:

```sh
sudo apt install build-essential pkg-config libcairo2-dev libpango1.0-dev
```

Render the video and the offline step player from the repository root:

```sh
uv run --no-project --python 3.12 --with manim==0.20.0 python examples/proof_animation/render.py
```

The scene uses Manim text objects. Rendering needs no LaTeX installation.

Open `examples/proof_animation/rendered/step-player.html` in a browser. Use
**Previous step** or **Next step** to jump to a settled goal, and **Replay
transition** to see how that goal was reached. The adjacent
`has-lim-at-id.mp4` plays on its own. Pass `--output DIRECTORY` to write the
two files elsewhere.

`trace.json` is a snapshot of the real proof at the recorded Knuckledragger
revision. The scene is laid out for this trace. Rendering uses the snapshot
and requires no proof execution.
