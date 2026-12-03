"""Prepare a proof against the independently written statement in this directory."""
import sys
from pathlib import Path

REVIEW = Path(__file__).resolve().parent
sys.path.insert(0, str(REVIEW.parent))
from bundle import build

ID = "chen-lin-path-direction-flip-threshold"
MODULE = "OMAStatements.S_chen_lin_path_direction_flip_threshold"


def solution():
    data, _, _ = build(["FlipThreshold"], [])
    lines = [f"import {MODULE}"]
    lines.extend(line for line in data.decode("utf-8").splitlines()
                 if not line.startswith("#print axioms "))
    bridge = (REVIEW / "StatementBridge.lean").read_text(encoding="utf-8").splitlines()
    lines.extend(line for line in bridge if not line.startswith(("import ", "#print ")))
    lines.extend(["", f"theorem OMA.solution : type_of% @OMA.S_{ID.replace('-', '_')}.main :=",
                  "  ChenLin.StatementBridge.transfer ChenLin.PathThreshold.exact_liminf"])
    return ("\n".join(lines) + "\n").encode("utf-8")


if __name__ == "__main__":
    out = REVIEW / "proofs" / (ID + ".lean")
    out.parent.mkdir(exist_ok=True)
    data = solution()
    if len(data) > 512 * 1024:
        raise ValueError(f"submission has {len(data)} bytes, above the 512 KiB limit")
    out.write_bytes(data)
    print(f"{len(data)} bytes written to {out}")
