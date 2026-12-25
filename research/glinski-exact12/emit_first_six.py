"""Connect the six certified starting branches to the checked reflection step."""

import json
from pathlib import Path


def main():
    data = json.loads(Path("lanes12.json").read_text())
    imports = ["Mathlib.Tactic.IntervalCases", "AllLanes12", "FirstCover12", "Side12Postprocess"]
    imports.extend(f"Upper{i}" for i in range(6))
    output = [f"import {name}" for name in imports]
    output.extend(["namespace Q.Twelve", "set_option maxRecDepth 12000",
                   "set_option maxHeartbeats 1800000"])
    for i, point in enumerate(data["points"][:6]):
        p = "(" + ",".join(str(v) for v in point) + ")"
        output.extend([
            f"theorem firstBranch{i} {{s : Finset Cell}} (sol : glinskiQueens 12 s) "
            f"(hp : {p} ∈ s) :",
            "    ∃ w ∈ wins, ∀ q ∈ s, bitOn w (idx q) := by",
            f"  apply coveredFromFirst allLanes12 (move := m{i}) (sol := sol) (hp := hp)",
            "  · decide +kernel",
            f"  · exact cover{i}",
        ])
    output.extend([
        "theorem firstSixCovered (s : Finset Cell) (sol : glinskiQueens 12 s)",
        "    (h : ∃ p ∈ s, p.1 = -11 ∧ p.2.1 < 6) :",
        "    ∃ w ∈ wins, ∀ q ∈ s, bitOn w (idx q) := by",
        "  obtain ⟨⟨x, y, z⟩, hp, hx, hy⟩ := h",
        "  obtain ⟨eq, bx, by', bz⟩ := sol.2.1 _ hp",
        "  change x = -11 at hx",
        "  change y < 6 at hy",
        "  change x + y + z = 0 at eq",
        "  change z.natAbs < 12 at bz",
        "  have hy0 : 0 ≤ y := by omega",
        "  subst x",
        "  have hz : z = 11 - y := by omega",
        "  subst z",
        "  interval_cases y",
    ])
    output.extend(f"  · exact firstBranch{i} sol hp" for i in range(6))
    output.extend([
        "theorem exact12 : glinskiCount 12 = 72 :=",
        "  countFromFirstSix firstSixCovered",
        "#print axioms exact12",
        "end Q.Twelve",
    ])
    Path("Exact12.lean").write_text("\n".join(output) + "\n")


if __name__ == "__main__":
    main()
