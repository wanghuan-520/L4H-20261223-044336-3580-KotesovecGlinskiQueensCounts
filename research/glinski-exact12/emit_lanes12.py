"""Generate exact lane-table checks in small independent Lean modules."""

import json
from pathlib import Path


def main():
    data = json.loads(Path("lanes12.json").read_text())
    keys = data["keys"]
    module_names = []
    for start in range(0, len(keys), 4):
        name = f"LaneChecks12X{start}"
        module_names.append(name)
        text = [
            "import Certify12",
            "import Lanes12",
            "namespace Q.Twelve",
            "set_option maxRecDepth 12000",
            "set_option maxHeartbeats 1800000",
        ]
        for lane in range(start, min(start + 4, len(keys))):
            axis, coordinate = keys[lane]
            text.extend([
                f"theorem lane_ok{lane} : certified 12 idx lane{lane} := by",
                f"  apply lineSound12 (i := {axis}) (j := ({coordinate}))",
                "  · rw [mem_line]",
                "    decide",
                "  · decide +kernel",
            ])
        Path(name + ".lean").write_text("\n".join(text + ["end Q.Twelve"]) + "\n")

    certificate_list = ",".join(f"lane_ok{i}" for i in range(len(keys)))
    text = [f"import {name}" for name in module_names]
    text.extend([
        "namespace Q.Twelve",
        "theorem allLanes12 : ∀ l ∈ lanes, certified 12 idx l := by",
        "  simp only [lanes,List.forall_mem_cons,List.not_mem_nil,false_implies]",
        f"  exact ⟨{certificate_list},fun _ => True.intro⟩",
        "end Q.Twelve",
    ])
    Path("AllLanes12.lean").write_text("\n".join(text) + "\n")
    Path("lanes12.list").write_text("\n".join(module_names + ["AllLanes12"]) + "\n")


if __name__ == "__main__":
    main()
