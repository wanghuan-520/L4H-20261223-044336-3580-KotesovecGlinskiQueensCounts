"""Turn the prior six lane traces into bounded kernel-evaluation modules."""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path


@dataclass
class SearchNode:
    start: int
    stop: int
    available: int
    selected: int
    lane: int
    depth: int
    children: list


def load_tree(code, compatible, lanes, first, wins):
    cursor = 0

    def read(available, selected, depth):
        nonlocal cursor
        start = cursor
        if depth == 0:
            assert available == 0 and selected in wins
            return SearchNode(start, start, available, selected, -1, 0, [])
        lane = code[cursor]
        cursor += 1
        assert lanes[lane] & selected == 0
        remaining = available & lanes[lane]
        children = []
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            index = bit.bit_length() - 1
            children.append(read(available & compatible[index], selected | bit, depth - 1))
        return SearchNode(start, cursor, available, selected, lane, depth, children)

    result = read(compatible[first], 1 << first, 22)
    assert cursor == len(code)
    return result


def packed(code, start, stop):
    value = 0
    for lane in reversed(code[start:stop]):
        assert lane < 128
        value = (value << 7) | lane
    return hex(value)


def emit_root(first, root, code, module_limit, leaf_limit):
    modules = []

    def branch_name(path):
        return f"cover{first}" + "".join(f"x{i}" for i in path)

    def emit_module(node, path):
        name = f"Upper{first}" + "".join(f"X{i}" for i in path)
        imports = []
        declarations = []

        def emit_theorem(current, loc):
            proof = branch_name(loc)
            a, b = hex(current.available), hex(current.selected)
            header = f"theorem {proof} : Covered wins lanes {a} {b} := by\n"
            if current.stop - current.start <= leaf_limit:
                trace = packed(code, current.start, current.stop)
                declarations.append(header + f"  exact checkedBlock (t := {trace}) "
                                    f"(r := 0) (d := {current.depth}) (by decide +kernel)\n")
                return proof
            child_proofs = []
            for i, child in enumerate(current.children):
                next_path = (*loc, i)
                if node.stop - node.start > module_limit:
                    imports.append(emit_module(child, next_path))
                    child_proofs.append(branch_name(next_path))
                else:
                    child_proofs.append(emit_theorem(child, next_path))
            children = ", ".join(
                f"({hex(child.available)}, {hex(child.selected)})" for child in current.children
            )
            declarations.append(header + f"  apply splitBlock (lane := lane{current.lane}) "
                f"(children := [{children}])\n"
                f"  · exact List.mem_of_getElem? (i := {current.lane}) (by rfl)\n"
                "  · decide +kernel\n  · decide +kernel\n"
                "  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]\n"
                f"    exact ⟨{', '.join(child_proofs + ['True.intro'])}⟩\n")
            return proof

        emit_theorem(node, path)
        source = ["import Covered12", "import Lanes12"]
        source.extend(f"import {module}" for module in imports)
        source.extend(["namespace Q.Twelve", "set_option maxRecDepth 12000",
                       "set_option maxHeartbeats 1800000", *declarations, "end Q.Twelve"])
        Path(name + ".lean").write_text("\n".join(source) + "\n")
        modules.append(name)
        return name

    emit_module(root, ())
    Path(f"upper{first}.list").write_text("\n".join(modules) + "\n")
    return len(modules)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--module-limit", type=int, default=12000)
    parser.add_argument("--leaf-limit", type=int, default=1700)
    args = parser.parse_args()
    data = json.loads(Path("lanes12.json").read_text())
    for first in range(6):
        code = Path(f"trace12x{first}.bin").read_bytes()
        root = load_tree(code, data["compat"], data["lines"], first, set(data["solutions"]))
        count = emit_root(first, root, code, args.module_limit, args.leaf_limit)
        print(f"initial cell {first}: {root.stop} lane tests, {count} Lean modules")


if __name__ == "__main__":
    main()
