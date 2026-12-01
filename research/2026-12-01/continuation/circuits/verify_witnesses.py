#!/usr/bin/env python3
"""Check the stored circuits using scalar booleans and no solver dependency.

This checks every promised one-row/one-column input, gate arities, backward
references, output bounds, and the stated gate counts. It also checks that the
JSON gate lists and outputs agree with the corresponding Lean definitions.
It does not prove that a smaller circuit is impossible.
"""

import argparse
import json
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_witness(row, lean_text):
    task = row["official_task"]
    n, m = row["n"], row["m"]
    gates, output, mask = row["gates"], row["output"], row["mask"]
    require(n > 0 and m > 0, f"{task}: matrix dimensions must be positive")
    require(0 <= mask < 2 ** (n * m), f"{task}: mask is out of range")
    require(len(gates) == row["actual_gate_count"], f"{task}: gate count mismatch")
    require(0 <= output < n + m + len(gates), f"{task}: invalid output wire")
    for index, (op, inputs) in enumerate(gates):
        require(op in ("and", "or", "not"), f"{task}: unsupported operation")
        arity = 1 if op == "not" else 2
        require(len(inputs) == arity, f"{task}: incorrect arity at gate {index}")
        require(all(type(wire) is int and 0 <= wire < n + m + index for wire in inputs),
                f"{task}: invalid backward reference at gate {index}")

    actual_mask = 0
    for i in range(n):
        for j in range(m):
            wires = [r == i for r in range(n)] + [c == j for c in range(m)]
            for op, inputs in gates:
                if op == "and":
                    value = wires[inputs[0]] and wires[inputs[1]]
                elif op == "or":
                    value = wires[inputs[0]] or wires[inputs[1]]
                else:
                    value = not wires[inputs[0]]
                wires.append(value)
            expected = bool((mask >> (m * i + j)) & 1)
            require(wires[output] == expected, f"{task}: wrong output at ({i}, {j})")
            if wires[output]:
                actual_mask |= 1 << (m * i + j)

    # This intentionally recognizes only the small literal format in this pack.
    name = row["lean_name"].split(".")[-1]
    definition = re.search(
        rf"def\s+{re.escape(name)}\s*:\s*Circuit\s*:=\s*⟨\[(.*?)\],\s*(\d+)⟩",
        lean_text, re.DOTALL)
    require(definition is not None, f"{task}: Lean definition not found")
    lean_gates = []
    for op, inputs in re.findall(r"⟨\.(and|or|not),\s*\[([\d,\s]*)\]⟩", definition.group(1)):
        lean_gates.append([op, [int(value.strip()) for value in inputs.split(",") if value.strip()]])
    require(lean_gates == gates, f"{task}: JSON and Lean gate lists differ")
    require(int(definition.group(2)) == output, f"{task}: JSON and Lean output wires differ")
    return {
        "official_task": task,
        "mask": actual_mask,
        "checked_inputs": n * m,
        "actual_gate_count": len(gates),
        "official_gate_bound": row["official_gate_bound"],
        "meets_official_gate_bound": len(gates) <= row["official_gate_bound"],
        "agrees_with_lean_definition": True,
        "status": "pass",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve().parent
    parser.add_argument("--witnesses", type=Path, default=here / "witnesses.json")
    parser.add_argument("--lean", type=Path, default=here / "CircuitResearch.lean")
    args = parser.parse_args()
    data = json.loads(args.witnesses.read_text())
    require(data["schema_version"] == 1, "unsupported witness schema")
    lean_text = args.lean.read_text()
    results = [check_witness(row, lean_text) for row in data["witnesses"]]
    require(len({row["official_task"] for row in results}) == len(results), "duplicate task IDs")
    print(json.dumps({"status": "pass", "witness_count": len(results),
                      "checked_inputs": sum(row["checked_inputs"] for row in results),
                      "results": results}, indent=2))


if __name__ == "__main__":
    main()
