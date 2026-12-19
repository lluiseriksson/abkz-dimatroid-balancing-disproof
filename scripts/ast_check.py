#!/usr/bin/env python3
"""AST zero-float audit for verify_zero_float.py.

Reports (float_literals, float_calls, float_imports) and exits nonzero if any > 0.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {"math", "numpy", "scipy", "mpmath", "cmath", "statistics", "random"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_lits = 0
    float_calls = 0
    float_imps = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    float_imps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                float_imps += 1
    return float_lits, float_calls, float_imps


def main() -> int:
    target = Path(__file__).resolve().parent / "verify_zero_float.py"
    counts = audit_file(target)
    print(f"AST_ZERO_FLOAT({target.name}) = {counts}")
    if any(c > 0 for c in counts):
        print("FAIL: non-zero float construct detected", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
