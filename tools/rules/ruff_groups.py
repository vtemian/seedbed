from __future__ import annotations

import re

GROUPS = (
    (31, "pyflakes_names", "F401-407 F722 F811-842"),
    (32, "pyflakes_format", "F501-541"),
    (33, "pyflakes_statements", "F601-707 F901"),
    (34, "pycodestyle_lines", "E101-703 E902 W191-605"),
    (35, "pycodestyle_statements", "E711-743"),
    (36, "bugbear_expressions", "B002-020"),
    (37, "bugbear_definitions", "B021-912"),
    (38, "comprehensions", "C400-420"),
    (39, "pyupgrade_typing", "UP006-007 UP013-014 UP019 UP035 UP037 UP040 UP042-047 UP049"),
    (40, "pyupgrade_calls", "UP001-005 UP008 UP011 UP015 UP020-024 UP033 UP039 UP041"),
    (41, "pyupgrade_literals", "UP009-010 UP012 UP017-018 UP025-032 UP034 UP036 UP050"),
    (42, "simplify_statements", "SIM101-118"),
    (43, "simplify_expressions", "SIM201-911"),
    (44, "bandit_code", "S101-202"),
    (45, "bandit_suspicious", "S301-324"),
    (46, "bandit_config", "S501-509 S701-704"),
    (47, "bandit_shell", "S601-612"),
    (48, "naming", "N801-999"),
    (49, "annotations_and_messages", "ANN001-401 BLE001 C901 EM101-103 ERA001 T201-203"),
    (50, "shadowing_and_arguments", "A001-006 ARG001-005 TC004-010"),
    (51, "pylint_convention", "PLC0105-3002"),
    (52, "pylint_definitions", "PLE0100-0605"),
    (53, "pylint_calls", "PLE0643-2515"),
    (54, "pylint_refactor", "PLR0124-5501"),
    (55, "pylint_statements", "PLW0108-0604"),
    (56, "pylint_hazards", "PLW0642-3301"),
    (57, "ruff_collections", "RUF001-019"),
    (58, "ruff_typing", "RUF020-048"),
    (59, "ruff_misc", "RUF049-200"),
    (60, "exceptions_and_loops", "PERF101-403 TRY002-401"),
    (61, "returns_and_pie", "PIE790-810 RET501-508"),
)
CODE = re.compile(r"([A-Z]+)([0-9]+)")
RANGE = re.compile(r"([A-Z]+)([0-9]+)(?:-([0-9]+))?")


def within(code: str, spec: str) -> bool:
    letters, digits = CODE.fullmatch(code).groups()
    for part in spec.split():
        prefix, low, high = RANGE.fullmatch(part).groups()
        if prefix == letters and len(low) == len(digits) and int(low) <= int(digits) <= int(high or low):
            return True
    return False


def group_of(code: str) -> tuple[int, str]:
    found = [(batch, group) for batch, group, spec in GROUPS if within(code, spec)]
    if len(found) != 1:
        raise SystemExit(f"{code}: in {len(found)} groups of tools/rules/ruff_groups.py")
    return found[0]
