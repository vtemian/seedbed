from __future__ import annotations

import re
from dataclasses import dataclass


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def name(value):
    require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", value), f"Invalid name {value!r}")
    return value


def pascal(rule):
    return "".join(part.capitalize() for part in rule.split("_"))


@dataclass(frozen=True)
class Group:
    rule: str
    classifier: str
    rows: tuple[tuple[str, int], ...]
    count: int
    base: int
    suffix: str

    @property
    def scope(self):
        return "Choice" + pascal(self.rule)

    @property
    def fun(self):
        return "check_" + self.rule

    @property
    def rust_ns(self):
        return "seedbed_typescript.check." + self.rule


def load(data):
    entries = [(name(rule), name(label)) for rule, label in data["entries"]]
    require(len(entries) == len(set(entries)), "Non-unique checkAlternatives")
    suffixes = {}
    base = len(entries)
    tail = []
    for key, size in reversed(data["blocks"]):
        require(key not in suffixes and type(size) is int and size > 0, f"Bad block {key}")
        tail.insert(0, name(key))
        base -= size
        suffixes[key] = (base, size, " ++\n    ".join(tail))
    require(base >= 0, "Invalid registry suffix")
    groups = {}
    for item in data["groups"]:
        rule = name(item["rule"])
        require(rule not in groups, f"Duplicate family {rule}")
        matches = [(name(key), p) for p, (r, key) in enumerate(entries) if r == rule]
        require(sorted(k for k, _ in matches) == sorted(item["choices"]), rule)
        separate = item["separate"]
        require(set(separate) < {k for k, _ in matches}, f"Unknown separate alternative in {rule}")
        rows = tuple((k, p) for k, p in matches if k not in separate)
        require(item["block"] in suffixes, f"Unknown registry block for {rule}")
        start, size, suffix = suffixes[item["block"]]
        require(rows and all(start <= p < start + size for _, p in rows), rule)
        require(rows[-1][1] - rows[0][1] + 1 == len(rows), f"Interleaved family {rule}")
        groups[rule] = Group(rule, name(item["classifier"]), rows, len(entries), start, suffix)
    require(len({g.scope for g in groups.values()}) == len(groups), "Duplicate module name")
    code = {}
    for plan in data["plans"]:
        rule = plan["rule"]
        require(rule in groups and rule not in code, f"Unknown or repeated plan {rule}")
        require(sorted(a["label"] for a in plan["arms"]) == sorted(k for k, _ in groups[rule].rows),
                f"Incomplete plan {rule}")
        name(plan["tag"])
        name(plan["plan"])
        name(plan["equation"])
        for arm in plan["arms"]:
            name(arm["role"])
            require(type(arm["slot"]) is int and 0 <= arm["slot"] < 32, rule)
            require(arm["selector"] == "child_span" or
                    (arm["selector"] == "inner_range" and arm["many"] is True), rule)
        code[rule] = plan
    require(groups, "Expected at least one classifier")
    require("generator_check" not in groups or "method_check" in groups,
            "The generator classifier consumes the method result from the same visit")
    return groups, code


def key(label):
    return f'⟨"{label}", by decide⟩'


def ranked(group):
    rows = ",\n     ".join(f"({key(k)}, {p})" for k, p in group.rows)
    offsets = ", ".join(f"{group.base} + {p-group.base}" for _, p in group.rows)
    return f"""import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.{group.scope}

def group : ChoiceGroup .{group.rule} :=
  ⟨{group.classifier}, rfl,
    [{rows}], by decide⟩

private def following : List SyntaxCheck :=
  {group.suffix}

private theorem suffix : syntaxChecks.drop {group.base} = following := by
  have tail : following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have offset : {group.count} - following.length = {group.base} := by decide +kernel
  rw [offset] at tail
  exact tail.symm

private theorem slot (j : Nat) :
    indexedCheck ({group.base} + j) = following[j]?.map fun c => (c, {group.base} + j) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem registered : group.Registered := by
  change [{offsets}].filterMap indexedCheck = group.entries
  simp only [List.filterMap_cons, List.filterMap_nil, slot]
  rfl

theorem independent : IgnoresRegex group.entries :=
  group.independent (fun _ _ _ => rfl)

end Spec.TypeScript.Full.{group.scope}
"""


def mark_rust(group):
    arms = [f"""pub(crate) fn emit_{k}(span: Span) -> Issue {{
    Issue {{ priority: {p}, span }}
}}""" for k, p in group.rows]
    return "use crate::parser::full::check_stack::Issue;\nuse crate::text::Span;\n\n" + "\n\n".join(arms) + "\n"


def mark_proof(group):
    scope = group.rust_ns + ".marks"
    arms = [f"""theorem emit_{k}_spec (s : text.Span) (m : Span) (span : specSpan s = m) :
    emit_{k} s ⦃ i => Reports Full.{group.scope}.group (some i)
      (some ({key(k)}, m)) ⦄ :=
  (WP.spec_ok _).mpr (.hit (by dsimp only; decide) span)
""" for k, _ in group.rows]
    return f"""import Proofs.TypeScript.Parser.FullCheckChoice
import Spec.TypeScript.Full.Check{group.scope}
open Aeneas Aeneas.Std Result

namespace {scope}

open Spec.TypeScript parser.full.check_stack

{chr(10).join(arms)}
end {scope}
"""
