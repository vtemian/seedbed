from layout_header import BASE, CLOSE, OPEN, VIEW, imports
from layout_model import groups, snake


def token(c):
    value = c.field.var
    if c.selector == "phase":
        return f"(match {value} with | .Ordinary => none | .TypeOnly => some .KwType | .Deferred => some .KwDefer)"
    if c.selector == "attribute":
        return f"(some (if {value} then .KwAssert else .KwWith))"
    if c.selector == "heritage":
        return f"(some (if {value} then .KwExtends else .KwImplements))"
    if c.selector == "prefix":
        return f"(some (match {value} with | .Keyof => .KwKeyof | .Unique => .KwUnique | .Readonly => .KwReadonly))"
    return f"(some {value})"


def flag(c):
    if c.selector == "typed":
        return f"(match {c.field.var} with | .TypeOnly => true | _ => false)"
    return c.field.var if c.field else "false"


def actual(c):
    if c.form in {"child", "optional"}:
        val = "none"
        if c.field:
            val = (f"(some (.Arena {c.field.var}))" if c.field.ty == "NodeId"
                   else f"(maybe {c.field.var})")
        expr = f".One {val}"
    elif c.form in {"many", "optionalMany"}:
        val = "none"
        if c.field:
            val = f"(some {c.field.var})" if c.field.ty == "Items" else c.field.var
        expr = f".Many {val}"
    elif c.form == "flag":
        expr = f".Flag {flag(c)}"
    elif c.form == "derived":
        expr = ".Derived"
    else:
        expr = f".Token {token(c)}"
    return f"⟨{c.code}#usize, {expr}⟩"


def witness(c):
    if c.form == "derived":
        return f"(.derived .{c.recipe})"
    if c.form == "flag":
        return "(.flag _)"
    if c.form in {"token", "optionalToken"}:
        return "(.token _)"
    if not c.field:
        return ".absent" if c.form == "optionalMany" else "(.one .none)"
    h = f"h{c.field.ix}"
    if c.field.ty == "NodeId":
        return f"(.one (.some (.arena (ct {h}))))"
    if c.field.ty == "Option<NodeId>":
        return f"(.one (ct.optional {h}))"
    if c.field.ty == "Items":
        return f"(.many (ct.many {h}))"
    return f"(ct.optMany {h})"


def plan(row):
    end = ".nil"
    for c in reversed(row.columns):
        end = f"(.cons rfl {witness(c)} {end})"
    return end


def by_slot(row, number):
    fields = ",\n      ".join(map(actual, row.columns))
    eqs = ["direct", "layouts.direct", "form"]
    if row.columns:
        eqs.append(f"layouts.direct_{number}")
    else:
        eqs.append("List.getElem?_nil")
    lines = [f"  have rows : BySlot (direct raw i) [{fields}] := by",
             "    intro k",
             f"    simp only [{', '.join(eqs)}]"]
    if row.columns:
        lines += ["    generalize k.val = j", "    match j with"]
        for ix, c in enumerate(row.columns):
            proof = "rfl"
            if c.field and c.field.ty == "Option<NodeId>":
                proof = f"exact optional_one_eq {c.code}#usize {c.field.var}"
            elif c.field and c.field.ty == "Option<Items>":
                proof = f"exact optional_many_eq {c.code}#usize {c.field.var}"
            elif c.form in {"child", "optional"}:
                proof = "simp only [one, Std.bind_ok]; rfl"
            elif c.form in {"many", "optionalMany"}:
                proof = "simp only [many, Std.bind_ok]; rfl"
            elif c.selector in {"phase", "typed", "prefix", "attribute", "heritage"}:
                proof = f"cases {c.field.var} <;> rfl"
            lines.append(f"    | {ix} => {proof}")
        lines.append(f"    | _ + {len(row.columns)} => rfl")
    return lines


RESOLVERS = {
    "MappedType": "resolveMappedType",
    "ConditionalExpression": "resolveConditional",
    "IndexSignature": "resolveIndexSignature",
    "CallSignature": "resolveCallSignature",
    "ConstructSignature": "resolveCallSignature",
    "GetAccessor": "resolveAccessor",
    "SetAccessor": "resolveAccessor",
    "FunctionType": "resolveFunctionType",
    "MethodSignature": "resolveMethodSignature",
    "PropertySignature": "resolvePropertySignature",
    "ClassDeclaration": "resolveClass",
    "ClassExpression": "resolveClass",
    "Parameter": "resolveParameter",
    "TypeParameter": "resolveTypeParameter",
}
GUARDED = {
    "PrefixUnaryExpression": "decodeUnary",
    "PostfixUnaryExpression": "decodePostfix",
    "MetaProperty": "decodeMeta",
}


def invert(row):
    out = []
    current = "result"
    if not row.reads:
        return ["  cases result"]
    helper = RESOLVERS.get(row.raw)
    if helper:
        out.append("  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result")
        current = "value"
    do_form = helper is not None and row.raw != "MappedType"
    final_map = not do_form and row.raw not in GUARDED
    for i, f in enumerate(row.reads):
        v = f"tail{f.ix}"
        if i == len(row.reads) - 1 and final_map:
            out.append(f"  obtain ⟨_, h{f.ix}, rfl⟩ := Option.map_eq_some_iff.mp {current}")
        else:
            out.append(f"  obtain ⟨_, h{f.ix}, {v}⟩ := Option.bind_eq_some_iff.mp {current}")
        current = v
    if do_form:
        out.append(f"  cases {current}")
    if row.raw in GUARDED:
        out.append(f"  unfold {GUARDED[row.raw]} at {current}")
        if row.raw == "MetaProperty":
            out += [f"  split at {current}",
                    "  case' isTrue eq =>",
                    "    have e : p0 = .KwNew := specTokenKind_injective eq",
                    "    subst p0",
                    f"    cases {current}",
                    "  case' isFalse =>",
                    f"    split at {current}",
                    "    case' isTrue eq =>",
                    "      have e : p0 = .KwImport := specTokenKind_injective eq",
                    "      subst p0",
                    f"      cases {current}",
                    "    case isFalse => contradiction"]
        else:
            out += [f"  split at {current} <;> first | contradiction | cases {current}"]
    return out


def selector(row):
    if row.raw == "Operator":
        return ["  obtain ⟨op, selected, rfl⟩ := Option.map_eq_some_iff.mp result",
                "  have hk := ((Full.findToken_some Full.BinaryOp.distinct.1).mp selected).2",
                "  rw [lowered hk] at form"]
    primitive = row.raw == "KeywordType"
    select = "primitiveSelect" if primitive else "modifierSelect"
    names = "Full.primitiveKeywords, Full.dottedKeywords" if primitive else "Full.modifierKeywords"
    cases = " | ".join(["rfl"] * len(row.choices))
    return [f"  cases hs : Full.{select} (specTokenKind p0)",
            "  case none => rw [hs] at result; contradiction",
            "  case' some entry =>",
            "    rw [hs] at result",
            f"    obtain ⟨hm, hk⟩ := Full.{select}_some.mp hs",
            "    rw [lowered hk] at form",
            f"    simp only [{names}, List.cons_append, List.nil_append,",
            "      List.mem_cons, List.not_mem_nil, or_false] at hm",
            f"    rcases hm with {cases} <;> cases result"]


def operator_result(number):
    return f"""
  obtain ⟨tag, found, fits⟩ :
      ∃ tag, layouts.select_operator (token.TokenKind.ofNat op.token.ctorIdx) = ok (some tag) ∧
        tag.view = op.kind := by
    cases op <;> exact ⟨_, rfl, rfl⟩
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_{number}, form, found, context,
      Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, fits, rfl, rfl⟩
  · cases op <;> exact .nil"""


def theorem(row, number):
    args = " ".join("{" + f.var + " : " + f.type_name + "}" for f in row.fields)
    head = f"theorem ordinary_{snake(row.raw)}"
    if args:
        head += " " + args
    lines = [head, "    (d : Decoded src x i raw v)",
             f"    (form : raw.kind = {row.lean_pattern}) : DirectResult src x i raw v := by",
             "  have result := d.result",
             "  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result"]
    if row.reads:
        lines.append("  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i")
    lines += by_slot(row, number)
    if row.dynamic:
        lines += selector(row)
    else:
        lines += invert(row)
    if row.raw == "Operator":
        return "\n".join(lines) + operator_result(number)
    split = row.raw in {"ImportClause", "HeritageClause", "ImportAttributes", "TypeOperator"}
    if split:
        lines.append("  cases p0")
    pad = "  "
    if row.dynamic or split or row.raw == "MetaProperty":
        lines.append("  all_goals")
        pad = "    "
    lines.append(pad + "refine direct_intro rows ?_ ?_")
    header = f"ordinary, layouts.ordinary, layouts.ordinary_{number}, form"
    if row.dynamic:
        lines += [pad + f"· simp only [{header}, layouts.select_{snake(row.raw)}]",
                  pad + "  erw [Std.bind_ok]",
                  pad + "  simp only [context, Std.bind_ok, WP.spec_ok]"]
    else:
        lines.append(pad + f"· simp only [{header}, context, Std.bind_ok, WP.spec_ok]")
    lines += [pad + "  exact ⟨_, rfl, rfl, rfl, rfl⟩",
              pad + f"· exact {plan(row)}"]
    return "\n".join(lines)


def module(number, batch):
    texts = [theorem(row, number) for row in batch if not row.manual]
    return (imports("FullCheckDirect") + OPEN + VIEW + "\n"
            + "\n\n".join(texts) + "\n" + CLOSE)


def branches(rows, modules):
    cases = []
    classification = []
    for row in rows:
        classification.append(f"  | {row.shape} => {'False' if row.manual else 'True'}")
        proof = "False.elim supported" if row.manual else f"ordinary_{snake(row.raw)} d form"
        cases.append(f"  | {row.raw} => exact {proof}")
    return imports(*modules) + OPEN + VIEW + f"""
def Ordinary : Kind → Prop
{chr(10).join(classification)}

theorem ordinary_spec (d : Decoded src x i raw v) (supported : Ordinary raw.kind) :
    (ordinary raw ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄) ∧
      ∀ k : Usize, direct raw i k ⦃ r => Read src x r (fields v)[k.val]? ⦄ := by
  generalize form : raw.kind = tag at supported
  cases tag with
{chr(10).join(cases)}
""" + CLOSE


def bridge(rows):
    out = {"FullCheckDirect": BASE}
    modules = []
    for number, batch in groups(rows):
        if any(not row.manual for row in batch):
            name = f"FullCheckOrdinary{number:02}"
            out[name] = module(number, batch)
            modules.append(name)
    out["FullCheckOrdinary"] = branches(rows, modules)
    return out
