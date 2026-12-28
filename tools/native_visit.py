import link_rattle as link
from native_check import other_chain, way_chain


def attach(target, paths):
    control = "λ i. FieldControl ({way}.is i)"
    hits = way_chain("hit.matches!in-Lbrace.is", 7, control)
    other = other_chain(target, 7, control)
    unnamed = other_chain(target, 1, "λ i. FieldName ({way}.is i)")
    unnamed = unnamed.replace("miss.matches!in_default.is", "miss.matches!in_default-kind.is")
    ctl = "subst (λ b. FieldControl known.args.tok.kind ≡ b)"
    name = "subst (λ b. FieldName known.args.tok.kind ≡ b)"
    paths(target, "check", "needs_field", "fn needs_field(source: &[u8], tok: Token, pending: bool) -> bool",
          "FieldVisit", "Needs", "field_visit_model", (), ("source.now", "tok", "pending"),
          witnesses=("byte_at-first.result", "matches!match-kind.control", "matches!match-kind-2.name",
                     "candidate.result", "byte_at-first.ensures.model"), evidence=f"""(elim known.matches!match-kind.branch [
        inl hit ↦ {ctl} (sym hit.control-is) ({hits})
        | inr miss ↦ {ctl} (sym miss.control-is) ({other}) ])
    (elim known.matches!match-kind-2.branch [
        inl hit ↦ {name} (sym hit.name-is) (λ i. FieldName (hit.matches!in-Name.is i))
        | inr miss ↦ {name} (sym miss.name-is) ({unnamed}) ]) known.candidate.is refl""")
    lib = target / "proofs/Lib.antt"
    lib.write_text(link.replace_once(lib.read_text(), "FieldVisit use field_visit_model",
                                    "FieldVisit use field_visit_model, control as FieldControl, named as FieldName"))
