import Spec.TypeScript.Full.NamespaceRest

namespace Spec.TypeScript.Full

open Initial

def namespaceTry (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (label : String) (kw : TokenKind) : Reply Node :=
  markReply .namespace_body label pos
    (bindReply (namespaceLead src ctx pos d kw) fun lead q =>
      namespaceRest src ctx q (run (incremental extra) src d) (kw == .kwNamespace)
        lead [] (src.length - q + 1))

def namespaceReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) : Reply Node :=
  choiceReply (namespaceTry src ctx pos d extra "module" .kwModule)
    (namespaceTry src ctx pos d extra "namespace" .kwNamespace)

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem eval_namespacePart (label : Alternative .namespace_body) (kw : TokenKind)
    (allow : enabled .namespace_body label ctx = true)
    (ne : kw ≠ .eof) (nt : kw ≠ .kwType) :
    eval src (run (incremental extra) src d) ctx pos (namespacePart label kw) =
      namespaceTry src ctx pos d extra label.val kw := by
  have same : run (incremental extra) src d .identifier_reference =
      run grammar src d .identifier_reference := incremental_available rfl
  rw [namespacePart, eval_tag, ite_eq_left allow]
  simp only [eval_importMap, eval_map, eval_seq, eval_importWord ne, eval_namespaceLook nt,
    eval_cut, eval_ref, same, eval_many, bindReply_assoc, bindReply_pure,
    namespaceTry, namespaceLead, namespaceRest, List.nil_append, ← eval_namespaceFinish,
    namespaceRoot]

theorem run_incremental_namespace_body (d : Nat) (on : extra .namespace_body = true) :
    run (incremental extra) src (d + 1) .namespace_body ctx pos =
      namespaceReply src ctx pos d extra := by
  rw [run, incremental_step (body := namespaceBody) on rfl]
  change eval src (run (incremental extra) src d) ctx pos namespaceBody = _
  rw [namespaceBody, eval_choice, eval_namespacePart _ _ rfl (by decide) (by decide),
    eval_namespacePart _ _ rfl (by decide) (by decide)]
  rfl

theorem namespaceReply_module {lead : Token × Node} {q : Nat} {tr : Derivation}
    (hit : namespaceLead src ctx pos d .kwModule = .hit lead q tr) :
    namespaceReply src ctx pos d extra =
      markReply .namespace_body "module" pos (prependReply tr
        (namespaceRest src ctx q (run (incremental extra) src d) false lead [] (src.length - q + 1))) := by
  rw [namespaceReply, namespaceTry, hit, import_bind_hit]
  have no := namespaceRest_committed (src := src) (ctx := ctx) (pos := q)
    (call := run (incremental extra) src d) (ns := false) (lead := lead) (prior := [])
    (fuel := src.length - q + 1)
  change choiceReply (markReply _ _ _ (prependReply tr
    (namespaceRest src ctx q (run (incremental extra) src d) false lead [] (src.length - q + 1)))) _ = _
  cases hr : namespaceRest src ctx q (run (incremental extra) src d) false lead []
      (src.length - q + 1) with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (no hr)

theorem namespaceReply_fallback (miss : namespaceLead src ctx pos d .kwModule = .fail .miss) :
    namespaceReply src ctx pos d extra = namespaceTry src ctx pos d extra "namespace" .kwNamespace := by
  rw [namespaceReply, namespaceTry, miss]
  rfl

end Spec.TypeScript.Full
