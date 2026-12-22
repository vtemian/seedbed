import Spec.TypeScript.Full.FileElement
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

structure ImportHints where
  dynamic : Bool := false
  importMeta : Bool := false
  deriving DecidableEq, Repr

def ImportHints.merge (a b : ImportHints) : ImportHints :=
  ⟨a.dynamic || b.dynamic, a.importMeta || b.importMeta⟩

private def deferCall (src : Source) (mode : Mode) (stop : Nat) : Bool :=
  match Initial.scan src stop .normal mode with
  | .error _ => false
  | .ok token => token.kind == .leftParen || token.kind == .less

def Node.importHints (src : Source) (mode : Mode) : Node → ImportHints
  | .mk _ .importKeyword _ _ | .mk _ .importType _ _ => { dynamic := true }
  | .mk span .metaProperty (.token keyword _ (.child name .nil)) _ =>
    if keyword != .kwImport then {}
    else if name.identifierIs src "defer" then { dynamic := deferCall src mode span.stop }
    else { importMeta := true }
  | _ => {}

private def importDot (pos : Nat) : List Token → Bool
  | [] | [_] => false
  | a :: b :: rest =>
    (a.kind == .kwImport && b.kind == .dot && b.span.start == pos) || importDot pos (b :: rest)

def typeProbeImport (src : Source) (ctx : Initial.Context) (trace : Initial.Derivation) : Bool :=
  trace.marks.any fun m =>
    m.rule == .left_hand_side &&
      match Initial.scan src m.stop .typeDelimiter ctx.mode with
      | .error _ => false
      | .ok t =>
        t.kind == .less &&
          match Initial.run grammar src (ranks.fuel src) .type_arguments (ctx.enter .typeProbe) m.stop with
          | .fail (.syntaxError pos) => importDot pos trace.tokens
          | .hit _ _ tr => tr.marks.any fun a => a.rule == .import_type
          | .fail _ => false

variable {src : Source} {kind : FileKind}

def FileElement.hints (e : FileElement src kind) : ImportHints :=
  if !e.trace.tokens.any (fun t => t.kind == .kwImport) then {}
  else
    let direct := e.node.preorder.foldl (fun h n => h.merge (n.importHints src kind.mode)) ({} : ImportHints)
    let extra := !direct.dynamic && e.trace.tokens.any (fun t => t.kind == .less || t.kind == .leftShift) &&
      typeProbeImport src (e.pass.context kind) e.trace
    direct.merge { dynamic := extra }

def sourceHints (first : List (FirstElement src kind)) : ImportHints :=
  first.foldl (fun h e => h.merge e.item.hints) {}

theorem ImportHints.merge_assoc (a b c : ImportHints) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  simp [merge, Bool.or_assoc]

theorem sourceHints_append (xs ys : List (FirstElement src kind)) :
    sourceHints (xs ++ ys) = (sourceHints xs).merge (sourceHints ys) := by
  have aux (acc : ImportHints) :
      ys.foldl (fun h e => h.merge e.item.hints) acc = acc.merge (sourceHints ys) := by
    induction ys generalizing acc with
    | nil => cases acc; simp [sourceHints, ImportHints.merge]
    | cons y ys ih =>
      have he : ImportHints.merge {} y.item.hints = y.item.hints := by simp [ImportHints.merge]
      rw [List.foldl_cons, ih, ImportHints.merge_assoc]
      conv => rhs; arg 2; rw [sourceHints, List.foldl_cons, he, ih]
  rw [sourceHints, List.foldl_append, aux]
  rfl

end Spec.TypeScript.Full
