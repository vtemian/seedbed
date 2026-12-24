import Spec.TypeScript.Full.CheckIndexed

namespace Spec.TypeScript.Full

def parseCheckedActive (active : CheckMask) (src : Source) (kind : FileKind) :
    Except CheckedError (SourceFile src kind) :=
  match parseFile src kind with
  | .error e => .error (.inl e)
  | .ok file =>
    match checkActive active file.env file.tree with
    | none => .ok file
    | some i => .error (.inr i)

theorem parseCheckedActive_all (src : Source) (kind : FileKind) :
    parseCheckedActive (fun _ _ => true) src kind = parseChecked src kind := by
  cases h : parseFile src kind with
  | error => simp [parseCheckedActive, parseChecked, h]
  | ok file =>
    simp only [parseCheckedActive, parseChecked, h, checkActive_all]
    cases file.check <;> rfl

theorem parseCheckedActive_clean (active : CheckMask) {src : Source} {kind : FileKind}
    {file : SourceFile src kind} (parsed : parseFile src kind = .ok file) :
    parseCheckedActive active src kind = .ok file ↔
      (candidates syntaxChecks file.env file.tree).filter (issueEnabled active) = [] := by
  rw [← firstIssue_none, ← checkActive_eq]
  simp only [parseCheckedActive, parsed]
  cases checkActive active file.env file.tree <;> simp

end Spec.TypeScript.Full
