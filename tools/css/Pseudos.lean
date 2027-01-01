import Spec.CSS.Selector.Key

open Spec.CSS.Selector

def variant (role : Pseudo) : String :=
  ((reprStr role).splitOn ".").getLast!.capitalize

def literal (k : Nat) : String :=
  let positions := (List.range 8).reverse.filter fun i => i = 0 ∨ 65536 ^ i ≤ k
  let groups := positions.map fun i =>
    let digits := Nat.toDigits 16 (k / 65536 ^ i % 65536)
    String.ofList (List.replicate (4 - digits.length) '0' ++ digits)
  "0x" ++ String.intercalate "_" groups

def render : String :=
  let roles := (spellings.map Prod.snd).eraseDups.mergeSort (fun a b => a.ctorIdx ≤ b.ctorIdx)
  let variants := roles.map fun r => s!"    {variant r},"
  let rows := (packed.mergeSort (fun a b => a.1 ≤ b.1)).map fun (k, r) =>
    s!"    ({literal k}, CssPseudo::{variant r}),"
  let cases := spellings.map fun (name, r) => s!"    ({reprStr name}, CssPseudo::{variant r}),"
  String.intercalate "\n" <|
    ["#[derive(Clone, Copy, PartialEq, Eq)]", "pub enum CssPseudo {"] ++ variants ++
    ["}", "", s!"pub(super) const PSEUDOS: [(u128, CssPseudo); {rows.length}] = ["] ++ rows ++
    ["];", "", "#[cfg(test)]", s!"pub(super) const NAMES: [(&str, CssPseudo); {cases.length}] = ["] ++
    cases ++ ["];", ""]

def main : IO Unit := do
  let dir : System.FilePath := "../crates/seedbed_css/src/selectors"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "pseudos.rs") render
