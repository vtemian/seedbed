import Lean.Data.Json
import Spec.TypeScript.Regex.PropertyData

open Lean Spec.TypeScript.Regex

def main : IO Unit := do
  let data := Json.mkObj [
    ("names", toJson PropertyData.names),
    ("binary", toJson PropertyData.binary),
    ("strings", toJson PropertyData.strings),
    ("categories", toJson PropertyData.categories),
    ("scripts", toJson PropertyData.scripts)]
  IO.println data.compress
