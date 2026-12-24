from layout_model import lean, snake


def imports(*names):
    return "".join(f"import Proofs.TypeScript.Parser.{n}\n" for n in names)


SCOPE = "seedbed_typescript.parser.full.check_view"
OPEN = f"""open Aeneas Aeneas.Std Result

namespace {SCOPE}

open Spec.TypeScript
"""
VIEW = """
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}
"""
CLOSE = f"\nend {SCOPE}\n"


def role_code(layouts, roles):
    keys = ",\n    ".join('"' + key + '"' for key in roles)
    table = []
    for layout in layouts.values():
        ctor = lean(layout["ctor"])
        ids = [roles.index(s["role"]) for s in layout["slots"]]
        table.append(f"  | .{ctor} => {ids}")
    return f"""import Spec.TypeScript.Full.CheckSlots

namespace Spec.TypeScript.Full.CheckView

def roleNames : List String :=
  [{keys}]

def roleKey (k : Nat) : Option String := roleNames[k]?

def roleIds : Kind → List Nat
{chr(10).join(table)}

theorem unique_roles : roleNames.Nodup := by decide +kernel

theorem layout_roles (k : Kind) :
    (roleIds k).mapM roleKey = some (k.layout.map Slot.name) := by
  cases k <;> rfl

end Spec.TypeScript.Full.CheckView
"""


def tags(layouts):
    forward, backward, lemmas = [], [], []
    for tag, layout in layouts.items():
        ctor = lean(layout["ctor"])
        forward.append(f"  | .{tag} => .{ctor}")
        backward.append(f"  | .{ctor} => .{tag}")
        lemmas.append(f"""theorem Tag.{snake(tag)}_iff (tag : Tag) :
    tag = .{tag} ↔ tag.view = .{ctor} := Tag.view_iff tag .{tag}
""")
    return imports("FullCheckView") + OPEN + f"""
def Tag.view : Tag → Full.Kind
{chr(10).join(forward)}

def Tag.ofKind : Full.Kind → Tag
{chr(10).join(backward)}

theorem Tag.ofKind_view (tag : Tag) : Tag.ofKind tag.view = tag := by cases tag <;> rfl

theorem Tag.view_ofKind (k : Full.Kind) : (Tag.ofKind k).view = k := by cases k <;> rfl

theorem Tag.view_iff (a b : Tag) : a = b ↔ a.view = b.view :=
  ⟨congrArg Tag.view, fun h => a.ofKind_view.symm.trans ((congrArg Tag.ofKind h).trans b.ofKind_view)⟩

{chr(10).join(lemmas)}""" + CLOSE


BASE = imports("FullCheckDecoded") + "import Proofs.TypeScript.Lexical.Resume\n" + OPEN + VIEW + """
def DirectResult (src : Source) (x : SourceFile) (i : NodeId) (raw : Node) (v : Full.Node) : Prop :=
  (ordinary raw ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄) ∧
  ∀ k : Usize, direct raw i k ⦃ r => Read src x r (fields v)[k.val]? ⦄

theorem direct_intro {fs : List Field}
    (rows : BySlot (direct raw i) fs)
    (header : ordinary raw ⦃ r => ∃ info, r = some info ∧ HeaderRel info v ⦄)
    (plan : Plan src x fs (fields v)) : DirectResult src x i raw v :=
  ⟨header, plan.read rows⟩

theorem optional_one_eq (role : Usize) (child : Option NodeId) :
    (do let value ← handle child; let f ← one role value; ok (some f)) =
      ok (some ⟨role, .One (maybe child)⟩) := by
  simp only [handle_eq, one, Std.bind_ok]

theorem optional_many_eq (role : Usize) (xs : Option Items) :
    (do let f ← layouts.optional_many role xs; ok (some f)) = ok (some ⟨role, .Many xs⟩) := by
  cases xs <;> simp only [layouts.optional_many, many, Std.bind_ok]

theorem lowered {k : token.TokenKind} {t : TokenKind} (h : specTokenKind k = t) :
    k = token.TokenKind.ofNat t.ctorIdx := by
  subst t
  cases k <;> rfl
""" + CLOSE
