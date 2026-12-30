import link_rattle as link


MODULE = "ArenaListActions"
LISTS = (
    ("list", "lists", "nodes", "NodeId", "NodeList", "word_code", "project.tree-NodeId"),
    ("identifiers", "identifiers", "identifiers", "TextRange", "IdentifierList",
     "model.TextRange-coded", "project.text-TextRange"),
    ("optional_list", "optional_lists", "optional", "Option<NodeId>", "OptionalNodeList",
     "(Option-coded ⦃cα = word_code⦄)", "(project.optional project.tree-NodeId)"),
    ("cmp_operators", "cmp_operators", "comparisons", "CmpOperator", "CmpOperatorList",
     "model.CmpOperator-coded", "project.tree-CmpOperator"),
)

HEADER = """from Prim.Native.Nat use ℕ
from ml.Init.Prelude use Option-coded
use ml.SeedbedPython.FunsPart001 as impl
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
use Rattle.seedbed_python.specs.Copies as loops
from Rattle.seedbed_python.specs.Arena use word_code
from Rattle.seedbed_python.specs.Lists use Facts, Push, lift, Add, add
from RattleGenerated.Prelude use Result, List, Option
from std.Path use refl, subst, ◌≡◌
"""


def tree(stem, field, equation, item, span, code, project):
    name = f"push_{stem}"
    op = f"impl.Tree-push-{stem.replace('_', '-')}"
    element = {"NodeId": "rt.tree-NodeId", "TextRange": "rt.text-TextRange",
               "Option<NodeId>": "(Option rt.tree-NodeId)", "CmpOperator": "rt.tree-CmpOperator"}[item]
    push = f"""
abbrev pub Model-{name} : rt.tree-Tree → rt.tree-Tree → List {element} →
    Result rt.tree-{span} rt.error-ParseError → Type 0
Model-{name} = Push {code} model.{span}-coded {project} project.tree-{span} {op}

pub {name}_model : (old new : rt.tree-Tree) (items : List {element}) (r : Result rt.tree-{span} rt.error-ParseError) →
    Facts (λ p n. record {{ start = p; len = n }}) old.{field} items (λ ys. record old {{ {field} = ys }}) new r →
    Model-{name} old new items r
unfolding Push
{name}_model old new items r h t xs same eq =
    let span : ℕ → ℕ → rt.tree-{span} = λ p n. record {{ start = p; len = n }} in
    lift {code} model.{span}-coded {op}-loop
        t t.{field} (λ v. record t {{ {field} = v }}) xs
        {project} project.tree-{span} span model.{span}-mk (λ _ _. refl) loops.{equation}
        (λ ys. record (project.tree-Tree t) {{ {field} = ys }}) refl (λ _. refl) new r
        (subst (λ P. P) (λ i. Facts span (same i).{field} (eq i)
            (λ ys. record (same i) {{ {field} = ys }}) new r) h)
"""
    if stem == "identifiers":
        return push
    args = f"{code} model.{span}-coded {project} project.tree-{span}"
    return push + f"""
abbrev pub Model-add_{stem} : rt.parser-Parser → rt.parser-Parser → List {element} →
    Result rt.tree-{span} rt.error-ParseError → Type 0
Model-add_{stem} = Add {args} impl.add-{stem.replace('_', '-')}

pub add_{stem}_model : (old new : rt.parser-Parser) (items : List {element}) (r : Result rt.tree-{span} rt.error-ParseError)
    (tree : rt.tree-Tree) → Model-{name} old.arena tree items r → new ≡ record old {{ arena = tree }} →
    Model-add_{stem} old new items r
add_{stem}_model = add {args} {op}
"""


def attach(target, paths):
    (target / f"specs/{MODULE}.antt").write_text(HEADER + "".join(tree(*row) for row in LISTS))
    lib = target / "proofs/Lib.antt"
    needs = "from Rattle.seedbed_python.crate.needs use\n"
    for stem, _, _, item, span, _, _ in LISTS:
        name = f"push_{stem}"
        args = f"&mut self, items: &[{item}]"
        if stem in ("optional_list", "cmp_operators"):
            args = f"\n        &mut self,\n        items: &[{item}],\n    "
        signature = f"pub fn {name}({args}) -> Result<{span}, ParseError>"
        paths(target, "tree", name, signature, MODULE, f"Model-{name}", f"{name}_model",
              ("-else-try_from", "-else-try_from-2", "-else-try_from-3"),
              ("self.old", "self.new", "items.now"), owner="Tree")
        if stem != "identifiers":
            args = f"state: &mut Parser, items: &[{item}]"
            if stem != "list":
                args = f"\n    state: &mut Parser,\n    items: &[{item}],\n"
            signature = f"pub(super) fn add_{stem}({args}) -> Result<{span}, ParseError>"
            paths(target, "parser/action", f"add_{stem}", signature, MODULE, f"Model-add_{stem}",
                  f"add_{stem}_model", (), ("state.old", "state.new", "items.now"),
                  witnesses=(f"borrow-{name}.new", f"{name}.ensures.model"))
            goal = f"parser-action-add_{stem}-returns-clause-frame"
            proof = link.replace_once(lib.read_text(), needs, f"{needs}    {goal}-goal,\n")
            lib.write_text(proof + f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = grind only (with_elements, at_front, known.{name}.ensures.value, known.end-state)
""")
    callers(lib, needs)


def callers(lib, needs):
    text = lib.read_text()
    common = """with_elements, at_front, known.add_list-patterns.ensures.frame,
        known.push_identifiers-kwd_attrs.ensures.value, known.in_ok-kwd_attrs.is,
        known.add_list-kwd_patterns.ensures.frame"""
    proofs = {
        "parser-pattern-class_node-returns-in_err-kwd_patterns-clause-frame":
            f"grind only ({common}, known.end-state)",
        "parser-pattern-class_node-returns-clause-frame":
            f"grind only ({common}, known.finish.ensures.frame)",
        "parser-statement-parse_file-returns-clause-root": """λ hit ok.
    grind only (with_elements, known.finish.ensures.unnamed-5 hit ok, known.finish.ensures.lists,
        known.add_list-body.ensures.unnamed-2, known.in_ok-body.is,
        known.add_list-type_ignores.ensures.unnamed-2, known.in_ok-type_ignores.is,
        known.new-2.ensures.value, known.deref-2.ensures.value)""",
    }
    for goal, proof in proofs.items():
        text = link.replace_once(text, needs, f"{needs}    {goal}-goal,\n")
        text += f"""
pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}
{goal} known = {proof}
"""
    lib.write_text(text)
