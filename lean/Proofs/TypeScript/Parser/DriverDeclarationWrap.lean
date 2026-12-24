import Proofs.TypeScript.Parser.DriverDeclarationWorker
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverParameterFront
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request}
  {a : full.Items} {v : Initial.Items Full.Node} {word : Usize} {tr : Initial.Derivation}
  {ctx : Initial.Context} {style : Style}

private theorem wrap_spec (item : full.Parsed) (n : Full.Node) (last : Initial.Derivation)
    (wide : U32.max < Usize.max) (ext : full.Extends s u)
    (mods : full.ItemsRel (specSource src) u a v a.span.stop.val)
    (kinds : Full.modifierKinds v.values = true)
    (first : v.values.head?.map (·.span.start) = some word.val)
    (low : word.val ≤ item.span.stop.val) (bare : Full.bareDeclaration n = true)
    (node : full.NodeRel (specSource src) u item n item.span.stop.val)
    (tokens : u.log.tokens.map specToken = s.log.tokens.map specToken ++ (tr.append last).tokens) :
    let out : full.Node := ⟨⟨word, item.span.stop⟩, q.context,
      .ModifiedDeclaration a item.id style.ambient⟩
    publish u out ⦃ next state => Delivers src (q.depth.val + 1) (nodePost src s
      (.hit (Full.declarationModifiers (Full.styledModifiers v style.ambient) n)
        item.span.stop.val (tr.append last))) next state ⦄ := by
  intro out
  have high : item.span.stop.val ≤ (specSource src).length := by
    have bound := node.2.2.bounds.2
    rw [node.2.1] at bound
    exact bound
  let value := Full.declarationModifiers (Full.styledModifiers v style.ambient) n
  have span : value.span = specSpan out.span := by
    unfold value
    rw [Full.declarationModifiers_span bare, Full.modifiedSpan, Full.styledModifiers_head, first, node.2.1]
    rfl
  have decode : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val) out =
      some value := by
    rw [full.decodeNode, ite_eq_left (And.intro low high)]
    change full.resolveModifiedDeclaration (specSource src) _ (specSpan out.span) a item.id
      style.ambient = _
    refine Option.bind_eq_some_iff.mpr ⟨v, mods.2, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨n, node.2.2, ?_⟩
    exact ite_eq_left ⟨kinds, bare, span⟩
  apply WP.spec_mono (publish_spec ext.2.1 wide decode span)
  rintro ⟨k, state⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨result, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  exact Delivers.done ⟨ext.trans more, value, _, tr.append last,
    rfl, ⟨result, rfl, rel⟩, by rw [same, tokens]⟩

def modified (q : full.Request) (s : full.Parser) (a : full.Items) (word : Usize)
    (style : Style) : Head := ⟨q, ⟨s.log.live, some a, word⟩, style⟩

theorem modified_complete (h : s.log.Valid) (wide : U32.max < Usize.max) (ext : full.Extends s t)
    (mods : full.ItemsRel (specSource src) t a v a.span.stop.val)
    (kinds : Full.modifierKinds v.values = true)
    (first : v.values.head?.map (·.span.start) = some word.val) (low : word.val ≤ q.pos.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    let head := modified q s a word style
    let answer := work src head ctx
    Complete src t head (nodePost src s (Initial.prependReply tr
      (Full.declarationApply v style.ambient q.pos.val answer))) answer := by
  intro head answer r u post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [head, modified, finish, Std.bind_ok]
      exact pending_spec h grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [head, modified, finish, failed, Std.bind_ok, WP.spec_ok]
      case TooLarge => exact Delivers.done ⟨grow, result⟩
      case Miss =>
        apply Delivers.done
        exact ⟨grow, by rw [result.2]; rfl⟩
      all_goals exact Delivers.done ⟨grow, by rw [result]; rfl⟩
  | Ok x =>
    obtain ⟨n, stop, last, hit, ⟨item, rfl, rel⟩, tokens⟩ := result
    obtain ⟨bare, advance⟩ := Full.declarationWork_hit hit
    have eq := rel.1
    subst stop
    rw [hit]
    simp only [head, modified, finish, Std.bind_ok, Full.declarationApply, Initial.prependReply]
    exact wrap_spec (q := q) (style := style) (tr := tr) item n last wide grow
      (mods.grow more.2.2.1) kinds first (low.trans advance) bare rel
      (by rw [tokens, ht]; simp [Initial.Derivation.append])

end seedbed_typescript.parser.driver.declaration
