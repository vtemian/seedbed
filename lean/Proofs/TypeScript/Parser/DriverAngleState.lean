import Proofs.TypeScript.Parser.DriverAngleRead
import Proofs.TypeScript.Parser.DriverListComma
import Proofs.TypeScript.Parser.DriverCut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript
open list (Head)

def Site.site : Site → Full.AngleSite
  | .«Type» => .strict
  | .Expression => .expression

def Site.raw (site : Site) (src : Source) (d : Nat) (ctx : Initial.Context) (pos : Nat) :
    Initial.Reply Full.Delimited :=
  match site with
  | .«Type» => Initial.run (Full.incremental Full.driverRules) src d .type_arguments ctx pos
  | .Expression =>
    Initial.run (Full.incremental Full.driverRules) src d .type_arguments_in_expression ctx pos

abbrev read (src : Slice U8) (depth : Nat) (ctx : Initial.Context) :=
  nodeRun (specSource src) depth .TypeArgument ctx

abbrev Goal (src : Slice U8) (s : full.Parser) (depth : Nat) (site : Site)
    (ctx : Initial.Context) (first : Initial.Derivation) (a : Initial.Reply Full.Delimited) :=
  Delivers src (depth + 1) (relatedPost (dispatch.DelimitedValue (specSource src)) s
    (site.site.resolve (specSource src) ctx (Initial.prependReply first a)))

structure Ready (src : Slice U8) (s t : full.Parser) (depth : Nat) (ctx : Initial.Context)
    (head : Head) (items : Initial.Items Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.context = full.project ctx
  level : head.depth.val = depth
  saved : head.saved = s.log.live
  ext : full.Extends s t
  valid : head.Valid (specSource src) t items
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t u : full.Parser} {depth : Nat} {ctx : Initial.Context}
  {head after : Head} {items done : Initial.Items Full.Node} {first more : Initial.Derivation}

theorem Ready.advance (ready : Ready src s t depth ctx head items first)
    (ext : full.Extends t u) {stop : Nat}
    (rel : list.CommaRel (specSource src) head u after done stop)
    (ht : u.log.tokens.map specToken = t.log.tokens.map specToken ++ more.tokens) :
    Ready src s u depth ctx after done (first.append more) :=
  ⟨ready.mode.trans (congrArg specMode ext.1.symm), rel.2.2.2.1.trans ready.context,
    (congrArg UScalar.val rel.2.2.1).trans ready.level, rel.1.trans ready.saved,
    ready.ext.trans ext, rel.2.2.2.2.2.2, by simp [ht, ready.tokens, Initial.Derivation.append]⟩

theorem Ready.grow (ready : Ready src s t depth ctx head items first)
    (ext : full.Extends t u) (ht : u.log.tokens = t.log.tokens) :
    Ready src s u depth ctx head items first :=
  ⟨ready.mode.trans (congrArg specMode ext.1.symm), ready.context, ready.level, ready.saved,
    ready.ext.trans ext, ready.valid.grow ext, by rw [ht, ready.tokens]⟩

theorem Ready.cursor (ready : Ready src s t depth ctx head items first) :
    items.span.stop = head.items.span.stop.val :=
  congrArg Span.stop ready.valid.rel.span

theorem Ready.bound (ready : Ready src s t depth ctx head items first) :
    items.span.stop ≤ (specSource src).length := by
  rw [ready.cursor]
  exact ready.valid.rel.bounds.2

theorem rejected_miss {d : Nat} {a : Initial.Reply Full.Delimited}
    (h : s.log.Valid) (ext : full.Extends s t) (miss : a = .fail .miss) :
    (do let log ← t.log.rewind s.log.live
        let k ← failed .Miss
        ok (k, { t with log })) ⦃ next u => Delivers src d
      (relatedPost (dispatch.DelimitedValue (specSource src)) s a) next u ⦄ := by
  apply WP.spec_bind (trace.Trace.rollback h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  exact Delivers.done ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, miss⟩

theorem rejected_lexical (site : Site) (e : error.LexError)
    (h : s.log.Valid) (ext : full.Extends s t) :
    rejected t site s.log.live (.Lexical e) ⦃ next u => Goal src s depth site ctx first
      (.fail (.lexical (specLexError e))) next u ⦄ := by
  cases site with
  | «Type» =>
    simp only [rejected, failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Expression =>
    simp only [rejected, Std.bind_ok, ↓reduceIte]
    apply rejected_miss h ext
    rfl

theorem rejected_syntax (site : Site) (p : Usize)
    (h : s.log.Valid) (ext : full.Extends s t) :
    rejected t site s.log.live (.SyntaxError p) ⦃ next u => Goal src s depth site ctx first
      (.fail (.syntaxError p.val)) next u ⦄ := by
  cases site with
  | «Type» =>
    simp only [rejected, failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Expression =>
    simp only [rejected, Std.bind_ok, ↓reduceIte]
    apply rejected_miss h ext
    rfl

end seedbed_typescript.parser.driver.angle
