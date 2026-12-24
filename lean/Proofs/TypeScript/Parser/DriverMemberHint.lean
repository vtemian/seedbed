import Proofs.TypeScript.Parser.DriverMemberPath
import Proofs.TypeScript.Parser.DriverHintMark
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member

open Spec.TypeScript

def recorded (owner : Owner) (label : String) (start stop : Nat)
    (raw : Initial.Derivation) : Initial.Derivation :=
  { raw with marks := ⟨owner.site.rule, label, start, stop⟩ :: raw.marks }

theorem entered_spec {src : reader.Input} {s t : full.Parser} {head : Head} {left : full.Parsed}
    {ctx : Initial.Context} {pos stop : Nat} {raw : Initial.Derivation}
    (label : String) (ext : full.Extends s t)
    (seen : trace.view t.log.entries = trace.view s.log.entries ++ raw.observed)
    (seg : Initial.Doc.Logical src.spec.bytes ctx.mode pos stop raw.tokens)
    (positive : pos < stop) {post : Step → full.Parser → Prop}
    (go : ∀ log : trace.Trace, full.Extends s {t with log} →
      trace.view log.entries = trace.view s.log.entries ++ (recorded head.owner label pos stop raw).observed →
      tail src {t with log} ⟨head, left⟩ ⦃ next u => post next u ⦄) :
    entered src t ⟨head, left⟩ ⦃ next u => post next u ⦄ := by
  obtain ⟨owner, saved, inner⟩ := head
  cases owner with
  | Member =>
    simp [entered]
    apply go t.log ext
    have quiet : (recorded .Member label pos stop raw).observed = raw.observed :=
      Initial.Derivation.observed_quiet raw .member_expression label pos stop (by decide) (by decide)
    exact seen.trans (congrArg (trace.view s.log.entries ++ ·) quiet.symm)
  | Left =>
    simp [entered]
    apply WP.spec_bind (full.signal ext seen seg positive .left label pos)
    rintro log ⟨more, observed⟩
    apply go log more
    exact observed

namespace Path

variable {p : Path} {t out : full.Parser} {item : full.Parsed} {node : Full.Node}
    {stop : Nat} {raw : Initial.Derivation}

theorem Ready.loop_mark (h : p.Ready t) (recur : p.Recur)
    (label : String) (ext : full.Extends t out)
    (rel : full.NodeRel p.source out item node stop)
    (seen : trace.view out.log.entries = trace.view t.log.entries ++ raw.observed)
    (seg : Initial.Doc.Logical p.source.bytes p.ctx.mode p.cursor stop raw.tokens)
    (progress : p.cursor < stop ∧ stop ≤ p.source.bytes.length) :
    entered p.src out ⟨p.head, item⟩ ⦃ next u =>
      Delivers p.src (p.depth + 1) (nodePost p.src p.s (Initial.prependReply
        (p.first.append (recorded p.head.owner label p.cursor stop raw))
        (Full.accessRest p.source p.ctx p.site p.read node stop p.fuel))) next u ⦄ := by
  have rest := Full.access_remaining (src := p.source.bytes) p.enough progress.1 progress.2
  apply entered_spec (ctx := p.ctx) label ext seen seg progress.1
  intro log more marked
  have hit : full.NodeRel p.source { out with log } item node item.span.stop.val :=
    ⟨rfl, rel.2.1, rel.2.2⟩
  have next := recur {out with log} item node (p.first.append
      (recorded p.head.owner label p.cursor stop raw)) (h.ext.trans more) hit
    (by simp [marked, h.tokens]) (by rw [← rel.1]; exact rest)
  rw [← rel.1] at next
  exact next

end Path

end seedbed_typescript.parser.driver.member
