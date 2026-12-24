import Proofs.TypeScript.Parser.DriverTypeDeclarationHead
import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.InterfaceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.interface

open Spec.TypeScript

abbrev calls (src : reader.Input) (head : Header) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.depth.val

abbrev Related (src : reader.Input) (t : full.Parser) (items : Option full.Items)
    (value : Option (Initial.Items Full.Node)) :=
  full.resolveOptionalItems src.spec (full.decode src.spec t.nodes.val)
    items = some value

structure Ready (src : reader.Input) (s t : full.Parser) (header : Header) (ctx : Initial.Context)
    (v : Token × Full.Node) (ps : Option Full.Delimited) (pos : Nat)
    (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : header.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src header.depth.val
  saved : header.saved = s.log.live
  ext : full.Extends s t
  start : v.1.span.start = header.start.val
  ident : full.Means src.spec t header.ident v.2
  params : Related src t header.params (ps.map Full.Delimited.items)
  lo : header.start.val ≤ pos
  hi : pos ≤ src.spec.bytes.length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : reader.Input} {s t u : full.Parser} {header : Header} {ctx : Initial.Context}
  {v : Token × Full.Node} {ps : Option Full.Delimited} {pos stop : Nat} {first tr : Initial.Derivation}
  {tail : Tail} {bases : Option (Initial.Items Full.Node)}

theorem Ready.move (h : Ready src s t header ctx v ps pos first) (more : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : Ready src s u header ctx v ps pos first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.start, h.ident.grow more.2.2.1, full.resolveOptionalItems_grow h.params more.2.2.1,
    h.lo, h.hi, by rw [same, h.tokens]⟩

theorem Ready.push (h : Ready src s t header ctx v ps pos first) (more : full.Extends t u)
    (advance : pos ≤ stop) (hi : stop ≤ src.spec.bytes.length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u header ctx v ps stop (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.start, h.ident.grow more.2.2.1, full.resolveOptionalItems_grow h.params more.2.2.1,
    h.lo.trans advance, hi, by simp [tokens, h.tokens, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.interface
