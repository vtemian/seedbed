import Proofs.Parser.Basic
import Spec.Actions
import Spec.PegLemmas
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def specTok (t : token.Token) : Spec.Tok := ⟨t.kind, t.range.start.val, t.range.«end».val⟩

def specToks (toks : alloc.vec.Vec token.Token) : List Spec.Tok := toks.val.map specTok

def specSrc (src : Slice U8) : List Nat := src.val.map (fun b => b.val)

def specSpan (r : text.TextRange) : Spec.Span := ⟨r.start.val, r.«end».val⟩

def slice {α : Type} (l : List α) (start len : Nat) : Option (List α) :=
  if ((l.drop start).take len).length = len then some ((l.drop start).take len) else none

theorem slice_le {α : Type} {l l' : List α} (hp : l <+: l') (start len : Nat) :
    Spec.Le (slice l start len) (slice l' start len) := by
  intro xs h
  obtain ⟨t, rfl⟩ := hp
  unfold slice at h ⊢
  split at h
  · rename_i hlen
    have hle : len ≤ (l.drop start).length := by
      have hm := Nat.min_le_right len (l.drop start).length
      rw [List.length_take] at hlen
      rw [hlen] at hm
      exact hm
    have e : ((l ++ t).drop start).take len = (l.drop start).take len := by
      rw [List.drop_append, List.take_append_of_le_length hle]
    rw [e]
    simp only [hlen, ↓reduceIte]
    exact h
  · cases h

def constantOf : tree.LiteralKind → Option Spec.Constant
  | .Int => some .Number
  | .Float => some .Number
  | .Complex => some .Number
  | .True => some .True
  | .False => some .False
  | .None => some .None
  | .Ellipsis => some .Ellipsis
  | .Str => some .Str
  | .Bytes => some .Bytes

def meaning (v : View) : Nat → tree.NodeId → Option Spec.Node
  | 0, _ => none
  | k + 1, id =>
    match v.nodes[id.val]? with
    | none => none
    | some n =>
      let sp := specSpan n.range
      let one := meaning v k
      let many := fun (l : tree.NodeList) => (slice v.lists l.start.val l.len.val).bind (fun ids => ids.mapM one)
      match n.kind with
      | .Mod (.Module body _) => (many body).map .module
      | .Stmt (.Expr e) => (one e).map (fun e => .expr e sp)
      | .Stmt .Pass => some (.pass sp)
      | .Stmt (.Raise exc cause) => do
        let a ← exc.mapM one
        let c ← cause.mapM one
        pure (.raise a c sp)
      | .Stmt (.Return value) => (value.mapM one).map (fun v => .returnStmt v sp)
      | .Stmt .Break => some (.breakStmt sp)
      | .Stmt .Continue => some (.continueStmt sp)
      | .Stmt (.Assign targets value _) => do pure (.assign (← many targets) (← one value) sp)
      | .Stmt (.AugAssign target op value) => do
        pure (.augAssign (← one target) op (← one value) sp)
      | .Stmt (.AnnAssign target annotation value simple) => do
        pure (.annAssign (← one target) (← one annotation) (← value.mapM one) simple.val sp)
      | .Stmt (.Global names) => (slice v.ids names.start.val names.len.val).map (fun l => .globalStmt l.length sp)
      | .Stmt (.Nonlocal names) => (slice v.ids names.start.val names.len.val).map (fun l => .nonlocalStmt l.length sp)
      | .Stmt (.Import names) => (many names).map (fun ns => .importStmt ns sp)
      | .Stmt (.ImportFrom m names level) => do
        let l ← level
        pure (.importFrom (m.map specSpan) (← many names) l.val sp)
      | .Stmt (.If t b o) => do pure (.ifStmt (← one t) (← many b) (← many o) sp)
      | .Stmt (.While t b o) => do pure (.whileStmt (← one t) (← many b) (← many o) sp)
      | .Stmt (.For t i b o _) => do pure (.forStmt (← one t) (← one i) (← many b) (← many o) sp)
      | .Stmt (.AsyncFor t i b o _) => do
        pure (.asyncForStmt (← one t) (← one i) (← many b) (← many o) sp)
      | .Stmt (.With items b _) => do pure (.withStmt (← many items) (← many b) sp)
      | .Stmt (.AsyncWith items b _) => do pure (.asyncWithStmt (← many items) (← many b) sp)
      | .Stmt (.FunctionDef nm args body decs returns _ tps) => do
        pure (.functionDef (specSpan nm) (← one args) (← many body) (← many decs)
          (← returns.mapM one) (← many tps) sp)
      | .Stmt (.AsyncFunctionDef nm args body decs returns _ tps) => do
        pure (.asyncFunctionDef (specSpan nm) (← one args) (← many body) (← many decs)
          (← returns.mapM one) (← many tps) sp)
      | .Stmt (.ClassDef nm bases kws body decs tps) => do
        pure (.classDef (specSpan nm) (← many bases) (← many kws) (← many body)
          (← many decs) (← many tps) sp)
      | .TypeParam (.TypeVar nm b d) => do
        pure (.typeVar (specSpan nm) (← b.mapM one) (← d.mapM one) sp)
      | .TypeParam (.TypeVarTuple nm d) => do pure (.typeVarTuple (specSpan nm) (← d.mapM one) sp)
      | .TypeParam (.ParamSpec nm d) => do pure (.paramSpec (specSpan nm) (← d.mapM one) sp)
      | .Pattern (.MatchValue v) => (one v).map (fun v => .matchValue v sp)
      | .Pattern (.MatchSingleton lit) => (constantOf lit.kind).map (fun c => .matchSingleton c sp)
      | .Stmt (.Match subj cases) => do pure (.matchStmt (← one subj) (← many cases) sp)
      | .MatchCase c => do pure (.matchCase (← one c.pattern) (← c.guard.mapM one) (← many c.body) sp)
      | .Pattern (.MatchSequence ps) => (many ps).map (fun ps => .matchSequence ps sp)
      | .Pattern (.MatchAs p nm) => do pure (.matchAs (← p.mapM one) (nm.map specSpan) sp)
      | .Pattern (.MatchOr ps) => (many ps).map (fun ps => .matchOr ps sp)
      | .Pattern (.MatchStar nm) => some (.matchStar (nm.map specSpan) sp)
      | .Pattern (.MatchMapping ks ps rest) => do
        pure (.matchMapping (← many ks) (← many ps) (rest.map specSpan) sp)
      | .Pattern (.MatchClass cls ps attrs kps) => do
        pure (.matchClass (← one cls) (← many ps)
          ((← slice v.ids attrs.start.val attrs.len.val).map specSpan) (← many kps) sp)
      | .WithItem w => do pure (.withItem (← one w.context_expr) (← w.optional_vars.mapM one) sp)
      | .Stmt (.Try b h o f) => do
        pure (.tryStmt (← many b) (← many h) (← many o) (← many f) sp)
      | .Stmt (.TryStar b h o f) => do
        pure (.tryStarStmt (← many b) (← many h) (← many o) (← many f) sp)
      | .ExceptHandler (.ExceptHandler t n b) => do
        pure (.exceptHandler (← t.mapM one) (n.map specSpan) (← many b) sp)
      | .Alias a => some (.importAlias (specSpan a.name) (a.asname.map specSpan) sp)
      | .Stmt (.Delete targets) => (many targets).map (fun ts => .deleteStmt ts sp)
      | .Stmt (.Assert test msg) => do pure (.assertStmt (← one test) (← msg.mapM one) sp)
      | .Stmt (.TypeAlias tgt params value) => do
        pure (.typeAlias (← one tgt) (← many params) (← one value) sp)
      | .Expr (.BoolOp op values) => (many values).map (fun vs => .boolOp op vs sp)
      | .Expr (.NamedExpr t e) => do pure (.namedExpr (← one t) (← one e) sp)
      | .Expr (.BinOp l op r) => do pure (.binOp (← one l) op (← one r) sp)
      | .Expr (.UnaryOp op e) => (one e).map (fun e => .unaryOp op e sp)
      | .Expr (.IfExp t b o) => do pure (.ifExp (← one t) (← one b) (← one o) sp)
      | .Expr (.Await e) => (one e).map (fun e => .await e sp)
      | .Expr (.Compare l ops cs) => do
        pure (.compare (← one l) (← slice v.ops ops.start.val ops.len.val) (← many cs) sp)
      | .Expr (.Call f args kws) => do pure (.call (← one f) (← many args) (← many kws) sp)
      | .Expr (.Constant c _) => (constantOf c.kind).map (fun c => .constant c sp)
      | .Expr (.Attribute e attr ctx) => (one e).map (fun e => .attribute e (specSpan attr) ctx sp)
      | .Expr (.Subscript e sl ctx) => do pure (.subscript (← one e) (← one sl) ctx sp)
      | .Expr (.Starred e ctx) => (one e).map (fun e => .starred e ctx sp)
      | .Expr (.Name _ ctx) => some (.name ctx sp)
      | .Expr (.Tuple elts ctx) => (many elts).map (fun es => .tuple es ctx sp)
      | .Expr (.List elts ctx) => (many elts).map (fun es => .list es ctx sp)
      | .Expr (.Set elts) => (many elts).map (fun es => .set es sp)
      | .Expr (.Dict ks vs) => do
        pure (.dict (← (slice v.olists ks.start.val ks.len.val).bind
          (fun ids => ids.mapM (fun o => o.mapM one))) (← many vs) sp)
      | .Expr (.ListComp e gs) => do
        let a ← one e
        let bs ← many gs
        pure (.ext "ListComp" (a :: bs) sp)
      | .Expr (.SetComp e gs) => do
        let a ← one e
        let bs ← many gs
        pure (.ext "SetComp" (a :: bs) sp)
      | .Expr (.GeneratorExp e gs) => do
        let a ← one e
        let bs ← many gs
        pure (.ext "GeneratorExp" (a :: bs) sp)
      | .Expr (.DictComp k val gs) => do
        let a ← one k
        let b ← one val
        let cs ← many gs
        pure (.ext "DictComp" (a :: b :: cs) sp)
      | .Comprehension c => do
        let t ← one c.target
        let i ← one c.iter
        let fs ← many c.ifs
        pure (.comprehension t i fs c.is_async.val sp)
      | .Arg a => (a.annotation.mapM one).map (fun o => .arg o sp)
      | .Arguments a => do
        let po ← many a.posonlyargs
        let ar ← many a.args
        let va ← a.vararg.mapM one
        let ko ← many a.kwonlyargs
        let kd ← (slice v.olists a.kw_defaults.start.val a.kw_defaults.len.val).bind
          (fun ids => ids.mapM (fun o => o.mapM one))
        let kw ← a.kwarg.mapM one
        let df ← many a.defaults
        pure (.arguments po ar va ko kd kw df sp)
      | .Expr (.Lambda args body) => do pure (.lambda (← one args) (← one body) sp)
      | .Keyword k => (one k.value).map (fun v => .keyword (k.arg.map specSpan) v sp)
      | .Expr (.Slice lo up st) => do
        pure (.slice (← lo.mapM one) (← up.mapM one) (← st.mapM one) sp)
      | .Expr (.Yield value) => (value.mapM one).map (fun v => .ext "Yield" v.toList sp)
      | .Expr (.JoinedStr values) => (many values).map (fun vs => .ext "JoinedStr" vs sp)
      | .Expr (.FormattedValue e conv fmt) => do
        pure (.formatted (← one e) conv.val (← fmt.mapM one) sp)
      | .Expr (.TemplateStr values) => (many values).map (fun vs => .ext "TemplateStr" vs sp)
      | .Expr (.Interpolation e _ conv fmt) => do
        pure (.interpolation (← one e) conv.val (← fmt.mapM one) sp)
      | .Expr (.YieldFrom e) => (one e).map (fun e => .ext "YieldFrom" [e] sp)
      | _ => none

def Means (nodes : View) (id : tree.NodeId) (n : Spec.Node) : Prop :=
  ∃ k, meaning nodes k id = some n

theorem listMapM_le {α β : Type} {f g : α → Option β} (h : ∀ a, Spec.Le (f a) (g a)) :
    ∀ l : List α, Spec.Le (l.mapM f) (l.mapM g)
  | [] => Spec.Le.refl _
  | a :: l => by
    simp only [List.mapM_cons]
    exact Spec.Le.bind (h a) (fun b => Spec.Le.bind (listMapM_le h l) (fun bs => Spec.Le.refl _))

theorem optionMapM_le {α β : Type} {f g : α → Option β} (h : ∀ a, Spec.Le (f a) (g a)) :
    ∀ o : Option α, Spec.Le (o.mapM f) (o.mapM g)
  | none => Spec.Le.refl _
  | some a => by
    simp only [Option.mapM_some]
    exact Spec.Le.map _ (h a)

theorem meaning_le_gen {l l' : View} (hp : l.Sub l') :
    ∀ k k', k ≤ k' → ∀ id, Spec.Le (meaning l k id) (meaning l' k' id)
  | 0, _, _, _ => Spec.Le.none _
  | k + 1, 0, hk, _ => absurd hk (Nat.not_succ_le_zero k)
  | k + 1, k' + 1, hk, id => by
    have ih := meaning_le_gen hp k k' (Nat.le_of_succ_le_succ hk)
    have ihm : ∀ nl : tree.NodeList,
        Spec.Le ((slice l.lists nl.start.val nl.len.val).bind (fun ids => ids.mapM (meaning l k)))
          ((slice l'.lists nl.start.val nl.len.val).bind (fun ids => ids.mapM (meaning l' k'))) :=
      fun nl => Spec.Le.bind (slice_le hp.2.1 _ _) (fun ids => listMapM_le ih ids)
    have iho : ∀ a b : Nat, Spec.Le (slice l.ops a b) (slice l'.ops a b) :=
      fun a b => slice_le hp.2.2.1 a b
    have ihk : ∀ kl : tree.OptionalNodeList,
        Spec.Le ((slice l.olists kl.start.val kl.len.val).bind
          (fun ids => ids.mapM (fun o => o.mapM (meaning l k))))
          ((slice l'.olists kl.start.val kl.len.val).bind
            (fun ids => ids.mapM (fun o => o.mapM (meaning l' k')))) :=
      fun kl => Spec.Le.bind (slice_le hp.2.2.2.1 _ _)
        (fun ids => listMapM_le (fun o => optionMapM_le ih o) ids)
    have ihi : ∀ a b : Nat, Spec.Le (slice l.ids a b) (slice l'.ids a b) :=
      fun a b => slice_le hp.2.2.2.2 a b
    intro n h
    unfold meaning at h ⊢
    cases hl : l.nodes[id.val]? with
    | none => rw [hl] at h; cases h
    | some x =>
      rw [hl] at h
      obtain ⟨t, ht⟩ := hp.1
      have hl' : l'.nodes[id.val]? = some x := by
        rw [← ht, List.getElem?_append_left ((Spec.lt_of_getElem?_some hl))]; exact hl
      rw [hl']
      rcases x with ⟨kind, range⟩
      cases kind <;> rename_i inner <;> cases inner
      all_goals simp only [] at h ⊢
      all_goals first
        | exact h
        | cases h
        | (revert n h
           change Spec.Le _ _
           repeat (first
             | exact ih _
             | exact ihm _
             | exact iho _ _
             | exact ihi _ _
             | exact ihk _
             | exact optionMapM_le ih _
             | refine Spec.Le.map _ ?_
             | refine Spec.Le.bind ?_ (fun _ => ?_)
             | exact Spec.Le.refl _))

theorem meaning_le {l l' : View} (hp : l.Sub l') (k : Nat) (id : tree.NodeId) :
    Spec.Le (meaning l k id) (meaning l' k id) :=
  meaning_le_gen hp k k (Nat.le_refl k) id

theorem Means.grow {l l' : View} {id : tree.NodeId} {n : Spec.Node} (h : Means l id n)
    (hp : l.Sub l') : Means l' id n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, meaning_le hp k id n hk⟩

def SpecAns (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p : Nat) (o : Spec.Outcome Spec.Value) : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → Spec.parseRule (Spec.grammar st) src toks n rule p = some o

theorem SpecAns.of_fuel {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {rule : Spec.Rule} {p n : Nat} {o : Spec.Outcome Spec.Value}
    (h : Spec.parseRule (Spec.grammar st) src toks n rule p = some o) :
    SpecAns st src toks rule p o :=
  ⟨n, fun _ hm => Spec.parseRule_mono src toks _ hm h⟩

theorem SpecAns.unique {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {rule : Spec.Rule} {p : Nat} {o o' : Spec.Outcome Spec.Value}
    (h : SpecAns st src toks rule p o) (h' : SpecAns st src toks rule p o') : o = o' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨n', hn'⟩ := h'
  have e := (hn (max n n') (Nat.le_max_left _ _)).symm.trans (hn' (max n n') (Nat.le_max_right _ _))
  exact Option.some.inj e

theorem parseRule_zero (st : Spec.Stubs) (src : List Nat)
    (toks : List Spec.Tok) (rule : Spec.Rule) (p : Nat) :
    Spec.parseRule (Spec.grammar st) src toks 0 rule p = none := by
  simp [Spec.parseRule, Spec.run]

def Agrees (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok none => SpecAns st src toks rule p .noMatch
  | .Ok (some hit) => ∃ v, SpecAns st src toks rule p (.matched (.node v) hit.«end».val) ∧
    Means nodes hit.value v
  | .Err (.InvalidSyntax _) => SpecAns st src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule (Spec.grammar st) src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def specRule : Memoized → Spec.Rule
  | .SimpleStmt => .simple_stmt
  | .StarExpression => .star_expression
  | .Expression => .expression
  | .Disjunction => .disjunction
  | .Conjunction => .conjunction
  | .Inversion => .inversion
  | .Factor => .factor
  | .AwaitPrimary => .await_primary
  | .BitwiseOr => .bitwise_or
  | .BitwiseXor => .bitwise_xor
  | .BitwiseAnd => .bitwise_and
  | .ShiftExpr => .shift_expr
  | .Sum => .sum
  | .Term => .term
  | .Primary => .primary
  | .Strings => .strings
  | .Tstring => .tstring
  | .StarTarget => .star_target
  | .TargetWithStarAtom => .target_with_star_atom
  | .TPrimary => .t_primary
  | .DelTarget => .del_target
  | .DottedName => .dotted_name
  | .ClosedPattern => .closed_pattern
  | .Attr => .attr
  | .StarPattern => .star_pattern

abbrev Seeds := Memoized → Nat → Option (Spec.Res Spec.Value)

def noSeeds : Seeds := fun _ _ => none

def EntryOk (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (nodes : View) (rule : Memoized) (i : Nat) : Memo → Prop
  | .Unknown => True
  | .NoMatch => SpecAns st src toks (specRule rule) i .noMatch
  | .Matched node e => ∃ v, SpecAns st src toks (specRule rule) i (.matched (.node v) e.val) ∧
    Means nodes node v

def SeedOk (nodes : View) : Spec.Res Spec.Value → Memo → Prop
  | .fail, .NoMatch => True
  | .ok (.val (.node v)) q, .Matched node e => e.val = q ∧ Means nodes node v
  | _, _ => False

def MemoCorrect (st : Spec.Stubs) (src : List Nat)
    (toks : List Spec.Tok) (seeds : Seeds) (nodes : View) (memo : List MemoRow) : Prop :=
  (∀ rule i best, seeds rule i = some best → (specRule rule).leftRecursive = true) ∧
  ∀ i (h : i < memo.length) rule,
    match seeds rule i with
    | some best => SeedOk nodes best (memoAt memo[i] rule)
    | none => EntryOk st src toks nodes rule i (memoAt memo[i] rule)

theorem EntryOk.grow {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {l l' : View} {rule : Memoized} {i : Nat} {e : Memo}
    (h : EntryOk st src toks l rule i e) (hp : l.Sub l') : EntryOk st src toks l' rule i e := by
  cases e with
  | Unknown => trivial
  | NoMatch => exact h
  | Matched node q =>
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, h1, h2.grow hp⟩

theorem SeedOk.grow {l l' : View} {best : Spec.Res Spec.Value} {e : Memo}
    (h : SeedOk l best e) (hp : l.Sub l') : SeedOk l' best e := by
  match best, e, h with
  | .fail, .NoMatch, _ => trivial
  | .ok (.val (.node v)) q, .Matched node e, ⟨h1, h2⟩ => exact ⟨h1, h2.grow hp⟩

theorem MemoCorrect.grow {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {seeds : Seeds} {l l' : View} {memo : List MemoRow}
    (h : MemoCorrect st src toks seeds l memo) (hp : l.Sub l') :
    MemoCorrect st src toks seeds l' memo := by
  refine ⟨h.1, fun i hi rule => ?_⟩
  have h2 := h.2 i hi rule
  revert h2
  cases seeds rule i with
  | some best => exact fun h2 => h2.grow hp
  | none => exact fun h2 => h2.grow hp

theorem MemoCorrect.unknown (st : Spec.Stubs) (src : List Nat)
    (toks : List Spec.Tok) (nodes : View) (memo : List MemoRow)
    (hu : ∀ i (h : i < memo.length) rule, memoAt memo[i] rule = .Unknown) :
    MemoCorrect st src toks noSeeds nodes memo := by
  refine ⟨fun _ _ _ h => by simp [noSeeds] at h, fun i hi rule => ?_⟩
  simp only [noSeeds]
  rw [hu i hi rule]
  trivial

end seedbed_python.parser
