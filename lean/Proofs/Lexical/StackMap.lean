import Proofs.Lexical.MiddleLex
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles

def closingOf (b : Nat) : Spec.TokenKind :=
  if b = 41 then .Rpar else if b = 93 then .Rsqb else .Rbrace

def fieldOf : Part → Field
  | .Text => .resumed_format_spec
  | .Field => .expression
  | .Spec => .format_spec
  | .ResumedSpec => .resumed_format_spec

def fieldsOf (c : Context) : Stack :=
  match c.fields.val with
  | 0 => []
  | n + 1 => .field (fieldOf c.part) :: List.replicate n (.field .resumed_format_spec)

def bracketsOf (bs : List U8) : Stack := bs.reverse.map fun b => .bracket (closingOf b.val)

def build (bs : List U8) : List Context → Stack
  | [] => bracketsOf bs
  | c :: cs => bracketsOf (bs.drop c.depth.val) ++ fieldsOf c ++
      .string (interpolatedOf c) :: build (bs.take (c.depth.val - c.fields.val)) cs

def live (state : Lexer compact) : List Context :=
  (state.contexts.val.take state.context_levels.val).reverse

def stack (state : Lexer compact) : Stack := build (state.brackets.val.take state.depth.val) (live state)

def Ctx (c : Context) : Prop :=
  (c.quote.val = 39 ∨ c.quote.val = 34) ∧ c.fields.val ≤ 3 ∧ c.fields.val ≤ c.depth.val ∧
    (c.part = .Text ↔ c.fields.val = 0)

def Chain (bs : List U8) : List Context → Prop
  | [] => True
  | c :: cs => Ctx c ∧ c.depth.val ≤ bs.length ∧ (∀ d ∈ cs, d.part = .Field) ∧
      (∀ b ∈ (bs.take c.depth.val).drop (c.depth.val - c.fields.val), b.val = 125) ∧
      Chain (bs.take (c.depth.val - c.fields.val)) cs

def Closers (bs : List U8) : Prop := ∀ b ∈ bs, b.val = 41 ∨ b.val = 93 ∨ b.val = 125

def StackInv (state : Lexer compact) : Prop :=
  state.depth.val ≤ state.brackets.val.length ∧ state.depth.val ≤ 200 ∧
  state.context_levels.val ≤ state.contexts.val.length ∧ state.context_levels.val ≤ 149 ∧
  Closers (state.brackets.val.take state.depth.val) ∧
  Chain (state.brackets.val.take state.depth.val) (live state) ∧
  ∀ c ∈ (live state).head?, c.part ≠ .Field → c.depth = state.depth

def Emitted (state st : Lexer compact) (t : Spec.Tok) : Prop :=
  t.start = state.pos.val ∧ t.stop = st.pos.val ∧
  st.tokens.val = state.tokens.val ++ [⟨t.kind, ⟨state.pos, st.pos⟩⟩] ∧
  st.at_line_start = state.at_line_start ∧ st.line_has_token = true ∧
  st.indent = state.indent ∧ st.outer_indents = state.outer_indents ∧ st.levels = state.levels

def Moves (state : Lexer compact) :
    core.result.Result (Lexer compact) error.LexError → Except Spec.Lexical.LexError (Spec.Tok × Stack) → Prop
  | .Ok st, .ok (t, s) => Emitted state st t ∧ stack st = s ∧ StackInv st
  | .Err e, .error e' => specErr e = e'
  | _, _ => False

theorem not_string_brackets (bs : List U8) : ∀ o ∈ bracketsOf bs, o.is_string = false := by
  intro o ho
  simp only [bracketsOf, List.mem_map] at ho
  obtain ⟨b, _, rfl⟩ := ho
  rfl

theorem not_string_fields (c : Context) : ∀ o ∈ fieldsOf c, o.is_string = false := by
  intro o ho
  unfold fieldsOf at ho
  split at ho
  · simp at ho
  · simp only [List.mem_cons, List.mem_replicate] at ho
    rcases ho with rfl | ⟨_, rfl⟩ <;> rfl

theorem countP_none (l : Stack) (p : Open → Bool) (h : ∀ o ∈ l, p o = false) : l.countP p = 0 :=
  List.countP_eq_zero.2 (fun o ho => by simp [h o ho])

theorem open_strings_build (bs : List U8) (L : List Context) :
    open_strings (build bs L) = L.length := by
  induction L generalizing bs with
  | nil => exact countP_none _ _ (not_string_brackets bs)
  | cons c cs ih =>
    have h := ih (bs.take (c.depth.val - c.fields.val))
    unfold open_strings at h ⊢
    simp only [build, List.countP_append, List.countP_cons, h,
      countP_none _ _ (not_string_brackets _), countP_none _ _ (not_string_fields c),
      Open.is_string, List.length_cons]
    simp

theorem depth_brackets (bs : List U8) : depth (bracketsOf bs) = bs.length := by
  unfold depth
  rw [List.countP_eq_length.2]
  · simp [bracketsOf]
  · intro o ho
    simp [not_string_brackets bs o ho]

theorem depth_fields (c : Context) : depth (fieldsOf c) = c.fields.val := by
  unfold depth
  rw [List.countP_eq_length.2]
  · unfold fieldsOf
    split <;> simp_all
  · intro o ho
    simp [not_string_fields c o ho]

theorem depth_build (bs : List U8) (L : List Context) (h : Chain bs L) :
    depth (build bs L) = bs.length := by
  induction L generalizing bs with
  | nil => exact depth_brackets bs
  | cons c cs ih =>
    obtain ⟨⟨_, _, hfd, _⟩, hdl, _, _, hc⟩ := h
    have h1 := ih _ hc
    have h2 := depth_brackets (bs.drop c.depth.val)
    have h3 := depth_fields c
    unfold depth at h1 h2 h3 ⊢
    rw [build, List.countP_append, List.countP_append, List.countP_cons, h1, h2, h3]
    simp only [Open.is_string, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      List.length_take, List.length_drop]
    scalar_tac

theorem innermost_skip (l rest : Stack) (h : ∀ o ∈ l, o.is_string = false) :
    innermost (l ++ rest) = innermost rest := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    have ho := h o List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem o hx))
    unfold innermost at ih' ⊢
    rw [List.cons_append, List.findSome?_cons, ih']
    cases o with
    | string s => simp [Open.is_string] at ho
    | bracket k => rfl
    | field p => rfl

theorem innermost_build (bs : List U8) (L : List Context) :
    innermost (build bs L) = L.head?.map interpolatedOf := by
  cases L with
  | nil =>
    have h := innermost_skip (bracketsOf bs) [] (not_string_brackets bs)
    rw [List.append_nil] at h
    rw [build, h]
    rfl
  | cons c cs =>
    rw [build, List.append_assoc, innermost_skip _ _ (not_string_brackets _),
      innermost_skip _ _ (not_string_fields c)]
    rfl

theorem take_while_skip (l rest : Stack) (s : Interpolated) (h : ∀ o ∈ l, o.is_string = false) :
    (l ++ .string s :: rest).takeWhile (fun o => !o.is_string) = l := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    have ho := h o List.mem_cons_self
    rw [List.cons_append, List.takeWhile_cons, ho, ih (fun x hx => h x (List.mem_cons_of_mem o hx))]
    rfl

theorem fields_count (c : Context) : (fieldsOf c).countP Open.is_field = c.fields.val := by
  rw [List.countP_eq_length.2]
  · unfold fieldsOf
    split <;> simp_all
  · intro o ho
    unfold fieldsOf at ho
    split at ho
    · simp at ho
    · simp only [List.mem_cons, List.mem_replicate] at ho
      rcases ho with rfl | ⟨_, rfl⟩ <;> rfl

theorem bracketsOf_nil : bracketsOf [] = [] := rfl

theorem build_top (bs : List U8) (c : Context) (cs : List Context) (h : c.depth.val = bs.length) :
    build bs (c :: cs) = fieldsOf c ++ .string (interpolatedOf c) ::
      build (bs.take (c.depth.val - c.fields.val)) cs := by
  rw [build, List.drop_eq_nil_of_le (by rw [h]), bracketsOf_nil, List.nil_append]

theorem open_fields_top (bs : List U8) (c : Context) (cs : List Context)
    (h : c.depth.val = bs.length) : open_fields (build bs (c :: cs)) = c.fields.val := by
  rw [build_top bs c cs h, open_fields, take_while_skip _ _ _ (not_string_fields c), fields_count]

theorem innermost_resumed (n : Nat) (s : Interpolated) (rest : Stack) :
    innermost (List.replicate n (.field .resumed_format_spec) ++ .string s :: rest) = some s := by
  rw [innermost_skip]
  · rfl
  · intro o ho
    rw [(List.mem_replicate.1 ho).2]
    rfl

theorem text_mode_nil (bs : List U8) : text_mode (bracketsOf bs) = none := by
  unfold bracketsOf
  cases bs.reverse with
  | nil => rfl
  | cons b r => rfl

theorem text_mode_build (bs : List U8) (c : Context) (cs : List Context) (hc : Ctx c)
    (hle : c.depth.val ≤ bs.length) (ht : c.part ≠ .Field → c.depth.val = bs.length) :
    text_mode (build bs (c :: cs)) = middleOf c := by
  obtain ⟨_, _, _, htx⟩ := hc
  rcases Nat.lt_or_ge c.depth.val bs.length with g | g
  · have hp : c.part = .Field := by
      by_contra hn
      have := ht hn
      scalar_tac
    have hne : bs.drop c.depth.val ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      scalar_tac
    obtain ⟨b, r, hbr⟩ : ∃ b r, (bs.drop c.depth.val).reverse = b :: r := by
      cases hh : (bs.drop c.depth.val).reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.1 hh) hne
      | cons b r => exact ⟨b, r, rfl⟩
    rw [build, bracketsOf, hbr]
    simp only [middleOf, hp, List.map_cons, List.cons_append]
    rfl
  · rw [build_top bs c cs (by scalar_tac)]
    unfold fieldsOf middleOf
    cases hp : c.part with
    | Text =>
      have h0 : c.fields.val = 0 := htx.1 hp
      simp only [h0, List.nil_append]
      rfl
    | Field =>
      have h0 : c.fields.val ≠ 0 := fun h => by simp [htx.2 h] at hp
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [hn, fieldOf, List.cons_append]
      rfl
    | Spec =>
      have h0 : c.fields.val ≠ 0 := fun h => by simp [htx.2 h] at hp
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [hn, fieldOf, List.cons_append, text_mode, innermost_resumed]
      rfl
    | ResumedSpec =>
      have h0 : c.fields.val ≠ 0 := fun h => by simp [htx.2 h] at hp
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [hn, fieldOf, List.cons_append, text_mode, innermost_resumed]
      rfl

theorem build_push (bs : List U8) (L : List Context) (x : U8)
    (h : ∀ c ∈ L.head?, c.depth.val ≤ bs.length) :
    build (bs ++ [x]) L = .bracket (closingOf x.val) :: build bs L := by
  cases L with
  | nil => simp [build, bracketsOf]
  | cons c cs =>
    have hc : c.depth.val ≤ bs.length := h c rfl
    rw [build, build, List.drop_append_of_le_length hc,
      List.take_append_of_le_length (by scalar_tac)]
    simp [bracketsOf]

theorem chain_push (bs : List U8) (L : List Context) (x : U8) (h : Chain bs L) :
    Chain (bs ++ [x]) L := by
  cases L with
  | nil => trivial
  | cons c cs =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, by simp; scalar_tac, h3, ?_, ?_⟩
    · rw [List.take_append_of_le_length h2]
      exact h4
    · rw [List.take_append_of_le_length (by scalar_tac)]
      exact h5

theorem resume_top (c : Context) (hc : Ctx c) (hp : c.part ≠ .Field) (rest : Stack) :
    resume (fieldsOf c ++ .string (interpolatedOf c) :: rest) =
      List.replicate c.fields.val (.field .resumed_format_spec) ++
        .string (interpolatedOf c) :: rest := by
  obtain ⟨_, _, _, htx⟩ := hc
  unfold fieldsOf
  cases hq : c.part with
  | Text =>
    have h0 : c.fields.val = 0 := htx.1 hq
    simp only [h0, List.nil_append, List.replicate_zero]
    rfl
  | Field => exact absurd hq hp
  | Spec =>
    have h0 : c.fields.val ≠ 0 := fun h => by simp [htx.2 h] at hq
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    simp only [hn, fieldOf, List.cons_append, List.replicate_succ]
    rfl
  | ResumedSpec =>
    have h0 : c.fields.val ≠ 0 := fun h => by simp [htx.2 h] at hq
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    simp only [hn, fieldOf, List.cons_append, List.replicate_succ]
    rfl

end Proofs.Lexical.Stacks
