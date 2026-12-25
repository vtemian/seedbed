import Proofs.TypeScript.Check.FullMemberFacts
import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.PropertyName
import Spec.TypeScript.Full.CheckOverload
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.overload_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open property_key

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

def choose : Full.Kind → Option «Sort»
  | .functionDeclaration => some .Function
  | .methodDeclaration => some .Method
  | .methodSignature => some .Signature
  | .«constructor» => some .Constructor
  | _ => none

def kindOf : «Sort» → Full.Kind
  | .Function => .functionDeclaration
  | .Method => .methodDeclaration
  | .Signature => .methodSignature
  | .Constructor => .«constructor»

theorem sort_eq (t : Tag) : sort t = ok (choose t.view) := by
  cases t <;> simp only [sort, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem kind_chosen (k : Full.Kind) : (choose k).all (fun so => kindOf so == k) = true := by
  cases k <;> rfl

private def agrees : «Sort» → Option «Sort» → Bool
  | .Function, some .Function => true
  | .Method, some .Method => true
  | .Signature, some .Signature => true
  | .Constructor, some .Constructor => true
  | _, _ => false

private theorem same_sort_agrees (a : «Sort») (b : Option «Sort») :
    same_sort a b = ok (agrees a b) := by
  cases a <;> rcases b with _ | b <;> first | rfl | (cases b <;> rfl)

private theorem agrees_kind (a : «Sort») (k : Full.Kind) :
    agrees a (choose k) = (kindOf a == k) := by
  cases a <;> cases k <;> rfl

theorem same_sort_eq (a : «Sort») (k : Full.Kind) :
    same_sort a (choose k) = ok (kindOf a == k) := by
  rw [same_sort_agrees, agrees_kind]

theorem constructor_eq (a : «Sort») :
    «constructor» a = ok (kindOf a == .«constructor») := by
  cases a <;> rfl

theorem signature_eq (a : «Sort») : signature a = ok (kindOf a == .methodSignature) := by
  cases a <;> rfl

structure Subject.Rel (src : Slice U8) (x : SourceFile) (a : Subject) (n : Full.Node) : Prop where
  node : At (specSource src) x a.node n
  info : HeaderRel a.info n
  sort : kindOf a.sort = n.kind
  key : Owned src a.key (n.memberKey (specSource src))
  seen : a.seen.Facts n

theorem alike_spec (all : Complete (specSource src) x) {a : Subject} (own : a.Rel src x n)
    {other : Handle} {m : Full.Node} (there : At (specSource src) x other m) {tag : Tag}
    (kind : tag.view = m.kind) :
    alike src x a other tag ⦃ r => r = Full.sameName (specSource src) n m ⦄ := by
  rw [alike, Full.sameName, sort_eq, Std.bind_ok, same_sort_eq, Std.bind_ok, own.sort, kind,
    bne]
  cases n.kind == m.kind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, constructor_eq, own.sort,
      Std.bind_ok]
    cases n.kind == .«constructor» with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have mine := own.key
      generalize a.key = left at mine ⊢
      generalize n.memberKey (specSource src) = key at mine ⊢
      cases mine with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some k want reads =>
        apply WP.spec_bind (member_key_spec all there)
        intro got owned
        generalize m.memberKey (specSource src) = value at owned ⊢
        cases owned with
        | none => exact (WP.spec_ok _).mpr rfl
        | @some r other_ valid =>
          apply WP.spec_mono (same_member_spec reads valid)
          rintro _ rfl
          exact Bool.beq_comm

def paired (bytes : Source) (n m : Full.Node) : Bool :=
  Full.sameName bytes n m && n.hasModifier .staticKeyword == m.hasModifier .staticKeyword

def before (n m : Full.Node) : Bool := decide (m.span.start ≤ n.span.start)

def matching (bytes : Source) (n : Full.Node) (xs : List Full.Node) : List Full.Node :=
  xs.filter (paired bytes n)

def bodies (bytes : Source) (n : Full.Node) (xs : List Full.Node) : List Full.Node :=
  (matching bytes n xs).filter (·.hasRole "body")

def after (n : Full.Node) (xs : List Full.Node) : List Full.Node := xs.dropWhile (before n)

structure Group.Rel (src : Slice U8) (x : SourceFile) (n : Full.Node) (g : Group)
    (xs : List Full.Node) : Prop where
  first : ChildView (specSource src) x g.first (matching (specSource src) n xs).head?
  body : ChildView (specSource src) x g.body (bodies (specSource src) n xs).head?
  several : g.several = decide (1 < (bodies (specSource src) n xs).length)
  next : ChildView (specSource src) x g.next (after n xs).head?
  later : g.later = (after n xs).any (paired (specSource src) n)

theorem after_step (n m : Full.Node) (xs : List Full.Node) :
    (after n (xs ++ [m])).head? =
      (after n xs).head?.or (if before n m then none else some m) := by
  rw [after, after, List.dropWhile_append]
  cases xs.dropWhile (before n) with
  | nil =>
    rw [List.isEmpty_nil, ite_eq_left rfl, List.dropWhile_cons]
    cases before n m <;> rfl
  | cons a rest => rfl

private theorem later_step (n m : Full.Node) (xs : List Full.Node) (p : Full.Node → Bool) :
    (after n (xs ++ [m])).any p =
      ((after n xs).any p || ((after n (xs ++ [m])).head?.isSome && p m)) := by
  rw [after, after, List.dropWhile_append]
  cases xs.dropWhile (before n) with
  | nil =>
    rw [List.isEmpty_nil, ite_eq_left rfl, List.dropWhile_cons]
    cases before n m with
    | true => rfl
    | false =>
      change (p m || false) = (false || (true && p m))
      cases p m <;> rfl
  | cons a rest =>
    change (a :: rest ++ [m]).any p = ((a :: rest).any p || (true && p m))
    rw [List.any_append, Bool.true_and, List.any_cons (l := []), List.any_nil, Bool.or_false]

private theorem head_append (xs : List Full.Node) (m : Full.Node) :
    (xs ++ [m]).head? = xs.head?.or (some m) := by
  cases xs <;> rfl

private theorem fresh_view {g : Option Handle} {old : Option Full.Node}
    (rel : ChildView (specSource src) x g old) {member : Handle} {m : Full.Node}
    (there : At (specSource src) x member m) :
    (if core.option.Option.is_none g = true then ok (some member) else ok g) ⦃ r =>
      ChildView (specSource src) x r (old.or (some m)) ⦄ := by
  cases rel with
  | none => exact (WP.spec_ok _).mpr (.some there)
  | some present => exact (WP.spec_ok _).mpr (.some present)

private theorem joined_spec {g : Group} {xs : List Full.Node} {m : Full.Node} {member : Handle}
    (there : At (specSource src) x member m) (same : paired (specSource src) n m = true)
    (first : ChildView (specSource src) x g.first (matching (specSource src) n xs).head?)
    (body : ChildView (specSource src) x g.body (bodies (specSource src) n xs).head?)
    (several : g.several = decide (1 < (bodies (specSource src) n xs).length))
    (next : ChildView (specSource src) x g.next (after n (xs ++ [m])).head?)
    (later : g.later = (after n xs).any (paired (specSource src) n)) :
    joined g member (m.hasRole "body") ⦃ r => r.Rel src x n (xs ++ [m]) ⦄ := by
  have grown : matching (specSource src) n (xs ++ [m]) = matching (specSource src) n xs ++ [m] := by
    rw [matching, List.filter_append, List.filter_cons, same]
    rfl
  have last := later_step n m xs (paired (specSource src) n)
  rw [same, Bool.and_true, ← later] at last
  rw [joined]
  apply WP.spec_bind (fresh_view first there)
  intro o ho
  rw [← head_append, ← grown] at ho
  have chosen : (if m.hasRole "body" = true then
      if core.option.Option.is_some g.body = true then ok (g.body, true)
      else ok (some member, g.several)
      else ok (g.body, g.several)) ⦃ r =>
        ChildView (specSource src) x r.1 (bodies (specSource src) n (xs ++ [m])).head? ∧
        r.2 = decide (1 < (bodies (specSource src) n (xs ++ [m])).length) ⦄ := by
    have shape : bodies (specSource src) n (xs ++ [m]) =
        bodies (specSource src) n xs ++ if m.hasRole "body" then [m] else [] := by
      rw [bodies, grown, List.filter_append, List.filter_cons]
      rfl
    rw [shape]
    cases m.hasRole "body" with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, List.append_nil]
      exact (WP.spec_ok _).mpr ⟨body, several⟩
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      generalize bodies (specSource src) n xs = old at body several ⊢
      generalize g.body = had at body ⊢
      cases old with
      | nil =>
        cases body
        rw [several]
        exact (WP.spec_ok _).mpr ⟨.some there, rfl⟩
      | cons b rest =>
        change ChildView _ _ had (some b) at body
        cases body with
        | some present =>
          refine (WP.spec_ok _).mpr ⟨.some present, ?_⟩
          apply Eq.symm
          rw [decide_eq_true_eq, List.length_append]
          exact Nat.succ_lt_succ (Nat.succ_pos _)
  apply WP.spec_bind chosen
  rintro ⟨o1, b1⟩ ⟨hb, hs⟩
  dsimp only
  have tail : ChildView (specSource src) x g.next (after n (xs ++ [m])).head? := next
  generalize known : (after n (xs ++ [m])).head? = answer at tail last
  generalize g.next = got at tail ⊢
  cases tail with
  | none =>
    refine (WP.spec_ok _).mpr ⟨ho, hb, hs, ?_, ?_⟩
    · rw [known]
      exact .none
    · rw [last]
      exact (Bool.or_false _).symm
  | some present =>
    refine (WP.spec_ok _).mpr ⟨ho, hb, hs, ?_, ?_⟩
    · rw [known]
      exact .some present
    · rw [last]
      exact (Bool.or_true _).symm

theorem skipped {g : Group} {xs : List Full.Node} {m : Full.Node} {next : Option Handle}
    (rel : g.Rel src x n xs) (off : paired (specSource src) n m = false)
    (head : ChildView (specSource src) x next (after n (xs ++ [m])).head?) :
    Group.Rel src x n { g with next } (xs ++ [m]) := by
  have grown : matching (specSource src) n (xs ++ [m]) = matching (specSource src) n xs := by
    rw [matching, List.filter_append, List.filter_cons, off]
    exact List.append_nil _
  have more : bodies (specSource src) n (xs ++ [m]) = bodies (specSource src) n xs := by
    rw [bodies, grown, bodies]
  refine ⟨?_, ?_, ?_, head, ?_⟩
  · rw [grown]
    exact rel.first
  · rw [more]
    exact rel.body
  · rw [more]
    exact rel.several
  · rw [later_step, off, Bool.and_false, Bool.or_false]
    exact rel.later

theorem step_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) {g : Group} {xs : List Full.Node} (rel : g.Rel src x n xs)
    {member : Handle} {m : Full.Node} (there : At (specSource src) x member m) :
    step src x a g member ⦃ r => r.Rel src x n (xs ++ [m]) ⦄ := by
  rw [step]
  apply WP.spec_bind (all.header there)
  rintro _ ⟨info, rfl, hdr⟩
  dsimp only
  have advance : (if core.option.Option.is_none g.next = true then do
      let o2 ← if a.info.span.start < info.span.start then ok (some member) else ok g.next
      ok (a, o2, info)
      else ok (a, g.next, info)) ⦃ r => r.1 = a ∧ r.2.2 = info ∧
        ChildView (specSource src) x r.2.1 (after n (xs ++ [m])).head? ⦄ := by
    rw [after_step]
    have old := rel.next
    generalize g.next = got at old ⊢
    generalize (after n xs).head? = answer at old ⊢
    cases old with
    | some present => exact (WP.spec_ok _).mpr ⟨rfl, rfl, .some present⟩
    | none =>
      have left : a.info.span.start.val = n.span.start := congrArg Span.start own.info.span
      have right : info.span.start.val = m.span.start := congrArg Span.start hdr.span
      rw [Option.none_or, before, ← left, ← right]
      change (do
        let o2 ← if a.info.span.start < info.span.start then ok (some member) else ok none
        ok (a, o2, info)) ⦃ _ ⦄
      by_cases less : a.info.span.start < info.span.start
      · rw [ite_eq_left less, Std.bind_ok, WP.spec_ok,
          decide_eq_false (Nat.not_le_of_lt less)]
        exact ⟨rfl, rfl, .some there⟩
      · rw [ite_eq_right less, Std.bind_ok, WP.spec_ok,
          decide_eq_true (Nat.le_of_not_lt less)]
        exact ⟨rfl, rfl, .none⟩
  apply WP.spec_bind advance
  rintro ⟨a1, o1, info1⟩ ⟨eq, eq1, next⟩
  dsimp only at eq eq1 next
  subst eq eq1
  apply WP.spec_bind (alike_spec all own there hdr.tag)
  intro same named
  rw [named]
  cases yes : Full.sameName (specSource src) n m with
  | false =>
    refine (WP.spec_ok _).mpr (skipped rel ?_ next)
    rw [paired, yes, Bool.false_and]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (modifiers.facts_spec all there)
    intro seen facts
    rw [facts.fixed, own.seen.fixed]
    by_cases fixed : n.hasModifier .staticKeyword = m.hasModifier .staticKeyword
    · rw [ite_eq_left fixed]
      apply WP.spec_bind (signatures.has_spec (key := 21#usize) (role := "body") all there rfl)
      rintro _ rfl
      refine joined_spec there ?_ rel.first rel.body rel.several next rel.later
      rw [paired, yes, beq_iff_eq.mpr fixed]
      rfl
    · rw [ite_eq_right fixed]
      refine (WP.spec_ok _).mpr (skipped rel ?_ next)
      rw [paired, beq_eq_false_iff_ne.mpr fixed, Bool.and_false]

private theorem gather_loop_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) {owner : Handle} {p : Full.Node}
    (above : At (specSource src) x owner p) {slot : Usize} {role : String}
    (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role) (i : Usize) (g : Group)
    (rel : g.Rel src x n ((p.childrenAt role).take i.val)) :
    gather_loop i src x a owner slot g ⦃ r => r.Rel src x n (p.childrenAt role) ⦄ := by
  rw [gather_loop]
  apply WP.spec_bind (roles.child_room_spec all above position i)
  rintro r ⟨view, room⟩
  generalize found : (p.childrenAt role)[i.val]? = result at view
  cases view with
  | none =>
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp found)] at rel
    exact (WP.spec_ok _).mpr rel
  | @some k m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room k rfl
    apply WP.spec_bind (step_spec all own rel present)
    intro g1 rel1
    have next_ : (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
      clear * - fits
      step as ⟨j, move⟩
      exact move
    apply WP.spec_bind next_
    intro j move
    refine gather_loop_spec all own above position j g1 ?_
    rw [move, List.take_succ_eq_append_getElem inside, eq]
    exact rel1
termination_by (p.childrenAt role).length - i.val
decreasing_by scalar_decr_tac

theorem empty_spec : empty ⦃ g => g.Rel src x n [] ⦄ :=
  (WP.spec_ok _).mpr ⟨.none, .none, rfl, .none, rfl⟩

theorem gather_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) {owner : Handle} {p : Full.Node}
    (above : At (specSource src) x owner p) {slot : Usize} {role : String}
    (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role) :
    gather src x a owner slot ⦃ r => r.Rel src x n (p.childrenAt role) ⦄ := by
  rw [gather]
  apply WP.spec_bind empty_spec
  intro g rel
  exact gather_loop_spec all own above position 0#usize g rel

end seedbed_typescript.check.overload_check
