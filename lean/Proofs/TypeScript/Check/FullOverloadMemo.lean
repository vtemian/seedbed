import Proofs.TypeScript.Check.FullOverloadGroup
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.overload_check

open Spec.TypeScript

def printed (bytes : Source) (m : Full.Node) : Nat :=
  if (choose m.kind).isSome && m.kind != .«constructor» then
    ((m.memberKey bytes).map fun k => property_key.print k.2 + 1).getD 0
  else 0

end seedbed_typescript.check.overload_check

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript check_view source_file
open check.overload_check (printed)

structure Sibling.Rel (bytes : Source) (e : Sibling) (m : Full.Node) : Prop where
  start : e.start.val = m.span.start
  print : e.print.val = printed bytes m

def Siblings.Valid (src : Slice U8) (x : SourceFile) (e : Siblings) : Prop :=
  ∀ owner, e.owner = some owner → ∀ p, At (specSource src) x owner p →
    ∀ role, (p.kind.layout.map Full.Slot.name)[e.slot.val]? = some role →
      List.Forall₂ (Sibling.Rel (specSource src)) e.list.val (p.childrenAt role)

theorem Handle.same_spec (a b : Handle) : a.same b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp only [Handle.same, NodeId.same] <;>
    first
    | exact (WP.spec_ok _).mpr (by simp)
    | (split <;> exact (WP.spec_ok _).mpr (by simp_all))

end seedbed_typescript.parser.full.check_stack

namespace seedbed_typescript.check.overload_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open property_key (member_key_spec member_print_spec)

variable {src : Slice U8} {x : SourceFile} {n : Full.Node} {s : Stack}
  {fs : List Full.CheckCursor.Frame} {owner : Handle} {p : Full.Node} {slot : Usize}
  {role : String}

def Known (src : Slice U8) (x : SourceFile) (memo : alloc.vec.Vec Siblings) : Prop :=
  ∀ e ∈ memo.val, e.Valid src x

theorem printed_same {bytes : Source} {n m : Full.Node} (same : Full.sameName bytes n m = true) :
    printed bytes n = printed bytes m := by
  rw [Full.sameName, bne] at same
  cases kind : n.kind == m.kind with
  | false =>
    rw [kind] at same
    exact absurd same Bool.false_ne_true
  | true =>
    rw [kind] at same
    rw [printed, printed, ← beq_iff_eq.mp kind, bne]
    cases special : n.kind == .«constructor» with
    | true => rw [Bool.not_true, Bool.and_false]; rfl
    | false =>
      rw [special] at same
      change (n.memberKey bytes).any (fun key => m.memberKey bytes == some key) = true at same
      cases mine : n.memberKey bytes with
      | none =>
        rw [mine] at same
        exact absurd same Bool.false_ne_true
      | some key =>
        rw [mine] at same
        rw [beq_iff_eq.mp (show (m.memberKey bytes == some key) = true from same)]

theorem print_spec (all : Complete (specSource src) x) {member : Handle} {m : Full.Node}
    (there : At (specSource src) x member m) {tag : Tag} (kind : tag.view = m.kind) :
    overload_check.print src x member tag ⦃ r => r.val = printed (specSource src) m ⦄ := by
  rw [overload_check.print, printed, sort_eq, kind, Std.bind_ok]
  have known := kind_chosen m.kind
  generalize choose m.kind = chosen at known ⊢
  cases chosen with
  | none => exact (WP.spec_ok _).mpr rfl
  | some so =>
    dsimp only
    rw [constructor_eq, beq_iff_eq.mp known, Std.bind_ok, bne]
    cases m.kind == .«constructor» with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (member_key_spec all there)
      intro got owned
      generalize m.memberKey (specSource src) = value at owned ⊢
      cases owned with
      | none => exact (WP.spec_ok _).mpr rfl
      | some reads => exact member_print_spec reads

theorem sibling_spec (all : Complete (specSource src) x) {member : Handle} {m : Full.Node}
    (there : At (specSource src) x member m) :
    sibling src x member ⦃ r => r.Rel (specSource src) m ⦄ := by
  rw [sibling]
  apply WP.spec_bind (all.header there)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (print_spec all there hdr.tag)
  intro i hi
  exact (WP.spec_ok _).mpr ⟨congrArg Span.start hdr.span, hi⟩

private theorem next_spec {i : Usize} (fits : i.val < Usize.max) :
    (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
  step as ⟨j, move⟩
  exact move

private theorem push_spec {α : Type} (list : alloc.vec.Vec α) (a : α)
    (room : list.val.length < Usize.max) :
    alloc.vec.Vec.push list a ⦃ r => r.val = list.val ++ [a] ⦄ := by
  step as ⟨r, grown⟩
  exact grown

private theorem siblings_loop_spec (all : Complete (specSource src) x)
    (above : At (specSource src) x owner p)
    (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role) (i : Usize)
    (list : alloc.vec.Vec Sibling)
    (done : List.Forall₂ (Sibling.Rel (specSource src)) list.val
      ((p.childrenAt role).take i.val)) :
    siblings_loop i src x owner slot list ⦃ r =>
      List.Forall₂ (Sibling.Rel (specSource src)) r.val (p.childrenAt role) ⦄ := by
  rw [siblings_loop]
  apply WP.spec_bind (roles.child_room_spec all above position i)
  rintro r ⟨view, room⟩
  generalize found : (p.childrenAt role)[i.val]? = result at view
  cases view with
  | none =>
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp found)] at done
    exact (WP.spec_ok _).mpr done
  | @some k m present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    have fits := room k rfl
    have size : list.val.length < Usize.max := by
      rw [done.length_eq]
      exact Nat.lt_of_le_of_lt (List.length_take_le _ _) fits
    apply WP.spec_bind (sibling_spec all present)
    intro e rel
    apply WP.spec_bind (push_spec list e size)
    intro list1 grown
    apply WP.spec_bind (next_spec fits)
    intro j move
    refine siblings_loop_spec all above position j list1 ?_
    rw [move, List.take_succ_eq_append_getElem inside, eq, grown]
    exact List.rel_append done (.cons rel .nil)
termination_by (p.childrenAt role).length - i.val
decreasing_by scalar_decr_tac

theorem siblings_spec (all : Complete (specSource src) x)
    (above : At (specSource src) x owner p)
    (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role) :
    siblings src x owner slot ⦃ r => r.Valid src x ⦄ := by
  have whole {q : Full.Node} {part : String} (there : At (specSource src) x owner q)
      (at_ : (q.kind.layout.map Full.Slot.name)[slot.val]? = some part) :=
    siblings_loop_spec all there at_ 0#usize (alloc.vec.Vec.new Sibling) .nil
  have made := whole above position
  rw [siblings]
  generalize siblings_loop 0#usize src x owner slot (alloc.vec.Vec.new Sibling) = run
    at whole made ⊢
  cases run with
  | ret list =>
    rw [Std.bind_ok]
    refine (WP.spec_ok _).mpr ?_
    rintro _ ⟨⟩ q there part at_
    have every := whole there at_
    rw [WP.spec_ok] at every
    exact every
  | vis e k => exact ((WP.spec_vis e k).mp made).elim
  | div => exact (WP.spec_div.mp made).elim

theorem covers_spec (e : Siblings) (owner : Handle) (slot : Usize) :
    covers e owner slot ⦃ r => r = true → e.owner = some owner ∧ e.slot = slot ⦄ := by
  rw [covers]
  cases e.owner with
  | none => exact (WP.spec_ok _).mpr fun no => absurd no Bool.false_ne_true
  | some known =>
    apply WP.spec_bind (Handle.same_spec known owner)
    intro b same
    cases b with
    | false => exact (WP.spec_ok _).mpr fun no => absurd no Bool.false_ne_true
    | true =>
      exact (WP.spec_ok _).mpr fun yes => ⟨congrArg some (same.mp rfl), of_decide_eq_true yes⟩

theorem padded_for_spec (valid : Siblings → Prop) (empty : ∀ e : Siblings, e.owner = none → valid e)
    (level : Usize) (room : level.val < Usize.max) (memo : alloc.vec.Vec Siblings)
    (known : ∀ e ∈ memo.val, valid e) :
    padded_loop level memo ⦃ r => (∀ e ∈ r.val, valid e) ∧ level.val < r.val.length ⦄ := by
  rw [padded_loop]
  by_cases short : alloc.vec.Vec.len memo ≤ level
  · have less : memo.val.length ≤ level.val := by
      clear known
      scalar_tac
    rw [ite_eq_left short]
    apply WP.spec_bind (push_spec memo _ (Nat.lt_of_le_of_lt less room))
    intro memo1 grown
    refine padded_for_spec valid empty level room memo1 ?_
    intro e mem
    rw [grown, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact known e old
    · exact empty _ rfl
  · rw [ite_eq_right short]
    refine (WP.spec_ok _).mpr ⟨known, ?_⟩
    clear known
    scalar_tac
termination_by level.val + 1 - memo.val.length
decreasing_by
  rw [grown, List.length_append, List.length_singleton]
  exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le less) (Nat.lt_succ_self _)

private theorem padded_spec (level : Usize) (room : level.val < Usize.max)
    (memo : alloc.vec.Vec Siblings) (known : Known src x memo) :
    padded_loop level memo ⦃ r => Known src x r ∧ level.val < r.val.length ⦄ :=
  padded_for_spec (Siblings.Valid src x) (fun _ missing _ hit => nomatch missing.symm.trans hit)
    level room memo known

theorem listed_spec {f : Frame} {role : String} (code : RoleRel f.role role) :
    listed f ⦃ r => match r with
      | none => (role == "statements" || role == "members") = false
      | some key => Full.CheckView.roleKey key.val = some role ∧
          (role == "statements" || role == "members") = true ⦄ := by
  rw [listed, site.role_eq code 0#usize "statements" rfl, Std.bind_ok]
  cases first : role == "statements" with
  | true =>
    refine (WP.spec_ok _).mpr ⟨?_, rfl⟩
    rw [beq_iff_eq.mp first]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [site.role_eq code 8#usize "members" rfl, Std.bind_ok]
    cases second : role == "members" with
    | true =>
      refine (WP.spec_ok _).mpr ⟨?_, rfl⟩
      rw [beq_iff_eq.mp second]
      rfl
    | false => exact (WP.spec_ok _).mpr rfl

theorem replace_for_spec (valid : Siblings → Prop) {level : Usize} {memo : alloc.vec.Vec Siblings}
    (known : ∀ e ∈ memo.val, valid e) (room : level.val < memo.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Siblings) memo level
      ⦃ r => ∀ e, valid e → ∀ other ∈ (r.2 e).val, valid other ⦄ := by
  step as ⟨r, _, eq, e, fresh, other, mem⟩
  rw [eq, alloc.vec.Vec.set_val_eq] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact known other old
  · exact fresh

private theorem placed_spec {level : Usize} {memo : alloc.vec.Vec Siblings}
    (known : Known src x memo) (room : level.val < memo.val.length) {e : Siblings}
    (fresh : e.Valid src x) : (do
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Siblings)
        memo level
      ok (back e)) ⦃ r => Known src x r ⦄ := by
  apply WP.spec_bind (replace_for_spec (Siblings.Valid src x) known room)
  intro r done
  exact (WP.spec_ok _).mpr (done e fresh)

private theorem level_spec (path : (projection (specSource src) x).Path s fs)
    (inside : 0 < (Full.CheckCursor.path fs).length) {α : Type} {rest : Usize → Result α}
    {post : α → Prop} (next : ∀ level : Usize, level.val < Usize.max → rest level ⦃ post ⦄) :
    (do
      let i ← s.depth
      let level ← i - 1#usize
      rest level) ⦃ post ⦄ := by
  apply WP.spec_bind path.depth
  intro i eq
  rw [← eq] at inside
  have less : (i - 1#usize) ⦃ r => r.val < Usize.max ⦄ := by
    clear * - inside
    step as ⟨r, hr⟩
    scalar_tac
  exact WP.spec_bind less next

theorem recall_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (info : Header)
    {memo : alloc.vec.Vec Siblings} (known : Known src x memo) :
    «recall» src x info s memo ⦃ r => Known src x r ⦄ := by
  rw [«recall», sort_eq, Std.bind_ok]
  dsimp only
  cases core.option.Option.is_some (choose info.tag.view) with
  | false => exact (WP.spec_ok _).mpr known
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (path.ancestor 0#usize)
    intro got up
    change (projection (specSource src) x).Parent got (Full.CheckCursor.path fs)[0]? at up
    generalize top : (Full.CheckCursor.path fs)[0]? = parent at up
    cases up with
    | none => exact (WP.spec_ok _).mpr known
    | @some frame p role above code =>
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp top
      apply WP.spec_bind (listed_spec code)
      intro got named
      cases got with
      | none => exact (WP.spec_ok _).mpr known
      | some key =>
        apply WP.spec_bind (roles.locate_spec all above named.1)
        intro got found
        cases found with
        | none => exact (WP.spec_ok _).mpr known
        | @some slot position =>
          apply level_spec path inside
          intro level room
          apply WP.spec_bind (padded_spec level room memo known)
          rintro memo1 ⟨known1, long⟩
          have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Siblings) memo1
              level ⦃ _ => True ⦄ := by
            clear * - long
            step
          apply WP.spec_bind read
          intro e _
          apply WP.spec_bind (covers_spec e frame.parent slot)
          intro b _
          cases b with
          | true => exact (WP.spec_ok _).mpr known1
          | false =>
            apply WP.spec_bind (siblings_spec all above position)
            intro e1 fresh
            exact placed_spec known1 long fresh

private theorem relevant_spec (e : Sibling) (mine : U64) (start : Usize) (g : Group) :
    relevant e mine start g ⦃ r => r = false →
      e.print ≠ mine ∧ (g.next = none → ¬ start < e.start) ⦄ := by
  rw [relevant]
  by_cases same : e.print = mine
  · rw [ite_eq_left same]
    exact (WP.spec_ok _).mpr fun no => nomatch no
  · rw [ite_eq_right same]
    cases g.next with
    | none => exact (WP.spec_ok _).mpr fun no => ⟨same, fun _ => of_decide_eq_false no⟩
    | some _ => exact (WP.spec_ok _).mpr fun _ => ⟨same, fun no => absurd no (by simp)⟩

private theorem passed_spec {a : Subject} (own : a.Rel src x n) {g : Group}
    {xs : List Full.Node} (rel : g.Rel src x n xs) {e : Sibling} {m : Full.Node}
    (known : e.Rel (specSource src) m) {mine : U64}
    (print : mine.val = printed (specSource src) n) (other : e.print ≠ mine)
    (behind : g.next = none → ¬ a.info.span.start < e.start) :
    g.Rel src x n (xs ++ [m]) := by
  have off : paired (specSource src) n m = false := by
    rw [paired]
    cases yes : Full.sameName (specSource src) n m with
    | false => exact Bool.false_and _
    | true =>
      exact absurd (UScalar.eq_of_val_eq
        (known.print.trans ((printed_same yes).symm.trans print.symm))) other
  refine skipped rel off ?_
  rw [after_step]
  have old := rel.next
  generalize g.next = got at old behind ⊢
  generalize (after n xs).head? = answer at old ⊢
  cases old with
  | some present => exact .some present
  | none =>
    have left : a.info.span.start.val = n.span.start := congrArg Span.start own.info.span
    have low : before n m = true := by
      rw [before, ← left, ← known.start]
      exact decide_eq_true (Nat.le_of_not_lt (behind rfl))
    rw [low]
    exact .none

private theorem select_loop_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) (above : At (specSource src) x owner p) {entry : Siblings}
    (position : (p.kind.layout.map Full.Slot.name)[entry.slot.val]? = some role)
    (listed : List.Forall₂ (Sibling.Rel (specSource src)) entry.list.val (p.childrenAt role))
    {mine : U64} (print : mine.val = printed (specSource src) n) (g : Group) (i : Usize)
    (rel : g.Rel src x n ((p.childrenAt role).take i.val)) :
    select_loop src x a.node a.info.tag a.info.span a.info.flags a.sort a.key a.seen owner entry
      mine g i ⦃ r => r.Rel src x n (p.childrenAt role) ⦄ := by
  rw [select_loop]
  by_cases more : i < alloc.vec.Vec.len entry.list
  · have short : i.val < entry.list.val.length := by
      clear * - more
      scalar_tac
    have inside : i.val < (p.childrenAt role).length := by
      rw [← listed.length_eq]
      exact short
    have fits : i.val < Usize.max := by
      clear * - more
      scalar_tac
    rw [ite_eq_left more]
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Sibling) entry.list i
        ⦃ e => e.Rel (specSource src) (p.childrenAt role)[i.val] ⦄ := by
      have known := listed.get short inside
      clear * - known short
      step as ⟨e, eq⟩
      rw [eq]
      exact known
    apply WP.spec_bind read
    intro e known
    apply WP.spec_bind (relevant_spec e mine a.info.span.start g)
    intro b skip
    have grown : (if b = true then do
          let o1 ← child x owner entry.slot i
          match o1 with
          | none => ok g
          | some member => step src x a g member
        else ok g) ⦃ r => r.Rel src x n
          ((p.childrenAt role).take i.val ++ [(p.childrenAt role)[i.val]]) ⦄ := by
      cases b with
      | false =>
        obtain ⟨other, behind⟩ := skip rfl
        exact (WP.spec_ok _).mpr (passed_spec own rel known print other behind)
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (roles.child_room_spec all above position i)
        rintro got ⟨view, _⟩
        rw [List.getElem?_eq_getElem inside] at view
        cases view with
        | some present => exact step_spec all own rel present
    apply WP.spec_bind grown
    intro g1 rel1
    apply WP.spec_bind (next_spec fits)
    intro j move
    refine select_loop_spec all own above position listed print g1 j ?_
    rw [move, List.take_succ_eq_append_getElem inside]
    exact rel1
  · have whole : (p.childrenAt role).length ≤ i.val := by
      rw [← listed.length_eq]
      clear * - more
      scalar_tac
    rw [ite_eq_right more]
    rw [List.take_of_length_le whole] at rel
    exact (WP.spec_ok _).mpr rel
termination_by (p.childrenAt role).length - i.val
decreasing_by scalar_decr_tac

theorem select_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) (above : At (specSource src) x owner p) {entry : Siblings}
    (position : (p.kind.layout.map Full.Slot.name)[entry.slot.val]? = some role)
    (listed : List.Forall₂ (Sibling.Rel (specSource src)) entry.list.val (p.childrenAt role)) :
    select src x a owner entry ⦃ r => r.Rel src x n (p.childrenAt role) ⦄ := by
  rw [select]
  apply WP.spec_bind (print_spec all own.node own.info.tag)
  intro mine print
  apply WP.spec_bind empty_spec
  intro g rel
  exact select_loop_spec all own above position listed print g 0#usize rel

theorem collected_spec (all : Complete (specSource src) x) {a : Subject}
    (own : a.Rel src x n) (above : At (specSource src) x owner p)
    (position : (p.kind.layout.map Full.Slot.name)[slot.val]? = some role)
    {entry : Option Siblings} (valid : ∀ e, entry = some e → e.Valid src x) :
    collected src x a (owner, slot) entry ⦃ r => r.Rel src x n (p.childrenAt role) ⦄ := by
  rw [collected]
  cases entry with
  | none => exact gather_spec all own above position
  | some e =>
    apply WP.spec_bind (covers_spec e owner slot)
    intro b covered
    cases b with
    | false => exact gather_spec all own above position
    | true =>
      obtain ⟨held, same⟩ := covered rfl
      subst same
      exact select_spec all own above position (valid e rfl owner held p above role position)

end seedbed_typescript.check.overload_check
