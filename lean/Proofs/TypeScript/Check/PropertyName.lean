import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Check.NumberName
import Proofs.TypeScript.Parser.FullKeyView
import Proofs.TypeScript.Parser.FullRoleSearch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.property_key

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open parser.full.check_key_view (Direct direct_spec public_member private_member)

def PropertyKey.Reads (src : Slice U8) : PropertyKey → List Nat → Prop
  | .Text key, xs => key.Reads src xs
  | .Number name_, xs => specSource (alloc.vec.Vec.deref name_) = xs

inductive Named (src : Slice U8) : Option PropertyKey → Option (List Nat) → Prop
  | none : Named src none none
  | some {k xs} (h : k.Reads src xs) : Named src (some k) (some xs)

structure MemberKey.Reads (src : Slice U8) (k : MemberKey) (want : Bool × List Nat) : Prop where
  «private» : k.«private» = want.1
  key : k.key.Reads src want.2

inductive Owned (src : Slice U8) : Option MemberKey → Option (Bool × List Nat) → Prop
  | none : Owned src none none
  | some {k want} (h : k.Reads src want) : Owned src (some k) (some want)

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem identifier_eq (t : Tag) : identifier t = ok (t.view == .identifier) := by
  cases t <;> rfl

private theorem numeric_eq (t : Tag) : numeric t = ok (t.view == .numericLiteral) := by
  cases t <;> rfl

private theorem prefix_eq (t : Tag) : «prefix» t = ok (t.view == .prefixUnaryExpression) := by
  cases t <;> rfl

theorem text_spec {key : Option check_keys.Key} {xs : Option (List Nat)}
    (h : check_keys.Valid src key xs) : text key ⦃ r => Named src r xs ⦄ := by
  cases h with
  | none => exact (WP.spec_ok _).mpr .none
  | some h => exact (WP.spec_ok _).mpr (.some h)

private theorem deref_source (v : alloc.vec.Vec U8) :
    specSource (alloc.vec.Vec.deref v) = number_key.render.codes v.val := by
  simp [specSource, alloc.vec.Vec.deref]

theorem number_spec {info : Header} (hdr : HeaderRel info n) (negative : Bool) :
    number src info negative ⦃ r => Named src r
      ((Full.NumberKey.read (specSource src) n.span).map (number_key.signed negative)) ⦄ := by
  rw [number, ← hdr.span]
  apply WP.spec_bind (number_key.number_key_spec src info.span negative)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr .none
  | some name_ => exact (WP.spec_ok _).mpr (.some (deref_source name_))

theorem same_key_spec {a b : PropertyKey} {xs ys : List Nat} (l : a.Reads src xs)
    (r : b.Reads src ys) : same_key src a b ⦃ answer => answer = (xs == ys) ⦄ := by
  cases a with
  | Text left =>
    cases b with
    | Text right => exact check_keys.matching_spec l r
    | Number right =>
      rw [← show specSource (alloc.vec.Vec.deref right) = ys from r]
      exact check_keys.word_spec l _
  | Number left =>
    rw [← show specSource (alloc.vec.Vec.deref left) = xs from l]
    cases b with
    | Text right =>
      apply WP.spec_mono (check_keys.word_spec r _)
      intro answer eq
      rw [eq, Bool.beq_comm]
    | Number right =>
      rw [← show specSource (alloc.vec.Vec.deref right) = ys from r]
      apply WP.spec_bind (check_keys.bytes_spec _)
      intro k hk
      apply WP.spec_bind (check_keys.bytes_spec _)
      intro k1 hk1
      exact check_keys.matching_spec hk hk1

theorem same_member_spec {a b : MemberKey} {k m : Bool × List Nat} (l : a.Reads src k)
    (r : b.Reads src m) : same_member src a b ⦃ answer => answer = (k == m) ⦄ := by
  obtain ⟨p, xs⟩ := k
  obtain ⟨q, ys⟩ := m
  have shape : ((p, xs) == (q, ys)) = (p == q && xs == ys) := rfl
  rw [same_member, l.private, r.private, shape]
  by_cases same : p = q
  · rw [ite_eq_left same, beq_iff_eq.mpr same, Bool.true_and]
    exact same_key_spec l.key r.key
  · rw [ite_eq_right same, beq_eq_false_iff_ne.mpr same, Bool.false_and]
    exact (WP.spec_ok _).mpr rfl

theorem public_word_spec {k : MemberKey} {want : Bool × List Nat} (h : k.Reads src want)
    (expected : Slice U8) :
    public_word src k expected ⦃ r => r = (want == (false, specSource expected)) ⦄ := by
  obtain ⟨p, xs⟩ := want
  have shape : ((p, xs) == (false, specSource expected)) =
      (p == false && xs == specSource expected) := rfl
  have hp : k.«private» = p := h.private
  have key : k.key.Reads src xs := h.key
  rw [public_word, hp, shape]
  cases p with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true, beq_self_eq_true, Bool.true_and]
    generalize k.key = inner at key
    cases inner with
    | Text t => exact check_keys.word_spec key _
    | Number name_ =>
      rw [← show specSource (alloc.vec.Vec.deref name_) = xs from key]
      apply WP.spec_bind (check_keys.bytes_spec _)
      intro k1 hk1
      exact check_keys.word_spec hk1 _

private def polarity : TokenKind → Option Bool
  | .minus => some true
  | .plus => some false
  | _ => none

private theorem sign_eq (t : token.TokenKind) :
    sign (some t) = ok (polarity (specTokenKind t)) := by
  cases t <;> rfl

private theorem unary_shape (n : Full.Node) (h : n.kind = .prefixUnaryExpression) :
    ∃ s op p arg f, n = .mk s .prefixUnaryExpression (.token op p (.child arg .nil)) f := by
  obtain ⟨s, k, fields, f⟩ := n
  change k = _ at h
  subst h
  match fields with
  | .token op p (.child arg .nil) => exact ⟨s, op, p, arg, f, rfl⟩

private theorem literal_number (bytes : Source) {arg : Full.Node} (h : arg.kind = .numericLiteral) :
    Full.literalKey bytes arg = Full.NumberKey.read bytes arg.span := by
  rw [Full.literalKey, h]

private theorem signed_key (bytes : Source) (s : Span) (op : TokenKind) (p) (arg : Full.Node) (f) :
    Full.computedKey bytes (.mk s .prefixUnaryExpression (.token op p (.child arg .nil)) f) =
      (polarity op).bind fun negative =>
        if arg.kind == .numericLiteral then
          (Full.NumberKey.read bytes arg.span).map (number_key.signed negative)
        else none := by
  have shape : Full.computedKey bytes
      (.mk s .prefixUnaryExpression (.token op p (.child arg .nil)) f) = (do
        guard ((op == .minus || op == .plus) && arg.kind == .numericLiteral)
        let key ← Full.literalKey bytes arg
        return if op == .minus then 45 :: key else key) := rfl
  rw [shape]
  cases kind : arg.kind == .numericLiteral with
  | false =>
    rw [Bool.and_false]
    cases polarity op <;> rfl
  | true =>
    rw [Bool.and_true, literal_number bytes (beq_iff_eq.mp kind)]
    generalize Full.NumberKey.read bytes arg.span = key
    by_cases minus : op = .minus
    · rw [minus]
      cases key <;> rfl
    · by_cases plus : op = .plus
      · rw [plus]
        cases key <;> rfl
      · have none_ : polarity op = none := by
          unfold polarity
          split <;> first | contradiction | rfl
        rw [none_, beq_eq_false_iff_ne.mpr minus, beq_eq_false_iff_ne.mpr plus]
        rfl

theorem signed_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    (kind : n.kind = .prefixUnaryExpression) :
    signed src x h ⦃ r => Named src r (Full.computedKey (specSource src) n) ⦄ := by
  obtain ⟨s, op, p, arg, f, rfl⟩ := unary_shape n kind
  rw [signed, signed_key]
  apply WP.spec_bind (site.token_spec (role := "operator") (k := op) all node rfl)
  rintro _ ⟨t, rfl, eq⟩
  rw [sign_eq, eq]
  apply WP.spec_bind ((WP.spec_ok _).mpr rfl)
  rintro _ rfl
  cases polarity op with
  | none => exact (WP.spec_ok _).mpr .none
  | some negative =>
    dsimp only [Option.bind_some]
    apply WP.spec_bind (roles.first_spec (key := 107#usize) (role := "operand") all node rfl)
    intro got found
    change ChildView _ _ got (some arg) at found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [numeric_eq, hdr.tag, Std.bind_ok]
      cases arg.kind == .numericLiteral with
      | false => exact (WP.spec_ok _).mpr .none
      | true => exact number_spec hdr negative

private theorem unsigned (key : Option (List Nat)) :
    key.map (number_key.signed false) = key := by
  cases key <;> rfl

private theorem property_literal (bytes : Source) {n : Full.Node} (a : n.kind ≠ .identifier)
    (b : n.kind ≠ .computedPropertyName) : n.propertyKey bytes = Full.literalKey bytes n := by
  unfold Full.Node.propertyKey
  split <;> first | contradiction | rfl

private theorem literal_missing (bytes : Source) {n : Full.Node}
    (h : n.kind = .identifier ∨ n.kind = .privateIdentifier ∨ n.kind = .computedPropertyName) :
    Full.literalKey bytes n = none := by
  unfold Full.literalKey
  rcases h with h | h | h <;> rw [h]

theorem literal_spec {info : Header} (hdr : HeaderRel info n) :
    literal src info ⦃ r => Named src r (Full.literalKey (specSource src) n) ⦄ := by
  rw [literal]
  simp only [identifier_eq, hdr.tag, Std.bind_ok]
  cases word : n.kind == .identifier with
  | true =>
    rw [literal_missing _ (.inl (beq_iff_eq.mp word))]
    exact (WP.spec_ok _).mpr .none
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    apply WP.spec_bind (direct_spec src hdr)
    intro got rel
    cases rel with
    | named _ plain data =>
      rw [property_literal _ (beq_eq_false_iff_ne.mp word) plain] at data
      exact text_spec data
    | secret kind _ =>
      rw [literal_missing _ (.inr (.inl kind))]
      exact (WP.spec_ok _).mpr .none
    | number kind =>
      rw [literal_number _ kind, ← unsigned (Full.NumberKey.read _ _)]
      exact number_spec hdr false
    | expression kind =>
      rw [literal_missing _ (.inr (.inr kind))]
      exact (WP.spec_ok _).mpr .none

private theorem computed_literal (bytes : Source) {n : Full.Node}
    (h : n.kind ≠ .prefixUnaryExpression) :
    Full.computedKey bytes n = Full.literalKey bytes n := by
  obtain ⟨s, k, fields, f⟩ := n
  cases k <;> first | exact absurd rfl h | rfl

theorem computed_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n) :
    computed src x h ⦃ r => Named src r
      ((n.atRole "expression").bind (Full.computedKey (specSource src))) ⦄ := by
  rw [computed]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key v present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [prefix_eq, hdr.tag, Std.bind_ok, Option.bind_some]
    cases unary : v.kind == .prefixUnaryExpression with
    | true => exact signed_spec all present (beq_iff_eq.mp unary)
    | false =>
      rw [computed_literal _ (beq_eq_false_iff_ne.mp unary)]
      exact literal_spec hdr

private theorem numeric_key (bytes : Source) (h : n.kind = .numericLiteral) :
    n.propertyKey bytes = Full.NumberKey.read bytes n.span := by
  rw [property_literal, literal_number _ h] <;> rw [h] <;> decide

private theorem private_key (bytes : Source) (h : n.kind = .privateIdentifier) :
    n.propertyKey bytes = none := by
  rw [property_literal, literal_missing _ (.inr (.inl h))] <;> rw [h] <;> decide

private theorem computed_name (bytes : Source) (h : n.kind = .computedPropertyName) :
    n.propertyKey bytes = (n.atRole "expression").bind (Full.computedKey bytes) := by
  unfold Full.Node.propertyKey
  rw [h]

theorem property_key_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) :
    property_key src x h info ⦃ r => Named src r (n.propertyKey (specSource src)) ⦄ := by
  rw [property_key]
  apply WP.spec_bind (direct_spec src hdr)
  intro got rel
  cases rel with
  | named _ _ data => exact text_spec data
  | secret kind _ =>
    rw [private_key _ kind]
    exact (WP.spec_ok _).mpr .none
  | number kind =>
    rw [numeric_key _ kind, ← unsigned (Full.NumberKey.read _ _)]
    exact number_spec hdr false
  | expression kind =>
    rw [computed_name _ kind]
    exact computed_spec all node

theorem wrapped_spec {key : Option PropertyKey} {xs : Option (List Nat)} (h : Named src key xs)
    (secret : Bool) : wrapped secret key ⦃ r => Owned src r (xs.map fun k => (secret, k)) ⦄ := by
  cases h with
  | none => exact (WP.spec_ok _).mpr .none
  | some h => exact (WP.spec_ok _).mpr (.some ⟨rfl, h⟩)

theorem member_key_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n) :
    member_key src x h ⦃ r => Owned src r (n.memberKey (specSource src)) ⦄ := by
  rw [member_key]
  apply WP.spec_bind (roles.first_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize title : n.atRole "name" = value at found
  cases found with
  | none =>
    have missing : n.memberKey (specSource src) = none := by
      rw [Full.Node.memberKey, title]
      rfl
    rw [missing]
    exact (WP.spec_ok _).mpr .none
  | @some key m present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    dsimp only
    apply WP.spec_bind (direct_spec src hdr)
    intro got rel
    have usual (open_ : m.kind ≠ .privateIdentifier) : (do
        let o2 ← property_key src x key info
        wrapped false o2) ⦃ r => Owned src r (n.memberKey (specSource src)) ⦄ := by
      rw [Full.SourceKey.member_public _ title open_]
      apply WP.spec_bind (property_key_spec all present hdr)
      intro word valid
      exact wrapped_spec valid false
    cases rel with
    | named open_ _ _ => exact usual open_
    | secret kind data =>
      rw [Full.SourceKey.member_private _ title kind]
      apply WP.spec_bind (text_spec data)
      intro word valid
      exact wrapped_spec valid true
    | number kind => exact usual (by rw [kind]; decide)
    | expression kind => exact usual (by rw [kind]; decide)

def mix (state unit : Nat) : Nat := (state * 31 + unit) % 4294967291

def print (xs : List Nat) : Nat := xs.foldl mix 0

private theorem folded_loop_spec {bytes : Slice U8} (fuel : Nat) :
    ∀ (key : check_keys.Key) (xs : List Nat) (state : U64), key.Reads bytes xs →
      xs.length ≤ fuel → state.val < 4294967291 →
      folded_loop key bytes state ⦃ r => r.val = xs.foldl mix state.val ⦄ := by
  induction fuel with
  | zero =>
    intro key xs state reads room _
    rw [folded_loop.eq_def]
    apply WP.spec_bind (check_keys.take_spec reads)
    intro got took
    cases took with
    | done => exact (WP.spec_ok _).mpr rfl
    | more => exact absurd room (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro key xs state reads room small
    rw [folded_loop.eq_def]
    apply WP.spec_bind (check_keys.take_spec reads)
    intro got took
    cases took with
    | done => exact (WP.spec_ok _).mpr rfl
    | @more tail u next rest =>
      have m : MODULUS.val = 4294967291 := by unfold MODULUS; rfl
      have times : (state * 31#u64) ⦃ i => i.val = state.val * 31 ⦄ := by
        clear ih rest reads
        step as ⟨i, hi⟩
        exact hi
      dsimp only
      apply WP.spec_bind times
      intro i hi
      apply WP.spec_bind (Pₘ := fun r : U64 => r.val = u.val)
        ((WP.spec_ok _).mpr (core.convert.num.FromU64U32.from_val_eq u))
      intro i1 h1
      have plus : (i + i1) ⦃ r => r.val = state.val * 31 + u.val ⦄ := by
        rw [← hi, ← h1]
        clear ih rest reads
        step as ⟨r, hr⟩
        exact hr
      apply WP.spec_bind plus
      intro i2 h2
      apply WP.spec_bind (UScalar.rem_spec i2 (y := MODULUS) (by rw [m]; decide))
      intro state1 eq
      rw [h2, m] at eq
      change state1.val = mix state.val u.val at eq
      rw [List.foldl_cons, ← eq]
      exact ih next tail state1 rest (Nat.le_of_succ_le_succ room) (by
        rw [eq]
        exact Nat.mod_lt _ (by decide))

theorem fingerprint_spec {key : PropertyKey} {xs : List Nat} (h : key.Reads src xs) :
    fingerprint src key ⦃ r => r.val = print xs ⦄ := by
  cases key with
  | Text key => exact folded_loop_spec _ key xs 0#u64 h (Nat.le_refl _) (by decide)
  | Number name_ =>
    rw [← show specSource (alloc.vec.Vec.deref name_) = xs from h]
    apply WP.spec_bind (check_keys.bytes_spec _)
    intro k hk
    exact folded_loop_spec _ k _ 0#u64 hk (Nat.le_refl _) (by decide)

theorem print_small (xs : List Nat) : print xs < 4294967291 := by
  rw [print]
  have grow (ys : List Nat) :
      ∀ state, state < 4294967291 → ys.foldl mix state < 4294967291 := by
    induction ys with
    | nil => exact fun _ small => small
    | cons y ys ih => exact fun _ _ => ih _ (Nat.mod_lt _ (by decide))
  exact grow xs 0 (by decide)

theorem member_print_spec {k : MemberKey} {want : Bool × List Nat} (h : k.Reads src want) :
    member_print src k ⦃ r => r.val = print want.2 + 1 ⦄ := by
  rw [member_print]
  apply WP.spec_bind (fingerprint_spec h.key)
  intro i hi
  have small := print_small want.2
  rw [← hi] at small ⊢
  clear * - small
  step as ⟨r, hr⟩
  exact hr

end seedbed_typescript.check.property_key
