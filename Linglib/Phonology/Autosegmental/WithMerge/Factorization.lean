/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Linglib.Phonology.Autosegmental.Factorization
public import Linglib.Phonology.Autosegmental.WithMerge.Star
public import Linglib.Phonology.Autosegmental.TwoTier

/-!
# Factorization under merging concatenation

Merging concatenation has neither cancellation nor irreducible factors. A node `a` of the melody
tier with no lines satisfies `a * a = a`, and a representation whose melody ends in `a` absorbs it
on the right. What is left of cancellation is that `X * Y = X * Z` exactly when `a * Y = a * Z`. In
the terms of semigroup theory, each representation is related by Green's starred relations to an
idempotent, so the monoid is abundant.

On two tiers the slots take the place of the irreducible factors. Cutting a representation after
each slot, and giving the melody node at the cut to both parts, writes every representation that
obeys the No-Crossing Constraint and has a slot as a product of representations with one slot. When
moreover the melody is OCP-clean and has no floating node, the factor of a slot consists of the slot
and the nodes linked to it, and the factorization is unique. Such representations are the free
monoid on the pairs of a clean melody and a slot.

## Main definitions

* `AR.WithMerge.lastNode X`, `AR.WithMerge.firstNode X`: the last and the first node of the melody
  of `X`, without lines.
* `AR.NoFloating X`: every node of the upper tier of `X` is linked.
* `AR.WithMerge.associated α β`: the representations that obey the No-Crossing Constraint, are
  OCP-clean, and have no floating node, as a submonoid.

## Main results

* `AR.WithMerge.mul_left_eq_mul_left_iff`, `AR.WithMerge.mul_right_eq_mul_right_iff`: cancellation
  up to a node.
* `AR.WithMerge.not_irreducible`: a representation with a melody is not irreducible.
* `AR.WithMerge.toMerge_take_mul_toMerge_drop`: a representation is the product of two parts that
  share a node of the melody.
* `AR.WithMerge.exists_list_prod_eq`: a representation with a slot that obeys the No-Crossing
  Constraint is a product of representations with one slot.
* `AR.WithMerge.exists_forall_link_mem_Ico`: the number of nodes linked to a slot is bounded by the
  factors.
* `AR.WithMerge.collapseHom_primitive`: collapsing a melody over one slot collapses the melody.
* `AR.WithMerge.associatedEquiv`: the members of `associated α β` are the strings over the pairs of
  a clean melody and a slot.

## References

* [jardine-heinz-2015]
-/

@[expose] public section

namespace Autosegmental.AR

open Tier

namespace WithMerge

section

variable {ι : Type*} {τ : ι → Type*} {m : ι} [DecidableEq ι] [DecidableEq (τ m)]
  (X : WithMerge m τ) {Y Z : WithMerge m τ}

/-! ### Cancellation -/

/-- The last node of the melody, without lines; it is empty when the melody is. -/
def lastNode : WithMerge m τ :=
  toMerge (ofWords (Function.update (fun _ ↦ []) m ((ofMerge X).word m).getLast?.toList))

/-- The first node of the melody, without lines; it is empty when the melody is. -/
def firstNode : WithMerge m τ := star (lastNode (star X))

omit [DecidableEq (τ m)] in
@[simp] theorem word_lastNode_self :
    (ofMerge (lastNode X)).word m = ((ofMerge X).word m).getLast?.toList := by
  simp [lastNode]

omit [DecidableEq (τ m)] in
@[simp] theorem word_lastNode_of_ne {i : ι} (h : i ≠ m) : (ofMerge (lastNode X)).word i = [] := by
  simp [lastNode, h]

omit [DecidableEq (τ m)] in
@[simp] theorem not_link_lastNode (i j : ι) (p q : ℕ) : ¬ (ofMerge (lastNode X)).Link i j p q :=
  (not_link_ofWords _ i j p q : ¬ (ofWords _).Link i j p q)

omit [DecidableEq (τ m)] in
theorem firstNode_eq : firstNode X =
    toMerge (ofWords (Function.update (fun _ ↦ []) m ((ofMerge X).word m).head?.toList)) := by
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ by
    simp [firstNode, link_star]
  rcases eq_or_ne i m with rfl | hi
  · simp only [firstNode, ofMerge_star, word_star, word_lastNode_self, List.getLast?_reverse,
      word_ofWords, Function.update_self]
    cases ((ofMerge X).word i).head? <;> rfl
  · simp [firstNode, hi]

@[simp] theorem mul_lastNode : X * lastNode X = X := by
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ by simp [link_ofMerge_mul]
  rcases eq_or_ne i m with rfl | hi
  · simp
  · simp [hi]

@[simp] theorem firstNode_mul : firstNode X * X = X := by
  rw [← star_inj, star_mul, firstNode, star_star, mul_lastNode]

theorem isIdempotentElem_lastNode : IsIdempotentElem (lastNode X) := by
  have h : lastNode (lastNode X) = lastNode X := by
    unfold lastNode
    congr 3
    simp only [word_ofWords, Function.update_self]
    cases ((ofMerge X).word m).getLast? <;> rfl
  have := mul_lastNode (lastNode X)
  rwa [h] at this

variable (Y) in
/-- What the last node of `X` makes of `Y` is the part of `X * Y` from that node on. -/
theorem lastNode_mul : lastNode X * Y = toMerge ((ofMerge (X * Y)).drop fun i ↦
    if i = m then ((ofMerge X).word i).length - 1 else ((ofMerge X).word i).length) := by
  have ho (i : ι) : offset X Y i = (if i = m then ((ofMerge X).word i).length - 1
      else ((ofMerge X).word i).length) + offset (lastNode X) Y i := by
    rcases eq_or_ne i m with rfl | hi
    · simp [offset, ← List.mergeOffset_eq_add]
    · simp [offset, hi]
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · rcases eq_or_ne i m with rfl | hi
    · simp [List.drop_mergeAppend]
    · simp [hi]
  · simp only [link_drop, link_ofMerge_mul, not_link_lastNode, false_or, ho]
    refine ⟨fun ⟨p, q, hl, hr, hs⟩ ↦ .inr ⟨p, q, hl, by omega, by omega⟩, ?_⟩
    rintro (hl | ⟨p, q, hl, hr, hs⟩)
    · have h₁ := hl.lt_left
      have h₂ := hl.lt_right
      have h₃ := hl.ne
      split_ifs at h₁ h₂ with hi hj hj
      · exact absurd (hi.trans hj.symm) h₃
      all_goals omega
    · exact ⟨p, q, hl, by omega, by omega⟩

/-- A representation is cancelled on the left up to the last node of its melody. -/
theorem mul_left_eq_mul_left_iff : X * Y = X * Z ↔ lastNode X * Y = lastNode X * Z := by
  refine ⟨fun h ↦ by rw [lastNode_mul, lastNode_mul, h], fun h ↦ ?_⟩
  rw [← mul_lastNode X, mul_assoc, h, mul_assoc]

/-- A representation is cancelled on the right up to the first node of its melody. -/
theorem mul_right_eq_mul_right_iff : Y * X = Z * X ↔ Y * firstNode X = Z * firstNode X := by
  rw [← star_inj, star_mul, star_mul, mul_left_eq_mul_left_iff, ← star_inj, star_mul, star_mul,
    star_star, star_star, firstNode]

variable {X} in
/-- A representation with a melody is not irreducible, since it absorbs its last node. -/
theorem not_irreducible (h : (ofMerge X).word m ≠ []) : ¬ Irreducible X := fun hX ↦ by
  rcases hX.isUnit_or_isUnit (mul_lastNode X).symm with hu | hu
  · exact hX.not_isUnit hu
  · obtain ⟨Y, hY⟩ := hu.exists_right_inv
    have := congrArg (fun W ↦ (ofMerge W).word m) hY
    simp only [word_ofMerge_mul_self, ofMerge_one, word_one] at this
    have := List.prefix_nil.1 (this ▸ List.prefix_mergeAppend _ _)
    simp [h] at this

/-! ### Parts that share a node -/

/-- A representation is the product of two parts that share the melody node at `c m`, if each of its
lines is in one of them. -/
theorem toMerge_take_mul_toMerge_drop {X : AR τ} {c : ι → ℕ} (hm : c m < (X.word m).length)
    (h : ∀ ⦃i j p q⦄, X.Link i j p q → (p < Function.update c m (c m + 1) i ∧
      q < Function.update c m (c m + 1) j) ∨ (c i ≤ p ∧ c j ≤ q)) :
    (toMerge (X.take (Function.update c m (c m + 1))) * toMerge (X.drop c) : WithMerge m τ) =
      toMerge X := by
  have ho {i : ι} (hi : c i ≤ (X.word i).length) :
      offset (toMerge (X.take (Function.update c m (c m + 1))) : WithMerge m τ)
        (toMerge (X.drop c)) i = c i := by
    rcases eq_or_ne i m with rfl | him
    · simp [offset, List.mergeOffset_take_succ_drop hm]
    · simp [offset, him, hi]
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · rcases eq_or_ne i m with rfl | hi
    · simp [List.mergeAppend_take_succ_drop hm]
    · simp [hi]
  · simp only [link_ofMerge_mul, link_take, link_drop]
    constructor
    · rintro (hl | ⟨p, q, hl, rfl, rfl⟩)
      · exact hl.1
      · have := hl.lt_left
        have := hl.lt_right
        rwa [ho (by omega), ho (by omega)]
    · intro hl
      have := hl.lt_left
      have := hl.lt_right
      refine (h hl).imp (⟨hl, ·⟩) fun ⟨hp, hq⟩ ↦ ⟨r - c i, s - c j, ?_, ?_, ?_⟩
      · rwa [Nat.add_sub_cancel' hp, Nat.add_sub_cancel' hq]
      · rw [ho (by omega), Nat.add_sub_cancel' hp]
      · rw [ho (by omega), Nat.add_sub_cancel' hq]

end

/-! ### Factors with one slot -/

section OneSlot

variable {τ : Tier → Type*} [DecidableEq (τ upper)]

private def cutAt (k n : ℕ) : Tier → ℕ
  | upper => k
  | lower => n

private theorem update_cutAt (k n : ℕ) :
    Function.update (cutAt k n) upper (k + 1) = cutAt (k + 1) n := by
  funext i
  cases i <;> simp [cutAt]

/-- A representation with a slot that obeys the No-Crossing Constraint is a product of
representations with one slot, whose melodies are parts of its melody. -/
theorem exists_list_prod_eq {X : AR τ} (hX : X.NoCrossing) (hl : X.word lower ≠ []) :
    ∃ l : List (AR τ), (∀ P ∈ l, (P.word lower).length = 1 ∧ P.word upper <:+: X.word upper) ∧
      (l.map (toMerge : AR τ → WithMerge upper τ)).prod = toMerge X := by
  induction hn : (X.word lower).length using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  have hpos := List.length_pos_iff.2 hl
  by_cases h1 : (X.word lower).length = 1
  · exact ⟨[X], by simp [h1], by simp⟩
  have hcross := (noCrossing_iff_of_ne (i := upper) (j := lower) nofun).1 hX
  -- the rest of `X`, from the melody position `k` and the second slot on
  have key (k k' : ℕ) (hp : (toMerge (X.take (cutAt k' 1)) * toMerge (X.drop (cutAt k 1)) :
      WithMerge upper τ) = toMerge X) : ∃ l : List (AR τ),
        (∀ P ∈ l, (P.word lower).length = 1 ∧ P.word upper <:+: X.word upper) ∧
          (l.map (toMerge : AR τ → WithMerge upper τ)).prod = toMerge X := by
    have hlen : ((X.drop (cutAt k 1)).word lower).length = (X.word lower).length - 1 := by
      simp [cutAt]
    have hN : (X.drop (cutAt k 1)).NoCrossing :=
      (noCrossing_iff_of_ne (i := upper) (j := lower) nofun).2 fun p q p' q' h h' hlt ↦ by
        rw [link_drop] at h h'
        have := hcross h h' (by omega)
        omega
    obtain ⟨l, hl, hprod⟩ := ih _ (by omega) hN (List.length_pos_iff.1 (by omega)) hlen
    refine ⟨X.take (cutAt k' 1) :: l, List.forall_mem_cons.2 ⟨⟨?_, ?_⟩, fun P hP ↦ ⟨(hl P hP).1,
      (hl P hP).2.trans (List.drop_suffix _ _).isInfix⟩⟩, by
        rw [List.map_cons, List.prod_cons, hprod, hp]⟩
    · simp only [word_take, cutAt, List.length_take]
      omega
    · exact (List.take_prefix _ _).isInfix
  rcases eq_or_ne (X.word upper) [] with hu | hu
  · refine key 0 0 ?_
    rw [toMerge_mul_toMerge (by simp [hu]), take_mul_drop]
    refine fun i j p q h ↦ absurd h ?_
    cases i <;> cases j
    · exact fun h ↦ h.ne rfl
    · exact fun h ↦ by simpa [hu] using h.lt_left
    · exact fun h ↦ by simpa [hu] using h.lt_right
    · exact fun h ↦ h.ne rfl
  obtain ⟨k, hk, hk₀, hk₁⟩ : ∃ k < (X.word upper).length,
      (∀ p, X.Link upper lower p 0 → p ≤ k) ∧
        ∀ p q, X.Link upper lower p q → 1 ≤ q → k ≤ p := by
    by_cases h0 : ∃ p, X.Link upper lower p 0
    · have hb : ∀ p, X.Link upper lower p 0 → p ≤ (X.word upper).length := fun p h ↦ h.lt_left.le
      classical
      obtain ⟨p₀, hp₀⟩ := h0
      have hs := Nat.findGreatest_spec (P := fun p ↦ X.Link upper lower p 0) (hb _ hp₀) hp₀
      refine ⟨_, hs.lt_left, fun p h ↦ Nat.le_findGreatest (hb p h) h, fun p q h hq ↦ ?_⟩
      by_contra! hlt
      have := hcross h hs hlt
      omega
    · exact ⟨0, List.length_pos_iff.2 hu, fun p h ↦ absurd ⟨p, h⟩ h0, fun _ _ _ _ ↦ Nat.zero_le _⟩
  refine key k (k + 1) ?_
  have side {p q : ℕ} (h : X.Link upper lower p q) : (p < k + 1 ∧ q < 1) ∨ (k ≤ p ∧ 1 ≤ q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact .inl ⟨Nat.lt_succ_of_le (hk₀ p h), Nat.one_pos⟩
    · exact .inr ⟨hk₁ p q h hq, hq⟩
  have := toMerge_take_mul_toMerge_drop (m := upper) (X := X) (c := cutAt k 1) hk ?_
  · simpa only [cutAt, update_cutAt] using this
  · rw [show cutAt k 1 upper = k from rfl, update_cutAt]
    intro i j p q h
    cases i <;> cases j
    · exact absurd rfl h.ne
    · exact side h
    · exact (side h.symm).imp And.symm And.symm
    · exact absurd rfl h.ne

/-- In a product of representations with one slot, the nodes linked to a slot lie within a stretch
of the melody no longer than the longest melody of a factor. -/
theorem exists_forall_link_mem_Ico {l : List (AR τ)} {k : ℕ}
    (h : ∀ P ∈ l, (P.word lower).length = 1 ∧ (P.word upper).length ≤ k) (q : ℕ) :
    ∃ a, ∀ p, (ofMerge (l.map (toMerge : AR τ → WithMerge upper τ)).prod).Link upper lower p q →
      p ∈ Set.Ico a (a + k) := by
  induction l generalizing q with
  | nil => exact ⟨0, fun p h ↦ by simp at h⟩
  | cons P l ih =>
    obtain ⟨⟨h₁, h₂⟩, hl⟩ := List.forall_mem_cons.1 h
    obtain ⟨a, ha⟩ := ih hl (q - 1)
    have ho (Y : WithMerge upper τ) : offset (toMerge P) Y lower = 1 := by simp [offset, h₁]
    simp only [List.map_cons, List.prod_cons, link_ofMerge_mul, ho, Set.mem_Ico]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨0, fun p hp ↦ ⟨Nat.zero_le _, ?_⟩⟩
      rcases hp with hp | ⟨_, _, -, -, h⟩
      · have := hp.lt_left
        change p < (P.word upper).length at this
        omega
      · omega
    · refine ⟨offset (toMerge P) (l.map (toMerge : AR τ → WithMerge upper τ)).prod upper + a,
        fun p hp ↦ ?_⟩
      rcases hp with hp | ⟨p, q, hp, rfl, rfl⟩
      · have := hp.lt_right
        change q < (P.word lower).length at this
        omega
      · have := ha p (by simpa using hp)
        simp only [Set.mem_Ico] at this
        omega

end OneSlot

/-! ### Representations without floating nodes -/

section NoFloating

variable {τ : Tier → Type*}

/-- Every node of the upper tier is linked. -/
def _root_.Autosegmental.AR.NoFloating (X : AR τ) : Prop :=
  ∀ p < (X.word upper).length, ∃ q, X.Link upper lower p q

variable [DecidableEq (τ upper)]

private theorem offset_le (X Y : WithMerge upper τ) :
    offset X Y upper ≤ ((ofMerge X).word upper).length := by
  simp only [offset, ↓reduceIte, List.mergeOffset]
  split_ifs <;> omega

variable (τ) in
/-- The representations without floating nodes, as a submonoid under merging concatenation. -/
def noFloating : Submonoid (WithMerge upper τ) where
  carrier := {X | (ofMerge X).NoFloating}
  one_mem' p hp := by simp at hp
  mul_mem' {X Y} hX hY p hp := by
    by_cases h : p < ((ofMerge X).word upper).length
    · exact (hX p h).imp fun q hq ↦ link_ofMerge_mul.2 (.inl hq)
    · have := offset_le X Y
      rw [length_word_ofMerge_mul] at hp
      obtain ⟨q, hq⟩ := hY (p - offset X Y upper) (by omega)
      exact ⟨_, link_ofMerge_mul.2 (.inr ⟨_, _, hq, by omega, rfl⟩)⟩

@[simp] theorem mem_noFloating {X : WithMerge upper τ} :
    X ∈ noFloating τ ↔ (ofMerge X).NoFloating := .rfl

private theorem lastNode_mul_eq_or (X Y : WithMerge upper τ) : lastNode X * Y = Y ∨
      ¬ (ofMerge (lastNode X * Y)).NoFloating ∧
        lastNode X * Y = toMerge (ofMerge (lastNode X) * ofMerge Y) := by
  by_cases h : ((ofMerge X).word upper).getLast? = ((ofMerge Y).word upper).head?
  · left
    conv_rhs => rw [← firstNode_mul Y]
    rw [firstNode_eq, ← h, lastNode]
  rcases ha : ((ofMerge X).word upper).getLast? with _ | a
  · left
    convert one_mul Y using 2
    refine ofMerge_injective <| AR.eq_one_iff.2 fun i ↦ ?_
    cases i <;> simp [lastNode, ha]
  right
  have he : lastNode X * Y = toMerge (ofMerge (lastNode X) * ofMerge Y) := by
    refine toMerge_mul_toMerge ?_
    change ∀ a ∈ ((ofMerge (lastNode X)).word upper).getLast?, _
    rw [word_lastNode_self, ha]
    rintro _ ⟨⟩ hb
    exact h (ha.trans hb.symm)
  refine ⟨fun hf ↦ ?_, he⟩
  obtain ⟨q, hq⟩ := hf 0 (by rw [he]; simp [ha])
  rw [he] at hq
  rcases (link_mul ..).1 hq with hq | ⟨h₀, -⟩
  · exact not_link_lastNode _ _ _ _ _ hq
  · simp [ha] at h₀

end NoFloating

section Associated

universe u
variable {α β : Type u} [DecidableEq α]

variable (α β) in
/-- The representations on two tiers that obey the No-Crossing Constraint, are OCP-clean, and have
no floating node. -/
def associated : Submonoid (WithMerge upper (TwoTier α β)) :=
  noCrossing _ _ ⊓ clean _ _ ⊓ noFloating _

theorem mem_associated {X : WithMerge upper (TwoTier α β)} : X ∈ associated α β ↔
    ((ofMerge X).NoCrossing ∧ (ofMerge X).IsCleanAt upper) ∧ (ofMerge X).NoFloating := .rfl

theorem toMerge_primitive_mem_associated {as : List α} (h : OCP.IsClean as) (b : β) :
    toMerge (primitive as b) ∈ associated α β :=
  ⟨⟨noCrossing_primitive as b, h⟩, fun _ hp ↦ ⟨0, link_primitive.2 ⟨hp, rfl⟩⟩⟩

private theorem link_primitive_mul {as : List α} {b : β} {X : WithMerge upper (TwoTier α β)}
    {p : ℕ} : (ofMerge (toMerge (primitive as b) * X)).Link upper lower p 0 ↔ p < as.length := by
  rw [link_ofMerge_mul]
  refine (or_iff_left ?_).trans (link_primitive.trans (and_iff_left rfl))
  rintro ⟨p, q, -, -, h⟩
  simp [offset] at h

private theorem primitive_mul_inj {as as' : List α} {b b' : β}
    {X X' : WithMerge upper (TwoTier α β)} (hX : (ofMerge X).NoFloating)
    (hX' : (ofMerge X').NoFloating)
    (h : toMerge (primitive as b) * X = toMerge (primitive as' b') * X') :
    as = as' ∧ b = b' ∧ X = X' := by
  have hlen : as.length = as'.length := eq_of_forall_lt_iff fun p ↦ by
    rw [← link_primitive_mul (b := b) (X := X), h, link_primitive_mul]
  have hu := congrArg (fun W ↦ (ofMerge W).word upper) h
  have hl := congrArg (fun W ↦ (ofMerge W).word lower) h
  simp only [word_ofMerge_mul_self, word_ofMerge_mul_of_ne (show lower ≠ upper by decide)] at hu hl
  obtain rfl : as = as' := (List.prefix_of_prefix_length_le (List.prefix_mergeAppend as _)
    (hu ▸ List.prefix_mergeAppend as' _) hlen.le).eq_of_length hlen
  obtain rfl : b = b' := (List.cons.inj hl).1
  refine ⟨rfl, rfl, ?_⟩
  rw [mul_left_eq_mul_left_iff] at h
  rcases lastNode_mul_eq_or (toMerge (primitive as b)) X with h₁ | ⟨h₁, h₂⟩ <;>
    rcases lastNode_mul_eq_or (toMerge (primitive as b)) X' with h₃ | ⟨h₃, h₄⟩
  · rw [← h₁, h, h₃]
  · exact absurd (by rwa [← h, h₁]) h₃
  · exact absurd (by rwa [h, h₃]) h₁
  · rw [h₂, h₄] at h
    exact ofMerge_injective (mul_left_cancel (congrArg ofMerge h))

variable (α β) in
/-- The merging concatenation of a string of clean melodies, each on its slot. -/
def ofContours : FreeMonoid ({as : List α // OCP.IsClean as} × β) →* associated α β :=
  FreeMonoid.lift fun x ↦ ⟨_, toMerge_primitive_mem_associated x.1.2 x.2⟩

theorem ofContours_injective : Function.Injective (ofContours α β) := by
  intro l l' h
  induction l using FreeMonoid.inductionOn' generalizing l' with
  | one =>
    induction l' using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul x l' =>
      have := congrArg (fun W ↦ (ofMerge W.1).word lower) h
      simp [ofContours] at this
  | of_mul x l ih =>
    induction l' using FreeMonoid.inductionOn' with
    | one =>
      have := congrArg (fun W ↦ (ofMerge W.1).word lower) h
      simp [ofContours] at this
    | of_mul x' l' =>
      rw [map_mul, map_mul] at h
      obtain ⟨h₁, h₂, h₃⟩ := primitive_mul_inj (ofContours α β l).2.2 (ofContours α β l').2.2
        (congrArg Subtype.val h)
      rw [ih (Subtype.ext h₃), show x = x' from Prod.ext (Subtype.ext h₁) h₂]

theorem ofContours_surjective : Function.Surjective (ofContours α β) := by
  suffices ∀ X : AR (TwoTier α β), toMerge X ∈ associated α β →
      ∃ l, (ofContours α β l).1 = toMerge X from
    fun X ↦ (this (ofMerge X.1) X.2).imp fun _ ↦ Subtype.ext
  intro X
  induction hn : (X.word lower).length using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  rintro ⟨⟨hN, hC⟩, hF⟩
  change X.NoCrossing at hN
  change X.IsCleanAt upper at hC
  change X.NoFloating at hF
  have hcross := (noCrossing_iff_of_ne (i := upper) (j := lower) nofun).1 hN
  rcases hw : X.word lower with _ | ⟨b, v⟩
  · refine ⟨1, congrArg toMerge (AR.eq_one_iff.2 fun i ↦ ?_).symm⟩
    cases i
    · by_contra hu
      obtain ⟨q, hq⟩ := hF 0 (List.length_pos_iff.2 hu)
      simpa [hw] using hq.lt_right
    · exact hw
  -- the nodes linked to the first slot are the first `k`
  obtain ⟨k, hk⟩ : ∃ k, ∀ p, X.Link upper lower p 0 ↔ p < k := by
    have hex : ∃ p, ¬ X.Link upper lower p 0 := ⟨_, fun h ↦ h.lt_left.false⟩
    refine ⟨Nat.find hex, fun p ↦ ⟨fun h ↦ ?_, fun h ↦ not_not.1 (Nat.find_min hex h)⟩⟩
    by_contra! hle
    have hne := Nat.find_spec hex
    have hlt : Nat.find hex < p := hle.lt_of_ne fun he ↦ hne (he ▸ h)
    obtain ⟨q, hq⟩ := hF _ (hlt.trans h.lt_left)
    obtain rfl : q = 0 := Nat.le_zero.1 (hcross hq h hlt)
    exact hne hq
  have hkl : k ≤ (X.word upper).length := by
    by_contra! h
    exact ((hk _).2 h).lt_left.false
  have hhead : X.take (cutAt k 1) = primitive ((X.word upper).take k) b := by
    refine ext_of_upper_lower rfl (by simp [cutAt, hw]) fun p q ↦ ?_
    rw [link_take, link_primitive, List.length_take, min_eq_left hkl]
    constructor
    · rintro ⟨-, hp, hq⟩
      exact ⟨hp, Nat.lt_one_iff.1 hq⟩
    · rintro ⟨hp, rfl⟩
      exact ⟨(hk p).2 hp, hp, Nat.one_pos⟩
  have key (c : ℕ) (hc : ∀ p, c ≤ p → p < (X.word upper).length →
      ∃ q, 1 ≤ q ∧ X.Link upper lower p q)
      (hp : (toMerge (X.take (cutAt k 1)) * toMerge (X.drop (cutAt c 1)) :
        WithMerge upper (TwoTier α β)) = toMerge X) : ∃ l, (ofContours α β l).1 = toMerge X := by
    obtain ⟨l, hl⟩ := ih _ (by rw [← hn]; simp [cutAt, hw]) (X.drop (cutAt c 1)) rfl
      ⟨⟨(noCrossing_iff_of_ne (i := upper) (j := lower) nofun).2 fun p q p' q' h h' hlt ↦ by
          rw [ofMerge_toMerge, link_drop] at h h'
          have := hcross h h' (by omega)
          omega,
        List.IsChain.drop hC c⟩, fun p hp ↦ by
          simp only [word_drop, List.length_drop] at hp
          obtain ⟨q, hq, hl⟩ := hc (c + p) (by omega) (by simp only [cutAt] at hp; omega)
          exact ⟨q - 1, link_drop.2 (by
            change X.Link upper lower (c + p) (1 + (q - 1))
            rwa [Nat.add_sub_cancel' hq])⟩⟩
    refine ⟨.of (⟨(X.word upper).take k, List.IsChain.take hC k⟩, b) * l, ?_⟩
    rw [map_mul, Submonoid.coe_mul, hl, ← hp, hhead]
    rfl
  have hge {p : ℕ} (hkp : k ≤ p) (hpl : p < (X.word upper).length) :
      ∃ q, 1 ≤ q ∧ X.Link upper lower p q := by
    obtain ⟨q, hq⟩ := hF p hpl
    refine ⟨q, Nat.one_le_iff_ne_zero.2 ?_, hq⟩
    rintro rfl
    exact hkp.not_gt ((hk p).1 hq)
  by_cases hs : ∃ q, 0 < k ∧ 1 ≤ q ∧ X.Link upper lower (k - 1) q
  · obtain ⟨q₀, hk0, hq₀, hl₀⟩ := hs
    refine key (k - 1) (fun p hp hpl ↦ ?_) ?_
    · rcases hp.eq_or_lt with rfl | hp
      exacts [⟨q₀, hq₀, hl₀⟩, hge (by omega) hpl]
    have side {p q : ℕ} (h : X.Link upper lower p q) : (p < k ∧ q < 1) ∨ (k - 1 ≤ p ∧ 1 ≤ q) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact .inl ⟨(hk p).1 h, Nat.one_pos⟩
      · refine .inr ⟨?_, hq⟩
        by_contra! hlt
        have := hcross h ((hk (k - 1)).2 (by omega)) hlt
        omega
    have hu : Function.update (cutAt (k - 1) 1) upper (k - 1 + 1) = cutAt k 1 := by
      rw [update_cutAt, Nat.sub_add_cancel hk0]
    have := toMerge_take_mul_toMerge_drop (m := upper) (X := X) (c := cutAt (k - 1) 1)
      (by change k - 1 < _; omega) ?_
    · rwa [show cutAt (k - 1) 1 upper = k - 1 from rfl, hu] at this
    · rw [show cutAt (k - 1) 1 upper = k - 1 from rfl, hu]
      intro i j p q h
      cases i <;> cases j
      · exact absurd rfl h.ne
      · exact side h
      · exact (side h.symm).imp And.symm And.symm
      · exact absurd rfl h.ne
  · refine key k (fun p ↦ hge) ?_
    have side {p q : ℕ} (h : X.Link upper lower p q) : p < k ↔ q < 1 := by
      refine ⟨fun hp ↦ ?_, fun hq ↦ (hk p).1 (by rwa [Nat.lt_one_iff.1 hq] at h)⟩
      by_contra! hq
      refine hs ⟨q, by omega, hq, ?_⟩
      rcases (show p ≤ k - 1 by omega).eq_or_lt with rfl | hlt
      · exact h
      · have := hcross h ((hk (k - 1)).2 (by omega)) hlt
        omega
    rw [toMerge_mul_toMerge, take_mul_drop]
    · intro i j p q h
      cases i <;> cases j
      · exact absurd rfl h.ne
      · exact side h
      · exact (side h.symm).symm
      · exact absurd rfl h.ne
    · have := (List.isChain_append.1 ((List.take_append_drop k (X.word upper)).symm ▸ hC :
        OCP.IsClean ((X.word upper).take k ++ (X.word upper).drop k))).2.2
      exact fun a ha hb ↦ this a ha a hb rfl

/-- Collapsing a melody over one slot collapses the melody. -/
theorem collapseHom_primitive (as : List α) (b : β) :
    collapseHom upper (primitive as b) = toMerge (primitive (as.destutter (· ≠ ·)) b) := by
  refine ofMerge_injective <| ext_of_upper_lower (word_collapse_self _ _)
    (word_collapse_of_ne _ _ nofun) fun p q ↦ ?_
  simp only [ofMerge_collapseHom, link_collapse_upper_lower, link_primitive, word_primitive_upper]
  constructor
  · rintro ⟨k, ⟨hk, rfl⟩, rfl⟩
    exact ⟨List.runIdx_lt_length_destutter _ hk, rfl⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.exists_runIdx_eq hp
    exact ⟨k, ⟨hk, rfl⟩, rfl⟩

variable (α β) in
/-- The representations that obey the No-Crossing Constraint, are OCP-clean, and have no floating
node are the strings over the pairs of a clean melody and a slot. -/
noncomputable def associatedEquiv :
    FreeMonoid ({as : List α // OCP.IsClean as} × β) ≃* associated α β :=
  .ofBijective (ofContours α β) ⟨ofContours_injective, ofContours_surjective⟩

end Associated

end WithMerge

end Autosegmental.AR
