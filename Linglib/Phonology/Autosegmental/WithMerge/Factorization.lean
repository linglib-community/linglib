/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Linglib.Phonology.Autosegmental.PaddleWheel
public import Linglib.Phonology.Autosegmental.WithMerge.Star

/-!
# Factorization under merging concatenation

Merging concatenation has neither cancellation nor irreducible factors. A node `a` of a merging tier
with no lines satisfies `a * a = a`, and a representation whose melody ends in `a` absorbs it on the
right. What is left of cancellation is that `X * Y = X * Z` exactly when `L * Y = L * Z`, where `L`
consists of the last node of `X` on each merging tier and the lines between these nodes. In the
terms of semigroup theory, each representation is related by Green's starred relations to an
idempotent, so the monoid is abundant.

On a paddle wheel whose melodies all merge, the slots take the place of the irreducible factors.
Cutting a representation after each slot, and giving the melody nodes at the cut to both parts,
writes every paddle wheel that obeys the No-Crossing Constraint and has a slot as a product of
paddle wheels with one slot. When moreover the melodies are OCP-clean and have no floating node, the
factor of a slot consists of the slot and the nodes linked to it, and the factorization is unique.
Such representations are the free monoid on the slots with a clean melody on each of the other
tiers, however many these are.

## Main definitions

* `AR.WithMerge.lastNodes X`, `AR.WithMerge.firstNodes X`: the last and the first nodes of `X` on
  the merging tiers.
* `AR.WithMerge.associated M t`: the paddle wheels that obey the No-Crossing Constraint, are
  OCP-clean, and have no floating node, as a submonoid.
* `AR.WithMerge.Contours M t`: a label for one slot and a clean melody on each merging tier.

## Main results

* `AR.WithMerge.mul_left_eq_mul_left_iff`, `AR.WithMerge.mul_right_eq_mul_right_iff`: cancellation
  up to the nodes at the seam.
* `AR.WithMerge.not_irreducible`: a representation with a melody is not irreducible.
* `AR.WithMerge.exists_list_prod_eq`: a paddle wheel with a slot that obeys the No-Crossing
  Constraint is a product of paddle wheels with one slot.
* `AR.WithMerge.exists_forall_link_mem_Ico`: the number of nodes linked to a slot is bounded by the
  factors.
* `AR.WithMerge.associatedEquiv`: the members of `associated M t` are the strings over
  `Contours M t`.
* `AR.WithMerge.ofMelodies_injective`: on two tiers, distinct strings of clean melodies, each on its
  slot, have distinct realizations.

## Implementation notes

That every tier but `t` merges is the hypothesis `∀ i, i ∈ M ↔ i ≠ t` and not the choice
`M = {t}ᶜ`, so that on two tiers `M` can be written `{upper}`.

## References

* [jardine-heinz-2015]
-/

@[expose] public section

namespace Autosegmental.AR

open Tier

namespace WithMerge

section

variable {ι : Type*} {τ : ι → Type*} {M : Set ι} [DecidablePred (· ∈ M)] [∀ i, DecidableEq (τ i)]
  (X : WithMerge M τ) {Y Z : WithMerge M τ}

/-! ### Cancellation -/

omit [∀ i, DecidableEq (τ i)] in
/-- The last node on each merging tier, with the lines between these nodes. -/
def lastNodes : WithMerge M τ := toMerge <| (ofMerge X).drop fun i ↦
  if i ∈ M then ((ofMerge X).word i).length - 1 else ((ofMerge X).word i).length

omit [∀ i, DecidableEq (τ i)] in
/-- The first node on each merging tier, with the lines between these nodes. -/
def firstNodes : WithMerge M τ := star (lastNodes (star X))

theorem word_lastNodes_of_mem {i : ι} (h : i ∈ M) :
    (ofMerge (lastNodes X)).word i = ((ofMerge X).word i).getLast?.toList := by
  simp [lastNodes, h, List.drop_length_sub_one_eq_toList]

omit [∀ i, DecidableEq (τ i)] in
theorem word_lastNodes_of_notMem {i : ι} (h : i ∉ M) : (ofMerge (lastNodes X)).word i = [] := by
  simp [lastNodes, h]

@[simp] theorem mul_lastNodes : X * lastNodes X = X := by
  have ho (i : ι) : offset X (lastNodes X) i =
      if i ∈ M then ((ofMerge X).word i).length - 1 else ((ofMerge X).word i).length := by
    by_cases hi : i ∈ M
    · simp only [hi, offset_of_mem, word_lastNodes_of_mem, List.mergeOffset, ↓reduceIte]
      cases ((ofMerge X).word i).getLast? <;> simp
    · simp [hi]
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M
    · simp [hi, word_lastNodes_of_mem]
    · simp [hi, word_lastNodes_of_notMem]
  · rw [link_ofMerge_mul, ho, ho]
    refine or_iff_left_of_imp ?_
    rintro ⟨p, q, h, rfl, rfl⟩
    exact link_drop.1 h

@[simp] theorem firstNodes_mul : firstNodes X * X = X := by
  rw [← star_inj, star_mul, firstNodes, star_star, mul_lastNodes]

variable {X} in
/-- At most one node on each merging tier, and none elsewhere, is absorbed by itself. -/
theorem isIdempotentElem_of_length_le_one (h : ∀ i ∈ M, ((ofMerge X).word i).length ≤ 1)
    (h' : ∀ i ∉ M, (ofMerge X).word i = []) : IsIdempotentElem X := by
  have hX : lastNodes X = X := by
    have h0 : (fun i ↦ if i ∈ M then ((ofMerge X).word i).length - 1
        else ((ofMerge X).word i).length) = fun _ ↦ 0 := funext fun i ↦ by
      split_ifs with hi
      · have := h i hi
        omega
      · simp [h' i hi]
    refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j p q ↦ ?_ <;>
      simp [lastNodes, h0]
  have := mul_lastNodes X
  rwa [hX] at this

theorem isIdempotentElem_lastNodes : IsIdempotentElem (lastNodes X) :=
  isIdempotentElem_of_length_le_one (fun i hi ↦ by
    rw [word_lastNodes_of_mem X hi]
    cases ((ofMerge X).word i).getLast? <;> simp) fun i hi ↦ word_lastNodes_of_notMem X hi

variable (Y) in
/-- What the last nodes of `X` make of `Y` is the part of `X * Y` from those nodes on. -/
theorem lastNodes_mul : lastNodes X * Y = toMerge ((ofMerge (X * Y)).drop fun i ↦
    if i ∈ M then ((ofMerge X).word i).length - 1 else ((ofMerge X).word i).length) := by
  have ho (i : ι) : offset X Y i = (if i ∈ M then ((ofMerge X).word i).length - 1
      else ((ofMerge X).word i).length) + offset (lastNodes X) Y i := by
    by_cases hi : i ∈ M
    · simp [hi, word_lastNodes_of_mem, ← List.mergeOffset_eq_add]
    · simp [hi, word_lastNodes_of_notMem]
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M
    · simp [hi, word_lastNodes_of_mem, List.drop_mergeAppend]
    · simp [hi, word_lastNodes_of_notMem]
  · simp only [link_drop, link_ofMerge_mul, ho]
    refine or_congr (by simp [lastNodes]) ⟨?_, ?_⟩
    · exact fun ⟨p, q, hl, hr, hs⟩ ↦ ⟨p, q, hl, by omega, by omega⟩
    · exact fun ⟨p, q, hl, hr, hs⟩ ↦ ⟨p, q, hl, by omega, by omega⟩

/-- A representation is cancelled on the left up to its last nodes. -/
theorem mul_left_eq_mul_left_iff : X * Y = X * Z ↔ lastNodes X * Y = lastNodes X * Z := by
  refine ⟨fun h ↦ by rw [lastNodes_mul, lastNodes_mul, h], fun h ↦ ?_⟩
  rw [← mul_lastNodes X, mul_assoc, h, mul_assoc]

/-- A representation is cancelled on the right up to its first nodes. -/
theorem mul_right_eq_mul_right_iff : Y * X = Z * X ↔ Y * firstNodes X = Z * firstNodes X := by
  rw [← star_inj, star_mul, star_mul, mul_left_eq_mul_left_iff, ← star_inj, star_mul, star_mul,
    star_star, star_star, firstNodes]

variable {X} in
/-- A representation with a melody is not irreducible, since it absorbs its last node. -/
theorem not_irreducible {m : ι} (hm : m ∈ M) (h : (ofMerge X).word m ≠ []) : ¬ Irreducible X :=
  fun hX ↦ by
    rcases hX.isUnit_or_isUnit (mul_lastNodes X).symm with hu | hu
    · exact hX.not_isUnit hu
    · obtain ⟨Y, hY⟩ := hu.exists_right_inv
      have := congrArg (fun W ↦ (ofMerge W).word m) hY
      simp only [word_ofMerge_mul_of_mem hm, ofMerge_one, word_one, word_lastNodes_of_mem X hm]
        at this
      have := List.prefix_nil.1 (this ▸ List.prefix_mergeAppend _ _)
      simp [h] at this

/-! ### Cutting into two parts -/

/-- A representation is the product of the part before `c'` and the part from `c` on, if on each
tier the parts share the node at the cut, or do not share it and have no equal nodes there to merge,
and each line is in one of the parts. -/
theorem toMerge_take_mul_toMerge_drop {X : AR τ} {c c' : ι → ℕ}
    (hc : ∀ i, (i ∈ M ∧ c' i = c i + 1 ∧ c i < (X.word i).length) ∨ (c' i = c i ∧
      (i ∈ M → ∀ a ∈ ((X.word i).take (c i)).getLast?, a ∉ ((X.word i).drop (c i)).head?)))
    (h : ∀ ⦃i j p q⦄, X.Link i j p q → (p < c' i ∧ q < c' j) ∨ (c i ≤ p ∧ c j ≤ q)) :
    (toMerge (X.take c') * toMerge (X.drop c) : WithMerge M τ) = toMerge X := by
  have ho {i : ι} (hi : c i ≤ (X.word i).length) :
      offset (toMerge (X.take c') : WithMerge M τ) (toMerge (X.drop c)) i = c i := by
    rcases hc i with ⟨hm, hc, hlt⟩ | ⟨hc, hne⟩
    · simp [hm, hc, List.mergeOffset_take_succ_drop hlt]
    · by_cases hm : i ∈ M
      · simp [hm, hc, List.mergeOffset_of_forall (hne hm), hi]
      · simp [hm, hc, hi]
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · rcases hc i with ⟨hm, hc, hlt⟩ | ⟨hc, hne⟩
    · simp [hm, hc, List.mergeAppend_take_succ_drop hlt]
    · by_cases hm : i ∈ M
      · simp [hm, hc, List.mergeAppend_of_forall (hne hm)]
      · simp [hm, hc]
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

/-! ### Factors with one slot -/

variable {t : ι}

/-- A paddle wheel with a slot that obeys the No-Crossing Constraint is a product of paddle wheels
with one slot, whose melodies are parts of its melodies. -/
theorem exists_list_prod_eq (hM : ∀ i, i ∈ M ↔ i ≠ t) {X : AR τ} (hX : X.NoCrossing)
    (hw : X.IsPaddleWheel t) (hl : X.word t ≠ []) :
    ∃ l : List (AR τ), (∀ P ∈ l, ((P.word t).length = 1 ∧ P.IsPaddleWheel t) ∧
        ∀ i ≠ t, P.word i <:+: X.word i) ∧
      (l.map (toMerge : AR τ → WithMerge M τ)).prod = toMerge X := by
  classical
  induction hn : (X.word t).length using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  have hpos := List.length_pos_iff.2 hl
  by_cases h1 : (X.word t).length = 1
  · exact ⟨[X], by simp [h1, hw], by simp⟩
  -- on each melody, a node that divides those linked to the first slot from the rest
  have hk (i : ι) : ∃ k, X.word i ≠ [] → k < (X.word i).length ∧
      (∀ p, X.Link i t p 0 → p ≤ k) ∧ ∀ p q, X.Link i t p q → 1 ≤ q → k ≤ p := by
    by_cases hu : X.word i = []
    · exact ⟨0, fun h ↦ absurd hu h⟩
    by_cases h0 : ∃ p, X.Link i t p 0
    · obtain ⟨p₀, hp₀⟩ := h0
      have hb : ∀ p, X.Link i t p 0 → p ≤ (X.word i).length := fun p h ↦ h.lt_left.le
      have hs := Nat.findGreatest_spec (P := fun p ↦ X.Link i t p 0) (hb _ hp₀) hp₀
      refine ⟨_, fun _ ↦ ⟨hs.lt_left, fun p h ↦ Nat.le_findGreatest (hb p h) h, fun p q h hq ↦ ?_⟩⟩
      by_contra! hlt
      have := isChain_lines_iff.1 (hX i t) h hs hlt
      omega
    · exact ⟨0, fun _ ↦ ⟨List.length_pos_iff.2 hu, fun p h ↦ absurd ⟨p, h⟩ h0,
        fun _ _ _ _ ↦ Nat.zero_le _⟩⟩
  choose k hk using hk
  let c (i : ι) : ℕ := if i = t then 1 else if X.word i = [] then 0 else k i
  let c' (i : ι) : ℕ := if i = t then 1 else if X.word i = [] then 0 else k i + 1
  have hlen : ((X.drop c).word t).length = (X.word t).length - 1 := by simp [c]
  obtain ⟨l, hl', hprod⟩ := ih _ (by omega) hX.drop hw.drop (List.length_pos_iff.1 (by omega)) hlen
  refine ⟨X.take c' :: l, List.forall_mem_cons.2 ⟨⟨⟨?_, hw.take⟩, fun i _ ↦
    (List.take_prefix _ _).isInfix⟩, fun P hP ↦ ⟨(hl' P hP).1, fun i hi ↦ ((hl' P hP).2 i hi).trans
      (List.drop_suffix _ _).isInfix⟩⟩, ?_⟩
  · simp only [word_take, c', List.length_take, ↓reduceIte]
    omega
  rw [List.map_cons, List.prod_cons, hprod]
  refine toMerge_take_mul_toMerge_drop (fun i ↦ ?_) ?_
  · by_cases hi : i = t
    · exact .inr ⟨by simp [c, c', hi], fun h ↦ absurd hi ((hM i).1 h)⟩
    by_cases hu : X.word i = []
    · exact .inr ⟨by simp [c, c', hi, hu], by simp [hu]⟩
    · exact .inl ⟨(hM i).2 hi, by simp [c, c', hi, hu], by simpa [c, hi, hu] using (hk i hu).1⟩
  · refine hw.forall_link (P := fun i j p q ↦ (p < c' i ∧ q < c' j) ∨ (c i ≤ p ∧ c j ≤ q))
      (fun _ _ _ _ h ↦ h.imp And.symm And.symm) fun i p q h ↦ ?_
    have hi := h.ne
    have hu : X.word i ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h.lt_left)
    obtain ⟨-, h₀, h₁⟩ := hk i hu
    simp only [c, c', hi, hu, ↓reduceIte]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact .inl ⟨Nat.lt_succ_of_le (h₀ p h), Nat.one_pos⟩
    · exact .inr ⟨h₁ p q h hq, hq⟩

/-- In a product of representations with one slot, the nodes of a tier linked to a slot lie within a
stretch no longer than the longest word of a factor on that tier. -/
theorem exists_forall_link_mem_Ico (ht : t ∉ M) {i : ι} {l : List (AR τ)} {k : ℕ}
    (h : ∀ P ∈ l, (P.word t).length = 1 ∧ (P.word i).length ≤ k) (q : ℕ) :
    ∃ a, ∀ p, (ofMerge (l.map (toMerge : AR τ → WithMerge M τ)).prod).Link i t p q →
      p ∈ Set.Ico a (a + k) := by
  induction l generalizing q with
  | nil => exact ⟨0, fun p h ↦ by simp at h⟩
  | cons P l ih =>
    obtain ⟨⟨h₁, h₂⟩, hl⟩ := List.forall_mem_cons.1 h
    obtain ⟨a, ha⟩ := ih hl (q - 1)
    have ho (Y : WithMerge M τ) : offset (toMerge P) Y t = 1 := by simp [ht, h₁]
    simp only [List.map_cons, List.prod_cons, link_ofMerge_mul, ho, Set.mem_Ico]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨0, fun p hp ↦ ⟨Nat.zero_le _, ?_⟩⟩
      rcases hp with hp | ⟨_, _, -, -, h⟩
      · have := hp.lt_left
        change p < (P.word i).length at this
        omega
      · omega
    · refine ⟨offset (toMerge P) (l.map (toMerge : AR τ → WithMerge M τ)).prod i + a,
        fun p hp ↦ ?_⟩
      rcases hp with hp | ⟨p, q, hp, rfl, rfl⟩
      · have := hp.lt_right
        change q < (P.word t).length at this
        omega
      · have := ha p (by simpa using hp)
        simp only [Set.mem_Ico] at this
        omega

/-! ### Representations without floating nodes -/

private theorem offset_le (X Y : WithMerge M τ) (i : ι) :
    offset X Y i ≤ ((ofMerge X).word i).length := by
  unfold offset List.mergeOffset
  split_ifs <;> omega

private theorem le_offset_add_one (X Y : WithMerge M τ) (i : ι) :
    ((ofMerge X).word i).length ≤ offset X Y i + 1 := by
  unfold offset List.mergeOffset
  split_ifs <;> omega

variable (τ M t) in
/-- The representations without floating nodes, as a submonoid under merging concatenation. -/
def noFloating : Submonoid (WithMerge M τ) where
  carrier := {X | (ofMerge X).NoFloating t}
  one_mem' i _ p hp := by simp at hp
  mul_mem' {X Y} hX hY i hi p hp := by
    by_cases h : p < ((ofMerge X).word i).length
    · exact (hX i hi p h).imp fun q hq ↦ link_ofMerge_mul.2 (.inl hq)
    · have := offset_le X Y i
      rw [length_word_ofMerge_mul] at hp
      obtain ⟨q, hq⟩ := hY i hi (p - offset X Y i) (by omega)
      exact ⟨_, link_ofMerge_mul.2 (.inr ⟨_, _, hq, by omega, rfl⟩)⟩

@[simp] theorem mem_noFloating {X : WithMerge M τ} :
    X ∈ noFloating τ M t ↔ (ofMerge X).NoFloating t := .rfl

variable (τ M t) in
/-- The paddle wheels, as a submonoid under merging concatenation. -/
def paddleWheel : Submonoid (WithMerge M τ) where
  carrier := {X | (ofMerge X).IsPaddleWheel t}
  one_mem' i j p q h := by simp at h
  mul_mem' hX hY i j p q h := by
    rcases link_ofMerge_mul.1 h with h | ⟨_, _, h, -, -⟩
    exacts [hX h, hY h]

@[simp] theorem mem_paddleWheel {X : WithMerge M τ} :
    X ∈ paddleWheel τ M t ↔ (ofMerge X).IsPaddleWheel t := .rfl

variable (τ M t) in
/-- The paddle wheels that obey the No-Crossing Constraint, are OCP-clean, and have no floating
node. -/
def associated : Submonoid (WithMerge M τ) :=
  noCrossing τ M ⊓ clean τ M ⊓ paddleWheel τ M t ⊓ noFloating τ M t

theorem mem_associated {X : WithMerge M τ} : X ∈ associated τ M t ↔
    (((ofMerge X).NoCrossing ∧ ∀ m ∈ M, (ofMerge X).IsCleanAt m) ∧ (ofMerge X).IsPaddleWheel t) ∧
      (ofMerge X).NoFloating t := .rfl

omit [DecidablePred (· ∈ M)] [∀ i, DecidableEq (τ i)] in
variable (τ M t) in
/-- A label for one slot and a clean word on each merging tier. -/
def Contours : Type _ :=
  {as : ∀ i, List (τ i) // (as t).length = 1 ∧ ∀ m ∈ M, OCP.IsClean (as m)}

variable [DecidableEq ι]

theorem toMerge_linkAll_mem_associated (x : Contours τ M t) :
    toMerge (linkAll t x.1) ∈ associated τ M t :=
  ⟨⟨⟨(isPaddleWheel_linkAll t x.1).noCrossing x.2.1.le, x.2.2⟩, isPaddleWheel_linkAll t x.1⟩,
    noFloating_linkAll (List.ne_nil_of_length_pos (by rw [x.2.1]; exact Nat.one_pos))⟩

section Injective

variable {as : ∀ i, List (τ i)} {X : WithMerge M τ}

private theorem offset_linkAll (ht : t ∉ M) (h1 : (as t).length = 1) :
    offset (toMerge (linkAll t as)) X t = 1 := by simp [ht, h1]

private theorem link_linkAll_mul (ht : t ∉ M) (h1 : (as t).length = 1) {i : ι} (hi : i ≠ t)
    {p : ℕ} : (ofMerge (toMerge (linkAll t as) * X)).Link i t p 0 ↔ p < (as i).length := by
  rw [link_ofMerge_mul, offset_linkAll ht h1, ofMerge_toMerge, link_linkAll]
  refine ⟨?_, fun h ↦ .inl ⟨hi, h, by omega, .inr rfl⟩⟩
  rintro (h | ⟨_, _, -, -, h⟩)
  · exact h.2.1
  · omega

private theorem drop_linkAll_mul (ht : t ∉ M) (h1 : (as t).length = 1) :
    (ofMerge (toMerge (linkAll t as) * X)).drop (offset (toMerge (linkAll t as)) X) =
      ofMerge X := by
  refine AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M <;> simp [hi, List.drop_mergeOffset_mergeAppend]
  · rw [link_drop, link_ofMerge_mul]
    constructor
    · rintro (h | ⟨p, q, h, hp, hq⟩)
      · obtain ⟨-, h₂, h₃, rfl | rfl⟩ := link_linkAll.1 h
        · rw [offset_linkAll ht h1] at h₂
          omega
        · rw [offset_linkAll ht h1] at h₃
          omega
      · obtain rfl : p = r := by omega
        obtain rfl : q = s := by omega
        exact h
    · exact fun h ↦ .inr ⟨_, _, h, rfl, rfl⟩

/-- The last node of a tier of the first factor is merged when it is linked to a later slot. -/
private theorem offset_lt_iff (ht : t ∉ M) (h1 : (as t).length = 1)
    (hX : (ofMerge X).NoFloating t) {i : ι} (hi : i ≠ t) (h0 : 0 < (as i).length) :
    offset (toMerge (linkAll t as)) X i < (as i).length ↔
      ∃ q, 1 ≤ q ∧ (ofMerge (toMerge (linkAll t as) * X)).Link i t ((as i).length - 1) q := by
  constructor
  · intro h
    have hle := le_offset_add_one (toMerge (linkAll t as)) X i
    rw [ofMerge_toMerge, word_linkAll] at hle
    have hpos : 0 < ((ofMerge X).word i).length := by
      by_contra! hn
      have hn := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
      have hne : (as i).getLast? ≠ none := by
        simpa using List.length_pos_iff.1 h0
      by_cases hm : i ∈ M <;> simp [hm, hn, List.mergeOffset, hne] at h
    obtain ⟨q, hq⟩ := hX i hi 0 hpos
    exact ⟨1 + q, by omega, link_ofMerge_mul.2 (.inr ⟨0, q, hq, by omega, by
      rw [offset_linkAll ht h1]⟩)⟩
  · rintro ⟨q, hq, h⟩
    rcases link_ofMerge_mul.1 h with h | ⟨p, _, -, hp, -⟩
    · have := (link_linkAll.1 h).2.2.1
      omega
    · omega

private theorem linkAll_mul_inj (ht : t ∉ M) {as' : ∀ i, List (τ i)} {X' : WithMerge M τ}
    (h1 : (as t).length = 1) (h1' : (as' t).length = 1) (hX : (ofMerge X).NoFloating t)
    (hX' : (ofMerge X').NoFloating t)
    (h : toMerge (linkAll t as) * X = toMerge (linkAll t as') * X') : as = as' ∧ X = X' := by
  have hlen (i : ι) : (as i).length = (as' i).length := by
    by_cases hi : i = t
    · rw [hi, h1, h1']
    · exact eq_of_forall_lt_iff fun p ↦ by
        rw [← link_linkAll_mul (X := X) ht h1 hi, h, link_linkAll_mul ht h1' hi]
  have hpre (as : ∀ i, List (τ i)) (X : WithMerge M τ) (i : ι) :
      as i <+: (ofMerge (toMerge (linkAll t as) * X)).word i := by
    by_cases hi : i ∈ M
    · simpa [hi] using List.prefix_mergeAppend _ _
    · simp [hi]
  obtain rfl : as = as' := funext fun i ↦ (List.prefix_of_prefix_length_le (hpre as X i)
    (h ▸ hpre as' X' i) (hlen i).le).eq_of_length (hlen i)
  refine ⟨rfl, ofMerge_injective ?_⟩
  have ho : offset (toMerge (linkAll t as)) X = offset (toMerge (linkAll t as)) X' :=
    funext fun i ↦ by
      by_cases hi : i = t
      · rw [hi, offset_linkAll ht h1, offset_linkAll ht h1]
      have hle := offset_le (toMerge (linkAll t as)) X i
      have hle' := offset_le (toMerge (linkAll t as)) X' i
      have hge := le_offset_add_one (toMerge (linkAll t as)) X i
      have hge' := le_offset_add_one (toMerge (linkAll t as)) X' i
      rw [ofMerge_toMerge, word_linkAll] at hle hle' hge hge'
      rcases Nat.eq_zero_or_pos (as i).length with h0 | h0
      · omega
      have := (offset_lt_iff ht h1 hX hi h0).trans (h ▸ (offset_lt_iff ht h1 hX' hi h0).symm)
      omega
  rw [← drop_linkAll_mul (X := X) ht h1, h, ho, drop_linkAll_mul ht h1]

end Injective

variable (τ M t) in
/-- The merging concatenation of a string of slots, each linked to clean melodies. -/
def ofContours : FreeMonoid (Contours τ M t) →* associated τ M t :=
  FreeMonoid.lift fun x ↦ ⟨_, toMerge_linkAll_mem_associated x⟩

@[simp] theorem coe_ofContours_of (x : Contours τ M t) :
    (ofContours τ M t (.of x) : WithMerge M τ) = toMerge (linkAll t x.1) := rfl

theorem ofContours_injective (ht : t ∉ M) : Function.Injective (ofContours τ M t) := by
  have hne (x : Contours τ M t) (l : FreeMonoid (Contours τ M t)) :
      ofContours τ M t (.of x * l) ≠ 1 := fun h ↦ by
    have := congrArg (fun W ↦ ((ofMerge W.1).word t).length) h
    simp [ht, x.2.1] at this
  intro l l' h
  induction l using FreeMonoid.inductionOn' generalizing l' with
  | one =>
    induction l' using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul x l' => exact absurd (h.symm.trans (map_one _)) (hne x l')
  | of_mul x l ih =>
    induction l' using FreeMonoid.inductionOn' with
    | one => exact absurd (h.trans (map_one _)) (hne x l)
    | of_mul x' l' =>
      rw [map_mul, map_mul] at h
      obtain ⟨h₁, h₂⟩ := linkAll_mul_inj ht x.2.1 x'.2.1 (ofContours τ M t l).2.2
        (ofContours τ M t l').2.2 (congrArg Subtype.val h)
      rw [ih (Subtype.ext h₂), show x = x' from Subtype.ext h₁]

omit [∀ i, DecidableEq (τ i)] [DecidableEq ι] in
private theorem exists_forall_link_zero_iff {X : AR τ} (hX : X.NoCrossing) (hF : X.NoFloating t)
    {i : ι} (hi : i ≠ t) : ∃ k, ∀ p, X.Link i t p 0 ↔ p < k := by
  classical
  have hex : ∃ p, ¬ X.Link i t p 0 := ⟨_, fun h ↦ h.lt_left.false⟩
  refine ⟨Nat.find hex, fun p ↦ ⟨fun h ↦ ?_, fun h ↦ not_not.1 (Nat.find_min hex h)⟩⟩
  by_contra! hle
  have hne := Nat.find_spec hex
  have hlt : Nat.find hex < p := hle.lt_of_ne fun he ↦ hne (he ▸ h)
  obtain ⟨q, hq⟩ := hF i hi _ (hlt.trans h.lt_left)
  obtain rfl : q = 0 := Nat.le_zero.1 (isChain_lines_iff.1 (hX i t) hq h hlt)
  exact hne hq

theorem ofContours_surjective (hM : ∀ i, i ∈ M ↔ i ≠ t) :
    Function.Surjective (ofContours τ M t) := by
  classical
  suffices ∀ X : AR τ, toMerge X ∈ associated τ M t → ∃ l, (ofContours τ M t l).1 = toMerge X from
    fun X ↦ (this (ofMerge X.1) X.2).imp fun _ ↦ Subtype.ext
  intro X
  induction hn : (X.word t).length using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  rintro ⟨⟨⟨hN, hC⟩, hW⟩, hF⟩
  change X.NoCrossing at hN
  change ∀ m ∈ M, X.IsCleanAt m at hC
  change X.IsPaddleWheel t at hW
  change X.NoFloating t at hF
  rcases Nat.eq_zero_or_pos (X.word t).length with h0 | h0
  · refine ⟨1, congrArg toMerge (AR.eq_one_iff.2 fun i ↦ ?_).symm⟩
    by_cases hi : i = t
    · exact hi ▸ List.length_eq_zero_iff.1 h0
    · by_contra hu
      obtain ⟨q, hq⟩ := hF i hi 0 (List.length_pos_iff.2 hu)
      have := hq.lt_right
      omega
  -- the nodes linked to the first slot are the first `k i` of each tier `i`
  choose! k hk using fun i (hi : i ≠ t) ↦ exists_forall_link_zero_iff hN hF hi
  have hkl {i : ι} (hi : i ≠ t) : k i ≤ (X.word i).length := by
    by_contra! h
    exact ((hk i hi _).2 h).lt_left.false
  -- the last of them is shared when it is also linked to a later slot
  let S (i : ι) : Prop := 0 < k i ∧ ∃ q, 1 ≤ q ∧ X.Link i t (k i - 1) q
  let c (i : ι) : ℕ := if i = t then 1 else if S i then k i - 1 else k i
  let c' (i : ι) : ℕ := if i = t then 1 else k i
  have hct : c t = 1 := by simp [c]
  have hct' : c' t = 1 := by simp [c']
  have hhead : X.take c' = linkAll t fun i ↦ (X.word i).take (c' i) := by
    refine AR.ext rfl fun i j p q ↦ ?_
    rw [link_take, link_linkAll]
    simp only [List.length_take]
    constructor
    · rintro ⟨h, hp, hq⟩
      have := h.lt_left
      have := h.lt_right
      exact ⟨h.ne, by omega, by omega, hW h⟩
    · rintro ⟨hij, hp, hq, rfl | rfl⟩
      · obtain rfl : p = 0 := by omega
        have hj : q < k j := by simpa [c', hij.symm] using (lt_min_iff.1 hq).1
        exact ⟨((hk j hij.symm q).2 hj).symm, by omega, by omega⟩
      · obtain rfl : q = 0 := by omega
        have hi : p < k i := by simpa [c', hij] using (lt_min_iff.1 hp).1
        exact ⟨(hk i hij p).2 hi, by omega, by omega⟩
  have hprod : (toMerge (X.take c') * toMerge (X.drop c) : WithMerge M τ) = toMerge X := by
    refine toMerge_take_mul_toMerge_drop (fun i ↦ ?_) ?_
    · by_cases hi : i = t
      · exact .inr ⟨by simp [c, c', hi], fun h ↦ absurd hi ((hM i).1 h)⟩
      have := hkl hi
      by_cases hs : S i
      · have := hs.1
        refine .inl ⟨(hM i).2 hi, ?_, ?_⟩ <;> simp only [c, c', hi, hs, ↓reduceIte] <;> omega
      · refine .inr ⟨by simp [c, c', hi, hs], fun hm a ha hb ↦ ?_⟩
        have hclean := hC i hm
        rw [IsCleanAt, ← List.take_append_drop (c i) (X.word i)] at hclean
        exact (List.isChain_append.1 hclean).2.2 a ha a hb rfl
    · refine hW.forall_link (P := fun i j p q ↦ (p < c' i ∧ q < c' j) ∨ (c i ≤ p ∧ c j ≤ q))
        (fun _ _ _ _ h ↦ h.imp And.symm And.symm) fun i p q h ↦ ?_
      have hi := h.ne
      rw [hct, hct']
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact .inl ⟨by simpa [c', hi] using (hk i hi p).1 h, Nat.one_pos⟩
      refine .inr ⟨?_, hq⟩
      have hcross : k i - 1 ≤ p := by
        by_contra! hlt
        have := isChain_lines_iff.1 (hN i t) h ((hk i hi (k i - 1)).2 (by omega)) hlt
        omega
      simp only [c, hi, ↓reduceIte]
      split_ifs with hs
      · exact hcross
      · by_contra! hlt
        exact hs ⟨by omega, q, hq, by rwa [show k i - 1 = p by omega]⟩
  have hlen' : ((X.drop c).word t).length = (X.word t).length - 1 := by simp [hct]
  have hF' : (X.drop c).NoFloating t := fun i hi p hp ↦ by
    simp only [word_drop, List.length_drop] at hp
    have hlt : c i + p < (X.word i).length := by omega
    suffices ∃ q, 1 ≤ q ∧ X.Link i t (c i + p) q by
      obtain ⟨q, hq, h⟩ := this
      exact ⟨q - 1, link_drop.2 (by rwa [hct, Nat.add_sub_cancel' hq])⟩
    obtain ⟨q, hq⟩ := hF i hi _ hlt
    rcases Nat.eq_zero_or_pos q with rfl | hq₀
    · have hlt := (hk i hi _).1 hq
      by_cases hs : S i
      · obtain ⟨h₀, q, hq, h⟩ := hs
        have hs : S i := ⟨h₀, q, hq, h⟩
        simp only [c, hi, hs, ↓reduceIte] at hlt ⊢
        exact ⟨q, hq, by rwa [show k i - 1 + p = k i - 1 by omega]⟩
      · simp only [c, hi, hs, ↓reduceIte] at hlt
        omega
    · exact ⟨q, hq₀, hq⟩
  obtain ⟨l, hl⟩ := ih _ (by omega) (X.drop c) hlen'
    ⟨⟨⟨hN.drop, fun m hm ↦ List.IsChain.drop (hC m hm) _⟩, hW.drop⟩, hF'⟩
  refine ⟨.of ⟨fun i ↦ (X.word i).take (c' i), by simp only [hct', List.length_take]; omega,
    fun m hm ↦ List.IsChain.take (hC m hm) _⟩ * l, ?_⟩
  rw [map_mul, Submonoid.coe_mul, hl, coe_ofContours_of, ← hprod, hhead]

variable (τ) in
/-- If all tiers but `t` merge, the paddle wheels that obey the No-Crossing Constraint, are
OCP-clean, and have no floating node are the strings over the slots with clean melodies. -/
noncomputable def associatedEquiv (hM : ∀ i, i ∈ M ↔ i ≠ t) :
    FreeMonoid (Contours τ M t) ≃* associated τ M t :=
  .ofBijective (ofContours τ M t)
    ⟨ofContours_injective fun h ↦ (hM t).1 h rfl, ofContours_surjective hM⟩

end

/-! ### Two tiers -/

section TwoTier

universe u
variable {α β : Type u} [DecidableEq α]

omit [DecidableEq α] in
variable (α β) in
/-- On two tiers, a slot with a clean melody is a pair of a melody and a slot. -/
def contoursEquiv :
    {as : List α // OCP.IsClean as} × β ≃ Contours (TwoTier α β) {upper} lower where
  toFun x := ⟨fun | upper => x.1.1 | lower => [x.2], rfl, by rintro _ rfl; exact x.1.2⟩
  invFun x := (⟨x.1 upper, x.2.2 _ rfl⟩, (x.1 lower).head (List.ne_nil_of_length_pos (by
    rw [x.2.1]; exact Nat.one_pos)))
  left_inv _ := rfl
  right_inv x := Subtype.ext <| funext fun
    | upper => rfl
    | lower => by
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 x.2.1
      simp [hb]

/-- Collapsing a melody over one slot collapses the melody. -/
theorem collapseHom_primitive [DecidableEq β] (as : List α) (b : β) :
    collapseHom {upper} (primitive as b) = toMerge (primitive (as.destutter (· ≠ ·)) b) := by
  refine ofMerge_injective <| ext_of_upper_lower (word_collapse_of_mem _ rfl)
    (word_collapse_of_notMem _ nofun) fun p q ↦ ?_
  simp only [ofMerge_collapseHom, link_collapse_upper_lower, link_primitive, word_primitive_upper]
  constructor
  · rintro ⟨k, ⟨hk, rfl⟩, rfl⟩
    exact ⟨List.runIdx_lt_length_destutter _ hk, rfl⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.exists_runIdx_eq hp
    exact ⟨k, ⟨hk, rfl⟩, rfl⟩

variable [DecidableEq β]

variable (α β) in
/-- The merging concatenation of a string of clean melodies, each on its slot. -/
def ofMelodies : FreeMonoid ({as : List α // OCP.IsClean as} × β) →*
    associated (TwoTier α β) {upper} lower :=
  (ofContours _ _ _).comp (FreeMonoid.map (contoursEquiv α β))

@[simp] theorem coe_ofMelodies_of (x : {as : List α // OCP.IsClean as} × β) :
    (ofMelodies α β (.of x) : WithMerge {upper} (TwoTier α β)) =
      toMerge (primitive x.1.1 x.2) :=
  congrArg toMerge (primitive_eq_linkAll x.1.1 x.2).symm

theorem ofMelodies_injective : Function.Injective (ofMelodies α β) :=
  (ofContours_injective (by simp)).comp fun v w h ↦ FreeMonoid.toListEquiv.injective <|
    List.map_injective_iff.2 (contoursEquiv α β).injective (congrArg FreeMonoid.toList h)

end TwoTier

end WithMerge

end Autosegmental.AR
