module

public import Linglib.Data.Examples.CoppockBrochhagen2013
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.English.NumeralModifiers
public import Linglib.Semantics.Focus.Particles
public import Linglib.Semantics.Questions.Hamblin.Degree
public import Linglib.Semantics.Questions.Hamblin.Unrestricted

/-!
# Coppock and Brochhagen (2013): Raising and resolving issues with scalar modifiers

The superlative modifiers *at least* and *at most* range over the answers to the question under
discussion, ranked by strength: *at least `i`* is `Focus.atLeast`, what *only `i`* presupposes,
and *at most `i`* is `Focus.atMost`, what it asserts. For the question of how many under a measure
`μ`, the two-sided answers are the fibres `μ ⁻¹' {i}` and the one-sided answers are
`μ ⁻¹' Ici i`. On either reading the number `μ w` is the strongest answer true at `w`, so
*at least `a`* is `μ ⁻¹' Ici a` and *at most `a`* is `μ ⁻¹' Iic a`, and the one-sided answers are
*at least* of the two-sided ones.

In unrestricted inquisitive semantics the modifiers raise the possibilities `inqAtLeast` and
`inqAtMost`. Over two-sided answers *at least `a`* is inquisitive and not attentive, and over
one-sided answers it is attentive and not inquisitive. On either reading *at least `a`* satisfies
the Maxim of Interactive Sincerity just in case the speaker's information leaves open two numbers
from `a` up, so a speaker who knows the number violates it, while the comparative *more than* raises
one possibility with the same union. Exhaustified against the question of how many,
`Question.degreeHamblin μ`, the one-sided numeral becomes two-sided, and the possibilities of *at
least `a`* keep the one-sided answer as their union. In the model of who snores, exhaustifying *Ann
snores* against the question excludes that Bill snores, and exhaustifying the possibilities of *at
least Ann snores* does not.

## Implementation notes

* The question of a measure `μ` has its answers indexed by number, and the scale ranks the
  indices. The paper's assumption of one world for each number is surjectivity of `μ`; the truth
  conditions hold without it, and only the results that need two distinct answers assume it.
* The choice-function entries are modelled by the sets of possibilities they denote, which is what
  applying them pointwise yields.
* Exhaustification against the question is `Exhaustification.exh` applied to each possibility,
  whose printed form is `Exhaustification.exh_eq_sdiff`.

## TODO

The interaction with modals is not formalized: the authoritative and speaker-insecurity readings
of *at least* under deontic modals and the missing readings of *at most* under *may*, which the
paper derives with Hackl's *-many*.

## References

* [E. Coppock and T. Brochhagen, *Raising and resolving issues with scalar modifiers*
  (2013)][coppock-brochhagen-2013]
* [E. Coppock and D. Beaver, *Principles of the exclusive muddle* (2014)][coppock-beaver-2014]
* [I. Ciardelli, J. Groenendijk, and F. Roelofsen, *Attention! 'Might' in Inquisitive Semantics*
  (2009)][ciardelli-groenendijk-roelofsen-2009]
-/

@[expose] public section

namespace CoppockBrochhagen2013

open Focus Inquisitive Exhaustification Set Function
open Inquisitive.Unrestricted

/-! ### The possibilities the modifiers raise -/

section Possibilities

variable {ι W : Type*}

section Defs

variable (S : ι → ι → Prop) (C : Set ι) (P : ι → Set W) (i : ι)

/-- *At least `i`* raises the content of every alternative in `C` at least as strong as `i` on
the scale `S` ([coppock-brochhagen-2013], (52)). -/
def inqAtLeast : Set (Set W) := P '' {j ∈ C | S j i}

/-- *At most `i`* raises the content of every alternative in `C` at most as strong as `i`, cut
down to the worlds where no stronger alternative is true ([coppock-brochhagen-2013], (60)). -/
def inqAtMost : Set (Set W) := (· ∩ Focus.atMost S C P i) '' (P '' {j ∈ C | S i j})

end Defs

variable {S : ι → ι → Prop} {C : Set ι} {P : ι → Set W} {i : ι} {k : Set W}

/-! ### Informative content -/

/-- The informative content of inquisitive *at least* is the classical *at least*. -/
theorem sUnion_inqAtLeast : ⋃₀ inqAtLeast S C P i = Focus.atLeast S C P i := by
  ext w
  simp only [inqAtLeast, sUnion_image, mem_iUnion, mem_ofPred_eq, exists_prop, Focus.mem_atLeast]
  exact ⟨fun ⟨j, ⟨hj, hs⟩, hw⟩ ↦ ⟨j, hj, hw, hs⟩, fun ⟨j, hj, hw, hs⟩ ↦ ⟨j, ⟨hj, hs⟩, hw⟩⟩

/-- The informative content of inquisitive *at most* is the classical *at most* within the union
of the alternatives. -/
theorem sUnion_inqAtMost : ⋃₀ inqAtMost S C P i = Focus.atMost S C P i ∩ ⋃ j ∈ C, P j := by
  ext w
  simp only [inqAtMost, image_image, sUnion_image, mem_iUnion, mem_ofPred_eq, mem_inter_iff,
    exists_prop]
  constructor
  · rintro ⟨j, ⟨hj, _⟩, hw, hmax⟩
    exact ⟨hmax, j, hj, hw⟩
  · rintro ⟨hmax, j, hj, hw⟩
    exact ⟨j, ⟨hj, hmax j hj hw⟩, hw, hmax⟩

/-- On pairwise disjoint alternatives, *at most `i`* raises the alternatives at most as strong as
`i` unchanged. -/
theorem inqAtMost_of_pairwiseDisjoint (h : C.PairwiseDisjoint P) :
    inqAtMost S C P i = P '' {j ∈ C | S i j} := by
  rw [inqAtMost, image_image]
  refine image_congr fun j ⟨hj, hij⟩ ↦ inter_eq_left.2 fun w hw j' hj' hw' ↦ ?_
  rwa [h.elim_set hj' hj w hw' hw]

/-- When no alternative includes another, *at least* is not attentive. -/
theorem not_isAttentive_inqAtLeast (h : IsAntichain (· ⊆ ·) (range P)) :
    ¬ IsAttentive (inqAtLeast S C P i) :=
  not_isAttentive_iff.2 (h.subset (image_subset_range _ _))

/-! ### Ordered alternatives -/

section Preorder

variable [Preorder ι] {a b : ι}

theorem inqAtLeast_ge_univ (a : ι) : inqAtLeast (· ≥ ·) univ P a = P '' Ici a := by
  rw [inqAtLeast]; congr 1; ext; simp

theorem inqAtMost_ge_univ (a : ι) :
    inqAtMost (· ≥ ·) univ P a = (· ∩ Focus.atMost (· ≥ ·) univ P a) '' (P '' Iic a) := by
  rw [inqAtMost]; congr 2; ext; simp

/-- *At least `a`* is attentive when a stronger alternative strictly entails `a`. -/
theorem isAttentive_inqAtLeast_ge (hab : a ≤ b) (h : P b ⊂ P a) :
    IsAttentive (inqAtLeast (· ≥ ·) univ P a) := by
  rw [inqAtLeast_ge_univ]
  exact isAttentive_of_ssubset (mem_image_of_mem _ hab) (mem_image_of_mem _ self_mem_Ici) h

end Preorder

/-! ### Ignorance -/

/-- A speaker who knows that no alternative stronger than `i` is true restricts *at least `i`* to
at most one possibility. -/
theorem subsingleton_restrict_inqAtLeast [Std.Antisymm S] (hk : k ⊆ Focus.atMost S C P i) :
    (restrict (inqAtLeast S C P i) k).Subsingleton := by
  have key : ∀ p ∈ inqAtLeast S C P i, (k ∩ p).Nonempty → p = P i := by
    rintro _ ⟨j, ⟨hj, hji⟩, rfl⟩ ⟨w, hwk, hwj⟩
    rw [antisymm hji (hk hwk j hj hwj)]
  exact subsingleton_restrict_iff.2 fun p hp q hq hkp hkq ↦ by rw [key p hp hkp, key q hq hkq]

/-- A speaker who knows *only `i`* cannot sincerely say *at least `i`* when that raises several
possibilities. -/
theorem not_interactiveSincerity_of_only [Std.Antisymm S]
    (hk : ∀ w ∈ k, Focus.only S C P i w = .true) (hi : (inqAtLeast S C P i).Nontrivial) :
    ¬ InteractiveSincerity (inqAtLeast S C P i) k :=
  not_interactiveSincerity hi
    (subsingleton_restrict_inqAtLeast fun w hw ↦ (Focus.only_eq_true_iff.1 (hk w hw)).2)

/-- If a value `μ w` settles which alternatives are true at `w` and is the strongest of them, then
*at least `a`* keeps several possibilities within an information set just in case the set leaves
open two values from `a` up. -/
theorem nontrivial_restrict_inqAtLeast_ge [PartialOrder ι] {μ : W → ι} {a : ι}
    (h : ∀ w, IsGreatest {j ∈ C | w ∈ P j} (μ w)) (hP : ∀ j, (· ∈ P j).FactorsThrough μ) :
    (restrict (inqAtLeast (· ≥ ·) C P a) k).Nontrivial ↔ (μ '' k ∩ Ici a).Nontrivial := by
  rw [nontrivial_restrict_iff]
  constructor
  · rintro ⟨_, ⟨i, ⟨hi, hai⟩, rfl⟩, _, ⟨j, ⟨hj, haj⟩, rfl⟩, ⟨w, hwk, hw⟩, ⟨v, hvk, hv⟩, hne⟩
    by_contra hs
    have key {i j u v} (hi : i ∈ C) (hai : a ≤ i) (hu : u ∈ k ∩ P i) (hj : j ∈ C) (haj : a ≤ j)
        (hv : v ∈ k ∩ P j) : u ∈ k ∩ P j :=
      ⟨hu.1, (hP j (not_nontrivial_iff.1 hs
        ⟨mem_image_of_mem μ hu.1, hai.trans ((h u).2 ⟨hi, hu.2⟩)⟩
        ⟨mem_image_of_mem μ hv.1, haj.trans ((h v).2 ⟨hj, hv.2⟩)⟩)).mpr hv.2⟩
    exact hne (Subset.antisymm (fun _ hu ↦ key hi hai hu hj haj ⟨hvk, hv⟩)
      fun _ hu ↦ key hj haj hu hi hai ⟨hwk, hw⟩)
  · rintro ⟨_, ⟨⟨w, hwk, rfl⟩, hw⟩, _, ⟨⟨v, hvk, rfl⟩, hv⟩, hne⟩
    refine ⟨_, ⟨_, ⟨(h w).1.1, hw⟩, rfl⟩, _, ⟨_, ⟨(h v).1.1, hv⟩, rfl⟩, ⟨w, hwk, (h w).1.2⟩,
      ⟨v, hvk, (h v).1.2⟩, fun he ↦ hne (le_antisymm ?_ ?_)⟩
    · exact (h v).2 ⟨(h w).1.1, (he.symm.subset ⟨hvk, (h v).1.2⟩).2⟩
    · exact (h w).2 ⟨(h v).1.1, (he.subset ⟨hwk, (h w).1.2⟩).2⟩

/-! ### Exhaustification -/

/-- On a scale of entailment, exhaustifying each possibility that *at least `i`* raises against the
alternatives leaves their union equal to the content of `i`, when each world of that content has a
strongest true alternative. -/
theorem sUnion_exh_inqAtLeast (hi : i ∈ C) (hS : ∀ j ∈ C, S j i ↔ P j ⊆ P i)
    (h : ∀ w ∈ P i, ∃ q, IsLeast {q ∈ P '' C | w ∈ q} q) :
    ⋃₀ (exh (P '' C) '' inqAtLeast S C P i) = P i := by
  refine Subset.antisymm (sUnion_subset ?_) fun w hw ↦ ?_
  · rintro _ ⟨_, ⟨j, ⟨hj, hji⟩, rfl⟩, rfl⟩
    exact (exh_subset _ _).trans ((hS j hj).1 hji)
  · obtain ⟨_, hq⟩ := h w hw
    obtain ⟨j, hj, rfl⟩ := hq.1.1
    exact ⟨_, ⟨P j, ⟨j, ⟨hj, (hS j hj).2 (hq.2 ⟨mem_image_of_mem P hi, hw⟩)⟩, rfl⟩, rfl⟩,
      (mem_exh_iff_isLeast_of_mem hq.1.1).2 hq⟩

end Possibilities

/-! ### Truth conditions (§2.6) -/

section Measure

variable {W α : Type*} [LinearOrder α] {μ : W → α}

/-- The two-sided answers to the question of how many, by the measure `μ`. -/
abbrev twoSided (μ : W → α) (i : α) : Set W := μ ⁻¹' {i}

/-- The one-sided answers to the question of how many, by the measure `μ`. -/
abbrev oneSided (μ : W → α) (i : α) : Set W := μ ⁻¹' Ici i

omit [LinearOrder α] in
theorem twoSided_injective (hμ : Surjective μ) : Injective (twoSided μ) :=
  hμ.preimage_injective.comp singleton_injective

omit [LinearOrder α] in
theorem isAntichain_range_twoSided (hμ : Surjective μ) :
    IsAntichain (· ⊆ ·) (range (twoSided μ)) := by
  rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hne hle
  obtain ⟨w, rfl⟩ := hμ c
  exact hne (congrArg _ (show μ w = d from hle (rfl : μ w ∈ ({μ w} : Set α))))

theorem antitone_oneSided : Antitone (oneSided μ) :=
  fun _ _ h ↦ preimage_mono (Ici_subset_Ici.2 h)

theorem oneSided_injective (hμ : Surjective μ) : Injective (oneSided μ) :=
  hμ.preimage_injective.comp Ici_injective

theorem strictAnti_oneSided (hμ : Surjective μ) : StrictAnti (oneSided μ) :=
  antitone_oneSided.strictAnti_of_injective (oneSided_injective hμ)

/-- On either reading of the numeral, the number is the strongest true answer to the question of
how many. -/
theorem isGreatest_twoSided (w : W) : IsGreatest {i ∈ univ | w ∈ twoSided μ i} (μ w) := by
  simp [IsGreatest, upperBounds]

theorem isGreatest_oneSided (w : W) : IsGreatest {i ∈ univ | w ∈ oneSided μ i} (μ w) := by
  simp [IsGreatest, upperBounds]

-- (30)
theorem atLeast_twoSided : atLeast (· ≥ ·) univ (twoSided μ) = oneSided μ :=
  funext (atLeast_ge_of_isGreatest isGreatest_twoSided)

-- (30), one-sided
theorem atLeast_oneSided : atLeast (· ≥ ·) univ (oneSided μ) = oneSided μ :=
  funext (atLeast_ge_of_isGreatest isGreatest_oneSided)

-- (31)
theorem atMost_twoSided (a : α) : atMost (· ≥ ·) univ (twoSided μ) a = μ ⁻¹' Iic a :=
  atMost_ge_of_isGreatest isGreatest_twoSided a

-- (31), one-sided
theorem atMost_oneSided (a : α) : atMost (· ≥ ·) univ (oneSided μ) a = μ ⁻¹' Iic a :=
  atMost_ge_of_isGreatest isGreatest_oneSided a

-- (59)
theorem twoSided_ssubset_atLeast (hμ : Surjective μ) {a b : α} (hab : a < b) :
    twoSided μ a ⊂ atLeast (· ≥ ·) univ (twoSided μ) a := by
  rw [atLeast_twoSided]
  obtain ⟨w, rfl⟩ := hμ b
  exact ⟨preimage_mono (singleton_subset_iff.2 le_rfl), fun h ↦ hab.ne' (h (hab.le : μ w ∈ Ici a))⟩

end Measure

section Fragment

open scoped Denotes

variable {W : Type*} {μ : W → ℕ}

-- On the question of how many, each modifier is the language file's reading of the numeral it
-- modifies, pulled back along the count.
theorem atLeast_fragment (n : ℕ) :
    ∀ m ∈ ⟦English.NumeralModifiers.atLeast⟧,
      atLeast (· ≥ ·) univ (twoSided μ) n = μ ⁻¹' m {n} := by
  rintro m (rfl : m = _)
  rw [atLeast_twoSided, Comparison.modifier_singleton, Comparison.interval_ge]

theorem atMost_fragment (n : ℕ) :
    ∀ m ∈ ⟦English.NumeralModifiers.atMost⟧,
      atMost (· ≥ ·) univ (twoSided μ) n = μ ⁻¹' m {n} := by
  rintro m (rfl : m = _)
  rw [atMost_twoSided, Comparison.modifier_singleton, Comparison.interval_le]

end Fragment

/-! ### The inquisitive entries (§3.3) -/

section Inquisitive

variable {W α : Type*} [LinearOrder α] {μ : W → α} {a b : α}

-- (53)
theorem range_choice_apply {T : Set (Set W)} (hT : T.Nonempty) :
    range (fun f : {f : Set (Set W) → Set W // ∀ U : Set (Set W), U.Nonempty → f U ∈ U} ↦
      f.val T) = T := by
  classical
  ext p
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ f.property T hT, fun hp ↦ ?_⟩
  refine ⟨⟨fun U ↦ if p ∈ U then p else if hU : U.Nonempty then hU.some else ∅, fun U hU ↦ ?_⟩, ?_⟩
  · by_cases h : p ∈ U
    · simp [h]
    · simpa [h, hU] using hU.some_mem
  · simp [hp]

-- (58)
theorem isAttentive_atLeast_oneSided (hμ : Surjective μ) (hab : a < b) :
    IsAttentive (inqAtLeast (· ≥ ·) univ (oneSided μ) a) :=
  isAttentive_inqAtLeast_ge hab.le (strictAnti_oneSided hμ hab)

-- (58): over one-sided answers the possibilities are nested, so *at least* is not inquisitive.
theorem not_isInquisitive_atLeast_oneSided (a : α) :
    ¬ IsInquisitive (inqAtLeast (· ≥ ·) univ (oneSided μ) a) := by
  rw [inqAtLeast_ge_univ]
  refine not_isInquisitive_of_isChain ?_
  rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ -
  exact (le_total i j).symm.imp (fun h ↦ antitone_oneSided h) fun h ↦ antitone_oneSided h

-- (59b)
theorem not_isAttentive_atLeast_twoSided (hμ : Surjective μ) (a : α) :
    ¬ IsAttentive (inqAtLeast (· ≥ ·) univ (twoSided μ) a) :=
  not_isAttentive_inqAtLeast (isAntichain_range_twoSided hμ)

-- (59b)
theorem isInquisitive_atLeast_twoSided (hμ : Surjective μ) (hab : a < b) :
    IsInquisitive (inqAtLeast (· ≥ ·) univ (twoSided μ) a) := by
  rw [inqAtLeast_ge_univ,
    isInquisitive_iff_nontrivial ((isAntichain_range_twoSided hμ).subset (image_subset_range _ _))]
  exact (nontrivial_of_lt self_mem_Ici hab.le hab).image (twoSided_injective hμ)

-- (63)
theorem possibilities_atMost_twoSided (a : α) :
    inqAtMost (· ≥ ·) univ (twoSided μ) a = twoSided μ '' Iic a := by
  rw [inqAtMost_of_pairwiseDisjoint (pairwiseDisjoint_fiber μ univ)]; congr 1; ext; simp

-- (64)
theorem possibilities_atMost_oneSided (a : α) :
    inqAtMost (· ≥ ·) univ (oneSided μ) a = (fun i ↦ μ ⁻¹' Icc i a) '' Iic a := by
  rw [inqAtMost_ge_univ, atMost_oneSided, image_image]
  simp only [oneSided, ← preimage_inter, Ici_inter_Iic]

-- (64)
theorem possibilities_atMost_id (a : ℕ) :
    inqAtMost (· ≥ ·) univ (oneSided (id : ℕ → ℕ)) a = (Icc · a) '' Iic a :=
  possibilities_atMost_oneSided a

-- (73)
theorem sUnion_atLeast_succ [SuccOrder α] [NoMaxOrder α] (a : α) :
    ⋃₀ inqAtLeast (· ≥ ·) univ (twoSided μ) (Order.succ a) = μ ⁻¹' Ioi a := by
  rw [sUnion_inqAtLeast, atLeast_twoSided]
  exact congrArg _ (Order.Ici_succ a)

-- (74a): exhaustified against the question of how many, the one-sided numeral is two-sided.
theorem exh_oneSided (hμ : Surjective μ) (a : α) :
    exh (Question.degreeHamblin μ) (oneSided μ a) = twoSided μ a :=
  Question.exh_degreeHamblin_of_surjective hμ a

/-- (74b): exhaustifying the possibilities of *at least `a`* against the question of how many
leaves their union at the one-sided answer, with no upper bound. -/
theorem sUnion_exh_atLeast_oneSided (hμ : Surjective μ) (a : α) :
    ⋃₀ (exh (Question.degreeHamblin μ) '' inqAtLeast (· ≥ ·) univ (oneSided μ) a) =
      oneSided μ a := by
  rw [Question.degreeHamblin, ← image_univ]
  refine sUnion_exh_inqAtLeast (mem_univ a)
    (fun _ _ ↦ (strictAnti_oneSided hμ).le_iff_ge.symm) fun w _ ↦ ⟨oneSided μ (μ w), ?_⟩
  rw [image_univ]
  exact Question.isStrongestTrueAnswer_degreeHamblin w

end Inquisitive

/-! ### Ignorance (§3.4.1) -/

section Ignorance

variable {W α : Type*} [LinearOrder α] {μ : W → α} {a b c : α} {k : Set W}

-- (67): on either reading *at least `a`* is interactive in an information set just in case the set
-- leaves open two numbers from `a` up.
theorem nontrivial_restrict_atLeast_twoSided :
    (restrict (inqAtLeast (· ≥ ·) univ (twoSided μ) a) k).Nontrivial ↔
      (μ '' k ∩ Ici a).Nontrivial :=
  nontrivial_restrict_inqAtLeast_ge isGreatest_twoSided fun j _ _ h ↦ congrArg (· ∈ ({j} : Set α)) h

theorem nontrivial_restrict_atLeast_oneSided :
    (restrict (inqAtLeast (· ≥ ·) univ (oneSided μ) a) k).Nontrivial ↔
      (μ '' k ∩ Ici a).Nontrivial :=
  nontrivial_restrict_inqAtLeast_ge isGreatest_oneSided fun j _ _ h ↦ congrArg (· ∈ Ici j) h

/-- *At least `a`* satisfies the Maxim of Interactive Sincerity just in case the speaker's
information leaves open two numbers from `a` up. -/
theorem interactiveSincerity_atLeast_twoSided_iff (hμ : Surjective μ) (hac : a < c) :
    InteractiveSincerity (inqAtLeast (· ≥ ·) univ (twoSided μ) a) k ↔
      (μ '' k ∩ Ici a).Nontrivial :=
  (imp_iff_right (nontrivial_iff_isInquisitive_or_isAttentive.2
    (.inl (isInquisitive_atLeast_twoSided hμ hac)))).trans nontrivial_restrict_atLeast_twoSided

theorem interactiveSincerity_atLeast_oneSided_iff (hμ : Surjective μ) (hac : a < c) :
    InteractiveSincerity (inqAtLeast (· ≥ ·) univ (oneSided μ) a) k ↔
      (μ '' k ∩ Ici a).Nontrivial :=
  (imp_iff_right (nontrivial_iff_isInquisitive_or_isAttentive.2
    (.inr (isAttentive_atLeast_oneSided hμ hac)))).trans nontrivial_restrict_atLeast_oneSided

omit [LinearOrder α] in
theorem subsingleton_image_of_subset_twoSided (hk : k ⊆ twoSided μ b) : (μ '' k).Subsingleton :=
  subsingleton_singleton.anti (image_subset_iff.2 hk)

-- (70a): a speaker who knows how many cannot sincerely say *at least `a`*.
theorem not_interactiveSincerity_atLeast_twoSided (hμ : Surjective μ) (hac : a < c)
    (hk : k ⊆ twoSided μ b) :
    ¬ InteractiveSincerity (inqAtLeast (· ≥ ·) univ (twoSided μ) a) k :=
  fun h ↦ ((interactiveSincerity_atLeast_twoSided_iff hμ hac).1 h).not_subsingleton
    ((subsingleton_image_of_subset_twoSided hk).anti inter_subset_left)

-- (70a), with one-sided answers
theorem not_interactiveSincerity_atLeast_oneSided (hμ : Surjective μ) (hac : a < c)
    (hk : k ⊆ twoSided μ b) :
    ¬ InteractiveSincerity (inqAtLeast (· ≥ ·) univ (oneSided μ) a) k :=
  fun h ↦ ((interactiveSincerity_atLeast_oneSided_iff hμ hac).1 h).not_subsingleton
    ((subsingleton_image_of_subset_twoSided hk).anti inter_subset_left)

end Ignorance

/-! ### The judgments -/

section Judgments

variable {W : Type*}

/-- The possibilities a modified numeral raises on the question of how many: *at least `n`* each
answer from `n` up, and *more than `n`* the one possibility that the number exceeds `n` (72). -/
def Examples.Modifier.raised (μ : W → ℕ) : Examples.Modifier → ℕ → Set (Set W)
  | .atLeast, n => inqAtLeast (· ≥ ·) univ (twoSided μ) n
  | .moreThan, n => {μ ⁻¹' Ioi n}

/-- Spoken by someone who knows the number, each sentence of (70) is felicitous exactly when it
satisfies the Maxim of Interactive Sincerity. -/
theorem judgment_rows {μ : W → ℕ} (hμ : Surjective μ) {b : ℕ} {k : Set W}
    (hk : k ⊆ twoSided μ b) :
    ∀ e ∈ Examples.all, ∃ m ∈ Examples.modifier e, ∃ n ∈ e.nat? "numeral",
      (e.JudgedFelicitous ↔ InteractiveSincerity (m.raised μ n) k) := by
  intro e he
  rcases List.mem_pair.1 he with rfl | rfl
  · exact ⟨.atLeast, by decide, 5, by decide, iff_of_false (by decide)
      (not_interactiveSincerity_atLeast_twoSided hμ (Nat.lt_succ_self 5) hk)⟩
  · exact ⟨.moreThan, by decide, 4, by decide, iff_of_true (by decide)
      (.of_subsingleton subsingleton_singleton k)⟩

end Judgments

/-! ### Who snores (§3.3, §3.4) -/

section WhoSnores

/-- The worlds of the four-world model of Figures 2 to 4, by whether Ann and whether Bill
snores. -/
abbrev World := Bool × Bool

/-- *Ann snores.* -/
def ann : Set World := {w | w.fst}

/-- *Bill snores.* -/
def bill : Set World := {w | w.snd}

/-- The question who snores, with answers *Ann*, *Bill*, and *Ann and Bill* (Figure 3). -/
def whoSnores : Set (Set World) := {ann, bill, ann ∩ bill}

theorem not_ann_subset_bill : ¬ ann ⊆ bill :=
  fun h ↦ by simpa [ann, bill] using h (show (true, false) ∈ ann from rfl)

theorem not_bill_subset_ann : ¬ bill ⊆ ann :=
  fun h ↦ by simpa [ann, bill] using h (show (false, true) ∈ bill from rfl)

-- (58), Figure 2(b)
theorem atLeast_ann : inqAtLeast (· ⊆ ·) whoSnores id ann = {ann, ann ∩ bill} := by
  rw [inqAtLeast, image_id]
  ext p
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · simp
    · exact absurd h not_bill_subset_ann
    · simp
  · rintro (rfl | rfl)
    · exact ⟨by simp [whoSnores], subset_rfl⟩
    · exact ⟨by simp [whoSnores], inter_subset_left⟩

-- Figure 2(b)
theorem isAttentive_atLeast_ann :
    IsAttentive (inqAtLeast (· ⊆ ·) whoSnores id ann) := by
  rw [atLeast_ann]
  exact isAttentive_of_ssubset (p := ann ∩ bill) (q := ann) (by simp) (by simp)
    ⟨inter_subset_left, fun h ↦ not_ann_subset_bill (h.trans inter_subset_right)⟩

-- (77), Figure 4(a)
theorem exh_whoSnores_ann : exh whoSnores ann = {(true, false)} := by
  rw [whoSnores, exh_insert_of_subset subset_rfl, exh_insert_of_not_subset not_ann_subset_bill,
    exh_singleton_of_not_subset fun h ↦ not_ann_subset_bill (h.trans inter_subset_right)]
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [ann, bill]

theorem exh_whoSnores_inter : exh whoSnores (ann ∩ bill) = {(true, true)} := by
  rw [exh_eq_self (by
    rintro q (rfl | rfl | rfl)
    exacts [inter_subset_left, inter_subset_right, subset_rfl])]
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [ann, bill]

-- (69)
theorem not_interactiveSincerity_ann :
    ¬ InteractiveSincerity (inqAtLeast (· ⊆ ·) whoSnores id ann) {(true, false)} :=
  not_interactiveSincerity_of_only
    (fun w hw ↦ Trivalent.mem_posExt.1 <| by
      rw [posExt_only_subset (by simp [whoSnores]), exh_whoSnores_ann]; exact hw)
    (nontrivial_iff_isInquisitive_or_isAttentive.2 (.inr isAttentive_atLeast_ann))

/-- (77), Figure 4(b): exhaustifying the possibilities of *at least Ann snores* keeps the world
where Bill snores too. -/
theorem exh_whoSnores_atLeast_ann :
    exh whoSnores '' inqAtLeast (· ⊆ ·) whoSnores id ann =
      {{(true, false)}, {(true, true)}} := by
  rw [atLeast_ann, image_pair, exh_whoSnores_ann, exh_whoSnores_inter]

end WhoSnores

end CoppockBrochhagen2013
