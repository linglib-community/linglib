module

public import Studies.BuccolaHaida2019
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

/-!
# Buccola and Haida (2020): Obligatory irrelevance, symmetric alternatives, and dense scales

*Bella weighs at least 8 kg* conveys that the speaker does not know whether Bella weighs exactly 8
kg or more, and *Bella weighs more than 8 kg* conveys no ignorance. On Buccola and Haida's account a
sentence has to entail the speaker's epistemic state about every relevant proposition. *At least
`n`* has the alternatives *exactly `n`* and *more than `n`*, which exclude one another and exhaust
it, so exhaustification above the covert belief operator gives ignorance about both. *More than `n`*
has the alternatives *more than `m`* and *exactly `m`* for `m` above `n`. On a dense scale a value
lies between `n` and `m`, these two do not exhaust the assertion, and they are obligatorily
irrelevant.

On a scale with a next value the two alternatives of *more than `n`* at that value do exhaust it,
and the account would predict ignorance. Buccola and Haida therefore adopt Fox and Hackl's
hypothesis that all scales of measurement are dense, and exhaustify below belief as well. For *more
than two dogs* the result is that the number lies strictly between two and three, which no context
allows. For *more than 100 people*, with alternatives at multiples of 100, it is the inference to
fewer than 200.

## Main results

* `BuccolaHaida2020.atLeast`: *at least `n`* entails ignorance about *exactly `n`* and *more than
  `n`*.
* `BuccolaHaida2020.obligatorilyIrrelevant_moreThan`: on a dense scale *more than `n`* leaves its
  stronger alternatives obligatorily irrelevant.
* `BuccolaHaida2020.moreThan_of_succOrder`: on a scale with a next value it entails ignorance.
* `BuccolaHaida2020.exhIE_moreThan`, `BuccolaHaida2020.disjoint_exhIE_moreThan_count`:
  exhaustification below belief places the amount strictly between the two values, which contradicts
  a context where the amounts are whole numbers if the values are consecutive.

## Implementation notes

* A measure `μ` gives the amount at each world, and is assumed to take every value of the scale.
* The derivation of the alternatives from the structure of the sentence, (35)–(39), and the
  hypothesis that relevance is closed under contextual equivalence, (41), are not formalized.
* Example numbers follow the manuscript.

## References

* [buccola-haida-2020]
* [buccola-haida-2019]
* [fox-hackl-2006]
-/

@[expose] public section

namespace BuccolaHaida2020

open Set SetRel Exhaustification Alternatives BuccolaHaida2019

variable {W α : Type*} {μ : W → α} {n m : α}

section LinearOrder

variable [LinearOrder α]

/-! ### *At least* -/

/-- *Exactly `n`* and *more than `n`* are symmetric alternatives of *at least `n`*. -/
theorem isSymmetric_Ici (μ : W → α) (n : α) :
    IsSymmetric (μ ⁻¹' Ici n) (μ ⁻¹' {n}) (μ ⁻¹' Ioi n) where
  union := by rw [← Set.preimage_union, singleton_union, insert_Ioi]
  disjoint := .preimage μ (by simp)

/-- (11)–(13): *at least `n`*, exhaustified above belief against any alternatives that include
*exactly `n`* and *more than `n`*, entails ignorance about both. -/
theorem atLeast [NoMaxOrder α] (hμ : Function.Surjective μ) {C : Set (Set W)}
    (h : μ ⁻¹' Ici n ∈ C) (h₁ : μ ⁻¹' {n} ∈ C) (h₂ : μ ⁻¹' Ioi n ∈ C) :
    exhᴵᴱ (bel.core '' C) (bel.core (μ ⁻¹' Ici n)) ⊆
      ignorance dox (fact (μ ⁻¹' {n})) ∩ ignorance dox (fact (μ ⁻¹' Ioi n)) :=
  subset_ignorance_of_isSymmetric (isSymmetric_Ici μ n) ((singleton_nonempty n).preimage hμ)
    (nonempty_Ioi.preimage hμ) h h₁ h₂

/-- (51): below belief the two alternatives are not innocently excludable, and exhaustification adds
nothing. -/
theorem exhIE_atLeast [NoMaxOrder α] (hμ : Function.Surjective μ) :
    exhᴵᴱ {μ ⁻¹' Ici n, μ ⁻¹' {n}, μ ⁻¹' Ioi n} (μ ⁻¹' Ici n) = μ ⁻¹' Ici n :=
  have h := isSymmetric_Ici μ n
  exhIE_eq_self_of_subset_union h.union.symm.subset
    (sdiff_nonempty.2 (h.not_subset_left (nonempty_Ioi.preimage hμ)))
    (sdiff_nonempty.2 (h.symm.not_subset_left ((singleton_nonempty n).preimage hμ)))

/-! ### *More than* -/

/-- The alternatives of *more than `n`* at a higher value `m`. -/
def moreThanAlts (μ : W → α) (n m : α) : Set (Set W) := {μ ⁻¹' Ioi n, μ ⁻¹' {m}, μ ⁻¹' Ioi m}

/-- (14)–(16): on a dense scale the alternatives of *more than `n`* at a higher value are
obligatorily irrelevant. The speaker may believe the amount to lie below that value, and may also be
ignorant. -/
theorem obligatorilyIrrelevant_moreThan [DenselyOrdered α] [NoMaxOrder α]
    (hμ : Function.Surjective μ) (hnm : n < m) :
    let S := exhᴵᴱ (bel.core '' moreThanAlts μ n m) (bel.core (μ ⁻¹' Ioi n))
    ObligatorilyIrrelevant dox S (fact (μ ⁻¹' {m})) ∧
      ObligatorilyIrrelevant dox S (fact (μ ⁻¹' Ioi m)) := by
  intro S
  obtain ⟨k, hnk, hkm⟩ := exists_between hnm
  obtain ⟨a, rfl⟩ := hμ k
  have hmem : μ ⁻¹' Ioi n ∈ moreThanAlts μ n m := .inl rfl
  have mem {w : W} {s : Set W} (hw : w ∈ s) (hs : s ⊆ μ ⁻¹' Ioi n) (has : a ∈ s) :
      Point.mk hw ∈ S := mk_mem_exhIE_bel hmem hw hs <| by
    rintro _ (rfl | rfl | rfl) h
    exacts [subset_rfl, (hkm.ne (h has)).elim, (hkm.not_gt (h has)).elim]
  have ha := mem (mem_singleton a) (singleton_subset_iff.2 hnk) rfl
  have key {q : Set W} (hq : (μ ⁻¹' Ioi n ∩ q).Nonempty) (haq : a ∉ q) :
      ObligatorilyIrrelevant dox S (fact q) :=
    let ⟨_, hd, hdq⟩ := hq
    (obligatorilyIrrelevant_iff (exhIE_bel_subset_core ⟨a, hnk⟩ hmem) ⟨_, ha⟩).2 <|
      not_transparent_fact ha (disjoint_singleton_left.2 haq) (mem hd subset_rfl hnk) hdq
  obtain ⟨b, hb⟩ := hμ m
  obtain ⟨l, hl⟩ := exists_gt m
  obtain ⟨c, rfl⟩ := hμ l
  exact ⟨key ⟨b, hnm.trans_eq hb.symm, hb⟩ hkm.ne, key ⟨c, hnm.trans hl, hl⟩ hkm.not_gt⟩

/-- (25)–(27): on a scale with a next value, the alternatives of *more than `n`* at that value are
symmetric, and the sentence would entail ignorance about them. -/
theorem moreThan_of_succOrder [SuccOrder α] [NoMaxOrder α] (hμ : Function.Surjective μ) :
    exhᴵᴱ (bel.core '' moreThanAlts μ n (Order.succ n)) (bel.core (μ ⁻¹' Ioi n)) ⊆
      ignorance dox (fact (μ ⁻¹' {Order.succ n})) ∩
        ignorance dox (fact (μ ⁻¹' Ioi (Order.succ n))) := by
  have hn : Ioi n = Ici (Order.succ n) := (Order.Ici_succ n).symm
  have := atLeast (n := Order.succ n) hμ (C := moreThanAlts μ n (Order.succ n))
    (hn ▸ .inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
  rwa [← hn] at this

/-! ### Exhaustification below belief -/

/-- (48), (54b): on a dense scale, exhaustifying *more than `n`* against its alternatives at `m`
says that the amount lies strictly between them. -/
theorem exhIE_moreThan [DenselyOrdered α] (hμ : Function.Surjective μ) (hnm : n < m) :
    exhᴵᴱ (moreThanAlts μ n m) (μ ⁻¹' Ioi n) = μ ⁻¹' Ioo n m := by
  have hexh : exh (moreThanAlts μ n m) (μ ⁻¹' Ioi n) = μ ⁻¹' Ioo n m := by
    obtain ⟨k, hnk, hkm⟩ := exists_between hnm
    obtain ⟨a, rfl⟩ := hμ k
    ext w
    refine ⟨fun ⟨hw, h⟩ ↦ ⟨hw, not_le.1 fun hle ↦ ?_⟩, fun ⟨hw, hwm⟩ ↦ ⟨hw, ?_⟩⟩
    · rcases eq_or_lt_of_le hle with he | hlt
      · exact hkm.ne (h _ (.inr (.inl rfl)) he.symm hnk)
      · exact hkm.not_gt (h _ (.inr (.inr rfl)) hlt hnk)
    · rintro _ (rfl | rfl | rfl) hw'
      exacts [subset_rfl, (hwm.ne hw').elim, (hwm.not_gt hw').elim]
  rw [exhIE_eq_exh_of_nonempty _ _ (hexh ▸ (nonempty_Ioo.2 hnm).preimage hμ), hexh]

end LinearOrder

/-! ### Counting

In a context where `μ` counts dogs or people, the amount is a whole number: the context is the
preimage under `μ` of the range of `Nat.cast`. -/

section Count

variable {μ : W → ℚ} {n g : ℕ}

/-- (49): at consecutive values the strengthened meaning contradicts a context in which the amount
is a whole number. -/
theorem disjoint_exhIE_moreThan_count (hμ : Function.Surjective μ) :
    Disjoint (exhᴵᴱ (moreThanAlts μ n (n + 1)) (μ ⁻¹' Ioi (n : ℚ))) (μ ⁻¹' range Nat.cast) := by
  rw [exhIE_moreThan hμ (lt_add_one _), disjoint_left]
  rintro w ⟨h₁, h₂⟩ ⟨k, hk⟩
  rw [← hk] at h₁ h₂
  norm_cast at h₁ h₂
  omega

/-- (54b): at values further apart, as for round numbers, it is consistent with such a context. -/
theorem exhIE_moreThan_inter_count_nonempty (hμ : Function.Surjective μ) (hg : 1 < g) :
    (exhᴵᴱ (moreThanAlts μ n (n + g)) (μ ⁻¹' Ioi (n : ℚ)) ∩ μ ⁻¹' range Nat.cast).Nonempty := by
  obtain ⟨w, hw⟩ := hμ (n + 1 : ℕ)
  have hg' : (1 : ℚ) < g := by exact_mod_cast hg
  rw [exhIE_moreThan hμ (by linarith)]
  refine ⟨w, ?_, n + 1, hw.symm⟩
  rw [Set.mem_preimage, hw]
  constructor <;> push_cast <;> linarith

end Count

end BuccolaHaida2020
