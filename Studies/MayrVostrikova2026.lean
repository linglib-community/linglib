module

public import Linglib.Semantics.Quantifier.Exceptive
public import Linglib.Data.Examples.MayrVostrikova2026

/-!
# Mayr & Vostrikova (2026): Exceptive-additive *besides*

An exceptive subtracts a set from the restrictor of a determiner, and its meaning is the
subtraction exhaustified against alternative subtractions. *But* takes the subtractions its focus
alternatives name, for an atom those of the other atoms. *Besides* takes the subtractions of the
proper parts of what it subtracts, for an atom the unsubtracted quantification alone.

Exhaustified, *besides* an atom says that the subtraction is restrictive: the quantification holds
with the atom subtracted and fails without. Under *every* the scope then fails of the atom, an
exception, and under *no* and *exactly n* it holds of it, an addition. Under a left-upward-monotone
determiner the alternative is entailed and nothing is added, so a modified numeral exhaustifies
*besides* on a constituent that says the count is exactly a degree, and says that a degree it admits
satisfies the result.

## Main definitions

* `MayrVostrikova2026.but`, `MayrVostrikova2026.besides`: the two exceptives.
* `MayrVostrikova2026.besidesNumeral`: *besides* below a modified numeral.

## Main results

* `MayrVostrikova2026.besides_singleton`: *besides* an atom is the restrictive subtraction.
* `MayrVostrikova2026.mem_inter_of_mem_besides`, `MayrVostrikova2026.mem_sdiff_of_mem_besides`:
  addition under an intersective determiner, exception under a co-intersective one.
* `MayrVostrikova2026.but_subset_besides`: under a left-downward-monotone determiner *but* an atom
  entails *besides* the atom.
* `MayrVostrikova2026.mem_but_every_iff`, `MayrVostrikova2026.but_every_eq_besides`: with *every*,
  *but* an atom names the least exception set, as *besides* does.
* `MayrVostrikova2026.mem_besidesNumeral_iff`: below a modified numeral, the others number as the
  numeral admits and the scope holds of the atom.
* `MayrVostrikova2026.but_some_eq_empty`: *some student but Ann* is contradictory.

## Implementation notes

* Restrictor and scope are functions from worlds to sets, and the alternatives of an exceptive
  are given by the sets they subtract. How the alternatives of *besides* are generated is left
  open.
* Exception and addition are stated for co-intersective and intersective determiners.
* Exhaustification denies the alternatives the prejacent does not entail and can contradict it.
  Innocent exclusion is not used.
* Containment, that the excepted individual is in the restrictor, is a definedness condition and
  is not formalized. Where the subtraction does not entail the alternative it is entailed by the
  exhaustified meaning.
* The constituent under a modified numeral, a maximality operator over the silent *many*, is
  *exactly n* by cardinality, which agrees with it where the restrictor and scope share finitely
  many individuals.
* Informativity-based maximality is minimality of a degree among those true at a world, in the
  order of the propositions the degrees express. The clause making zero maximal where the property
  holds of no degree is not formalized, nor is the separate treatment of degree zero under a
  collective predicate.
* In the model everyone is a student and a world is the finite set of those who passed.

## TODO

* The judgments of the data rows are not paired with the model. Contradiction of *but* is proved
  under *some* only, not under *exactly n*, *at most n* and the other modified numerals.
* Existential determiners and *wh*-phrases, where maximality ranges over pluralities.
* *Sufficient* and *can*, and collective predicates with entailments between degrees, as
  *gather*.
* The comparison with innocent exclusion on *some student but Ann and Bill*.
* *Most* and *many*, the definite, and *zero*.

## References

* [mayr-vostrikova-2026]
* [von-fintel-1993]
* [buccola-spector-2016]
* [keenan-1987]
-/

@[expose] public section

namespace MayrVostrikova2026

open Quantifier Quantifier.Det Quantifier.Exceptive Exhaustification Set

variable {α W : Type*} {Q : Det α} {A B : W → Set α} {C S : Set α} {F : Set (Set α)} {a : α}
  {w : W}

/-! ### The two exceptives -/

/-- (10), (15): *but* exhaustifies the subtraction of `C` against the subtractions of the sets in
`F`, those its focus alternatives name. -/
def but (F : Set (Set α)) (Q : Det α) (A B : W → Set α) (C : Set α) : Set W :=
  exh (subtraction Q A B '' F) (subtraction Q A B C)

/-- (40b), (44): *besides* exhaustifies the subtraction of `C` against the subtractions of its
proper parts. -/
def besides (Q : Det α) (A B : W → Set α) (C : Set α) : Set W := but (Iio C) Q A B C

-- (42), (45), (47), (55)
theorem mem_besides_iff (h : ∀ S < C, ¬ subtraction Q A B C ⊆ subtraction Q A B S) :
    w ∈ besides Q A B C ↔ Minimal (fun S ↦ Q (A w \ S) (B w)) C :=
  mem_exh_image_Iio_iff_minimal h

-- (45) as printed: no member of `C` can be left unsubtracted
theorem mem_besides_iff_forall_sdiff_singleton (hQ : RestrictorAntitone Q)
    (h : ∀ S < C, ¬ subtraction Q A B C ⊆ subtraction Q A B S) :
    w ∈ besides Q A B C ↔ Q (A w \ C) (B w) ∧ ∀ x ∈ C, ¬ Q (A w \ (C \ {x})) (B w) :=
  (mem_besides_iff h).trans <| minimal_iff_forall_sdiff_singleton fun _ _ hT hTS ↦
    hQ (B w) (sdiff_le_sdiff_left hTS) hT

/-- *Besides* an atom has one alternative, the unsubtracted quantification. Where its subtraction
does not entail that, it says that the subtraction is restrictive, the free exceptive of
[von-fintel-1993] ((41), (42), (46c), (47)). -/
theorem besides_singleton (h : ¬ subtraction Q A B {a} ⊆ subtraction Q A B ∅) :
    besides Q A B {a} = {w | Restrictive Q (A w) {a} (B w)} := by
  have hIio : Iio ({a} : Set α) = {∅} := Set.ext fun _ ↦ ssubset_singleton_iff
  rw [besides, but, hIio, image_singleton, exh_singleton_subtraction_empty h]

/-! ### Exception and addition -/

/-- Under an intersective determiner, *no*, *exactly n*, *besides* an atom whose subtraction does
not entail the unsubtracted quantification conveys that the scope holds of it, the additive
inference. -/
theorem mem_inter_of_mem_besides (hQ : Q.Intersective)
    (h : ¬ subtraction Q A B {a} ⊆ subtraction Q A B ∅) (hw : w ∈ besides Q A B {a}) :
    a ∈ A w ∩ B w := by
  rw [besides_singleton h] at hw
  obtain ⟨_, hAB, rfl⟩ := Restrictive.inter_nonempty hQ hw
  exact hAB

/-- Under a co-intersective determiner, *every*, *besides* an atom whose subtraction does not
entail the unsubtracted quantification conveys that the scope fails of it, the exceptive
inference. -/
theorem mem_sdiff_of_mem_besides (hQ : Q.CoIntersective)
    (h : ¬ subtraction Q A B {a} ⊆ subtraction Q A B ∅) (hw : w ∈ besides Q A B {a}) :
    a ∈ A w \ B w := by
  rw [besides_singleton h] at hw
  obtain ⟨_, hAB, rfl⟩ := Restrictive.sdiff_nonempty hQ hw
  exact hAB

-- (42), (45), `Examples.ex_1_besides`, `Examples.ex_43a`: with *every*, *besides* a set whose
-- subtraction entails none of its alternatives names the least exception set of
-- [von-fintel-1993]'s *but*
theorem mem_besides_every_iff
    (h : ∀ S < C, ¬ subtraction every A B C ⊆ subtraction every A B S) :
    w ∈ besides every A B C ↔ IsExceptionSet every (A w) C (B w) :=
  (mem_besides_iff h).trans minimal_every_iff

-- (47), `Examples.ex_2_besides`
theorem mem_besides_no_iff (h : ∀ S < C, ¬ subtraction no A B C ⊆ subtraction no A B S) :
    w ∈ besides no A B C ↔ IsExceptionSet no (A w) C (B w) :=
  (mem_besides_iff h).trans minimal_no_iff

-- under a left-downward-monotone determiner, one alternative that *but* denies makes its
-- subtraction restrictive
theorem restrictive_of_mem_but (hQ : RestrictorAntitone Q) (hS : S ∈ F)
    (h : ¬ subtraction Q A B C ⊆ subtraction Q A B S) (hw : w ∈ but F Q A B C) :
    Restrictive Q (A w) C (B w) :=
  .of_not_apply_sdiff hQ hw.1 fun hS' ↦ h (hw.2 _ (mem_image_of_mem _ hS) hS')

/-- Under a left-downward-monotone determiner, *every*, *no*, *but* an atom with an alternative it
does not entail conveys what *besides* the atom does: the two behave alike where *but* is
acceptable ((8)). -/
theorem but_subset_besides (hQ : RestrictorAntitone Q) (hS : S ∈ F)
    (h : ¬ subtraction Q A B {a} ⊆ subtraction Q A B S) :
    but F Q A B {a} ⊆ besides Q A B {a} := fun _ hw ↦ by
  rw [besides_singleton fun h' ↦ h (h'.trans (subtraction_mono hQ (empty_subset S)))]
  exact restrictive_of_mem_but hQ hS h hw

/-- With an alternative it does not entail, *every … but* an atom names the least exception set
((10), (14), (16)). -/
theorem mem_but_every_iff (hS : S ∈ F)
    (h : ¬ subtraction every A B {a} ⊆ subtraction every A B S) :
    w ∈ but F every A B {a} ↔ IsExceptionSet every (A w) {a} (B w) := by
  rw [isExceptionSet_every_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ⟨sdiff_le_comm.1 hw.le, ?_⟩⟩
  · obtain ⟨hsub, hne⟩ :=
      restrictive_every_iff.1 (restrictive_of_mem_but restrictorAntitone_every hS h hw)
    exact (subset_singleton_iff_eq.1 hsub).resolve_left fun e ↦ hne (sdiff_eq_bot_iff.1 e)
  · rintro _ ⟨T, -, rfl⟩ hT
    have hT' : A w \ B w ⊆ T := sdiff_le_comm.1 (show A w \ T ≤ B w from hT)
    exact subtraction_mono restrictorAntitone_every (singleton_subset_iff.2 (hT' (hw.ge rfl)))

-- (17), (18): *no* is *every* with the scope negated
theorem mem_but_no_iff (hS : S ∈ F) (h : ¬ subtraction no A B {a} ⊆ subtraction no A B S) :
    w ∈ but F no A B {a} ↔ IsExceptionSet no (A w) {a} (B w) :=
  mem_but_every_iff (B := fun w ↦ (B w)ᶜ) hS h

-- with *every* the two exceptives say the same of an atom
theorem but_every_eq_besides (hS : S ∈ F)
    (h : ¬ subtraction every A B {a} ⊆ subtraction every A B S) :
    but F every A B {a} = besides every A B {a} :=
  Set.ext fun _ ↦ (mem_but_every_iff hS h).trans <| .symm <| mem_besides_every_iff fun _ hT h' ↦
    h (h'.trans (subtraction_mono restrictorAntitone_every
      (ssubset_singleton_iff.1 hT ▸ empty_subset S)))

theorem but_no_eq_besides (hS : S ∈ F) (h : ¬ subtraction no A B {a} ⊆ subtraction no A B S) :
    but F no A B {a} = besides no A B {a} :=
  but_every_eq_besides (B := fun w ↦ (B w)ᶜ) hS h

/-- Under a left-upward-monotone determiner, *some*, *at least n*, every alternative of *besides*
is entailed and its exhaustification is idle ((56)–(58)). -/
theorem besides_eq_of_restrictorMonotone (hQ : RestrictorMonotone Q) :
    besides Q A B C = subtraction Q A B C :=
  exh_image_Iio_of_antitone (subtraction_anti hQ) C

/-! ### Modified numerals -/

/-- (64), (69), (73b), (75), (76b), (77): under a modified numeral admitting the degrees `U`,
*besides* is exhaustified on the constituent that says the count is exactly a degree, and the
numeral says that some degree it admits satisfies the result. -/
def besidesNumeral (U : Set ℕ) (A B : W → Set α) (C : Set α) : Set W :=
  ⋃ m ∈ U, besides (exactly m) A B C

/-- Where subtracting the atom does not entail the unsubtracted count, a modified numeral with
*besides* says that the others in the scope number as the numeral admits and that the scope holds
of the atom, whichever degrees the numeral admits ((69), (75), (77)). -/
theorem mem_besidesNumeral_iff {U : Set ℕ} {k : ℕ} (hfin : (A w).Finite)
    (h : ¬ subtraction (exactly k) A B {a} ⊆ subtraction (exactly k) A B ∅)
    (hk : ((A w \ {a}) ∩ B w).ncard = k) :
    w ∈ besidesNumeral U A B {a} ↔ k ∈ U ∧ a ∈ A w ∩ B w := by
  simp only [besidesNumeral, mem_iUnion₂, exists_prop]
  refine ⟨fun ⟨m, hm, hw⟩ ↦ ?_, fun ⟨hU, ha⟩ ↦ ⟨k, hU, ?_⟩⟩
  · obtain rfl : m = k := (show ((A w \ {a}) ∩ B w).ncard = m from hw.1).symm.trans hk
    exact ⟨hm, mem_inter_of_mem_besides (intersective_exactly m) h hw⟩
  · rw [besides_singleton h]
    refine ⟨hk, ?_⟩
    rw [exactly_apply, ← hk, ← inter_sdiff_right_comm]
    exact (ncard_sdiff_singleton_lt_of_mem ha (hfin.inter_of_left _)).ne'

-- (78)–(80): exhaustified above *at most n* in place of below it, *besides* an atom says that
-- exactly `n` others are in the scope
theorem mem_besides_atMost_iff {n : ℕ} (hfin : (A w).Finite)
    (h : ¬ subtraction (atMost n) A B {a} ⊆ subtraction (atMost n) A B ∅) :
    w ∈ besides (atMost n) A B {a} ↔ ((A w \ {a}) ∩ B w).ncard = n ∧ a ∈ A w ∩ B w := by
  rw [besides_singleton h, mem_ofPred_eq, restrictive_iff, atMost_apply, atMost_apply,
    ← inter_sdiff_right_comm]
  by_cases ha : a ∈ A w ∩ B w
  · have := ncard_sdiff_singleton_add_one ha (hfin.inter_of_left _)
    simp only [ha, and_true]
    omega
  · rw [sdiff_singleton_eq_self ha]
    simp only [ha, and_false, iff_false, not_and, not_not, imp_self]

/-! ### A model -/

section Model

/-- Everyone is a student. -/
abbrev students : Finset α → Set α := fun _ ↦ univ

/-- A world is the set of those who passed. -/
abbrev passed : Finset α → Set α := (↑)

variable {b c : α}

theorem ncard_others [DecidableEq α] (w : Finset α) :
    ((students w \ {a}) ∩ passed w).ncard = (w.erase a).card := by
  rw [← inter_sdiff_right_comm, univ_inter, ← Finset.coe_erase, ncard_coe_finset]

-- subtracting an atom does not entail the unsubtracted count once `k` others can pass with it
theorem not_subtraction_exactly_subset [DecidableEq α] {s : Finset α} (ha : a ∉ s) :
    ¬ subtraction (exactly s.card) students passed {a} ⊆
      subtraction (exactly s.card) students passed ∅ := fun h ↦ by
  have h' := h (show insert a s ∈ subtraction (exactly s.card) students passed {a} from
    (ncard_others _).trans (by rw [Finset.erase_insert ha]))
  rw [mem_subtraction, sdiff_empty, exactly_apply] at h'
  change (univ ∩ (↑(insert a s) : Set α)).ncard = s.card at h'
  rw [univ_inter, ncard_coe_finset, Finset.card_insert_of_notMem ha] at h'
  omega

-- (5), `Examples.ex_5_at_least`: Bill passes besides Ann; with Ann failing the sentence is false
example : {0, 1} ∈ besidesNumeral (Ici 1) students (passed (α := Fin 3)) {0} ∧
    {1} ∉ besidesNumeral (Ici 1) students (passed (α := Fin 3)) {0} := by
  have h := not_subtraction_exactly_subset (a := (0 : Fin 3)) (s := {1}) (by decide)
  rw [mem_besidesNumeral_iff (toFinite _) h ((ncard_others _).trans (by decide)),
    mem_besidesNumeral_iff (toFinite _) h ((ncard_others _).trans (by decide))]
  simp

/-- With two other individuals among its alternatives, *some student but Ann* is contradictory:
the one who passed is not excepted by one of the two alternatives, which is then true ((19),
(20), `Examples.ex_3a_but`). -/
theorem but_some_eq_empty (hb : {b} ∈ F) (hc : {c} ∈ F) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : but F Det.some students passed {a} = ∅ := by
  refine eq_empty_of_forall_notMem fun w ⟨⟨x, ⟨_, hxa⟩, hxw⟩, hall⟩ ↦ ?_
  have key : ∀ d, {d} ∈ F → a ≠ d → x ≠ d → False := fun d hd had hxd ↦ by
    obtain ⟨y, ⟨_, hyd⟩, hy⟩ := hall _ ⟨{d}, hd, rfl⟩ ⟨x, ⟨trivial, hxd⟩, hxw⟩
      (show ({d} : Finset α) ∈ _ from ⟨d, ⟨trivial, had.symm⟩, by simp⟩)
    exact hyd (by simpa using hy)
  by_cases hxb : x = b
  · exact key c hc hac (hxb ▸ hbc)
  · exact key b hb hab hxb

-- in the model an alternative that leaves the atom in the restrictor is not entailed, as the
-- other atoms of (14) are not
theorem not_subtraction_every_subset [Fintype α] [DecidableEq α] (haS : a ∉ S) :
    ¬ subtraction every students passed {a} ⊆ subtraction every students passed S := fun h ↦
  Finset.notMem_erase a _ <| Finset.mem_coe.1 <|
    h (show Finset.univ.erase a ∈ subtraction every students passed {a} from fun x hx ↦
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hx.2, Finset.mem_univ x⟩)) ⟨trivial, haS⟩

theorem not_subtraction_no_subset (haS : a ∉ S) :
    ¬ subtraction no students passed {a} ⊆ subtraction no students passed S := fun h ↦
  h (show ({a} : Finset α) ∈ subtraction no students passed {a} by simp [no]) ⟨trivial, haS⟩
    (by simp)

-- (16), (18) in the model
example [Fintype α] [DecidableEq α] {w : Finset α} (hS : S ∈ F) (haS : a ∉ S) :
    w ∈ but F every students passed {a} ↔ IsExceptionSet every univ {a} ↑w :=
  mem_but_every_iff hS (not_subtraction_every_subset haS)

example {w : Finset α} (hS : S ∈ F) (haS : a ∉ S) :
    w ∈ but F no students passed {a} ↔ IsExceptionSet no univ {a} ↑w :=
  mem_but_no_iff hS (not_subtraction_no_subset haS)

-- with Ann the only student there is no alternative and no exception: both hold where she passed
example : (Finset.univ : Finset Unit) ∈ but (range singleton) every students passed {()} ∧
    ¬ IsExceptionSet every univ {()} ↑(Finset.univ : Finset Unit) := by
  refine ⟨⟨fun x hx ↦ (hx.2 rfl).elim, ?_⟩, fun h ↦ ?_⟩
  · rintro _ ⟨_, ⟨⟨⟩, rfl⟩, rfl⟩ -
    exact subset_rfl
  · have := isExceptionSet_every_iff.1 h
    simp at this

-- fn. 9: with two students the alternatives are consistent with the prejacent
theorem but_some_two_nonempty :
    (but (range singleton) Det.some students (passed (α := Fin 2)) {0}).Nonempty := by
  refine ⟨{1}, ⟨1, ⟨trivial, by decide⟩, by simp⟩, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ ⟨x, ⟨_, hxi⟩, hx⟩
  obtain rfl : x = 1 := by simpa using hx
  obtain rfl : i = 0 := by_contra fun hi ↦ hxi (Fin.eq_one_of_ne_zero i hi).symm
  exact subset_rfl

end Model

/-! ### Informativity-based maximality -/

-- (122), (129), (130): where no degree that holds somewhere has a proposition strictly stronger
-- than that of `k`, a maximal `k` of the subtracted property is maximal for the unsubtracted one,
-- and the alternative of *besides* is entailed
theorem exh_minimalFor_eq_self {P P' : ℕ → Set W} {k : ℕ} (hsub : P' k ⊆ P k)
    (hP : ∀ m, (P m).Nonempty → ¬ P m ⊂ P k) :
    exh {{w | MinimalFor (w ∈ P ·) P k}} {w | MinimalFor (w ∈ P' ·) P' k} =
      {w | MinimalFor (w ∈ P' ·) P' k} :=
  exh_eq_self <| by
    rintro _ rfl w hw
    exact ⟨hsub hw.1, fun j hj ↦ not_lt_iff_le_imp_ge.1 (hP j ⟨w, hj⟩)⟩

-- the first hypothesis for (129): a group of `d` students without John is a group of `d` students
example {G : W → Set (Finset α)} (d : ℕ) :
    {w | ∃ X ∈ G w, ↑X ⊆ A w \ C ∧ X.card = d} ⊆ {w | ∃ X ∈ G w, ↑X ⊆ A w ∧ X.card = d} :=
  fun _ ⟨X, hX, hXA, hd⟩ ↦ ⟨X, hX, hXA.trans sdiff_subset, hd⟩

end MayrVostrikova2026
