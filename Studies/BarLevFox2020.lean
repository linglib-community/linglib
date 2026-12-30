module

public import Linglib.Semantics.Exhaustification.Cover
public import Linglib.Semantics.Conditionals.VariablyStrict
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Focus.Particles
public import Linglib.Logic.Modal.Defs
public import Linglib.Data.Examples.BarLevFox2020
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Bar-Lev and Fox 2020: Free choice, simplification, and Innocent Inclusion

Exhaustification with Innocent Inclusion returns the cell of the partition induced by the
alternatives whenever that cell is consistent. Free-choice disjunction `◇(a ∨ b)`, whose
alternatives are `◇a`, `◇b`, and `◇(a ∧ b)`, strengthens to `◇a ∧ ◇b ∧ ¬◇(a ∧ b)`; plain `a ∨ b`,
whose conjunctive alternative is the conjunction of the other two, only denies it. `only`
presupposes the includable alternatives, so free choice under `only` projects. Free choice
under a universal quantifier, its negative counterpart, the existential-over-universal case,
and *most* with a disjunctive restrictor are one computation over eight alternatives.
Simplification of disjunctive antecedents is the same strengthening over a variably strict
conditional: it fails when the consequent is one of the disjuncts, and an *or both*
antecedent, exhaustified by Hurford's constraint, turns the conjunctive simplification from
excluded into included.

## References

* [bar-lev-fox-2020]
* [fox-2007]
* [alxatib-2014]
* [chemla-2009b]
* [nouwen-2017]
* [mckay-vaninwagen-1977]
* [nute-1980]
* [ciardelli-zhang-champollion-2018]
* [chierchia-fox-spector-2012]
-/

@[expose] public section

namespace BarLevFox2020

open Exhaustification ModalLogic SetRel

variable {W : Type*}

/-! ### Free choice and simple disjunction -/

section FreeChoice

variable (R : SetRel W W) (a b : Set W)

/-- The alternatives of `◇(a ∨ b)` replace the disjunction by its disjuncts and their
conjunction. -/
def fcAlts : Set (Set W) := {R.preimage (a ∪ b), R.preimage a, R.preimage b, R.preimage (a ∩ b)}

/-- Free choice needs a world permitting only `a`, one permitting only `b`, and one permitting
each but not both. -/
structure FreeChoiceWitnesses : Prop where
  only_left : ∃ w ∈ R.preimage a, w ∉ R.preimage b
  only_right : ∃ w ∈ R.preimage b, w ∉ R.preimage a
  not_both : ∃ w ∈ R.preimage a ∩ R.preimage b, w ∉ R.preimage (a ∩ b)

variable {R a b} (hF : FreeChoiceWitnesses R a b)
include hF

private theorem FreeChoiceWitnesses.nonempty_left :
    (R.preimage (a ∪ b) \ (R.preimage b ∪ R.preimage (a ∩ b))).Nonempty :=
  hF.only_left.imp fun _ h ↦ ⟨preimage_mono Set.subset_union_left h.1,
    fun h' ↦ h.2 (h'.elim id fun h' ↦ (preimage_inter_subset _ h').2)⟩

private theorem FreeChoiceWitnesses.nonempty_right :
    (R.preimage (a ∪ b) \ (R.preimage a ∪ R.preimage (a ∩ b))).Nonempty :=
  hF.only_right.imp fun _ h ↦ ⟨preimage_mono Set.subset_union_right h.1,
    fun h' ↦ h.2 (h'.elim id fun h' ↦ (preimage_inter_subset _ h').1)⟩

private theorem FreeChoiceWitnesses.nonempty_both :
    ((R.preimage (a ∪ b) ∩ R.preimage a ∩ R.preimage b) \ R.preimage (a ∩ b)).Nonempty :=
  hF.not_both.imp fun _ h ↦ ⟨⟨⟨preimage_mono Set.subset_union_left h.1.1, h.1.1⟩, h.1.2⟩, h.2⟩

/-- Given the witnesses, `◇(a ∨ b)` strengthens to `◇a ∧ ◇b ∧ ¬◇(a ∧ b)`, free choice. -/
theorem freeChoice : exhᴵᴱ⁺ᴵᴵ (fcAlts R a b) (R.preimage (a ∪ b)) =
    (R.preimage a ∩ R.preimage b) \ R.preimage (a ∩ b) := by
  rw [fcAlts, exhII_pair (preimage_union ..).le hF.nonempty_left hF.nonempty_right hF.nonempty_both,
    Set.inter_assoc,
    Set.inter_eq_right.2 (Set.inter_subset_left.trans (preimage_mono Set.subset_union_left))]

/-- The includable alternatives of `◇(a ∨ b)` are the prejacent and the disjunct
alternatives. -/
theorem mem_II_fcAlts_iff {q : Set W} :
    q ∈ II (fcAlts R a b) (R.preimage (a ∪ b)) ↔
      q = R.preimage (a ∪ b) ∨ q = R.preimage a ∨ q = R.preimage b := by
  rw [fcAlts, II_pair (preimage_union ..).le hF.nonempty_left hF.nonempty_right hF.nonempty_both]
  rfl

/-- The only excludable alternative of `◇(a ∨ b)` is the conjunctive one. -/
theorem mem_IE_fcAlts_iff {q : Set W} :
    q ∈ IE (fcAlts R a b) (R.preimage (a ∪ b)) ↔ q = R.preimage (a ∩ b) := by
  rw [fcAlts, IE_pair (preimage_union ..).le hF.nonempty_left hF.nonempty_right]
  rfl

end FreeChoice

section SimpleDisjunction

variable {a b : Set W}

/-- Without the modal the conjunctive alternative is the conjunction of the disjunct
alternatives, so exhaustification denies it and includes neither disjunct. -/
theorem simpleDisjunction (h₁ : ∃ w ∈ a, w ∉ b) (h₂ : ∃ w ∈ b, w ∉ a) :
    exhᴵᴱ⁺ᴵᴵ {a ∪ b, a, b, a ∩ b} (a ∪ b) = (a ∪ b) \ (a ∩ b) :=
  exhII_pair_inter le_rfl (h₂.imp fun _ h ↦ ⟨.inr h.1, h.2⟩) (h₁.imp fun _ h ↦ ⟨.inl h.1, h.2⟩)

theorem simpleDisjunction_cell (h₁ : ∃ w ∈ a, w ∉ b) (h₂ : ∃ w ∈ b, w ∉ a) :
    cell {a ∪ b, a, b, a ∩ b} (a ∪ b) = ∅ :=
  cell_pair_inter le_rfl (h₂.imp fun _ h ↦ ⟨.inr h.1, h.2⟩) (h₁.imp fun _ h ↦ ⟨.inl h.1, h.2⟩)

end SimpleDisjunction

/-! ### `only` -/

open Classical in
/-- `only` presupposes the innocently includable alternatives and asserts that the innocently
excludable ones are false (32). -/
noncomputable def only (ALT : Set (Set W)) (φ : Set W) : W → Trivalent :=
  Trivalent.condEvent (fun w ↦ ∀ r, r ∈ II ALT φ → w ∈ r)
    (fun w ↦ ∀ q, q ∈ IE ALT φ → w ∉ q)

/-- Free choice under `only` is presupposed, since `only ◇(a ∨ b)` presupposes `◇a` and `◇b`. -/
theorem dom_only_fcAlts {R : SetRel W W} {a b : Set W}
    (hF : FreeChoiceWitnesses R a b) :
    Trivalent.dom (only (fcAlts R a b) (R.preimage (a ∪ b))) =
      R.preimage a ∩ R.preimage b := by
  ext w
  simp only [Trivalent.mem_dom, ne_eq, only, Trivalent.condEvent_eq_undefined_iff, not_not,
    mem_II_fcAlts_iff hF, forall_eq_or_imp, forall_eq]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨preimage_mono Set.subset_union_left h.1, h.1, h.2⟩⟩

/-- Where the prejacent is the only includable alternative and exactly the non-entailed ones are
excludable, `only` agrees with the exclusive entry (29b) on the entailment scale. -/
theorem posExt_only_eq {ALT : Set (Set W)} {φ : Set W} (hφ : φ ∈ ALT)
    (hIE : ∀ q, q ∈ IE ALT φ ↔ q ∈ ALT ∧ ¬ φ ⊆ q)
    (hII : ∀ r, r ∈ II ALT φ ↔ r = φ) :
    Trivalent.posExt (only ALT φ) =
      Trivalent.posExt (Focus.only (· ⊆ ·) ALT id φ) := by
  rw [Focus.posExt_only_subset hφ]
  ext w
  simp only [Trivalent.mem_posExt, only, Trivalent.condEvent_eq_true_iff, hII, forall_eq, hIE,
    and_imp, mem_exh]
  exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, fun q hq hwq ↦ by_contra fun hne ↦ h q hq hne hwq⟩,
    fun ⟨hw, h⟩ ↦ ⟨hw, fun q hq hne hwq ↦ hne (h q hq hwq)⟩⟩

/-! ### Simplification of disjunctive antecedents -/

section Simplification

open Conditional

variable (ord : W → Preorder W) (p q r : Set W)

/-- The alternatives of `(p ∨ q) → r` replace the antecedent's disjunction by its disjuncts
and their conjunction. -/
def sdaAlts : Set (Set W) :=
  {closestImp ord (p ∪ q) r, closestImp ord p r, closestImp ord q r,
    closestImp ord (p ∩ q) r}

variable {ord p q r}

/-- Disjunctive antecedents simplify. Over total similarity preorders, given a world where only
the first simplification holds, one where only the second does, and one where both hold but the
conjunctive one fails, `(p ∨ q) → r` strengthens to `(p → r) ∧ (q → r) ∧ ¬((p ∧ q) → r)`. -/
theorem sda [∀ w, Std.Total (ord w).le]
    (h₁ : ∃ w ∈ closestImp ord (p ∪ q) r,
      w ∉ closestImp ord q r ∪ closestImp ord (p ∩ q) r)
    (h₂ : ∃ w ∈ closestImp ord (p ∪ q) r,
      w ∉ closestImp ord p r ∪ closestImp ord (p ∩ q) r)
    (h : ∃ w ∈ closestImp ord p r ∩ closestImp ord q r,
      w ∉ closestImp ord (p ∩ q) r) :
    exhᴵᴱ⁺ᴵᴵ (sdaAlts ord p q r) (closestImp ord (p ∪ q) r) =
      (closestImp ord p r ∩ closestImp ord q r) \ closestImp ord (p ∩ q) r := by
  have hsub : closestImp ord p r ∩ closestImp ord q r ⊆ closestImp ord (p ∪ q) r :=
    fun _ h ↦ mem_closestImp_union h.1 h.2
  rw [sdaAlts, exhII_pair (fun _ h ↦ mem_closestImp_or_of_mem_union h) h₁ h₂
    (h.imp fun _ h ↦ ⟨⟨⟨hsub h.1, h.1.1⟩, h.1.2⟩, h.2⟩), Set.inter_assoc, Set.inter_eq_right.2 hsub]

/-- Simplification fails when the consequent is one of the disjuncts (71), since the other
simplification is the only contingent alternative and so is excluded. -/
theorem sda_consequent_disjunct
    (h : ∃ w ∈ closestImp ord (p ∪ q) p, w ∉ closestImp ord q p) :
    exhᴵᴱ⁺ᴵᴵ (sdaAlts ord p q p) (closestImp ord (p ∪ q) p) =
      closestImp ord (p ∪ q) p \ closestImp ord q p := by
  refine exhII_eq_diff_of_forall_subset (by simp [sdaAlts]) (fun x hx hne ↦ ?_) h
  simp only [sdaAlts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact fun _ _ ↦ by rw [closestImp_eq_univ_of_subset le_rfl]; trivial
  · exact absurd rfl hne
  · exact fun _ _ ↦ by rw [closestImp_eq_univ_of_subset Set.inter_subset_left]; trivial

variable (ord p q r) in
/-- The alternatives of `(Exh(p ∨ q) ∨ (p ∧ q)) → r`, the *or both* antecedent parsed with an
embedded exhaustifier by Hurford's constraint (80), are the antecedent's three cells. -/
def orBothAlts : Set (Set W) :=
  {closestImp ord (p ∪ q) r, closestImp ord (p \ q) r,
    closestImp ord (q \ p) r, closestImp ord (p ∩ q) r}

/-- With the antecedent's cells as alternatives, `(p ∨ q) → r` asserts the conjunctive conditional
(82). -/
theorem orBoth [∀ w, Std.Total (ord w).le]
    (h₁ : ∃ w ∈ closestImp ord (p ∪ q) r ∩ closestImp ord (p \ q) r,
      w ∉ closestImp ord (q \ p) r ∪ closestImp ord (p ∩ q) r)
    (h₂ : ∃ w ∈ closestImp ord (p ∪ q) r ∩ closestImp ord (q \ p) r,
      w ∉ closestImp ord (p \ q) r ∪ closestImp ord (p ∩ q) r)
    (h₃ : ∃ w ∈ closestImp ord (p ∪ q) r ∩ closestImp ord (p ∩ q) r,
      w ∉ closestImp ord (p \ q) r ∪ closestImp ord (q \ p) r)
    (h : ∃ w ∈ closestImp ord (p ∪ q) r, w ∈ closestImp ord (p \ q) r ∧
      w ∈ closestImp ord (q \ p) r ∧ w ∈ closestImp ord (p ∩ q) r) :
    exhᴵᴱ⁺ᴵᴵ (orBothAlts ord p q r) (closestImp ord (p ∪ q) r) =
      closestImp ord (p ∪ q) r ∩ closestImp ord (p \ q) r ∩
        closestImp ord (q \ p) r ∩ closestImp ord (p ∩ q) r := by
  have hcov : closestImp ord (p ∪ q) r ⊆
      ⋃ i, ![closestImp ord (p \ q) r, closestImp ord (q \ p) r,
        closestImp ord (p ∩ q) r] i := by
    intro w hw
    have hpq : p ∪ q = p \ q ∪ (q \ p ∪ p ∩ q) := by
      ext x; by_cases hp : x ∈ p <;> by_cases hq : x ∈ q <;> simp [hp, hq]
    rw [hpq] at hw
    rcases mem_closestImp_or_of_mem_union hw with h | h
    · exact Set.mem_iUnion.2 ⟨0, h⟩
    rcases mem_closestImp_or_of_mem_union h with h | h
    · exact Set.mem_iUnion.2 ⟨1, h⟩
    · exact Set.mem_iUnion.2 ⟨2, h⟩
  have hA : orBothAlts ord p q r = insert (closestImp ord (p ∪ q) r)
      (Set.range ![closestImp ord (p \ q) r, closestImp ord (q \ p) r,
        closestImp ord (p ∩ q) r]) := by
    simp only [orBothAlts, Matrix.range_cons, Matrix.range_empty, Set.singleton_union,
      Set.union_empty]
  have h' : (⋂ i, ![closestImp ord (p \ q) r, closestImp ord (q \ p) r,
      closestImp ord (p ∩ q) r] i) = closestImp ord (p \ q) r ∩
        (closestImp ord (q \ p) r ∩ closestImp ord (p ∩ q) r) := by
    ext w; simp [Fin.forall_fin_succ]
  rw [hA, exhII_insert_range hcov ?_ ?_, h', Set.inter_assoc, Set.inter_assoc]
  · intro i
    fin_cases i
    · exact h₁.imp fun w h ↦ ⟨h.1.1, by simpa [Fin.forall_fin_succ, not_or] using h.2⟩
    · exact h₂.imp fun w h ↦ ⟨h.1.1, by simpa [Fin.forall_fin_succ, not_or] using h.2⟩
    · exact h₃.imp fun w h ↦ ⟨h.1.1, by simpa [Fin.forall_fin_succ, not_or] using h.2⟩
  · exact h'.symm ▸ h

end Simplification

/-! ### The switches -/

/-- A world of [ciardelli-zhang-champollion-2018]'s scenario records whether each switch is up,
and the wiring of the light. -/
structure Switch where
  up₁ : Bool
  up₂ : Bool
  light : Bool → Bool → Bool
  deriving DecidableEq, Fintype

namespace Switch

open Conditional

/-- Worlds with a different wiring are farther than any with the same; among the latter,
distance is the number of switches in another position. -/
def rank (w₀ w : Switch) : ℕ :=
  (if w.light = w₀.light then 0 else 4) + (if w.up₁ = w₀.up₁ then 0 else 1) +
    (if w.up₂ = w₀.up₂ then 0 else 1)

/-- Similarity to `w₀`, ordered by `rank`. -/
abbrev sim (w₀ : Switch) : Preorder Switch := Preorder.lift (rank w₀)

/-- Switch A is down. -/
abbrev down₁ : Set Switch := {w | w.up₁ = false}

/-- Switch B is down. -/
abbrev down₂ : Set Switch := {w | w.up₂ = false}

/-- The light is off. -/
abbrev off : Set Switch := {w | w.light w.up₁ w.up₂ = false}

/-- Both switches up, and the light on exactly when the switches agree. -/
def actual : Switch := ⟨true, true, fun x y ↦ x == y⟩

-- (76)
theorem sda_actual :
    actual ∈ exhᴵᴱ⁺ᴵᴵ (sdaAlts sim down₁ down₂ off)
      (closestImp sim (down₁ ∪ down₂) off) := by
  rw [sda ⟨⟨false, true, fun x y ↦ !x && !y⟩, by decide⟩
    ⟨⟨true, false, fun x y ↦ !x && !y⟩, by decide⟩ ⟨actual, by decide⟩]
  decide

-- (78)
theorem orBoth_actual :
    actual ∉ exhᴵᴱ⁺ᴵᴵ (orBothAlts sim down₁ down₂ off)
      (closestImp sim (down₁ ∪ down₂) off) := by
  rw [orBoth ⟨⟨false, true, fun x y ↦ x || !y⟩, by decide⟩
    ⟨⟨true, false, fun x y ↦ y || !x⟩, by decide⟩ ⟨⟨false, false, fun x y ↦ x || y⟩, by decide⟩
    ⟨⟨true, true, fun x y ↦ x && y⟩, by decide⟩]
  decide

end Switch

/-! ### Free choice under quantifiers -/

section Quantified

variable {D : Type*} [Nonempty D] (P Q B : D → Set W)

/-- The alternatives of `∀x(Px ∨ Qx)` (41) replace the disjunction by its disjuncts and by
their conjunctive counterpart `B`, and the universal by the existential. -/
def universalAlts : Set (Set W) :=
  {⋂ x, P x ∪ Q x, ⋂ x, P x, ⋂ x, Q x, ⋂ x, B x, ⋃ x, P x ∪ Q x, ⋃ x, P x, ⋃ x, Q x, ⋃ x, B x}

variable {P Q B}

/-- Given the four witnessing worlds, `∀x(Px ∨ Qx)` strengthens to universal free choice `∀x Px ∧ ∀x
Qx ∧ ¬∃x Bx` (44), of which (36) is the modal instance. -/
theorem universalFreeChoice (hB : ∀ x, B x ⊆ P x ∩ Q x)
    (h₁ : ∃ w, (∀ x, w ∈ P x) ∧ ∀ x, w ∉ Q x) (h₂ : ∃ w, (∀ x, w ∈ Q x) ∧ ∀ x, w ∉ P x)
    (h₃ : ∃ w, (∀ x, w ∈ P x ∪ Q x) ∧ (∀ x, w ∉ B x) ∧ (∃ x, w ∉ P x) ∧ ∃ x, w ∉ Q x)
    (h : ∃ w, (∀ x, w ∈ P x) ∧ (∀ x, w ∈ Q x) ∧ ∀ x, w ∉ B x) :
    exhᴵᴱ⁺ᴵᴵ (universalAlts P Q B) (⋂ x, P x ∪ Q x) = ((⋂ x, P x) ∩ ⋂ x, Q x) \ ⋃ x, B x := by
  rw [universalAlts, exhII_quantified]
  · rw [Set.inter_assoc, Set.inter_eq_right.2]
    exact fun w hw ↦ Set.mem_iInter.2 fun x ↦ .inl (Set.mem_iInter.1 hw.1 x)
  · exact Set.iInter_subset_iUnion
  · exact Set.iInter_subset_iUnion
  · exact Set.iInter_subset_iUnion
  · exact Set.iUnion_mono fun _ ↦ Set.subset_union_left
  · exact Set.iUnion_mono fun _ ↦ Set.subset_union_right
  · exact Set.subset_inter (Set.iUnion_mono fun x ↦ (hB x).trans Set.inter_subset_left)
      (Set.iUnion_mono fun x ↦ (hB x).trans Set.inter_subset_right)
  · exact fun w hw ↦ Set.mem_iInter.2 fun x ↦ (Set.mem_iInter.1 hw.1 x).resolve_right
      fun h ↦ hw.2 (Set.mem_iUnion.2 ⟨x, h⟩)
  · exact fun w hw ↦ Set.mem_iInter.2 fun x ↦ (Set.mem_iInter.1 hw.1 x).resolve_left
      fun h ↦ hw.2 (Set.mem_iUnion.2 ⟨x, h⟩)
  · exact h₁.imp fun w hw ↦ ⟨Set.mem_iInter.2 fun x ↦ .inl (hw.1 x), by simpa using hw.2⟩
  · exact h₂.imp fun w hw ↦ ⟨Set.mem_iInter.2 fun x ↦ .inr (hw.1 x), by simpa using hw.2⟩
  · obtain ⟨w, hPQ, hB', ⟨y, hy⟩, ⟨z, hz⟩⟩ := h₃
    refine ⟨w, ⟨⟨Set.mem_iInter.2 hPQ, Set.mem_iUnion.2 ⟨z, (hPQ z).resolve_right hz⟩⟩,
      Set.mem_iUnion.2 ⟨y, (hPQ y).resolve_left hy⟩⟩, ?_⟩
    simp only [Set.mem_union, Set.mem_iInter, Set.mem_iUnion, not_or, not_forall, not_exists]
    exact ⟨⟨⟨y, hy⟩, ⟨z, hz⟩⟩, hB'⟩
  · exact h.imp fun w hw ↦ ⟨⟨⟨Set.mem_iInter.2 fun x ↦ .inl (hw.1 x), Set.mem_iInter.2 hw.1⟩,
      Set.mem_iInter.2 hw.2.1⟩, by simpa using hw.2.2⟩

section Negative

variable (R : SetRel W W) (p q : D → Set W)

/-- The alternatives of `¬∃x □(px ∧ qx)`, *no student is required to solve both* (46), replace
the conjunction by its conjuncts and their disjunction, and *no* by *not every*. -/
def negativeUniversalAlts : Set (Set W) :=
  {(⋃ x, R.core (p x ∩ q x))ᶜ, (⋃ x, R.core (p x))ᶜ, (⋃ x, R.core (q x))ᶜ,
    (⋃ x, R.core (p x ∪ q x))ᶜ, (⋂ x, R.core (p x ∩ q x))ᶜ, (⋂ x, R.core (p x))ᶜ,
    (⋂ x, R.core (q x))ᶜ, (⋂ x, R.core (p x ∪ q x))ᶜ}

variable {R p q}

/-- Given the corresponding worlds, `¬∃x □(px ∧ qx)` strengthens to negative universal free choice
`¬∃x □px ∧ ¬∃x □qx ∧ ∀x □(px ∨ qx)` (47). It is universal free choice for `¬□px ∨ ¬□qx`. -/
theorem negativeUniversalFreeChoice
    (h₁ : ∃ w, (∀ x, w ∉ R.core (p x)) ∧ ∀ x, w ∈ R.core (q x))
    (h₂ : ∃ w, (∀ x, w ∉ R.core (q x)) ∧ ∀ x, w ∈ R.core (p x))
    (h₃ : ∃ w, (∀ x, w ∈ R.core (p x ∪ q x)) ∧ (∀ x, w ∉ R.core (p x ∩ q x)) ∧
      (∃ x, w ∈ R.core (p x)) ∧ ∃ x, w ∈ R.core (q x))
    (h : ∃ w, (∀ x, w ∉ R.core (p x)) ∧ (∀ x, w ∉ R.core (q x)) ∧ ∀ x, w ∈ R.core (p x ∪ q x)) :
    exhᴵᴱ⁺ᴵᴵ (negativeUniversalAlts R p q) (⋃ x, R.core (p x ∩ q x))ᶜ =
      ((⋃ x, R.core (p x))ᶜ ∩ (⋃ x, R.core (q x))ᶜ) ∩ ⋂ x, R.core (p x ∪ q x) := by
  have hA : negativeUniversalAlts R p q = universalAlts (fun x ↦ (R.core (p x))ᶜ)
      (fun x ↦ (R.core (q x))ᶜ) fun x ↦ (R.core (p x ∪ q x))ᶜ := by
    simp only [negativeUniversalAlts, universalAlts, core_inter, Set.compl_iUnion, Set.compl_iInter,
      Set.compl_inter]
  have hφ : (⋃ x, R.core (p x ∩ q x))ᶜ = ⋂ x, (R.core (p x))ᶜ ∪ (R.core (q x))ᶜ := by
    simp only [core_inter, Set.compl_iUnion, Set.compl_inter]
  rw [hA, hφ, universalFreeChoice]
  · simp only [Set.compl_iUnion, ← Set.compl_iInter, sdiff_compl]
  · exact fun x ↦ Set.subset_inter
      (Set.compl_subset_compl.2 (core_mono Set.subset_union_left))
      (Set.compl_subset_compl.2 (core_mono Set.subset_union_right))
  · simpa only [Set.mem_compl_iff, not_not] using h₁
  · simpa only [Set.mem_compl_iff, not_not] using h₂
  · simpa only [core_inter, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, not_and_or,
      not_not, and_left_comm] using h₃
  · simpa only [Set.mem_compl_iff, not_not] using h

end Negative

section OverUniversal

variable (R : SetRel W W) (p q : D → Set W)

/-- The alternatives of `◇∀x(px ∨ qx)` (55). -/
def overUniversalAlts : Set (Set W) :=
  {R.preimage (⋂ x, p x ∪ q x), R.preimage (⋂ x, p x), R.preimage (⋂ x, q x),
    R.preimage (⋂ x, p x ∩ q x), R.preimage (⋃ x, p x ∪ q x), R.preimage (⋃ x, p x),
    R.preimage (⋃ x, q x), R.preimage (⋃ x, p x ∩ q x)}

variable {R p q}

/-- Given the corresponding worlds, `◇∀x(px ∨ qx)` strengthens to `◇∀x px ∧ ◇∀x qx ∧ ¬◇∃x(px ∧ qx)`
(57), [nouwen-2017]'s case. -/
theorem freeChoiceOverUniversal
    (h₁ : ∃ w ∈ R.preimage (⋂ x, p x), w ∉ R.preimage (⋃ x, q x))
    (h₂ : ∃ w ∈ R.preimage (⋂ x, q x), w ∉ R.preimage (⋃ x, p x))
    (h₃ : ∃ w ∈ R.preimage (⋂ x, p x ∪ q x) ∩ R.preimage (⋃ x, p x) ∩ R.preimage (⋃ x, q x),
      w ∉ R.preimage (⋂ x, p x) ∪ R.preimage (⋂ x, q x) ∪ R.preimage (⋃ x, p x ∩ q x))
    (h : ∃ w ∈ R.preimage (⋂ x, p x) ∩ R.preimage (⋂ x, q x), w ∉ R.preimage (⋃ x, p x ∩ q x)) :
    exhᴵᴱ⁺ᴵᴵ (overUniversalAlts R p q) (R.preimage (⋂ x, p x ∪ q x)) =
      (R.preimage (⋂ x, p x) ∩ R.preimage (⋂ x, q x)) \ R.preimage (⋃ x, p x ∩ q x) := by
  have hφ : R.preimage (⋂ x, p x) ⊆ R.preimage (⋂ x, p x ∪ q x) :=
    preimage_mono (Set.iInter_mono fun x ↦ Set.subset_union_left)
  have hφ' : R.preimage (⋂ x, q x) ⊆ R.preimage (⋂ x, p x ∪ q x) :=
    preimage_mono (Set.iInter_mono fun x ↦ Set.subset_union_right)
  have he₁ : R.preimage (⋂ x, p x) ⊆ R.preimage (⋃ x, p x) :=
    preimage_mono Set.iInter_subset_iUnion
  have he₂ : R.preimage (⋂ x, q x) ⊆ R.preimage (⋃ x, q x) :=
    preimage_mono Set.iInter_subset_iUnion
  rw [overUniversalAlts, exhII_quantified he₁ he₂]
  · rw [Set.inter_assoc, Set.inter_eq_right.2 (Set.inter_subset_left.trans hφ)]
  · exact preimage_mono Set.iInter_subset_iUnion
  · exact preimage_mono (Set.iUnion_mono fun _ ↦ Set.subset_union_left)
  · exact preimage_mono (Set.iUnion_mono fun _ ↦ Set.subset_union_right)
  · exact Set.subset_inter (preimage_mono (Set.iUnion_mono fun _ ↦ Set.inter_subset_left))
      (preimage_mono (Set.iUnion_mono fun _ ↦ Set.inter_subset_right))
  · exact fun w ⟨⟨v, hv, hwv⟩, hn⟩ ↦ ⟨v, Set.mem_iInter.2 fun x ↦
      (Set.mem_iInter.1 hv x).resolve_right fun h ↦ hn ⟨v, Set.mem_iUnion.2 ⟨x, h⟩, hwv⟩, hwv⟩
  · exact fun w ⟨⟨v, hv, hwv⟩, hn⟩ ↦ ⟨v, Set.mem_iInter.2 fun x ↦
      (Set.mem_iInter.1 hv x).resolve_left fun h ↦ hn ⟨v, Set.mem_iUnion.2 ⟨x, h⟩, hwv⟩, hwv⟩
  · exact h₁.imp fun _ h ↦ ⟨hφ h.1, h.2⟩
  · exact h₂.imp fun _ h ↦ ⟨hφ' h.1, h.2⟩
  · exact h₃
  · exact h.imp fun _ h ↦ ⟨⟨⟨hφ h.1.1, h.1.1⟩, h.1.2⟩, h.2⟩

end OverUniversal

end Quantified

/-! ### Simplification with *most* -/

section Most

variable {D : Type*} [DecidableEq D]

/-- `Most P S` says that more than half of `P` lies in `S` (86). -/
def Most (P S : Finset D) : Prop := P.card < 2 * (P ∩ S).card

/-- `Overlaps P S` says that `P` and `S` meet. -/
def Overlaps (P S : Finset D) : Prop := (P ∩ S).Nonempty

variable {P Q S : Finset D}

theorem Most.overlaps (h : Most P S) : Overlaps P S :=
  Finset.card_pos.1 (by unfold Most at h; omega)

theorem Overlaps.of_inter_left (h : Overlaps (P ∩ Q) S) : Overlaps P S :=
  h.mono (Finset.inter_subset_inter_right Finset.inter_subset_left)

theorem Overlaps.of_inter_right (h : Overlaps (P ∩ Q) S) : Overlaps Q S :=
  h.mono (Finset.inter_subset_inter_right Finset.inter_subset_right)

theorem overlaps_union_iff : Overlaps (P ∪ Q) S ↔ Overlaps P S ∨ Overlaps Q S := by
  simp only [Overlaps, Finset.union_inter_distrib_right, Finset.union_nonempty]

theorem Most.of_union (h : Most (P ∪ Q) S) (hQ : ¬ Overlaps Q S) : Most P S := by
  have h₁ : (P ∪ Q) ∩ S = P ∩ S := by
    rw [Finset.union_inter_distrib_right, Finset.not_nonempty_iff_eq_empty.1 hQ,
      Finset.union_empty]
  have h₂ := Finset.card_le_card (Finset.subset_union_left (s₁ := P) (s₂ := Q))
  unfold Most at h ⊢
  rw [h₁] at h
  omega

theorem Most.of_union_right (h : Most (P ∪ Q) S) (hP : ¬ Overlaps P S) : Most Q S :=
  (Finset.union_comm P Q ▸ h).of_union hP

variable (P Q S : W → Finset D)

/-- The alternatives of `most(P ∪ Q)(S)` (87) replace the disjunctive restrictor by its
disjuncts and their intersection, and *most* by *some*. -/
def mostAlts : Set (Set W) :=
  {{w | Most (P w ∪ Q w) (S w)}, {w | Most (P w) (S w)}, {w | Most (Q w) (S w)},
    {w | Most (P w ∩ Q w) (S w)}, {w | Overlaps (P w ∪ Q w) (S w)}, {w | Overlaps (P w) (S w)},
    {w | Overlaps (Q w) (S w)}, {w | Overlaps (P w ∩ Q w) (S w)}}

variable {P Q S}

/-- Given the four witnessing worlds, `most(P ∪ Q)(S)` strengthens to `most(P)(S) ∧ most(Q)(S) ∧
¬some(P ∩ Q)(S)` (89). -/
theorem simplificationMost
    (h₁ : ∃ w, Most (P w ∪ Q w) (S w) ∧ Most (P w) (S w) ∧ ¬ Overlaps (Q w) (S w))
    (h₂ : ∃ w, Most (P w ∪ Q w) (S w) ∧ Most (Q w) (S w) ∧ ¬ Overlaps (P w) (S w))
    (h₃ : ∃ w, Most (P w ∪ Q w) (S w) ∧ ¬ Most (P w) (S w) ∧ ¬ Most (Q w) (S w) ∧
      Overlaps (P w) (S w) ∧ Overlaps (Q w) (S w) ∧ ¬ Overlaps (P w ∩ Q w) (S w))
    (h : ∃ w, Most (P w ∪ Q w) (S w) ∧ Most (P w) (S w) ∧ Most (Q w) (S w) ∧
      ¬ Overlaps (P w ∩ Q w) (S w)) :
    exhᴵᴱ⁺ᴵᴵ (mostAlts P Q S) {w | Most (P w ∪ Q w) (S w)} =
      ({w | Most (P w ∪ Q w) (S w)} ∩ {w | Most (P w) (S w)} ∩ {w | Most (Q w) (S w)}) \
        {w | Overlaps (P w ∩ Q w) (S w)} := by
  refine exhII_quantified (fun _ ↦ Most.overlaps) (fun _ ↦ Most.overlaps) (fun _ ↦ Most.overlaps)
    (fun _ h ↦ overlaps_union_iff.2 (.inl h)) (fun _ h ↦ overlaps_union_iff.2 (.inr h))
    (fun _ h ↦ ⟨h.of_inter_left, h.of_inter_right⟩) (fun _ h ↦ h.1.of_union h.2)
    (fun _ h ↦ h.1.of_union_right h.2) (h₁.imp fun _ h ↦ ⟨h.1, h.2.2⟩)
    (h₂.imp fun _ h ↦ ⟨h.1, h.2.2⟩) ?_ (h.imp fun _ h ↦ ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩)
  obtain ⟨w, hPQ, hP, hQ, hP', hQ', hB⟩ := h₃
  exact ⟨w, ⟨⟨hPQ, hP'⟩, hQ'⟩, fun h ↦ h.elim (·.elim hP hQ) hB⟩

end Most

end BarLevFox2020
