module

public import Linglib.Semantics.Possession.Relationalizer
public import Linglib.Semantics.Quantifier.Individual
public import Linglib.Semantics.Quantifier.QuantityInvariant

/-!
# Possessive quantifiers

A possessive determiner such as *most students'* denotes a generalized quantifier built from a
possessor quantifier `Q₁` with restriction `C`, a quantifier `Q₂` over the possessed objects, and a
possession relation `R`. Only the members of `C` that possess something in the restrictor count, so
*most students' rackets are cheap* is about the students who own rackets. A possessor noun phrase
such as *John* gives a variant that takes a quantifier in place of `Q₁` and `C`. As a function of
the possessor, the variant commutes with all Boolean operations, so the individual possessors
determine it.

## Main definitions

* `Possession.Poss`: `Poss Q₁ C Q₂ R A B ↔ Q₁ (C ∩ dom A R) {x | Q₂ (π A R x) B}`.
* `Possession.PossNP`: `PossNP Q Q₂ R A B ↔ Q (dom A R ∩ {x | Q₂ (π A R x) B})`.
* `Possession.possNPHom`: `PossNP` as a complete lattice homomorphism in the possessor.

## Main results

* `Quantifier.Det.Conservative.poss`: `Poss Q₁ C Q₂ R` is conservative if `Q₂` is.
* `Quantifier.Det.ScopeMonotone.poss` and its variants: `Poss` is scope monotone in the product of
  the directions of `Q₁` and `Q₂`.
* `Quantifier.Det.QuantityInvariant.poss`: for quantity-invariant `Q₁` and `Q₂`, permuting `C`, `R`,
  the restrictor, and the scope together does not change `Poss`.
* `Possession.poss_eq_possNP_restrict`: `Poss Q₁ C = PossNP (Q₁ C)` for symmetric conservative `Q₁`.
* `Possession.eq_possNPHom_iff`: `PossNP` is the only complete lattice homomorphism with its values
  at the individuals.
* `Possession.possNP_individual_the`: `PossNP` at an individual with the definite as `Q₂` is the
  definite over the relationalized noun.
* `Possession.possNP_the_univ_iff_the_iff`: the definite over the possessed inside the scope of the
  possessor agrees with the definite outside it for every relation iff the possessor is an
  individual or holds of no set.
* `Possession.possNP_individual_the_iff_of_subset`: weakening the relation keeps the referent of a
  definite possessive iff the possessor has no further possessed item under the weaker relation.

## Implementation notes

The possession relation is a family `R : ι → Set α` of sets of possessed objects, as for the
relationalizer, so the possessors and the possessed may have different types. Peters and Westerståhl
write `R` as a binary relation on one universe and `R x` as its set of successors of `x`.

Restricting the possessors to `dom A R` is what Barker calls narrowing. `Poss` narrows both
arguments of `Q₁` when `Q₁` is conservative, and `PossNP` narrows only the scope. The quantifier
`Q₂` of a bare possessive such as *John's bikes* is a parameter.

## References

* [barker-1995]
* [peters-westerstahl-2006]
-/

@[expose] public section

namespace Possession

open Quantifier Quantifier.Det

variable {ι α : Type*}

/-! ### Possessive operators -/

/-- The possessive quantifier of a possessor quantifier `Q₁` with restriction `C`, under which *[Q₁
C]'s A are B* holds iff `Q₁` relates the `C`s that possess some `A` to the `x` with `Q₂ (π A R x) B`
([peters-westerstahl-2006], (7.30)). -/
def Poss (Q₁ : Det ι) (C : Set ι) (Q₂ : Det α) (R : ι → Set α) : Det α :=
  fun A B ↦ Q₁ (C ∩ dom A R) {x | Q₂ (π A R x) B}

/-- The possessive quantifier of a possessor noun phrase `Q`, under which *[Q]'s A are B* holds iff
`Q` holds of the `x` that possess some `A` and satisfy `Q₂ (π A R x) B` ([peters-westerstahl-2006],
(7.45)). -/
def PossNP (Q : Quantifier ι) (Q₂ : Det α) (R : ι → Set α) : Det α :=
  fun A B ↦ Q (dom A R ∩ {x | Q₂ (π A R x) B})

/-! ### Conservativity -/

theorem _root_.Quantifier.Det.Conservative.poss {Q₂ : Det α} (h₂ : Q₂.Conservative) (Q₁ : Det ι)
    (C : Set ι) (R : ι → Set α) : (Poss Q₁ C Q₂ R).Conservative := fun _ _ ↦
  iff_of_eq (congrArg (Q₁ _) (Set.ext fun _ ↦
    h₂.congr_scope fun _ hy ↦ (and_iff_right hy.1).symm))

theorem _root_.Quantifier.Det.Conservative.possNP {Q₂ : Det α} (h₂ : Q₂.Conservative)
    (Q : Quantifier ι) (R : ι → Set α) : (PossNP Q Q₂ R).Conservative := fun _ _ ↦
  iff_of_eq (congrArg Q (Set.ext fun _ ↦ and_congr_right fun _ ↦
    h₂.congr_scope fun _ hy ↦ (and_iff_right hy.1).symm))

/-! ### Negation -/

theorem compl_poss (Q₁ : Det ι) (C : Set ι) (Q₂ : Det α) (R : ι → Set α) :
    (Poss Q₁ C Q₂ R)ᶜ = Poss Q₁ᶜ C Q₂ R := rfl

theorem innerNeg_poss (Q₁ : Det ι) (C : Set ι) (Q₂ : Det α) (R : ι → Set α) :
    (Poss Q₁ C Q₂ R).innerNeg = Poss Q₁ C Q₂.innerNeg R := rfl

/-! ### Scope monotonicity

`Poss Q₁ C Q₂ R` is upward monotone in its scope when `Q₁` and `Q₂` are monotone in the same
direction, and downward monotone when they are monotone in opposite directions. -/

section Monotone

variable {Q₁ : Det ι} {Q₂ : Det α} (C : Set ι) (R : ι → Set α)

theorem _root_.Quantifier.Det.ScopeMonotone.poss (h₁ : ScopeMonotone Q₁)
    (h₂ : ScopeMonotone Q₂) : ScopeMonotone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

theorem _root_.Quantifier.Det.ScopeMonotone.poss_scopeAntitone (h₁ : ScopeMonotone Q₁)
    (h₂ : ScopeAntitone Q₂) : ScopeAntitone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

theorem _root_.Quantifier.Det.ScopeAntitone.poss (h₁ : ScopeAntitone Q₁)
    (h₂ : ScopeAntitone Q₂) : ScopeMonotone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

theorem _root_.Quantifier.Det.ScopeAntitone.poss_scopeMonotone (h₁ : ScopeAntitone Q₁)
    (h₂ : ScopeMonotone Q₂) : ScopeAntitone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

end Monotone

/-! ### Narrowing -/

theorem poss_eq_possNP_restrict {Q₁ : Det ι} (hSym : Std.Symm Q₁) (hCons : Q₁.Conservative)
    (C : Set ι) (Q₂ : Det α) (R : ι → Set α) :
    Poss Q₁ C Q₂ R = PossNP (Q₁ C) Q₂ R :=
  funext fun _ ↦ funext fun _ ↦
    propext (hCons.symm_iff_intersective.1 hSym _ _ _ _ (Set.inter_assoc _ _ _))

/-! ### Individual possessors -/

theorem possNP_individual_iff {Q₂ : Det α} {R : ι → Set α} {a : ι} {A B : Set α} :
    PossNP (individual a) Q₂ R A B ↔ a ∈ dom A R ∧ Q₂ (π A R a) B :=
  Iff.rfl

theorem poss_some_singleton (a : ι) (Q₂ : Det α) (R : ι → Set α) :
    Poss Det.some {a} Q₂ R = PossNP (individual a) Q₂ R := by
  rw [poss_eq_possNP_restrict symm_some conservative_some, some_singleton]

theorem possNP_individual_the {R : ι → Set α} {a : ι} {A B : Set α} :
    PossNP (individual a) the R A B ↔ the (π A R a) B :=
  ⟨And.right, fun h ↦ ⟨h.elim fun x hx ↦ ⟨x, (hx.1 x).2 rfl⟩, h⟩⟩

/-- Weakening the relation keeps the referent of a definite possessive iff the possessor stands in
the weaker relation to no further `A`. -/
theorem possNP_individual_the_iff_of_subset {R R' : ι → Set α} {a : ι} {A B : Set α}
    (hR : R a ⊆ R' a) (h : PossNP (individual a) the R A B) :
    PossNP (individual a) the R' A B ↔ A ∩ R' a ⊆ R a := by
  rw [possNP_individual_the, the_iff] at h ⊢
  obtain ⟨⟨x, ⟨hxA, hx⟩, huniq⟩, hB⟩ := h
  refine ⟨fun ⟨⟨z, _, hz⟩, _⟩ y hy ↦ ?_, fun h ↦ ⟨⟨x, ⟨hxA, hR hx⟩, fun y hy ↦
    huniq y ⟨hy.1, h hy⟩⟩, fun y hy ↦ hB ⟨hy.1, h hy⟩⟩⟩
  exact (hz y hy).trans (hz x ⟨hxA, hR hx⟩).symm ▸ hx

/-! ### Boolean operations on the possessor -/

/-- `PossNP` as a complete lattice homomorphism from possessors to determiner denotations. -/
def possNPHom (Q₂ : Det α) (R : ι → Set α) : CompleteLatticeHom (Quantifier ι) (Det α) where
  toFun Q := PossNP Q Q₂ R
  map_sInf' S := by ext A B; simp [PossNP]
  map_sSup' S := by ext A B; simp [PossNP]

@[simp] theorem possNPHom_apply (Q₂ : Det α) (R : ι → Set α) (Q : Quantifier ι) :
    possNPHom Q₂ R Q = PossNP Q Q₂ R := rfl

/-- A complete lattice homomorphism from possessors to determiner denotations is `PossNP` iff it
agrees with it at every individual possessor. -/
theorem eq_possNPHom_iff {F : CompleteLatticeHom (Quantifier ι) (Det α)} {Q₂ : Det α}
    {R : ι → Set α} :
    F = possNPHom Q₂ R ↔ ∀ a, F (individual a) = PossNP (individual a) Q₂ R :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ completeLatticeHom_ext h⟩

/-! ### The scope of the definite -/

theorem possNP_the_univ {Q : Quantifier ι} {R : ι → Set α} {B : Set α} :
    PossNP Q the R Set.univ B ↔ Q {u | the (R u) B} := by
  have h : ∀ u, π Set.univ R u = R u := fun u ↦ Set.univ_inter _
  simp only [PossNP, h]
  refine iff_of_eq (congrArg Q (Set.inter_eq_right.2 fun u ⟨x, hx, _⟩ ↦ ?_))
  exact ⟨x, trivial, (hx x).2 rfl⟩

/-- The definite over the possessed inside the scope of the possessor agrees with the definite
outside it, for every relation, iff the possessor is an individual or holds of no set. -/
theorem possNP_the_univ_iff_the_iff {Q : Quantifier α} :
    (∀ (R : α → Set α) B, PossNP Q the R Set.univ B ↔ the {y | Q {u | y ∈ R u}} B) ↔
      (∀ B, ¬ Q B) ∨ ∃ a, Q = individual a := by
  simp only [possNP_the_univ]
  constructor
  · intro h
    have key (B) : Q B ↔ the {y | Q {y}} B := by
      have hB := h (fun u ↦ {u}) B
      have e₁ : {u | the {u} B} = B := Set.ext fun u ↦
        ⟨fun ⟨x, hx, hxB⟩ ↦ (hx u).1 rfl ▸ hxB, fun hu ↦ ⟨u, fun _ ↦ .rfl, hu⟩⟩
      have e₂ (y : α) : {u | y ∈ ({u} : Set α)} = {y} := Set.ext fun u ↦ eq_comm
      simpa only [e₁, e₂] using hB
    refine or_iff_not_imp_left.2 fun hQ ↦ ?_
    obtain ⟨B, hB⟩ := not_forall_not.1 hQ
    obtain ⟨a, ha, -⟩ := (key B).1 hB
    refine ⟨a, funext fun C ↦ propext ((key C).trans ⟨?_, fun hC ↦ ⟨a, ha, hC⟩⟩)⟩
    rintro ⟨x, hx, hxC⟩
    exact ((hx a).1 ((ha a).2 rfl) : a = x) ▸ hxC
  · rintro (h | ⟨a, rfl⟩) R B
    · exact iff_of_false (h _) fun ⟨x, hx, _⟩ ↦ h _ ((hx x).2 rfl)
    · exact Iff.rfl

/-! ### Quantity invariance

A possessive quantifier is not quantity invariant in general, since `C` and `R` are fixed. The
operation that also takes `C` and `R` as arguments is. -/

/-- If `Q₁` and `Q₂` are quantity invariant, permuting the possessors and the possessed throughout
does not change `Poss` ([peters-westerstahl-2006], §9.2.3). -/
theorem _root_.Quantifier.Det.QuantityInvariant.poss {Q₁ : Det ι} {Q₂ : Det α}
    (h₁ : Q₁.QuantityInvariant) (h₂ : Q₂.QuantityInvariant) (τ : Equiv.Perm ι) (σ : Equiv.Perm α)
    (C : Set ι) (R : ι → Set α) (A B : Set α) :
    Poss Q₁ (τ ⁻¹' C) Q₂ (fun x ↦ σ ⁻¹' R (τ x)) (σ ⁻¹' A) (σ ⁻¹' B) ↔ Poss Q₁ C Q₂ R A B := by
  have hdom : dom (σ ⁻¹' A) (fun x ↦ σ ⁻¹' R (τ x)) = τ ⁻¹' dom A R :=
    Set.ext fun x ↦ σ.surjective.nonempty_preimage (s := A ∩ R (τ x))
  have hscope : {x | Q₂ (π (σ ⁻¹' A) (fun x ↦ σ ⁻¹' R (τ x)) x) (σ ⁻¹' B)} =
      τ ⁻¹' {x | Q₂ (π A R x) B} := Set.ext fun x ↦ h₂ σ (A ∩ R (τ x)) B
  rw [Poss, hdom, hscope]
  exact h₁ τ (C ∩ dom A R) _

theorem poss_not_quantityInvariant :
    ¬ (Poss (Det.some (α := Bool)) Set.univ Det.some fun _ ↦ {true}).QuantityInvariant := by
  intro h
  have hpos : Poss (Det.some (α := Bool)) Set.univ Det.some (fun _ ↦ {true}) {true} Set.univ :=
    ⟨true, ⟨trivial, true, rfl, rfl⟩, true, ⟨rfl, rfl⟩, trivial⟩
  obtain ⟨-, ⟨-, b, hb, rfl⟩, -⟩ := (h (Equiv.swap true false) {true} Set.univ).2 hpos
  exact absurd (show Equiv.swap true false true = true from hb) (by simp)

end Possession
