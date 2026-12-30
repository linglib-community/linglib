module

public import Linglib.Semantics.Possession.Relationalizer
public import Linglib.Semantics.Quantifier.Counting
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
* `Quantifier.Det.RestrictorAntitone.poss`, `Possession.poss_le_poss_of_scopeMonotone`, and their
  variants: the restrictor monotonicity of `Poss`, outright or among restrictors with the same
  possessors.
* `Quantifier.Det.UpSEMon.poss`, `Quantifier.Det.Intersective.poss`: smoothness of `Poss`.
* `Possession.not_upSEMon_poss_most_atLeast_two`: *at least two of most students'* is not smooth.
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

/-! ### Restrictor monotonicity

Enlarging the restrictor adds possessors and enlarges what each of them possesses, so the
restrictor monotonicity of `Poss Q₁ C Q₂ R` depends on `Q₁` in both arguments. If `Q₁` is monotone
in its scope only, shrinking the restrictor preserves `Poss` as long as every `C` that possesses
something still does. Peters and Westerståhl call this weak downward left monotonicity. -/

section RestrictorMonotone

variable {Q₁ : Det ι} {Q₂ : Det α} {C : Set ι} {R : ι → Set α} {A A' : Set α}

/-- *Some of at least five students'* is restrictor monotone. -/
theorem _root_.Quantifier.Det.RestrictorMonotone.poss (h₁ : Q₁.RestrictorMonotone)
    (h₁' : Q₁.ScopeMonotone) (h₂ : Q₂.RestrictorMonotone) : (Poss Q₁ C Q₂ R).RestrictorMonotone :=
  fun B _ _ hA h ↦ h₁ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) <|
    h₁' _ (fun x ↦ h₂ B (π_mono hA le_rfl x)) h

theorem _root_.Quantifier.Det.RestrictorMonotone.poss_restrictorAntitone
    (h₁ : Q₁.RestrictorMonotone) (h₁' : Q₁.ScopeAntitone) (h₂ : Q₂.RestrictorAntitone) :
    (Poss Q₁ C Q₂ R).RestrictorMonotone :=
  fun B _ _ hA h ↦ h₁ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) <|
    h₁' _ (fun x ↦ h₂ B (π_mono hA le_rfl x)) h

/-- *All of every professor's* is restrictor antitone. -/
theorem _root_.Quantifier.Det.RestrictorAntitone.poss (h₁ : Q₁.RestrictorAntitone)
    (h₁' : Q₁.ScopeMonotone) (h₂ : Q₂.RestrictorAntitone) : (Poss Q₁ C Q₂ R).RestrictorAntitone :=
  fun B _ _ hA h ↦ h₁ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) <|
    h₁' _ (fun x ↦ h₂ B (π_mono hA le_rfl x)) h

/-- *Some of at most three professors'* is restrictor antitone. -/
theorem _root_.Quantifier.Det.RestrictorAntitone.poss_restrictorMonotone
    (h₁ : Q₁.RestrictorAntitone) (h₁' : Q₁.ScopeAntitone) (h₂ : Q₂.RestrictorMonotone) :
    (Poss Q₁ C Q₂ R).RestrictorAntitone :=
  fun B _ _ hA h ↦ h₁ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) <|
    h₁' _ (fun x ↦ h₂ B (π_mono hA le_rfl x)) h

private theorem inter_dom_eq (hA : A' ⊆ A) (hdom : C ∩ dom A R ⊆ dom A' R) :
    C ∩ dom A' R = C ∩ dom A R :=
  (Set.inter_subset_inter_right C (dom_mono hA le_rfl)).antisymm
    (Set.subset_inter Set.inter_subset_left hdom)

/-- *All of most students'* is preserved by shrinking the restrictor if every student who
possesses something in the larger one possesses something in the smaller one. -/
theorem poss_le_poss_of_scopeMonotone (h₁ : Q₁.ScopeMonotone) (h₂ : Q₂.RestrictorAntitone)
    (hA : A' ⊆ A) (hdom : C ∩ dom A R ⊆ dom A' R) :
    Poss Q₁ C Q₂ R A ≤ Poss Q₁ C Q₂ R A' := fun B h ↦ by
  rw [Poss, inter_dom_eq hA hdom]
  exact h₁ _ (fun x ↦ h₂ B (π_mono hA le_rfl x)) h

/-- *Some of less than half of the professors'* is preserved by shrinking the restrictor if every
professor who possesses something in the larger one possesses something in the smaller one. -/
theorem poss_le_poss_of_scopeAntitone (h₁ : Q₁.ScopeAntitone) (h₂ : Q₂.RestrictorMonotone)
    (hA : A' ⊆ A) (hdom : C ∩ dom A R ⊆ dom A' R) :
    Poss Q₁ C Q₂ R A ≤ Poss Q₁ C Q₂ R A' := fun B h ↦ by
  rw [Poss, inter_dom_eq hA hdom]
  exact h₁ _ (fun x ↦ h₂ B (π_mono hA le_rfl x)) h

theorem _root_.Monotone.possNP {Q : Quantifier ι} (h : Monotone Q)
    (h₂ : Q₂.RestrictorMonotone) : (PossNP Q Q₂ R).RestrictorMonotone :=
  fun B _ _ hA ↦ h fun x hx ↦ ⟨dom_mono hA le_rfl hx.1, h₂ B (π_mono hA le_rfl x) hx.2⟩

/-- If all of John's dogs bark and John has a black dog, all of his black dogs bark. -/
theorem possNP_individual_le_of_mem_dom {a : ι} (h₂ : Q₂.RestrictorAntitone) (hA : A' ⊆ A)
    (ha : a ∈ dom A' R) : PossNP (individual a) Q₂ R A ≤ PossNP (individual a) Q₂ R A' :=
  fun B h ↦ ⟨ha, h₂ B (π_mono hA le_rfl a) h.2⟩

end RestrictorMonotone

/-! ### Smoothness

The cases where `Q₂` is a negative quantifier such as *none of* follow from these by
`innerNeg_poss`. -/

section Smooth

variable {Q₁ : Det ι} {Q₂ : Det α} {C : Set ι} {R : ι → Set α}

theorem _root_.Quantifier.Det.UpSEMon.poss (h₁ : Q₁.RestrictorMonotone) (h₁' : Q₁.ScopeMonotone)
    (h₂ : Q₂.UpSEMon) : (Poss Q₁ C Q₂ R).UpSEMon := fun _ B _ hA hB h ↦
  h₁ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) <|
    h₁' _ (fun x ↦ h₂ _ B _ (π_mono hA le_rfl x) fun _ hy ↦ ⟨hB ⟨hy.1.1, hy.2⟩, hy.1.2⟩) h

/-- *All of most professors'* is ↑SE monotone: a professor who possesses nothing in the smaller
restrictor possesses only members of the scope in the larger one. -/
theorem _root_.Quantifier.Det.UpSEMon.poss_of_coIntersective (h₁ : Q₁.UpSEMon)
    (hpos : Q₁ ≤ Det.some) (h₂ : Q₂.RestrictorAntitone) (h₂' : Q₂.CoIntersective) :
    (Poss Q₁ C Q₂ R).UpSEMon := fun A B A' hA hB h ↦ by
  have hS : {x | Q₂ (π A' R x) B} = {x | Q₂ (π A R x) B} := Set.ext fun x ↦ h₂' _ _ _ _ <|
    subset_antisymm (fun _ hy ↦ ⟨⟨hB ⟨hy.1.1, hy.2⟩, hy.1.2⟩, hy.2⟩)
      (Set.sdiff_subset_sdiff_left (π_mono hA le_rfl x))
  obtain ⟨a, -, ha⟩ := hpos _ _ h
  have h₀ : Q₂ ∅ B := h₂ B (Set.empty_subset _) ha
  rw [Poss, hS]
  refine h₁ _ _ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) ?_ h
  rintro x ⟨⟨hC, -⟩, hx⟩
  refine ⟨hC, Set.ne_empty_iff_nonempty.1 fun he ↦ hx ?_⟩
  rwa [Set.mem_ofPred_eq, he]

theorem _root_.Quantifier.Det.DownNEMon.poss_of_subset {A A' B : Set α} (h₂ : Q₂.DownNEMon)
    (h₁ : Q₁.ScopeMonotone) (hA : A' ⊆ A) (hB : A ∩ B ⊆ A') (hdom : C ∩ dom A R ⊆ dom A' R)
    (h : Poss Q₁ C Q₂ R A B) : Poss Q₁ C Q₂ R A' B := by
  rw [Poss, inter_dom_eq hA hdom]
  exact h₁ _ (fun x ↦ h₂ _ B _ (π_mono hA le_rfl x) fun _ hy ↦ ⟨hB ⟨hy.1.1, hy.2⟩, hy.1.2⟩) h

/-- *Some of at most three teachers'* is intersective, hence ↑SW and ↓NE monotone. -/
theorem _root_.Quantifier.Det.Intersective.poss (h₁ : Q₁.Intersective) (h₂ : Q₂.Intersective)
    (hpos : Q₂ ≤ Det.some) : (Poss Q₁ C Q₂ R).Intersective := by
  have key {A B A' B' : Set α} (h : A ∩ B = A' ∩ B') (x : ι) :
      Q₂ (π A R x) B ↔ Q₂ (π A' R x) B' := h₂ _ _ _ _ <| by
    simpa only [π_apply, Set.inter_right_comm] using congrArg (· ∩ R x) h
  have sub {A B A' B' : Set α} (h : A ∩ B = A' ∩ B') :
      C ∩ dom A R ∩ {x | Q₂ (π A R x) B} ⊆ C ∩ dom A' R ∩ {x | Q₂ (π A' R x) B'} := by
    rintro x ⟨⟨hC, -⟩, hx⟩
    have hx' := (key h x).1 hx
    exact ⟨⟨hC, (hpos _ _ hx').mono Set.inter_subset_left⟩, hx'⟩
  exact fun _ _ _ _ h ↦ h₁ _ _ _ _ (subset_antisymm (sub h) (sub h.symm))

/-- *Some of most students'* is ↑SE monotone: a student who possesses something only in the larger
restrictor possesses a member of the scope there. -/
theorem _root_.Quantifier.Det.UpSEMon.poss_some (h₁ : Q₁.UpSEMon) (h₁' : Q₁.ScopeMonotone) :
    (Poss Q₁ C Det.some R).UpSEMon := fun A B A' hA hB h ↦ by
  refine h₁ _ _ _ (Set.inter_subset_inter_right C (dom_mono hA le_rfl)) ?_ <|
    h₁' _ (fun x ↦ restrictorMonotone_some B (π_mono hA le_rfl x)) h
  rintro x ⟨⟨hC, y, hy, hR⟩, hx⟩
  exact ⟨hC, y, hB ⟨hy, fun hyB ↦ hx ⟨y, ⟨hy, hR⟩, hyB⟩⟩, hR⟩

end Smooth

/-! ### Possessives of *most*

*Some of most students'* is neither restrictor monotone nor restrictor antitone, and shrinking the
restrictor may falsify it even if the possessors stay the same. *At least two of most students'* is
not ↑SE monotone. -/

theorem not_restrictorMonotone_poss_most_some :
    ¬ (Poss (most (α := Bool)) Set.univ Det.some fun x ↦ {x}).RestrictorMonotone := fun h ↦
  absurd (h {true} (Set.subset_univ {true}) (by unfold Poss; decide)) (by unfold Poss; decide)

/-- Some of most students' red bikes may be stolen without some of most students' red racing bikes
being stolen, even if every student with a red bike has a red racing bike. -/
theorem exists_poss_most_some_and_not_of_dom_eq :
    ∃ (R : Unit → Set Bool) (A A' B : Set Bool), A' ⊆ A ∧ dom A' R = dom A R ∧
      Poss most Set.univ Det.some R A B ∧ ¬ Poss most Set.univ Det.some R A' B :=
  ⟨fun _ ↦ Set.univ, Set.univ, {true}, {false}, Set.subset_univ _,
    Set.ext fun _ ↦ iff_of_true ⟨true, rfl, trivial⟩ ⟨true, trivial, trivial⟩,
    by unfold Poss; decide, by unfold Poss; decide⟩

/-- *At least two of most students'* is not ↑SE monotone, since the larger restrictor may add a
student who possesses a single member of it. -/
theorem not_upSEMon_poss_most_atLeast_two :
    ¬ (Poss (most (α := Bool)) Set.univ (atLeast 2)
      fun x ↦ {y : Fin 3 | y = 2 ↔ x = false}).UpSEMon := fun h ↦
  absurd (h {0, 1} Set.univ Set.univ (Set.subset_univ _) (by simp) (by unfold Poss; decide))
    (by unfold Poss; decide)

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
