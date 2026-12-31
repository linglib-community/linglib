module

public import Linglib.Logic.Inquisitive.Generate
public import Linglib.Logic.Polarity

/-!
# Polar questions

The polar question `polar p` is the join `ofSet p ⊔ ofSet pᶜ` of the declaratives of `p` and of
its complement, Hamblin's yes/no question as an inquisitive content and Punčochář's
`?α := α ⩒ ¬α`. It is the non-informative projection of the declarative (`query_ofSet`), and a
nontrivial polar question has the alternatives `p` and `pᶜ` (`alt_polar_of_nontrivial`). A question
entails `polar p` if it settles whether `p`, and a question that settles two propositions settles
their intersection and their union.

## References

* [ciardelli-groenendijk-roelofsen-2018]
* [hamblin-1973b]
* [puncochar-2019]
-/

@[expose] public section

namespace Inquisitive.Proposition

variable {W : Type*}

/-! ### Polar question via inquisitive disjunction -/

/-- The **polar interrogative** content of a proposition `p`, defined
    via [puncochar-2019]'s `?α := α ⩒ ¬α`. Alternatives are `p`
    and `pᶜ`; non-informative (`info = univ`); inquisitive iff `p` is
    non-trivial. -/
def polar (p : Set W) : Proposition (Set W) :=
  ofSet p ⊔ ofSet pᶜ

@[simp] theorem polar_compl (p : Set W) : polar pᶜ = polar p := by
  rw [polar, polar, compl_compl, sup_comm]

theorem polar_eq_sup (p : Set W) :
    polar p = ofSet p ⊔ ofSet pᶜ := rfl

theorem polar_eq_generate_orbit (p : Set W) :
    polar p = generate (MulAction.orbit Polarity p) := by
  rw [polar_eq_sup, Polarity.orbit_eq_pair_compl, generate_pair]

@[simp] theorem polar_smul (s : Polarity) (p : Set W) : polar (s • p) = polar p := by
  rw [polar_eq_generate_orbit, polar_eq_generate_orbit, MulAction.orbit_smul]

theorem query_ofSet (p : Set W) : (ofSet p).query = polar p := by
  rw [query, info_ofSet, polar_eq_sup]

@[simp] theorem mem_polar {p σ : Set W} : σ ∈ polar p ↔ σ ⊆ p ∨ σ ⊆ pᶜ := by
  rw [polar_eq_sup]; simp only [mem_sup, mem_ofSet]

theorem isNormal_polar (p : Set W) : (polar p).IsNormal :=
  (isNormal_ofSet p).sup (isNormal_ofSet pᶜ)

@[simp] theorem info_polar (p : Set W) : (polar p).info = Set.univ := by
  rw [polar_eq_sup, info_sup, info_ofSet, info_ofSet,
      Set.union_compl_self]

theorem not_isInformative_polar (p : Set W) :
    ¬ (polar p).IsInformative :=
  fun h => h (info_polar p)

theorem isInquisitive_polar_iff (p : Set W) :
    (polar p).IsInquisitive ↔ p ≠ ∅ ∧ p ≠ Set.univ := by
  show (polar p).info ∉ polar p ↔ _
  rw [info_polar]
  simp only [mem_polar, Set.univ_subset_iff, Set.compl_univ_iff, not_or]
  tauto

/-! ### `alt`-characterization of `polar` -/

theorem coe_polar (p : Set W) : (polar p : Set (Set W)) = lowerClosure {p, pᶜ} := by
  ext q
  simp [mem_polar]

theorem alt_polar_of_nontrivial {p : Set W}
    (hne : p ≠ ∅) (hnu : p ≠ Set.univ) :
    alt (polar p) = {p, pᶜ} :=
  alt_eq_of_coe_eq_lowerClosure
    (Set.pairwise_pair.mpr fun _ ↦ ⟨fun h ↦ hne (le_compl_self.mp h),
      fun h ↦ hnu (compl_le_self.mp h)⟩) (coe_polar p)

theorem alt_polar_eq_orbit {p : Set W} (hne : p ≠ ∅) (hnu : p ≠ Set.univ) :
    alt (polar p) = MulAction.orbit Polarity p := by
  rw [alt_polar_of_nontrivial hne hnu, Polarity.orbit_eq_pair_compl]

/-! ### Polar degenerate-case identities -/

theorem polar_empty : (polar (∅ : Set W)) = ⊤ := by
  rw [polar_eq_sup, Set.compl_empty, ofSet_univ, sup_top_eq]

theorem polar_univ : (polar (Set.univ : Set W)) = ⊤ := by
  rw [polar_eq_sup, ofSet_univ, top_sup_eq]

/-! ### `alt`-characterization of `polar` (full) -/

theorem alt_polar_iff (p : Set W) (q : Set W) :
    q ∈ alt (polar p) ↔
      ((p = ∅ ∨ p = Set.univ) ∧ q = Set.univ) ∨
      (p ≠ ∅ ∧ p ≠ Set.univ ∧ (q = p ∨ q = pᶜ)) := by
  by_cases he : p = ∅
  · subst he
    rw [polar_empty, alt_top]
    simp
  · by_cases hu : p = Set.univ
    · subst hu
      rw [polar_univ, alt_top]
      simp
    · rw [alt_polar_of_nontrivial he hu]
      simp [he, hu]

theorem mem_alt_polar_of_nontrivial {p : Set W}
    (hne : p ≠ ∅) (hnu : p ≠ Set.univ) (q : Set W) :
    q ∈ alt (polar p) ↔ q = p ∨ q = pᶜ := by
  rw [alt_polar_of_nontrivial hne hnu]; simp

/-! ### Inf of two polar questions classified by a partition

When two polar questions `polar p ⊓ polar q` are answered together,
the joint resolution carves the world space into the four "corners"
`p ∩ q`, `p ∩ qᶜ`, `pᶜ ∩ q`, `pᶜ ∩ qᶜ`. Every state resolving both
polars lies in some corner. A wh-question whose cells contain these
corners is therefore entailed by `polar p ⊓ polar q`. -/

theorem mem_polar_inf_polar_iff {p q σ : Set W} :
    σ ∈ polar p ⊓ polar q ↔
      σ ⊆ p ∩ q ∨ σ ⊆ p ∩ qᶜ ∨ σ ⊆ pᶜ ∩ q ∨ σ ⊆ pᶜ ∩ qᶜ := by
  simp only [mem_inf, mem_polar, Set.subset_inter_iff]
  tauto

section Entailment

variable {Q : Proposition (Set W)}

/-! ### Entailment -/

theorem polar_le_iff {p : Set W} : polar p ≤ Q ↔ p ∈ Q ∧ pᶜ ∈ Q := by
  rw [polar_eq_sup, sup_le_iff, ← mem_iff_ofSet_le, ← mem_iff_ofSet_le]

theorem polar_le_polar_iff {p q : Set W} :
    polar p ≤ polar q ↔ polar q = polar p ∨ polar q = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.ge) (·.symm ▸ le_top)⟩
  rw [polar_le_iff, mem_polar, mem_polar] at h
  have hcover {s : Set W} (hp : p ⊆ s) (hpc : pᶜ ⊆ s) : s = Set.univ :=
    Set.univ_subset_iff.mp (Set.union_compl_self p ▸ Set.union_subset hp hpc)
  obtain ⟨hp | hp, hpc | hpc⟩ := h
  · rw [hcover hp hpc, polar_univ]; exact Or.inr rfl
  · rw [(Set.compl_subset_compl.mp hpc).antisymm hp]; exact Or.inl rfl
  · rw [(Set.subset_compl_comm.mp hp).antisymm hpc, polar_compl]; exact Or.inl rfl
  · rw [Set.compl_univ_iff.mp (hcover hp hpc), polar_empty]; exact Or.inr rfl

/-- A question that determines two propositions determines their intersection: a state settling
whether `p` and whether `q` settles whether both. -/
theorem le_polar_inter {p q : Set W} (hp : Q ≤ polar p) (hq : Q ≤ polar q) :
    Q ≤ polar (p ∩ q) := fun σ hσ ↦ by
  obtain h | h := mem_polar.1 (hp hσ)
  · obtain h' | h' := mem_polar.1 (hq hσ)
    · exact mem_polar.2 (.inl (Set.subset_inter h h'))
    · exact mem_polar.2 (.inr (h'.trans (Set.compl_subset_compl.2 Set.inter_subset_right)))
  · exact mem_polar.2 (.inr (h.trans (Set.compl_subset_compl.2 Set.inter_subset_left)))

theorem le_polar_union {p q : Set W} (hp : Q ≤ polar p) (hq : Q ≤ polar q) :
    Q ≤ polar (p ∪ q) := by
  rw [← polar_compl, Set.compl_union]
  exact le_polar_inter (by rwa [polar_compl]) (by rwa [polar_compl])

end Entailment

end Inquisitive.Proposition
