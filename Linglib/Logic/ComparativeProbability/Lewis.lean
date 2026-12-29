module

public import Linglib.Logic.ComparativePossibility
public import Linglib.Logic.ComparativeProbability.Patterns
public import Mathlib.Data.Set.Finite.Basic

/-!
# Lewis's comparative possibility as comparative likelihood

In Lewis's sense `A` is at least as possible as `B` if every `B`-world is dominated by some
`A`-world. Read as a likelihood order, comparative possibility is monotone and transitive and has
Halpern's two properties: it is closed under unions on the right, and a comparison with a single
world reduces to a comparison of single worlds. On a finite set these properties characterize it, so
that a monotone, transitive relation between propositions is Lewis's comparative possibility of a
reflexive relation on worlds exactly when it has both. Closure under unions also makes an event at
least as likely as its complement at least as likely as every event.

## Main statements

* `ComparativeProbability.rightUnion_lewis`, `ComparativeProbability.determinedBySingletons_lewis`:
  Halpern's two properties.
* `ComparativeProbability.qualitative_lewis`: Lewis's notion over a total preorder is qualitative.
* `ComparativeProbability.exists_eq_lewis_iff`: the representation for Halpern's logic WJR.

## References

* [lewis-1973b]
* [holliday-icard-2013]
* [halpern-2003]
-/

@[expose] public section

namespace ComparativeProbability

open ComparativePossibility

variable {α : Type*} {r : α → α → Prop}

/-! ### Lewis's comparative possibility as likelihood -/

instance [Std.Refl r] : IsLikelihoodMono (Lewis r) := ⟨fun _ _ h ↦ lewis_of_subset h⟩

instance [Nonempty α] : IsNontrivial (Lewis r) :=
  ⟨fun h ↦ Set.univ_nonempty.ne_empty (lewis_empty_left_iff.1 h)⟩

/-- Lewis's comparative possibility is right-union closed, Halpern's axiom `J`. -/
theorem rightUnion_lewis : RightUnion (Lewis r) := fun _ _ _ ↦ Lewis.union

section Preorder

variable [Std.Refl r] [IsTrans α r]

theorem equiprobabilityCollapse_lewis : EquiprobabilityCollapse (Lewis r) :=
  equiprobabilityCollapse_of_rightUnion rightUnion_lewis

theorem hamblinCollapse_lewis : HamblinCollapse (Lewis r) :=
  hamblinCollapse_of_equiprobabilityCollapse equiprobabilityCollapse_lewis

theorem complementTransfer_lewis : ComplementTransfer (Lewis r) :=
  complementTransfer_of_equiprobabilityCollapse equiprobabilityCollapse_lewis

/-- Lewis's comparative possibility of a total preorder is qualitative. -/
theorem qualitative_lewis [Std.Total r] : Qualitative (Lewis r) :=
  qualitative_of_rightUnion rightUnion_lewis

end Preorder

theorem determinedBySingletons_lewis : DeterminedBySingletons (Lewis r) :=
  fun _ _ hAb ↦
    let ⟨a, ha, hab⟩ := hAb rfl
    ⟨a, ha, lewis_singleton_iff.2 ⟨a, rfl, hab⟩⟩

/-! ### The WJR representation -/

section Representation

variable {W : Type*} [Finite W] {ge : Set W → Set W → Prop}

private lemma rel_of_forall_singleton [IsLikelihoodMono ge] (hJ : RightUnion ge) {A B : Set W}
    (h : ∀ b ∈ B, ge A {b}) : ge A B := by
  induction B, B.toFinite using Set.Finite.induction_on with
  | empty => exact mono _ _ (Set.empty_subset A)
  | @insert b B _ _ ih =>
    rw [Set.insert_eq]
    exact hJ A _ _ (h b (Set.mem_insert b B)) (ih fun c hc ↦ h c (Set.mem_insert_of_mem b hc))

/-- A monotone, transitive relation on the subsets of a finite set is Lewis's comparative
possibility of a reflexive relation on worlds exactly when it has right-union and is determined
by singletons: the model-theoretic content of the soundness and completeness of Halpern's logic
WJR over Lewis's comparative possibility (Holliday and Icard's Theorem 2, p. 520, citing Halpern's
Theorem 7.5.1a). -/
theorem exists_eq_lewis_iff [IsLikelihoodMono ge] [IsTrans (Set W) ge] :
    (∃ r : W → W → Prop, Std.Refl r ∧ Lewis r = ge) ↔
      RightUnion ge ∧ DeterminedBySingletons ge := by
  refine ⟨fun ⟨r, _, h⟩ ↦ h ▸ ⟨rightUnion_lewis, determinedBySingletons_lewis⟩,
    fun ⟨hJ, hDS⟩ ↦ ⟨fun u v ↦ ge {u} {v}, ⟨fun w ↦ mono _ _ subset_rfl⟩, ?_⟩⟩
  funext A B
  refine propext ⟨fun h ↦ rel_of_forall_singleton hJ fun b hb ↦ ?_, fun h b hb ↦
    hDS A b (trans_of ge h (mono _ _ (Set.singleton_subset_iff.2 hb)))⟩
  obtain ⟨a, ha, hab⟩ := h hb
  exact trans_of ge (mono _ _ (Set.singleton_subset_iff.2 ha)) hab

end Representation

end ComparativeProbability
