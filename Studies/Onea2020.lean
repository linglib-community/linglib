module

public import Linglib.Logic.Inquisitive.Declarative
public import Mathlib.Order.Filter.Finite
public import Studies.Krifka2015

/-!
# Onea (2020): An inquisitive stroll in commitment spaces

A commitment state closed under consequence is determined by its strongest proposition, its *base
proposition*. Replacing every state by its base proposition turns a commitment space into a set of
sets of worlds, on which the update by `p` keeps the sets included in `p`. A proposition of
inquisitive semantics is also a set of sets of worlds, and it is closed under subsets. If contexts
and sentences are both such propositions, an update is an intersection, and the update of a question
is again a question unless the context already resolves it.

Commitment spaces are not closed under subsets in general. Such a space has *holes*: it contains a
set of worlds and lacks one of its subsets. A monopolar question leaves a hole because it keeps the
root, and a denegation leaves holes below other states as well. With three worlds, denegating
`{w₁, w₂}` keeps `{w₂, w₃}` and removes `{w₂}`. A space without holes consists of all the subsets of
its root, so it carries no more than a context set.

The holes can be removed by leaving out the root, or by leaving out every state that lacks one of
its subsets. A monopolar question then has the same result as an assertion, and nothing is left of a
denegation. Holes are therefore what distinguishes commitment spaces from inquisitive propositions.

A focus with alternatives `A` is congruent with a space that the question with proposals `A` does
not change. A question makes a focus congruent when each of its answers entails an alternative given
the common ground, whatever the number and the size of the alternatives, and so does the assertion
of an alternative.

## Implementation notes

States are ordered by commitment, so sets of worlds carry the reversed inclusion order, and a space
without holes is an upper set. The source closes a commitment state under supersets and binary
intersections, which gives a base proposition when there are finitely many worlds, and the
isomorphism is stated for that case.

The source keeps the empty set in its spaces for ease of exposition. The empty set is what leaves
nothing of a denegation without holes. When it is set aside, what is left is the negation of
inquisitive semantics. That result and the one on the Table of Farkas and Bruce, whose futures have
no holes apart from the common ground, are additions to the source.

Removing the holes of a monopolar question gives the assertion when the proposition is compatible
with the context set. If the context set is a single world outside the proposition, the root has no
missing subset and stays.

A space here has a single root, where the source allows a set of roots. Conjoined questions and
contrastive topics are not formalized.

## References

* [onea-2020]
* [kamali-krifka-2020]
* [krifka-2015]
* [ciardelli-groenendijk-roelofsen-2018]
* [farkas-bruce-2010]
-/

@[expose] public section

namespace Onea2020

open Commitment Inquisitive Krifka2015 Filter OrderDual

variable {W : Type*}

/-! ### Base propositions -/

section Base

variable [Finite W] (C : Space (Filter W)ᵒᵈ) (p : Set W)

theorem principal_ker (f : Filter W) : 𝓟 f.ker = f := by
  obtain ⟨s, rfl⟩ := principal_surjective f
  rw [ker_principal]

/-- (4): A commitment state corresponds to its **base proposition**, the intersection of its
members. -/
def base : (Filter W)ᵒᵈ ≃o (Set W)ᵒᵈ where
  toFun d := toDual (ofDual d).ker
  invFun s := stateOf (ofDual s)
  left_inv d := congrArg toDual (principal_ker (ofDual d))
  right_inv s := congrArg toDual (ker_principal (ofDual s))
  map_rel_iff' {d e} := by
    change (ofDual e).ker ⊆ (ofDual d).ker ↔ ofDual e ≤ ofDual d
    rw [← principal_mono, principal_ker, principal_ker]

@[simp] theorem base_symm_apply (s : (Set W)ᵒᵈ) : base.symm s = stateOf (ofDual s) := rfl

@[simp] theorem base_stateOf : base (stateOf p) = toDual p := base.apply_symm_apply (toDual p)

/-- (7): The space of the base propositions of the states of `C`. -/
def baseSpace : Space (Set W)ᵒᵈ :=
  ⟨base.symm ⁻¹' C, base C.root, by
    rw [Set.mem_preimage, base.symm_apply_apply]; exact C.root_mem,
    fun _ hs ↦ base.le_symm_apply.1 (C.root_le hs)⟩

@[simp] theorem root_baseSpace : (baseSpace C).root = base C.root := rfl

theorem mem_baseSpace {s : (Set W)ᵒᵈ} : s ∈ baseSpace C ↔ stateOf (ofDual s) ∈ C := Iff.rfl

theorem stateOf_le_symm {s : (Set W)ᵒᵈ} : stateOf p ≤ base.symm s ↔ toDual p ≤ s := by
  rw [base.le_symm_apply, base_stateOf]

/-- (8): The base propositions after the update by `p` are those included in `p`. -/
theorem baseSpace_update : baseSpace (C.update (stateOf p)) = (baseSpace C).update (toDual p) := by
  have hr : base (C.update (stateOf p)).root = ((baseSpace C).update (toDual p)).root := by
    rw [Space.root_update, Space.root_update, base.map_sInf, ← sInf_image]
    congr 1
    ext s
    constructor
    · rintro ⟨d, ⟨hd, hp⟩, rfl⟩
      exact ⟨by simpa [baseSpace] using hd, base_stateOf p ▸ base.monotone hp⟩
    · exact fun ⟨hs, hp⟩ ↦ ⟨base.symm s, ⟨hs, (stateOf_le_symm p).2 hp⟩, base.apply_symm_apply s⟩
  ext s
  change base.symm s ∈ C.update (stateOf p) ↔ _
  rw [Space.mem_update, Space.mem_update, ← hr, base.symm_apply_eq, stateOf_le_symm]
  rfl

theorem baseSpace_question (P : Set (Set W)) :
    baseSpace (C.question (stateOf '' P)) = (baseSpace C).question (toDual '' P) := by
  ext s
  change base.symm s ∈ C.question _ ↔ _
  simp only [Space.mem_question, Set.exists_mem_image, stateOf_le_symm, base.symm_apply_eq]
  rfl

theorem baseSpace_denegate :
    baseSpace (C.denegate (C.update (stateOf p))) =
      (baseSpace C).denegate ((baseSpace C).update (toDual p)) := by
  ext s
  change base.symm s ∈ C.denegate _ ↔ _
  rw [Space.mem_denegate, Space.mem_denegate, base.symm_apply_eq, ← baseSpace_update]
  rfl

end Base

/-! ### Contexts as inquisitive propositions -/

section Inquisitive

variable (c p : Set W) (P : Proposition (Set W))

-- on a space without holes an update intersects the context set with `p`
theorem update_Ici : (Space.Ici (toDual c)).update (toDual p) = Space.Ici (toDual (c ∩ p)) := by
  have hr : ((Space.Ici (toDual c)).update (toDual p)).root = toDual (c ∩ p) := by
    rw [Space.root_update_of_mem _ (Space.mem_Ici.2 le_sup_right), sup_comm]; rfl
  ext s
  rw [Space.mem_update, hr, Space.mem_Ici, Space.mem_Ici, ← sup_le_iff]
  exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) id, .inr⟩

/-- (9): On a space without holes an update is the intersection of two inquisitive propositions. -/
theorem mem_update_Ici_iff {s : Set W} : toDual s ∈ (Space.Ici (toDual c)).update (toDual p) ↔
    s ∈ Proposition.ofSet c ⊓ Proposition.ofSet p := by
  rw [update_Ici, Proposition.ofSet_inf]; rfl

/-- (11): Updating a context set by a question gives a question, unless the context already resolves
it. -/
theorem isInquisitive_ofSet_inf_iff :
    (Proposition.ofSet c ⊓ P).IsInquisitive ↔ c ∩ P.info ∉ P := by
  simp [Proposition.IsInquisitive]

-- (11), with the worlds numbered from 0
example : (Proposition.ofSet {0, 1, 2} ⊓
    (Proposition.ofSet {0, 2, 3} ⊔ Proposition.ofSet {0, 1, 3}) :
      Proposition (Set (Fin 4))).IsInquisitive := by
  rw [isInquisitive_ofSet_inf_iff]
  simp [Set.subset_def]

end Inquisitive

/-! ### Holes -/

section Holes

variable (C : Space (Set W)ᵒᵈ) {c p : Set W} {s : Set W}

/-- (12a): Denegating `{w₁, w₂}` keeps `{w₂, w₃}` and removes `{w₂}`. -/
theorem denegate_example {s : Set (Fin 3)} :
    toDual s ∈ (Space.Ici (toDual Set.univ)).denegate (Set.Ici (toDual {0, 1})) ↔
      s ∈ ({Set.univ, {1, 2}, {0, 2}, {2}} : Set (Set (Fin 3))) := by
  simp only [Space.mem_denegate, Set.mem_Ici, Space.root_Ici, Space.mem_Ici, toDual_le_toDual,
    toDual_inj, Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff,
    Set.subset_def, Fin.forall_fin_succ]
  simp
  tauto

-- (12b): The monopolar question on `{w₁, w₂}` keeps the root and the subsets of `{w₁, w₂}`
theorem question_example {s : Set (Fin 3)} :
    toDual s ∈ (Space.Ici (toDual Set.univ)).question {toDual {0, 1}} ↔
      s ∈ ({Set.univ, {0, 1}, {0}, {1}, ∅} : Set (Set (Fin 3))) := by
  simp only [Space.mem_question, Set.mem_singleton_iff, exists_eq_left,
    Space.root_Ici, Space.mem_Ici, toDual_le_toDual, toDual_inj, Set.mem_insert_iff,
    Set.ext_iff, Set.subset_def, Fin.forall_fin_succ]
  simp
  tauto

-- without the root, a monopolar question on `k` has the states of the update by `k`
theorem coe_question_singleton_sdiff_root {S : Type*} [CompleteLattice S] (C : Space S) {k : S}
    (h : (C.update k).root ∈ C) :
    (C.question {k} : Set S) \ {C.root} = ↑(C.update k) \ {C.root} := by
  rw [C.question_singleton, Space.coe_restrict, C.coe_update_of_root_mem h]
  ext d
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
  tauto

/-- The states of `C` all of whose subsets are states of `C`. -/
def withoutHoles : Set (Set W) := {s | ∀ t ⊆ s, toDual t ∈ C}

variable {C}

/-- If `p` is compatible with the context set, removing the holes of the monopolar question on `p`
gives the update by `p`. -/
theorem withoutHoles_question (h : (c ∩ p).Nonempty) :
    withoutHoles ((Space.Ici (toDual c)).question {toDual p}) =
      {s | toDual s ∈ (Space.Ici (toDual c)).update (toDual p)} := by
  ext s
  simp only [withoutHoles, Set.mem_ofPred_eq, Space.mem_question, Set.mem_singleton_iff,
    exists_eq_left, Space.root_Ici, Space.mem_Ici, toDual_le_toDual, toDual_inj, update_Ici,
    Set.subset_inter_iff]
  refine ⟨fun hs ↦ ?_, fun hs t ht ↦ .inr ⟨ht.trans hs.1, ht.trans hs.2⟩⟩
  obtain rfl | hs' := hs s subset_rfl
  · refine ⟨subset_rfl, fun w hw ↦ ?_⟩
    obtain hw' | hw' := hs {w} (Set.singleton_subset_iff.2 hw)
    · obtain ⟨v, hv, hvp⟩ := h
      rw [← hw', Set.mem_singleton_iff] at hv
      exact hv ▸ hvp
    · exact hw'.2 rfl
  · exact hs'

/-- Removing the holes of a denegation leaves nothing, since the empty set is included in every
state. -/
theorem withoutHoles_denegate (h : C.root ≠ toDual ∅) :
    withoutHoles (C.denegate (Set.Ici (toDual p))) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
  obtain h' | h' := (C.mem_denegate).1 (hs ∅ (Set.empty_subset s))
  exacts [h h'.symm, h'.2 (Set.empty_subset p)]

-- with the empty set aside, removing the holes of a denegation gives the negation of
-- inquisitive semantics
theorem forall_nonempty_mem_denegate_iff (h : ¬ c ⊆ p) :
    (∀ t ⊆ s, t.Nonempty → toDual t ∈ (Space.Ici (toDual c)).denegate (Set.Ici (toDual p))) ↔
      s ∈ Proposition.ofSet c ⊓ (Proposition.ofSet p)ᶜ := by
  rw [Proposition.compl_eq, Proposition.info_ofSet]
  simp only [Space.mem_denegate, Space.root_Ici, Space.mem_Ici, toDual_le_toDual, toDual_inj,
    Set.mem_Ici, Proposition.mem_inf, Proposition.mem_ofSet]
  constructor
  · intro hs
    refine ⟨fun w hw ↦ ?_, fun w hw hp ↦ ?_⟩ <;>
      obtain hw' | hw' := hs {w} (Set.singleton_subset_iff.2 hw) (Set.singleton_nonempty w)
    · exact hw' ▸ rfl
    · exact hw'.1 rfl
    · exact h (hw' ▸ Set.singleton_subset_iff.2 hp)
    · exact hw'.2 (Set.singleton_subset_iff.2 hp)
  · rintro ⟨hc, hp⟩ t ht ⟨w, hw⟩
    exact .inr ⟨ht.trans hc, fun h' ↦ hp (ht hw) (h' hw)⟩

-- the futures of a Table have no holes apart from the common ground
theorem isUpperSet_toSpace_sdiff_root {A I : Type*} (K : Table A W I) (ans : I → Set (Set W)) :
    IsUpperSet ((toSpace K ans : Set (Filter W)ᵒᵈ) \ {(toSpace K ans).root}) := by
  rintro d e hde ⟨hd, hdr : d ≠ _⟩
  obtain ⟨hdc, hd⟩ := ((mem_toSpace K ans).1 hd).resolve_left hdr
  exact ⟨.inr ⟨le_trans (α := Filter W) hde hdc, fun i hi ↦ (hd i hi).imp fun _ h ↦ ⟨h.1, hde h.2⟩⟩,
    fun he ↦ hdr (le_antisymm (hde.trans_eq he) hdc)⟩

end Holes

/-! ### Focus congruence -/

section Focus

variable {S : Type*} [PartialOrder S] (C : Space S) {A Q : Set S}

-- (15): After a question a focus is congruent if every answer entails an alternative, given the
-- common ground
theorem question_question_eq (h : ∀ d ∈ C, ∀ q ∈ Q, q ≤ d → ∃ a ∈ A, a ≤ d) :
    (C.question Q).question A = C.question Q := by
  ext d
  rw [Space.mem_question]
  refine ⟨fun hd ↦ hd.elim (fun e ↦ e ▸ Space.root_mem _) And.left, fun hd ↦ ?_⟩
  obtain hr | ⟨hdC, q, hq, hqd⟩ := C.mem_question.1 hd
  exacts [.inl hr, .inr ⟨hd, h d hdC q hq hqd⟩]

-- (16): After the assertion of one of its alternatives a focus is congruent
theorem question_update_eq {S : Type*} [CompleteLattice S] (C : Space S) {A : Set S} {a : S}
    (ha : a ∈ A) : (C.update a).question A = C.update a :=
  (C.update a).question_eq_self ⟨a, ha, C.le_root_update a⟩

end Focus

end Onea2020
