module

public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Modal.Model

/-!
# Simulations and bisimulations

A relation between two sets of worlds carries necessity from one to the other when every step from
a related world is matched by a step between related worlds, and possibility when the matching goes
the other way. A relation between the worlds of two Kripke models is a *bisimulation* when related
worlds make the same atoms true and, for each modality, each world accessible from one is related
to a world accessible from the other. Related worlds then agree on the necessity and the
possibility of any two propositions that agree at related worlds.

## Main definitions

* `ModalLogic.KripkeModel.IsBisimulation`: a relation is a bisimulation between two models.

## Main results

* `ModalLogic.box_comp_box_le_iff`: the back condition of a simulation is a law between
  necessities.
* `ModalLogic.box_comp_eq_box_comp_iff`: functions form a bounded morphism exactly when pulling
  propositions back along them commutes with necessity.
* `ModalLogic.box_iff_of_comp_subset`, `ModalLogic.diamond_iff_of_comp_subset`: points related by
  a bisimulation agree on the necessity and the possibility of propositions it respects.
* `ModalLogic.KripkeModel.IsBisimulation.box_iff`,
  `ModalLogic.KripkeModel.IsBisimulation.diamond_iff`: the same for a modality of two models.
* `ModalLogic.KripkeModel.IsBisimulation.exists_reflTransGen`: a world reached from one of two
  related worlds is related to a world reached from the other.

## References

* [blackburn-derijke-venema-2001]
-/

@[expose] public section

namespace ModalLogic

open SetRel

/-! ### Transfer along a simulation

Relations `Z` and `Z'` carry necessity along `R` to necessity along `R'` when every step along
`R'` from a `Z`-related point is matched by a step along `R`, and carry possibility when every step
along `R` is matched by a step along `R'`. The two conditions are the back and forth conditions of
a bisimulation, and the forth condition is the back condition of the converse relations. Between
functions the two together say that the graphs commute with the relations, which is the definition
of a bounded morphism. -/

section Simulation

variable {α β α' β' : Type*} {R : SetRel α β} {R' : SetRel α' β'} {Z : SetRel α α'}
  {Z' : SetRel β β'} {p : β → Prop} {p' : β' → Prop} {w : α} {w' : α'}

/-- The back condition as a law between operators: necessity along `R` of what is necessary along
`Z'` entails what is necessary along `R'` being necessary along `Z`. -/
theorem box_comp_box_le_iff : Box R ∘ Box Z' ≤ Box Z ∘ Box R' ↔ Z ○ R' ⊆ R ○ Z' := by
  rw [← box_le_box_iff]
  exact forall_congr' fun p ↦ by rw [box_comp, box_comp]; rfl

/-- Functions `f` and `g` form a bounded morphism from `R` to `R'`, their graphs commuting with
the relations, exactly when pulling a proposition back along them commutes with necessity. -/
theorem box_comp_eq_box_comp_iff {f : α → α'} {g : β → β'} :
    (∀ p : β' → Prop, □[R] (p ∘ g) = □[R'] p ∘ f) ↔
      R ○ Function.graph g = Function.graph f ○ R' := by
  simp_rw [← box_graph, ← box_comp]
  exact ⟨fun h ↦ have h : Box (R ○ Function.graph g) = Box (Function.graph f ○ R') := funext h
    subset_antisymm (box_le_box_iff.1 h.ge) (box_le_box_iff.1 h.le), fun h p ↦ by rw [h]⟩

theorem box_of_comp_subset (back : Z ○ R' ⊆ R ○ Z') (hp : ∀ ⦃v v'⦄, v ~[Z'] v' → p v → p' v')
    (hw : w ~[Z] w') (h : □[R] p w) : □[R'] p' w' := fun v' hv' ↦
  let ⟨v, hv, hvv'⟩ := back (a := (w, v')) ⟨w', hw, hv'⟩
  hp hvv' (h v hv)

theorem diamond_of_inv_comp_subset (forth : Z.inv ○ R ⊆ R' ○ Z'.inv)
    (hp : ∀ ⦃v v'⦄, v ~[Z'] v' → p v → p' v') (hw : w ~[Z] w') (h : ◇[R] p w) : ◇[R'] p' w' :=
  let ⟨v, hv, hpv⟩ := h
  let ⟨v', hv', hvv'⟩ := forth (a := (w', v)) ⟨w, hw, hv⟩
  ⟨v', hv', hp hvv' hpv⟩

/-- Points related by a bisimulation agree on the necessity of propositions it respects. -/
theorem box_iff_of_comp_subset (forth : Z.inv ○ R ⊆ R' ○ Z'.inv) (back : Z ○ R' ⊆ R ○ Z')
    (hp : ∀ ⦃v v'⦄, v ~[Z'] v' → (p v ↔ p' v')) (hw : w ~[Z] w') : □[R] p w ↔ □[R'] p' w' :=
  ⟨box_of_comp_subset back (fun _ _ h ↦ (hp h).1) hw,
    box_of_comp_subset (Z := Z.inv) (Z' := Z'.inv) forth (fun _ _ h ↦ (hp h).2) hw⟩

/-- Points related by a bisimulation agree on the possibility of propositions it respects. -/
theorem diamond_iff_of_comp_subset (forth : Z.inv ○ R ⊆ R' ○ Z'.inv) (back : Z ○ R' ⊆ R ○ Z')
    (hp : ∀ ⦃v v'⦄, v ~[Z'] v' → (p v ↔ p' v')) (hw : w ~[Z] w') : ◇[R] p w ↔ ◇[R'] p' w' :=
  ⟨diamond_of_inv_comp_subset forth (fun _ _ h ↦ (hp h).1) hw,
    diamond_of_inv_comp_subset (Z := Z.inv) (Z' := Z'.inv) back (fun _ _ h ↦ (hp h).2) hw⟩

end Simulation

/-! ### Bisimulations of models -/

namespace KripkeModel

variable {ι W W' Atom : Type*}

/-- A relation between the worlds of two models is a *bisimulation* when related worlds make the
same atoms true and, for each modality, each world accessible from one is related to a world
accessible from the other. -/
structure IsBisimulation (M : KripkeModel ι W Atom) (M' : KripkeModel ι W' Atom)
    (Z : SetRel W W') : Prop where
  /-- Related worlds make the same atoms true. -/
  val_iff : ∀ ⦃w w'⦄, w ~[Z] w' → ∀ p, M.val p w ↔ M'.val p w'
  /-- Each world accessible from the first of two related worlds is related to one accessible from
  the second. -/
  forth : ∀ ⦃i w w' v⦄, w ~[Z] w' → w ~[M.rel i] v → ∃ v', w' ~[M'.rel i] v' ∧ v ~[Z] v'
  /-- Each world accessible from the second of two related worlds has one accessible from the first
  related to it. -/
  back : ∀ ⦃i w w' v'⦄, w ~[Z] w' → w' ~[M'.rel i] v' → ∃ v, w ~[M.rel i] v ∧ v ~[Z] v'

namespace IsBisimulation

variable {M : KripkeModel ι W Atom} {M' : KripkeModel ι W' Atom} {Z : SetRel W W'} {i : ι}
  {w : W} {w' : W'} {p : W → Prop} {p' : W' → Prop}

/-- The converse of a bisimulation is a bisimulation. -/
protected theorem symm (h : M.IsBisimulation M' Z) : M'.IsBisimulation M Z.inv :=
  ⟨fun _ _ hw p ↦ (h.val_iff hw p).symm, fun _ _ _ _ hw ↦ h.back hw, fun _ _ _ _ hw ↦ h.forth hw⟩

theorem inv_comp_rel_subset (h : M.IsBisimulation M' Z) (i : ι) :
    Z.inv ○ M.rel i ⊆ M'.rel i ○ Z.inv :=
  fun ⟨_, _⟩ ⟨_, hw, hv⟩ ↦ h.forth hw hv

theorem comp_rel_subset (h : M.IsBisimulation M' Z) (i : ι) : Z ○ M'.rel i ⊆ M.rel i ○ Z :=
  fun ⟨_, _⟩ ⟨_, hw, hv⟩ ↦ h.back hw hv

/-- Related worlds agree on the necessity of propositions that agree at related worlds. -/
theorem box_iff (h : M.IsBisimulation M' Z) (hp : ∀ ⦃v v'⦄, v ~[Z] v' → (p v ↔ p' v'))
    (hw : w ~[Z] w') : □[M.rel i] p w ↔ □[M'.rel i] p' w' :=
  box_iff_of_comp_subset (h.inv_comp_rel_subset i) (h.comp_rel_subset i) hp hw

/-- Related worlds agree on the possibility of propositions that agree at related worlds. -/
theorem diamond_iff (h : M.IsBisimulation M' Z) (hp : ∀ ⦃v v'⦄, v ~[Z] v' → (p v ↔ p' v'))
    (hw : w ~[Z] w') : ◇[M.rel i] p w ↔ ◇[M'.rel i] p' w' :=
  diamond_iff_of_comp_subset (h.inv_comp_rel_subset i) (h.comp_rel_subset i) hp hw

/-- A world reached from one of two related worlds is related to a world reached from the
other. -/
theorem exists_reflTransGen (h : M.IsBisimulation M' Z) (hw : w ~[Z] w') {u : W}
    (hu : Relation.ReflTransGen (· ~[M.rel i] ·) w u) :
    ∃ u', Relation.ReflTransGen (· ~[M'.rel i] ·) w' u' ∧ u ~[Z] u' := by
  induction hu with
  | refl => exact ⟨w', .refl, hw⟩
  | tail _ hbc ih =>
    obtain ⟨b', hb', hb⟩ := ih
    obtain ⟨c', hc', hc⟩ := h.forth hb hbc
    exact ⟨c', hb'.tail hc', hc⟩

end IsBisimulation

end KripkeModel

end ModalLogic
