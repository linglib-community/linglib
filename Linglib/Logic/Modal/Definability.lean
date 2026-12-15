/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Basic

/-!
# Modal axioms and the frame conditions they define

An axiom of modal logic, read as an inequality between operators on propositions, holds along a
relation exactly when the relation has a certain property. Most of the classical cases are cases
of one law about four relations, which need not be relations on one type. Whatever `p` is,
`◇[A] □[B] p` entails `□[C] ◇[D] p` exactly when two steps from one point, along `A` and along `C`,
can be brought back to one point by steps along `B` and `D`. The identity relation in place of one
of the four drops its operator. T then defines reflexivity, D seriality, B symmetry,
4 transitivity and 5 the Euclidean property.

Between two types there is no reflexivity, but T keeps its sense. Where a function `f` assigns each
thing a world, what is necessary at a thing is true at its world exactly when the relation contains
the graph of `f`.

Required at one world, excluded middle `□p ∨ □¬p` holds exactly when the world accesses at most
one world, and Negation Swap `□¬p ↔ ¬□p` exactly when it accesses one, so that Negation Swap holds
everywhere exactly when the relation is the graph of a function.

With `R` the relation of the future operators and `S` that of the past operators, the schemas
`p → □[R] ◇[S] p` and `p → □[S] ◇[R] p` are the two interaction axioms of the minimal tense logic,
which together say that past and future run along converse relations.

## Main definitions

* `ModalLogic.IsSerial`, `ModalLogic.IsEuclidean`: the frame conditions of D and 5.

## Main results

* `ModalLogic.diamond_comp_box_le_iff`: `◇[A] □[B] p → □[C] ◇[D] p` is valid iff
  `A.inv ○ C ⊆ B ○ D.inv`.
* `ModalLogic.box_le_comp_iff`: what is necessary at `a` is true at `f a` iff `f.graph ⊆ R`.
* `ModalLogic.box_T_iff`, `ModalLogic.box_D_iff`, `ModalLogic.box_B_iff`,
  `ModalLogic.box_four_iff`, `ModalLogic.box_five_iff`: the five classical correspondences.
* `ModalLogic.box_compl_eq_iff`: Negation Swap defines the graphs of functions.
* `ModalLogic.diamond_box_gc_iff`: `◇[S]` is left adjoint to `□[R]` iff `R.inv = S`.
* `SetRel.isEquiv_iff`: the equivalence relations are the reflexive Euclidean relations.

## Implementation notes

The frame conditions are stated as inclusions between composites of relations, as mathlib states
reflexivity and transitivity (`SetRel.id_subset_iff`, `SetRel.isTrans_iff_comp_subset_self`), and
the correspondences are read off them. [chellas-1980] states the schema for powers of one relation.

Reflexivity, symmetry and transitivity are mathlib's `SetRel.IsRefl`, `SetRel.IsSymm` and
`SetRel.IsTrans`. Mathlib has seriality as `R.dom = Set.univ`, not a class, so `IsSerial` is one
with that as a characterization. That a reflexive Euclidean relation is symmetric and transitive
is a theorem and not an instance, since instances from several properties to one would run on
every search for it.

## References

* [chellas-1980]
* [blackburn-derijke-venema-2001]
* [prior-1967]
* [goranko-2023]
* [gabbay-shehtman-1998]
* [gabbay-kurucz-wolter-zakharyaschev-2003]
-/

@[expose] public section

namespace ModalLogic

open SetRel

/-! ### Frame conditions -/

/-- `R` is *serial* when every world accesses some world. -/
class IsSerial {W' W : Type*} (R : SetRel W' W) : Prop where
  serial : ∀ w, ∃ v, w ~[R] v

theorem isSerial_iff_dom_eq_univ {W' W : Type*} {R : SetRel W' W} :
    IsSerial R ↔ R.dom = Set.univ :=
  ⟨fun h ↦ Set.eq_univ_of_forall h.serial, fun h ↦ ⟨fun w ↦ h.ge (Set.mem_univ w)⟩⟩

theorem isSerial_iff_id_subset {W' W : Type*} {R : SetRel W' W} :
    IsSerial R ↔ .id ⊆ R ○ R.inv :=
  ⟨fun h ⟨w, _⟩ e ↦ e ▸ let ⟨v, hv⟩ := h.serial w; ⟨v, hv, hv⟩,
    fun h ↦ ⟨fun w ↦ let ⟨v, hv, _⟩ := h (show (w, w) ∈ SetRel.id from rfl); ⟨v, hv⟩⟩⟩

section Frame

variable {W : Type*} (R : SetRel W W)

/-- `R` is *Euclidean* when any two worlds accessed from one world access each other. -/
class IsEuclidean : Prop where
  eucl : ∀ w v u, w ~[R] v → w ~[R] u → v ~[R] u

variable {R}

instance : IsEuclidean (.univ : SetRel W W) := ⟨fun _ _ _ _ _ ↦ trivial⟩

theorem isEuclidean_iff_inv_comp_subset_self : IsEuclidean R ↔ R.inv ○ R ⊆ R :=
  ⟨fun h ⟨v, u⟩ ⟨w, hwv, hwu⟩ ↦ h.eucl w v u hwv hwu, fun h ↦ ⟨fun w _ _ hv hu ↦ h ⟨w, hv, hu⟩⟩⟩

/-- Reflexive relations are serial. -/
instance (priority := 100) [R.IsRefl] : IsSerial R := ⟨fun w ↦ ⟨w, R.rfl⟩⟩

/-- A composite of serial relations is serial. -/
instance {S : SetRel W W} [IsSerial R] [IsSerial S] : IsSerial (R ○ S) where
  serial w := let ⟨v, hv⟩ := IsSerial.serial (R := R) w; let ⟨u, hu⟩ := IsSerial.serial (R := S) v
    ⟨u, v, hv, hu⟩

/-- Symmetric and transitive implies Euclidean. -/
instance (priority := 100) [R.IsSymm] [R.IsTrans] : IsEuclidean R where
  eucl _ _ _ hwv hwu := R.trans (R.symm hwv) hwu

variable (R) in
/-- A reflexive Euclidean relation is an equivalence relation, the frames of S5 in the
presentation by T and 5. -/
theorem _root_.SetRel.IsEquiv.of_isRefl_of_isEuclidean [R.IsRefl] [IsEuclidean R] : R.IsEquiv where
  symm w v h := IsEuclidean.eucl w v w h R.rfl
  trans w v u hwv hvu := IsEuclidean.eucl v w u (IsEuclidean.eucl w v w hwv R.rfl) hvu

/-- The equivalence relations are the reflexive Euclidean relations. -/
theorem _root_.SetRel.isEquiv_iff : R.IsEquiv ↔ R.IsRefl ∧ IsEuclidean R :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ .of_isRefl_of_isEuclidean R⟩

/-! ### Axiom correspondence -/

variable {p q : W → Prop} {w : W}

theorem box_K (hpq : □[R] (fun v ↦ p v → q v) w) (hp : □[R] p w) : □[R] q w :=
  fun v hwv ↦ hpq v hwv (hp v hwv)

theorem box_T [R.IsRefl] (h : □[R] p w) : p w := h w R.rfl

theorem box_D [IsSerial R] (h : □[R] p w) : ◇[R] p w :=
  let ⟨v, hwv⟩ := IsSerial.serial (R := R) w; ⟨v, hwv, h v hwv⟩

theorem disjoint_core_compl {s : Set W} [IsSerial R] : Disjoint (R.core s) (R.core sᶜ) :=
  Set.disjoint_left.2 fun w h h' ↦
    let ⟨_, hv⟩ := IsSerial.serial (R := R) w
    h' hv (h hv)

theorem box_B [R.IsSymm] (h : p w) : □[R] (◇[R] p) w := fun _ hwv ↦ ⟨w, R.symm hwv, h⟩

theorem box_four [R.IsTrans] (h : □[R] p w) : □[R] (□[R] p) w :=
  fun _ hwv u hvu ↦ h u (R.trans hwv hvu)

theorem diamond_four [R.IsTrans] (h : ◇[R] (◇[R] p) w) : ◇[R] p w :=
  let ⟨_, hwv, u, hvu, hu⟩ := h; ⟨u, R.trans hwv hvu, hu⟩

theorem box_five [IsEuclidean R] (h : ◇[R] p w) : □[R] (◇[R] p) w :=
  let ⟨u, hwu, hpu⟩ := h
  fun v hwv ↦ ⟨u, IsEuclidean.eucl w v u hwv hwu, hpu⟩

theorem box_of_diamond_box [IsEuclidean R] (h : ◇[R] (□[R] p) w) : □[R] p w :=
  let ⟨u, hwu, hpu⟩ := h
  fun v hwv ↦ hpu v (IsEuclidean.eucl w u v hwu hwv)

theorem diamond_box_of_box [IsSerial R] [R.IsTrans] (h : □[R] p w) : ◇[R] (□[R] p) w :=
  box_D (box_four h)

end Frame

/-! ### The confluence schema

A law between operators of the forms `◇ ∘ □` and `□ ∘ ◇` is valid exactly when its relations
satisfy an inclusion. The identity relation drops an operator, so the classical axioms are cases. -/

section Confluence

variable {α β γ δ : Type*}

/-- The schema `◇[A] □[B] p → □[C] ◇[D] p` is valid exactly when any step along `A` and step along
`C` from one point are completed by a step along `B` and a step along `D` to one point. For powers
of one relation this is the schema $G^{k,l,m,n}$ of [chellas-1980]. With `A = D` and `B = C` it is
the Church–Rosser property of a frame with two relations, which every product of two frames has
([gabbay-shehtman-1998], [gabbay-kurucz-wolter-zakharyaschev-2003]). -/
theorem diamond_comp_box_le_iff {A : SetRel α β} {B : SetRel β δ} {C : SetRel α γ}
    {D : SetRel γ δ} :
    Diamond A ∘ Box B ≤ Box C ∘ Diamond D ↔ A.inv ○ C ⊆ B ○ D.inv where
  mp h := fun ⟨y, z⟩ ⟨x, hxy, hxz⟩ ↦
    let ⟨w, hzw, hyw⟩ := h (y ~[B] ·) x ⟨y, hxy, fun _ hw ↦ hw⟩ z hxz
    ⟨w, hyw, hzw⟩
  mpr h _ x := fun ⟨y, hxy, hy⟩ z hxz ↦
    let ⟨w, hyw, hzw⟩ := h (a := (y, z)) ⟨x, hxy, hxz⟩
    ⟨w, hzw, hy w hyw⟩

/-- `□[R] p → ◇[S] p` is valid exactly when every point has a common successor along the two. -/
theorem box_le_diamond_iff {R S : SetRel α β} : Box R ≤ Diamond S ↔ .id ⊆ R ○ S.inv := by
  simpa [diamond_id_eq_id, box_id_eq_id] using
    diamond_comp_box_le_iff (A := .id) (B := R) (C := .id) (D := S)

/-- `◇[R] p → □[S] p` is valid exactly when a step along `R` and a step along `S` from one point
reach the same point. -/
theorem diamond_le_box_iff {R S : SetRel α β} : Diamond R ≤ Box S ↔ R.inv ○ S ⊆ .id := by
  simpa [diamond_id_eq_id, box_id_eq_id] using
    diamond_comp_box_le_iff (A := R) (B := .id) (C := S) (D := .id)

/-- `◇[R] p → □[S] ◇[T] p` is valid exactly when a step back along `S` and a step along `R` make a
step along `T`. -/
theorem diamond_le_box_comp_diamond_iff {R : SetRel α β} {S : SetRel α γ} {T : SetRel γ β} :
    Diamond R ≤ Box S ∘ Diamond T ↔ S.inv ○ R ⊆ T := by
  have h := diamond_comp_box_le_iff (A := R) (B := .id) (C := S) (D := T)
  rw [box_id_eq_id, Function.comp_id, id_comp] at h
  exact h.trans ⟨fun h ↦ by simpa using inv_mono h, fun h ↦ by simpa using inv_mono h⟩

/-- The schema `p → □[R] ◇[S] p` defines inclusion of the converse of `R` in `S`. Axiom B is the
case of one relation. -/
theorem id_le_box_comp_diamond_iff {R : SetRel α β} {S : SetRel β α} :
    id ≤ Box R ∘ Diamond S ↔ R.inv ⊆ S := by
  rw [← diamond_id_eq_id, diamond_le_box_comp_diamond_iff, comp_id]

/-- Along a relation from things to worlds, what is necessary at each thing is true at the world
`f` assigns it exactly when the relation relates each thing to that world. Axiom T is the case of
the identity. -/
theorem box_le_comp_iff {f : α → β} {R : SetRel α β} :
    (∀ p, □[R] p ≤ p ∘ f) ↔ f.graph ⊆ R := by
  rw [← box_le_box_iff, Pi.le_def]
  exact forall_congr' fun p ↦ by rw [box_graph]

end Confluence

/-! ### The classical axioms -/

section Axioms

variable {W W' : Type*} {R : SetRel W W}

/-- T defines reflexivity. -/
theorem box_T_iff : Box R ≤ id ↔ R.IsRefl := by
  rw [← box_id_eq_id, box_le_box_iff, id_subset_iff]

/-- Axiom T for the diamond, `p → ◇p`, defines reflexivity. -/
theorem diamond_T_iff : id ≤ Diamond R ↔ R.IsRefl := by
  rw [← diamond_id_eq_id, diamond_le_diamond_iff, id_subset_iff]

/-- D defines seriality. -/
theorem box_D_iff {R : SetRel W' W} : Box R ≤ Diamond R ↔ IsSerial R :=
  box_le_diamond_iff.trans isSerial_iff_id_subset.symm

/-- B defines symmetry. -/
theorem box_B_iff : id ≤ Box R ∘ Diamond R ↔ R.IsSymm :=
  id_le_box_comp_diamond_iff.trans ⟨fun h ↦ ⟨fun _ _ hab ↦ h hab⟩, fun h _ hab ↦ h.symm _ _ hab⟩

/-- 4 defines transitivity. -/
theorem box_four_iff : Box R ≤ Box R ∘ Box R ↔ R.IsTrans := by
  rw [show Box R ∘ Box R = Box (R ○ R) from (funext (box_comp R R)).symm, box_le_box_iff,
    isTrans_iff_comp_subset_self]

/-- 5 defines the Euclidean property. -/
theorem box_five_iff : Diamond R ≤ Box R ∘ Diamond R ↔ IsEuclidean R :=
  diamond_le_box_comp_diamond_iff.trans isEuclidean_iff_inv_comp_subset_self.symm

/-- Den, `◇p → ◇◇p`, the converse of 4 for possibility, defines density: whatever `R` relates, it
relates through an intermediate world. A reflexive relation validates it trivially, through the
endpoints, as [prior-1967] notes of a reflexive *later than* (p. 39). -/
theorem diamond_den_iff : Diamond R ≤ Diamond R ∘ Diamond R ↔ R ⊆ R ○ R := by
  rw [show Diamond R ∘ Diamond R = Diamond (R ○ R) from (funext (diamond_comp R R)).symm,
    diamond_le_diamond_iff]

/-- `p → ◇_R ◇_{R⁻¹} p` defines seriality: a world can return to itself through a successor
exactly when it has one. For the future this is the observation of [prior-1967] that if time has
an end, *it will have been that p* is not implied by *p* (p. 40). -/
theorem le_diamond_diamond_inv_iff : id ≤ Diamond R ∘ Diamond R.inv ↔ IsSerial R where
  mp h := ⟨fun w ↦ let ⟨v, hv, _⟩ := h (fun _ ↦ True) w trivial; ⟨v, hv⟩⟩
  mpr _ _ w hp := let ⟨v, hv⟩ := IsSerial.serial (R := R) w; ⟨v, hv, w, hv, hp⟩

end Axioms

/-! ### Seriality and functionality at a world

Each of the following laws, required at a world `w` for every `p`, defines a condition on the
worlds `w` accesses. Excluded middle `□p ∨ □¬p` holds exactly when there is at most one (Alt₁),
non-contradiction `¬(□p ∧ □¬p)` when there is at least one (D), and Negation Swap `□¬p ↔ ¬□p` when
there is exactly one. Negation Swap holds at every world exactly when the relation is the graph of
a function, along which necessity is precomposition. -/

section Functional

variable {W W' : Type*} {R : SetRel W' W} {w : W'}

/-- Axiom Alt₁, `◇p → □p` for every `p`, holds at `w` iff `w` sees at most one world. -/
theorem diamond_le_box_at_iff :
    (∀ p : W → Prop, ◇[R] p w → □[R] p w) ↔ {v | w ~[R] v}.Subsingleton where
  mp h v hv _ hu := (h (· = v) ⟨v, hv, rfl⟩ _ hu).symm
  mpr h _ := fun ⟨_, hu, hpu⟩ _ hv ↦ h hu hv ▸ hpu

/-- Alt₁ defines partial functionality. -/
theorem diamond_le_box_self_iff :
    Diamond R ≤ Box R ↔ ∀ w, {v | w ~[R] v}.Subsingleton :=
  ⟨fun h _ ↦ diamond_le_box_at_iff.1 fun p ↦ h p _, fun h p _ ↦ diamond_le_box_at_iff.2 (h _) p⟩

theorem box_or_box_not_at_iff :
    (∀ p : W → Prop, □[R] p w ∨ □[R] (fun v ↦ ¬ p v) w) ↔
      {v | w ~[R] v}.Subsingleton := by
  rw [← diamond_le_box_at_iff]
  refine forall_congr' fun p ↦ ?_
  rw [← not_diamond, or_comm, or_iff_not_imp_left, not_not]

theorem not_box_and_box_not_at_iff :
    (∀ p : W → Prop, ¬ (□[R] p w ∧ □[R] (fun v ↦ ¬ p v) w)) ↔ ∃ v, w ~[R] v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ p ⟨h₁, h₂⟩ ↦ h₂ v hv (h₁ v hv)⟩
  by_contra hn
  exact h (fun _ ↦ True) ⟨fun _ _ ↦ trivial, fun v hv _ ↦ hn ⟨v, hv⟩⟩

/-- Negation Swap for every `p` at `w`, `□¬p ↔ ¬□p`, holds iff `w` sees exactly one world. -/
theorem box_not_iff_not_box_at_iff :
    (∀ p : W → Prop, □[R] (fun v ↦ ¬ p v) w ↔ ¬ □[R] p w) ↔ ∃! v, w ~[R] v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := not_box_and_box_not_at_iff.1 fun p ⟨h₁, h₂⟩ ↦ (h p).1 h₂ h₁
    exact ⟨v, hv, fun u hu ↦ box_or_box_not_at_iff.1 (fun p ↦ (em _).imp_right (h p).2) hu hv⟩
  · rintro ⟨v, hv, hu⟩ p
    have key (q : W → Prop) : □[R] q w ↔ q v := ⟨fun h ↦ h v hv, fun hq u hwu ↦ hu u hwu ▸ hq⟩
    rw [key, key]

/-- Negation Swap at every world holds iff the relation is the graph of a function. -/
theorem box_compl_eq_iff :
    (∀ p : W → Prop, □[R] pᶜ = (□[R] p)ᶜ) ↔ ∃ f : W' → W, Function.graph f = R := by
  have : (∀ p : W → Prop, □[R] pᶜ = (□[R] p)ᶜ) ↔ ∀ w, ∃! v, w ~[R] v := by
    simp only [← box_not_iff_not_box_at_iff, funext_iff, Pi.compl_apply, compl_iff_not,
      eq_iff_iff]
    exact forall_comm
  rw [this, ← R.exists_graph_eq_iff]
  exact ⟨fun ⟨f, hf, _⟩ ↦ ⟨f, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, hf, fun _ hg ↦ Function.graph_injective (hg.trans hf.symm)⟩⟩

end Functional

/-! ### A pair of relations -/

section Pair

variable {W W' : Type*} {R : SetRel W W'} {S : SetRel W' W}

/-- Both interaction schemas are valid exactly when the two relations are converse. -/
theorem id_le_box_comp_diamond_and_iff :
    id ≤ Box R ∘ Diamond S ∧ id ≤ Box S ∘ Diamond R ↔ R.inv = S := by
  rw [id_le_box_comp_diamond_iff, id_le_box_comp_diamond_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.antisymm fun _ hx ↦ h₂ hx, by rintro rfl; exact ⟨subset_rfl, subset_rfl⟩⟩

/-- A possibility is left adjoint to a necessity exactly when their relations are converse. -/
theorem diamond_box_gc_iff : GaloisConnection (Diamond S) (Box R) ↔ R.inv = S := by
  refine ⟨fun h ↦ (diamondOrderEmbedding _ _).injective ?_, by rintro rfl; exact diamond_box_gc _⟩
  exact funext fun _ ↦ (diamond_box_gc R.inv).l_unique h fun _ ↦ rfl

end Pair

end ModalLogic
