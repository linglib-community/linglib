module

public import Linglib.Core.Order.Grade
public import Linglib.Semantics.Mereology.Basic
public import Linglib.Semantics.Modification.Basic
public import Linglib.Syntax.Number.Bivalent
public import Mathlib.Order.KrullDimension

/-!
# Number features as region operators

Harbour decomposes grammatical number into three features acting on a region of a
join-semilattice of individuals. `[±atomic]` keeps the region's atoms or the rest, `[±minimal]`
its minimal elements or the rest, and `[±additive]` the elements whose join with any element of a
subregion stays in it. Features compose by application, so the dual is `[+minimal]` applied to
`[−atomic]`, and the trial `[+minimal]` applied to `[−minimal]` applied to `[−atomic]`.

`[±atomic]` is an intersective modifier of regions, the meet with a fixed set, and `[±minimal]` is
not: which elements it keeps depends on the region. Applying `[−minimal]` repeatedly strips a region
of its layers, so that `[+minimal]` after `n` applications of `[−minimal]` selects the elements of
height `n` in the region.

A number head carries a bundle of features, whose values compose in a fixed order. Features commute
with the preimage along a strictly monotone map along which parts lift, such as cardinality, so the
region a bundle selects from a lattice of individuals can be computed on their numbers.

## Main definitions

* `Number.Feature.restrict`: the region a valued feature selects from a region.
* `Number.Feature.compose`: the region a list of valued features selects from a region.
* `Number.Bundle.exact`: the region the `[±atomic]` and `[±minimal]` values of a bundle select.
* `Number.additiveIn`: the `[+additive]` elements of a subregion.

## Main results

* `Number.Feature.isIntersective_restrict_atomic`: `[±atomic]` is intersective.
* `Number.singular_subset_minimal`: in a region without the null individual an atom is minimal,
  so `[+atomic]` entails `[+minimal]`.
* `Number.restrict_minimal_false_eq_empty_iff`: `[−minimal]` is empty exactly on quantized regions.
* `Number.mem_atomize_iterate_restrict_minimal_false_iff`: `[+minimal]` after `n` applications of
  `[−minimal]` selects the elements of height `n`.
* `Number.Feature.compose_inter_preimage`: features commute with the preimage along a map that is
  strictly monotone on a region and along which parts lift.
* `Number.Bundle.exact_eq_empty`: a bundle with `[+atomic]` and `[−minimal]` denotes nothing.
* `Number.additive_subregion_is_cum`: the `[+additive]` elements form a cumulative region.

## Implementation notes

Harbour presupposes that the element lies in the region (`[±minimal]`) and in the subregion
(`[±additive]`); here these are conjuncts. Minimality is mathlib's `Minimal`, exposed as
`Mereology.atomize`. With a null individual in the region an atom has a proper part, so
`[+atomic]` no longer entails `[+minimal]`; Martí's revision of `[±minimal]` for that case, which
counts only parts of nonzero numerosity, is not modelled.

`[−atomic]` gives the exclusive plural. Whether the inclusive reading in downward-entailing contexts
is a second meaning or an implicature is open. Martí argues for the former within Harbour's
typology, an inclusive-only plural lacking the `[−atomic]` that duals and paucals are built on, and
the experiments of Tieu, Bill, Romoli and Crain favour the latter. The region of a bundle is called
exact because the numbers it gives are those without the cut of `[±additive]`, which Harbour opposes
to the approximative numbers.

The operators apply to events as well as individuals.

## References

* [harbour-2014]
* [marti-2020a]
* [marti-2020b]
* [marti-2022]
* [tieu-etal-2020]
* [link-1983]
-/

@[expose] public section

namespace Number

open Mereology (CUM QUA atomize atomize_inter_preimage atomize_ne_bot atomize_preimage
  atomize_subset)

variable {D : Type*}

section Additive

variable [SemilatticeSup D] {Q : Set D} {x y : D}

/-- `x` is additive in the region `Q` if it lies in `Q` and so does `x ⊔ y` for every `y` in `Q`,
Harbour's `[+additive]`. -/
def additiveIn (Q : Set D) : Set D := {x | x ∈ Q ∧ ∀ y ∈ Q, x ⊔ y ∈ Q}

@[simp] theorem mem_additiveIn : x ∈ additiveIn Q ↔ x ∈ Q ∧ ∀ y ∈ Q, x ⊔ y ∈ Q := Iff.rfl

theorem additiveIn_subset (Q : Set D) : additiveIn Q ⊆ Q := fun _ h ↦ h.1

theorem additiveIn_sup (hx : x ∈ additiveIn Q) (hy : y ∈ additiveIn Q) :
    x ⊔ y ∈ additiveIn Q := by
  refine ⟨hx.2 y hy.1, fun z hz ↦ ?_⟩
  rw [sup_assoc]
  exact hx.2 (y ⊔ z) (hy.2 z hz)

/-- The additive elements of a region form a cumulative region. -/
theorem additive_subregion_is_cum (Q : Set D) : CUM (additiveIn Q) :=
  fun _ hx _ hy ↦ additiveIn_sup hx hy

instance [Fintype D] [DecidablePred (· ∈ Q)] : DecidablePred (· ∈ additiveIn Q) := fun x ↦
  decidable_of_iff (x ∈ Q ∧ ∀ y ∈ Q, x ⊔ y ∈ Q) Iff.rfl

end Additive

variable [PartialOrder D] [OrderBot D] {P : Set D} {x : D}

/-- The region a valued feature selects from the region `P`: `[+atomic]` its atoms and
`[−atomic]` the rest, `[+minimal]` its minimal elements and `[−minimal]` the rest. `[±additive]`
cuts a region at a height the region does not fix, and leaves it. -/
def Feature.restrict : Feature → Bool → Set D → Set D
  | .atomic, true, P => P ∩ {x | IsAtom x}
  | .atomic, false, P => P \ {x | IsAtom x}
  | .minimal, true, P => atomize P
  | .minimal, false, P => P \ atomize P
  | .additive, _, P => P

@[simp] theorem Feature.mem_restrict_atomic_true :
    x ∈ Feature.restrict .atomic true P ↔ x ∈ P ∧ IsAtom x := Iff.rfl

@[simp] theorem Feature.mem_restrict_atomic_false :
    x ∈ Feature.restrict .atomic false P ↔ x ∈ P ∧ ¬ IsAtom x := Iff.rfl

@[simp] theorem Feature.restrict_minimal_true (P : Set D) :
    Feature.restrict .minimal true P = atomize P := rfl

@[simp] theorem Feature.mem_restrict_minimal_false :
    x ∈ Feature.restrict .minimal false P ↔ x ∈ P ∧ x ∉ atomize P := Iff.rfl

@[simp] theorem Feature.restrict_additive (v : Bool) (P : Set D) :
    Feature.restrict .additive v P = P := rfl

theorem Feature.restrict_le (f : Feature) (v : Bool) (P : Set D) : f.restrict v P ⊆ P :=
  match f, v with
  | .atomic, true => Set.inter_subset_left
  | .atomic, false | .minimal, false => Set.sdiff_subset
  | .minimal, true => atomize_subset P
  | .additive, _ => subset_rfl

/-- `[±atomic]` is an intersective modifier of regions: it meets a region with the atoms or with
the rest, whatever the region. -/
theorem Feature.isIntersective_restrict_atomic (v : Bool) :
    Modifier.IsIntersective (Feature.restrict .atomic v : Set D → Set D) := by
  cases v
  exacts [⟨{x | IsAtom x}ᶜ, fun P ↦ by ext x; simp [and_comm]⟩,
    ⟨{x | IsAtom x}, fun P ↦ by ext x; simp [and_comm]⟩]

/-- `[−minimal]` selects nothing exactly from the quantized regions, whose elements are all
minimal. -/
theorem restrict_minimal_false_eq_empty_iff :
    Feature.restrict .minimal false P = ∅ ↔ QUA P := by
  rw [Feature.restrict, Set.sdiff_eq_empty]
  exact ⟨(setOfPred_minimal_antichain _).subset, fun h _ ↦ h.minimal_mem_iff.2⟩

/-- An atom of a region excluding the null individual is minimal in it, so
`[+atomic]` entails `[+minimal]`. -/
theorem singular_subset_minimal (hP : ∀ y ∈ P, y ≠ ⊥)
    (hx : x ∈ Feature.restrict .atomic true P) : x ∈ atomize P :=
  ⟨hx.1, fun _ hy hle ↦ ((hx.2.le_iff_eq (hP _ hy)).1 hle).ge⟩

/-! ### Recursion on `[±minimal]`

Each application of `[−minimal]` removes the lowest layer of what the last one left, so `n` of them
leave the elements above `n` layers. How many layers of a region lie below an element is its height
in the region, the length of the longest chain of the region that ends in it. -/

section Height

theorem iterate_restrict_minimal_false_subset (n : ℕ) (P : Set D) :
    (Feature.restrict .minimal false)^[n] P ⊆ P := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Feature.restrict_le _ _ _).trans ih

omit [OrderBot D] in
private theorem mem_atomize_iff_height_eq {n : ℕ} {Q : Set D} (hQ : Q ⊆ P)
    (h : ∀ x : P, (x : D) ∈ Q ↔ (n : ℕ∞) ≤ Order.height x) (x : P) :
    (x : D) ∈ atomize Q ↔ Order.height x = n := by
  rw [Order.height_eq_coe_iff_minimal_le_height]
  exact ⟨fun hx ↦ ⟨(h x).1 hx.1, fun y hy hyx ↦ hx.2 ((h y).2 hy) hyx⟩,
    fun hx ↦ ⟨(h x).2 hx.1, fun y hy hyx ↦ hx.2 (y := ⟨y, hQ hy⟩) ((h _).1 hy) hyx⟩⟩

/-- `n` applications of `[−minimal]` leave the elements of height at least `n` in the region. -/
theorem mem_iterate_restrict_minimal_false_iff (n : ℕ) (x : P) :
    (x : D) ∈ (Feature.restrict .minimal false)^[n] P ↔ (n : ℕ∞) ≤ Order.height x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Feature.mem_restrict_minimal_false,
      mem_atomize_iff_height_eq (iterate_restrict_minimal_false_subset n P) ih, ih,
      Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top n), lt_iff_le_and_ne, ne_comm]

/-- `[+minimal]` after `n` applications of `[−minimal]` selects the elements of height `n` in the
region. -/
theorem mem_atomize_iterate_restrict_minimal_false_iff (n : ℕ) (x : P) :
    (x : D) ∈ atomize ((Feature.restrict .minimal false)^[n] P) ↔ Order.height x = n :=
  mem_atomize_iff_height_eq (iterate_restrict_minimal_false_subset n P)
    (mem_iterate_restrict_minimal_false_iff n) x

end Height

/-! ### Composing features

A sequence of valued features composes by application, the last in the list first. -/

/-- The region a list of valued features selects from `P`, the features applying from the last to
the first: `[(.minimal, true), (.atomic, false)]` gives `(+minimal(−atomic(P)))`. -/
def Feature.compose (l : List (Feature × Bool)) (P : Set D) : Set D :=
  l.foldr (fun v ↦ v.1.restrict v.2) P

@[simp] theorem Feature.compose_nil (P : Set D) : Feature.compose [] P = P := rfl

@[simp] theorem Feature.compose_cons (v : Feature × Bool) (l : List (Feature × Bool)) (P : Set D) :
    Feature.compose (v :: l) P = v.1.restrict v.2 (Feature.compose l P) := rfl

theorem Feature.compose_subset (l : List (Feature × Bool)) (P : Set D) :
    Feature.compose l P ⊆ P :=
  List.foldrRecOn (motive := (· ⊆ P)) l _ subset_rfl fun _ h v _ ↦
    (v.1.restrict_le v.2 _).trans h

/-- Wherever `[±atomic]` stands in a composition, what is selected has the value it carries. -/
theorem Feature.compose_subset_restrict_atomic {l : List (Feature × Bool)} {v : Bool}
    (hv : (.atomic, v) ∈ l) (P : Set D) :
    Feature.compose l P ⊆ Feature.restrict .atomic v P := by
  induction l with
  | nil => cases hv
  | cons w l ih =>
    obtain rfl | h := List.mem_cons.1 hv
    · exact fun x hx ↦ by
        cases v <;> exact ⟨Feature.compose_subset l P hx.1, hx.2⟩
    · exact (w.1.restrict_le w.2 _).trans (ih h)

/-! ### Regions along a map

A map that is strictly monotone on a region, and along which the parts of an element of the region
lift to parts in the region, preserves and reflects minimality there. The features then act on the
region as they act on its image. In a part structure graded by `ℕ` the grade is such a map, and so
is the inclusion of a lower set. -/

section Preimage

variable {E : Type*} [PartialOrder E] [OrderBot E] {g : D → E}

/-- Let `g` be strictly monotone on a region `R` and match its atoms with atoms, and let every part
of `g x` in `S` be the image of a part of `x` in `R`. Then a valued feature selects from the
elements of `R` sent into `S` those sent into what it selects from `S`. -/
theorem Feature.restrict_inter_preimage {R : Set D} {S : Set E} (hg : StrictMonoOn g R)
    (ha : ∀ x ∈ R, IsAtom x ↔ IsAtom (g x))
    (hf : ∀ x ∈ R, ∀ j ∈ S, j ≤ g x → ∃ y ∈ R, y ≤ x ∧ g y = j) (f : Feature) (v : Bool) :
    f.restrict v (R ∩ g ⁻¹' S) = R ∩ g ⁻¹' f.restrict v S := by
  match f, v with
  | .atomic, true | .atomic, false => ext x; have := ha x; simp; tauto
  | .minimal, true => exact atomize_inter_preimage hg hf
  | .minimal, false =>
    ext x
    simp only [mem_restrict_minimal_false, atomize_inter_preimage hg hf, Set.mem_inter_iff,
      Set.mem_preimage]
    tauto
  | .additive, _ => rfl

/-- Composed features act on the elements of a region sent into `S` as they act on `S`. -/
theorem Feature.compose_inter_preimage {R : Set D} {S : Set E} (hg : StrictMonoOn g R)
    (ha : ∀ x ∈ R, IsAtom x ↔ IsAtom (g x))
    (hf : ∀ x ∈ R, ∀ j ∈ S, j ≤ g x → ∃ y ∈ R, y ≤ x ∧ g y = j) (l : List (Feature × Bool)) :
    Feature.compose l (R ∩ g ⁻¹' S) = R ∩ g ⁻¹' Feature.compose l S := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [compose_cons, compose_cons, ih, restrict_inter_preimage hg ha
      fun x hx j hj ↦ hf x hx j (compose_subset l S hj)]

/-- Under a strictly monotone map along which parts lift, a valued feature selects from the preimage
of a region the preimage of what it selects from the region. -/
theorem Feature.restrict_preimage (hg : StrictMono g)
    (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) g) (f : Feature) (v : Bool) (S : Set E) :
    f.restrict v (g ⁻¹' S) = g ⁻¹' f.restrict v S := by
  have hbot : g ⊥ = ⊥ := by
    obtain ⟨c, hc, h⟩ := hf (a := ⊥) (bot_le (a := g ⊥))
    rwa [le_bot_iff.1 hc] at h
  have hatom : g ⁻¹' {y | IsAtom y} = {x | IsAtom x} := by
    rw [← atomize_ne_bot, ← atomize_preimage hg hf, ← atomize_ne_bot]
    exact congrArg atomize <| Set.ext fun x ↦ not_congr <| hbot ▸ hg.apply_eq_bot_iff
  simpa using f.restrict_inter_preimage (R := .univ) (S := S) (hg.strictMonoOn _)
    (fun x _ ↦ (Set.ext_iff.1 hatom x).symm)
    (fun _ _ _ _ h ↦ let ⟨y, hy, e⟩ := hf h; ⟨y, trivial, hy, e⟩) v

/-- The region a valued feature selects from the individuals of the grades `S` is that of the
grades it selects from `S`. -/
theorem Feature.restrict_grade_preimage [GradeMinOrder ℕ D] (f : Feature) (v : Bool) (S : Set ℕ) :
    f.restrict v (grade ℕ ⁻¹' S : Set D) = grade ℕ ⁻¹' f.restrict v S :=
  f.restrict_preimage grade_strictMono (fun _ _ ↦ exists_le_grade_eq) v S

/-- Composed features select from the individuals of the grades `S` those of the grades they select
from `S`. -/
theorem Feature.compose_grade_preimage [GradeMinOrder ℕ D] (l : List (Feature × Bool))
    (S : Set ℕ) : Feature.compose l (grade ℕ ⁻¹' S : Set D) = grade ℕ ⁻¹' Feature.compose l S :=
  (List.foldr_hom (grade ℕ ⁻¹' ·) fun v S ↦ v.1.restrict_grade_preimage v.2 S)

end Preimage

/-- Composed features select from the part of a region inside a lower set the part of their
selection inside that set. -/
theorem Feature.compose_inter_of_isLowerSet (l : List (Feature × Bool)) (P : Set D) {L : Set D}
    (hL : IsLowerSet L) : Feature.compose l (P ∩ L) = Feature.compose l P ∩ L := by
  rw [Set.inter_comm P, Set.inter_comm _ L]
  exact Feature.compose_inter_preimage (g := id) strictMonoOn_id (fun _ _ ↦ Iff.rfl)
    (fun _ hx j _ hj ↦ ⟨j, hL hj hx, hj, rfl⟩) l

/-! ### Bundles -/

/-- The order in which the values of a bundle compose, `[±atomic]` before `[±minimal]` and the
negative value of each before the positive, listed from the last to apply. -/
def compositionOrder : List (Feature × Bool) :=
  [(.minimal, true), (.minimal, false), (.atomic, true), (.atomic, false)]

namespace Bundle

/-- The region a bundle's `[±atomic]` and `[±minimal]` values select from `P`. These are the
features of the exact numbers; the cut that `[±additive]` makes for the approximative ones is not
fixed by the region. -/
def exact (b : Bundle) (P : Set D) : Set D :=
  Feature.compose (compositionOrder.filter (· ∈ b)) P

theorem exact_subset (b : Bundle) (P : Set D) : b.exact P ⊆ P := Feature.compose_subset _ P

theorem exact_subset_restrict_atomic {b : Bundle} {v : Bool} (hb : (.atomic, v) ∈ b) (P : Set D) :
    b.exact P ⊆ Feature.restrict .atomic v P :=
  Feature.compose_subset_restrict_atomic
    (List.mem_filter.2 ⟨by cases v <;> simp [compositionOrder], decide_eq_true hb⟩) P

/-- A bundle with `[+atomic]` and `[−minimal]` denotes nothing, since the atoms of a region are all
minimal among themselves. -/
theorem exact_eq_empty {b : Bundle} (ha : (.atomic, true) ∈ b) (hm : (.minimal, false) ∈ b)
    (P : Set D) : b.exact P = ∅ := by
  have key : ∀ Q : Set D, Feature.restrict .minimal false (Feature.restrict .atomic true Q) = ∅ :=
    fun Q ↦ restrict_minimal_false_eq_empty_iff.2 fun x hx y hy hne hle ↦
      hne ((hy.2.le_iff_eq hx.2.1).1 hle)
  by_cases h₁ : (.minimal, true) ∈ b <;> by_cases h₂ : (.atomic, false) ∈ b <;>
    simp [exact, compositionOrder, ha, hm, h₁, h₂, key, -Feature.restrict_minimal_true] <;>
    exact Set.subset_empty_iff.1 (Feature.restrict_le _ _ _)

/-- The region of a bundle among the individuals of the grades `S` is that of the grades of its
region in `S`. -/
theorem exact_grade_preimage [GradeMinOrder ℕ D] (b : Bundle) (S : Set ℕ) :
    b.exact (grade ℕ ⁻¹' S : Set D) = grade ℕ ⁻¹' b.exact S :=
  Feature.compose_grade_preimage _ S

/-- The region of a bundle inside a lower set is the part of its region inside that set. -/
theorem exact_inter_of_isLowerSet (b : Bundle) (P : Set D) {L : Set D} (hL : IsLowerSet L) :
    b.exact (P ∩ L) = b.exact P ∩ L :=
  Feature.compose_inter_of_isLowerSet _ P hL

end Bundle

end Number
