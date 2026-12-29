module

public import Linglib.Core.Order.Grade
public import Linglib.Semantics.Mereology.Basic
public import Linglib.Semantics.Modification.Basic
public import Linglib.Syntax.Number.Bivalent
public import Mathlib.Order.Disjointed
public import Mathlib.Order.KrullDimension

/-!
# Number features as region operators

Harbour decomposes grammatical number into three features acting on a region of a join-semilattice
of individuals. `[±atomic]` keeps the region's atoms or the rest and `[±minimal]` its minimal
elements or the rest. `[±additive]` cuts the region in two and keeps the elements whose join with
any element on their side of the cut stays on it, or the rest. The height of the cut is not fixed by
the region, and is an argument of the operator. Features compose by application, so the dual is
`[+minimal]` applied to `[−atomic]`, and the trial `[+minimal]` applied to `[−minimal]` applied to
`[−atomic]`.

`[±atomic]` is an intersective modifier of regions and `[±minimal]` is not, since which elements it
keeps depends on the region.

A number head carries a bundle of features, whose values compose in a fixed order. `[±atomic]` and
`[±minimal]` commute with the map from individuals to their cardinalities, so what they select from
a lattice of individuals can be computed on their numbers. The same does not hold of `[±additive]`.

A language fixes which features are active and which may carry both values, and so its bundles.
Where the regions of two bundles are nested, the bundle with the larger region is used only outside
the smaller one, a competition that Harbour calls *Lexical Complementarity*.

## Main definitions

* `Number.restrictAtomic`, `Number.restrictMinimal`: the regions `[±atomic]` and `[±minimal]` select
  from a region.
* `Number.additiveIn`: the additive elements of a region.
* `Number.restrictAdditive`: the region `[±additive]` selects, given what lies above its cut.
* `Number.Feature.compose`: the region a list of valued features selects from a region.
* `Number.Bundle.region`: the region a bundle selects, its values composing in a fixed order.
* `Number.Setting.cell`: the region a bundle is used of in a system, after competition.

## Main results

* `Number.isIntersective_restrictAtomic`: `[±atomic]` is intersective.
* `Number.singular_subset_minimal`: in a region without the null individual an atom is minimal, so
  `[+atomic]` entails `[+minimal]`.
* `Number.restrictMinimal_false_eq_empty_iff`: `[−minimal]` is empty exactly on quantized regions.
* `Number.mem_atomize_iterate_restrictMinimal_false_iff`: `[+minimal]` after `n` applications of
  `[−minimal]` selects the elements of height `n`.
* `Number.additive_subregion_is_cum`: the additive elements of a region form a cumulative region.
* `Number.Feature.compose_inter_preimage`: `[±atomic]` and `[±minimal]` commute with the preimage
  along a map that is strictly monotone on a region and along which parts lift.
* `Number.Bundle.region_eq_empty`: a bundle with `[+atomic]` and `[−minimal]` denotes nothing.

## Implementation notes

Harbour presupposes that the element lies in the region (`[±minimal]`) and in the subregion
(`[±additive]`); here these are conjuncts. The subregion is a free variable of his `[±additive]`,
bounded or unbounded by the value that introduces it; here it is the side of the cut the element
lies on, and the cut is given by the set of the elements above it. Under recursion the feature
applies twice, with a cut for each application. Minimality is mathlib's `Minimal`, exposed as
`Mereology.atomize`. With a null individual in the region an atom has a proper part, so `[+atomic]`
no longer entails `[+minimal]`; Martí's revision of `[±minimal]` for that case, which counts only
parts of nonzero numerosity, is not modelled.

`[−atomic]` gives the exclusive plural. Whether the inclusive reading in downward-entailing contexts
is a second meaning or an implicature is open. Martí argues for the former within Harbour's
typology, an inclusive-only plural lacking the `[−atomic]` that duals and paucals are built on, and
the experiments of Tieu, Bill, Romoli, and Crain favour the latter.

The operators apply to events as well as individuals.

## References

* [harbour-2014]
* [harbour-2016]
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

/-! ### The operators -/

section Atomic

variable [PartialOrder D] [OrderBot D] {P : Set D} {x : D}

/-- `[+atomic]` selects the atoms of a region and `[−atomic]` the rest. -/
def restrictAtomic : Bool → Set D → Set D
  | true, P => P ∩ {x | IsAtom x}
  | false, P => P \ {x | IsAtom x}

@[simp] theorem mem_restrictAtomic_true : x ∈ restrictAtomic true P ↔ x ∈ P ∧ IsAtom x := Iff.rfl

@[simp] theorem mem_restrictAtomic_false :
    x ∈ restrictAtomic false P ↔ x ∈ P ∧ ¬ IsAtom x := Iff.rfl

theorem restrictAtomic_subset : ∀ (v : Bool) (P : Set D), restrictAtomic v P ⊆ P
  | true, _ => Set.inter_subset_left
  | false, _ => Set.sdiff_subset

/-- `[±atomic]` is an intersective modifier of regions: it meets a region with the atoms or with
the rest, whatever the region. -/
theorem isIntersective_restrictAtomic (v : Bool) :
    Modifier.IsIntersective (restrictAtomic v : Set D → Set D) := by
  cases v
  exacts [⟨{x | IsAtom x}ᶜ, fun P ↦ by ext x; simp [and_comm]⟩,
    ⟨{x | IsAtom x}, fun P ↦ by ext x; simp [and_comm]⟩]

end Atomic

section Minimal

variable [PartialOrder D] {P : Set D} {x : D}

/-- `[+minimal]` selects the minimal elements of a region and `[−minimal]` the rest. -/
def restrictMinimal : Bool → Set D → Set D
  | true, P => atomize P
  | false, P => P \ atomize P

@[simp] theorem restrictMinimal_true (P : Set D) : restrictMinimal true P = atomize P := rfl

@[simp] theorem mem_restrictMinimal_false :
    x ∈ restrictMinimal false P ↔ x ∈ P ∧ x ∉ atomize P := Iff.rfl

theorem restrictMinimal_subset : ∀ (v : Bool) (P : Set D), restrictMinimal v P ⊆ P
  | true, P => atomize_subset P
  | false, _ => Set.sdiff_subset

/-- `[−minimal]` selects nothing exactly from the quantized regions, whose elements are all
minimal. -/
theorem restrictMinimal_false_eq_empty_iff : restrictMinimal false P = ∅ ↔ QUA P := by
  rw [restrictMinimal, Set.sdiff_eq_empty]
  exact ⟨(setOfPred_minimal_antichain _).subset, fun h _ ↦ h.minimal_mem_iff.2⟩

/-- An atom of a region excluding the null individual is minimal in it, so
`[+atomic]` entails `[+minimal]`. -/
theorem singular_subset_minimal [OrderBot D] (hP : ∀ y ∈ P, y ≠ ⊥)
    (hx : x ∈ restrictAtomic true P) : x ∈ atomize P :=
  ⟨hx.1, fun _ hy hle ↦ ((hx.2.le_iff_eq (hP _ hy)).1 hle).ge⟩

end Minimal

section Additive

variable [SemilatticeSup D] {Q U : Set D} {x y : D}

/-- The additive elements of `Q` are those whose join with any element of `Q` lies in `Q`. -/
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

/-- Every element of a region is additive in it exactly when the region is cumulative. -/
theorem additiveIn_eq_self_iff : additiveIn Q = Q ↔ CUM Q :=
  ⟨fun h ↦ h ▸ additive_subregion_is_cum Q,
    fun h ↦ (additiveIn_subset Q).antisymm fun _ hx ↦ ⟨hx, fun _ hy ↦ h hx hy⟩⟩

/-- `[±additive]` with the cut under the elements of `U` divides a region into a side below the cut
and a side above it; `[+additive]` selects the elements additive in the side they lie in, and
`[−additive]` the rest. -/
def restrictAdditive (U : Set D) : Bool → Set D → Set D
  | true, P => additiveIn (P \ U) ∪ additiveIn (P ∩ U)
  | false, P => P \ (additiveIn (P \ U) ∪ additiveIn (P ∩ U))

theorem restrictAdditive_subset (U : Set D) : ∀ (v : Bool) (P : Set D), restrictAdditive U v P ⊆ P
  | true, _ => Set.union_subset ((additiveIn_subset _).trans Set.sdiff_subset)
      ((additiveIn_subset _).trans Set.inter_subset_left)
  | false, _ => Set.sdiff_subset

end Additive

/-! ### Recursion on `[±minimal]`

Each application of `[−minimal]` removes the lowest layer of what the last one left, so `n` of them
leave the elements above `n` layers. How many layers of a region lie below an element is its height
in the region, the length of the longest chain of the region that ends in it. -/

section Height

variable [PartialOrder D] {P : Set D}

theorem iterate_restrictMinimal_false_subset (n : ℕ) (P : Set D) :
    (restrictMinimal false)^[n] P ⊆ P := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (restrictMinimal_subset _ _).trans ih

private theorem mem_atomize_iff_height_eq {n : ℕ} {Q : Set D} (hQ : Q ⊆ P)
    (h : ∀ x : P, (x : D) ∈ Q ↔ (n : ℕ∞) ≤ Order.height x) (x : P) :
    (x : D) ∈ atomize Q ↔ Order.height x = n := by
  rw [Order.height_eq_coe_iff_minimal_le_height]
  exact ⟨fun hx ↦ ⟨(h x).1 hx.1, fun y hy hyx ↦ hx.2 ((h y).2 hy) hyx⟩,
    fun hx ↦ ⟨(h x).2 hx.1, fun y hy hyx ↦ hx.2 (y := ⟨y, hQ hy⟩) ((h _).1 hy) hyx⟩⟩

/-- `n` applications of `[−minimal]` leave the elements of height at least `n` in the region. -/
theorem mem_iterate_restrictMinimal_false_iff (n : ℕ) (x : P) :
    (x : D) ∈ (restrictMinimal false)^[n] P ↔ (n : ℕ∞) ≤ Order.height x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_restrictMinimal_false,
      mem_atomize_iff_height_eq (iterate_restrictMinimal_false_subset n P) ih, ih,
      Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top n), lt_iff_le_and_ne, ne_comm]

/-- `[+minimal]` after `n` applications of `[−minimal]` selects the elements of height `n` in the
region. -/
theorem mem_atomize_iterate_restrictMinimal_false_iff (n : ℕ) (x : P) :
    (x : D) ∈ atomize ((restrictMinimal false)^[n] P) ↔ Order.height x = n :=
  mem_atomize_iff_height_eq (iterate_restrictMinimal_false_subset n P)
    (mem_iterate_restrictMinimal_false_iff n) x

end Height

/-! ### Regions along a map

A map that is strictly monotone on a region, and along which the parts of an element of the region
lift to parts in the region, preserves and reflects minimality there. `[±atomic]` and `[±minimal]`
then act on the region as they act on its image. In a part structure graded by `ℕ` the grade is
such a map, and so is the inclusion of a lower set. -/

section Preimage

variable [PartialOrder D] {E : Type*} [PartialOrder E] {g : D → E} {R : Set D} {S : Set E}

theorem restrictAtomic_inter_preimage [OrderBot D] [OrderBot E]
    (ha : ∀ x ∈ R, IsAtom x ↔ IsAtom (g x)) (v : Bool) :
    restrictAtomic v (R ∩ g ⁻¹' S) = R ∩ g ⁻¹' restrictAtomic v S := by
  ext x
  have := ha x
  cases v <;> simp <;> tauto

theorem restrictMinimal_inter_preimage (hg : StrictMonoOn g R)
    (hf : ∀ x ∈ R, ∀ j ∈ S, j ≤ g x → ∃ y ∈ R, y ≤ x ∧ g y = j) (v : Bool) :
    restrictMinimal v (R ∩ g ⁻¹' S) = R ∩ g ⁻¹' restrictMinimal v S := by
  cases v
  · ext x
    simp only [mem_restrictMinimal_false, atomize_inter_preimage hg hf, Set.mem_inter_iff,
      Set.mem_preimage]
    tauto
  · exact atomize_inter_preimage hg hf

theorem restrictMinimal_preimage (hg : StrictMono g) (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) g)
    (v : Bool) (S : Set E) : restrictMinimal v (g ⁻¹' S) = g ⁻¹' restrictMinimal v S := by
  simpa using restrictMinimal_inter_preimage (R := .univ) (S := S) (hg.strictMonoOn _)
    (fun _ _ _ _ h ↦ let ⟨y, hy, e⟩ := hf h; ⟨y, trivial, hy, e⟩) v

/-- A strictly monotone map along which parts lift preserves and reflects atoms. -/
theorem isAtom_iff_of_fibration [OrderBot D] [OrderBot E] (hg : StrictMono g)
    (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) g) (x : D) : IsAtom x ↔ IsAtom (g x) := by
  have hbot : g ⊥ = ⊥ := by
    obtain ⟨c, hc, h⟩ := hf (a := ⊥) (bot_le (a := g ⊥))
    rwa [le_bot_iff.1 hc] at h
  have hatom : g ⁻¹' {y | IsAtom y} = {x | IsAtom x} := by
    rw [← atomize_ne_bot, ← atomize_preimage hg hf, ← atomize_ne_bot]
    exact congrArg atomize <| Set.ext fun x ↦ not_congr <| hbot ▸ hg.apply_eq_bot_iff
  exact (Set.ext_iff.1 hatom x).symm

theorem restrictAtomic_preimage [OrderBot D] [OrderBot E] (hg : StrictMono g)
    (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) g) (v : Bool) (S : Set E) :
    restrictAtomic v (g ⁻¹' S) = g ⁻¹' restrictAtomic v S := by
  simpa using restrictAtomic_inter_preimage (R := .univ) (S := S)
    (fun x _ ↦ isAtom_iff_of_fibration hg hf x) v

end Preimage

/-! ### Composing features

A sequence of valued features composes by application, the last in the list first. Under recursion
`[±additive]` applies twice, each time with a cut of its own. -/

section Compose

variable [SemilatticeSup D] [OrderBot D] {cut : ℕ → Set D} {P : Set D}

/-- The region a valued feature selects from a region, the cut of `[±additive]` lying under the
elements of `U`. -/
def Feature.restrict (U : Set D) : Feature → Bool → Set D → Set D
  | .atomic => restrictAtomic
  | .minimal => restrictMinimal
  | .additive => restrictAdditive U

@[simp] theorem Feature.restrict_atomic (U : Set D) :
    Feature.restrict U .atomic = restrictAtomic := rfl

@[simp] theorem Feature.restrict_minimal (U : Set D) :
    Feature.restrict U .minimal = restrictMinimal := rfl

@[simp] theorem Feature.restrict_additive (U : Set D) :
    Feature.restrict U .additive = restrictAdditive U := rfl

theorem Feature.restrict_subset (U : Set D) :
    ∀ (f : Feature) (v : Bool) (P : Set D), f.restrict U v P ⊆ P
  | .atomic => restrictAtomic_subset
  | .minimal => restrictMinimal_subset
  | .additive => restrictAdditive_subset U

/-- The region a list of valued features selects from `P`, the features applying from the last to
the first: `[(.minimal, true), (.atomic, false)]` gives `(+minimal(−atomic(P)))`. The `n`-th
application of `[±additive]`, counted from zero, cuts under the elements of `cut n`. -/
def Feature.compose (cut : ℕ → Set D) : List (Feature × Bool) → Set D → Set D
  | [], P => P
  | v :: l, P => v.1.restrict (cut (l.countP (·.1 = .additive))) v.2 (Feature.compose cut l P)

@[simp] theorem Feature.compose_nil : Feature.compose cut [] P = P := rfl

theorem Feature.compose_cons (v : Feature × Bool) (l : List (Feature × Bool)) :
    Feature.compose cut (v :: l) P =
      v.1.restrict (cut (l.countP (·.1 = .additive))) v.2 (Feature.compose cut l P) := rfl

theorem Feature.compose_append_subset (l l' : List (Feature × Bool)) (P : Set D) :
    Feature.compose cut (l ++ l') P ⊆ Feature.compose cut l' P := by
  induction l with
  | nil => exact subset_rfl
  | cons v l ih => exact (v.1.restrict_subset _ _ _).trans ih

theorem Feature.compose_subset (l : List (Feature × Bool)) (P : Set D) :
    Feature.compose cut l P ⊆ P := by
  simpa using Feature.compose_append_subset (cut := cut) l [] P

/-- Wherever `[±atomic]` stands in a composition, what is selected has the value it carries. -/
theorem Feature.compose_subset_restrictAtomic {l : List (Feature × Bool)} {v : Bool}
    (hv : (.atomic, v) ∈ l) (P : Set D) : Feature.compose cut l P ⊆ restrictAtomic v P := by
  induction l with
  | nil => cases hv
  | cons w l ih =>
    obtain rfl | h := List.mem_cons.1 hv
    · exact fun x hx ↦ by cases v <;> exact ⟨Feature.compose_subset l P hx.1, hx.2⟩
    · exact (w.1.restrict_subset _ _ _).trans (ih h)

/-- Composed features without `[±additive]` act on the elements of a region sent into `S` as they
act on `S`. -/
theorem Feature.compose_inter_preimage {E : Type*} [SemilatticeSup E] [OrderBot E] {g : D → E}
    {R : Set D} {S : Set E} (hg : StrictMonoOn g R) (ha : ∀ x ∈ R, IsAtom x ↔ IsAtom (g x))
    (hf : ∀ x ∈ R, ∀ j ∈ S, j ≤ g x → ∃ y ∈ R, y ≤ x ∧ g y = j) (cut' : ℕ → Set E)
    {l : List (Feature × Bool)} (hl : ∀ v ∈ l, v.1 ≠ .additive) :
    Feature.compose cut l (R ∩ g ⁻¹' S) = R ∩ g ⁻¹' Feature.compose cut' l S := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hf' := fun x hx j hj ↦ hf x hx j (compose_subset (cut := cut') l S hj)
    rw [compose_cons, compose_cons, ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)]
    obtain ⟨_ | _ | _, v⟩ := v
    · exact restrictAtomic_inter_preimage ha v
    · exact restrictMinimal_inter_preimage hg hf' v
    · exact absurd rfl (hl _ List.mem_cons_self)

end Compose

/-! ### Bundles -/

/-- The order in which the values of a bundle compose, listed from the last to apply: `[±atomic]`,
then `[±minimal]`, then `[±additive]`. The negative value of `[±minimal]` applies before the
positive, and the positive value of `[±additive]` before the negative. -/
def compositionOrder : List (Feature × Bool) :=
  [(.additive, false), (.additive, true), (.minimal, true), (.minimal, false), (.atomic, true),
    (.atomic, false)]

namespace Bundle

variable [SemilatticeSup D] [OrderBot D] {cut : ℕ → Set D} {b : Bundle}

/-- The region the values of a bundle select from `P`. -/
def region (cut : ℕ → Set D) (b : Bundle) (P : Set D) : Set D :=
  Feature.compose cut (compositionOrder.filter (· ∈ b)) P

theorem region_subset (cut : ℕ → Set D) (b : Bundle) (P : Set D) : b.region cut P ⊆ P :=
  Feature.compose_subset _ P

theorem region_subset_restrictAtomic {v : Bool} (hb : (.atomic, v) ∈ b) (P : Set D) :
    b.region cut P ⊆ restrictAtomic v P :=
  Feature.compose_subset_restrictAtomic
    (List.mem_filter.2 ⟨by cases v <;> simp [compositionOrder], decide_eq_true hb⟩) P

/-- A bundle with `[+atomic]` and `[−minimal]` denotes nothing, since the atoms of a region are all
minimal among themselves. -/
theorem region_eq_empty (ha : (.atomic, true) ∈ b) (hm : (.minimal, false) ∈ b) (P : Set D) :
    b.region cut P = ∅ := by
  have key (Q : Set D) : restrictMinimal false (restrictAtomic true Q) = ∅ :=
    restrictMinimal_false_eq_empty_iff.2 fun x hx y hy hne hle ↦
      hne ((hy.2.le_iff_eq hx.2.1).1 hle)
  have hl : compositionOrder.filter (· ∈ b) =
      [(.additive, false), (.additive, true), (.minimal, true)].filter (· ∈ b) ++
        (.minimal, false) :: (.atomic, true) :: [(.atomic, false)].filter (· ∈ b) := by
    simp [compositionOrder, List.filter_cons, ha, hm]
    split_ifs <;> rfl
  rw [region, hl]
  refine Set.subset_empty_iff.1 ((Feature.compose_append_subset _ _ P).trans ?_)
  rw [Feature.compose_cons, Feature.compose_cons]
  exact (key _).subset

end Bundle

/-! ### Competition

Two bundles of a system can both be true of a referent, as `[−atomic]` and `[+minimal −atomic]` are
of a pair. The one with the larger region is then used only where the other is not true. -/

namespace Setting

variable [SemilatticeSup D] [OrderBot D] {σ : Setting} {cut : ℕ → Set D} {P : Set D}
  {b : {b // b ∈ σ.bundles}} {x : D}

open Classical in
/-- The cell of a bundle in a setting is its region less the regions of the setting's bundles that
lie properly inside it. -/
noncomputable def cell (σ : Setting) (cut : ℕ → Set D) (P : Set D) (b : {b // b ∈ σ.bundles}) :
    Set D :=
  letI : LocallyFiniteOrderBot {R // R ∈ σ.bundles.map (Bundle.region cut · P)} :=
    .ofIic' _ (fun R ↦ {R' | R' ≤ R}) (by simp)
  disjointed (Subtype.val : {R // R ∈ σ.bundles.map (Bundle.region cut · P)} → Set D)
    ⟨b.1.region cut P, List.mem_map_of_mem (f := (Bundle.region cut · P)) b.2⟩

theorem mem_cell_iff : x ∈ σ.cell cut P b ↔ x ∈ b.1.region cut P ∧
    ∀ b' ∈ σ.bundles, b'.region cut P ⊂ b.1.region cut P → x ∉ b'.region cut P := by
  simp only [cell, disjointed_apply, Finset.sup_set_eq_biUnion]
  simpa using by grind

end Setting

end Number
