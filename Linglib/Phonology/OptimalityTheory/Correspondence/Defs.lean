/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

/-!
# Correspondences

A correspondence between two structures is a finite relation between their positions. When /pat/
surfaces as [pt], the first and the third segments of the input correspond to the two segments of
the output, and the second corresponds to none. Reading a correspondence from the output to the
input gives its converse. Following one from an input to an output, and then another from that
output to a third form, gives their composite. A relation between segments gives a correspondence
between any two strings, in which two positions correspond when their segments bear the relation.

## Main definitions

* `Correspondence ι κ`: the correspondences between the positions `ι` and `κ`.
* `Correspondence.rel R`: the correspondence `R` as a `SetRel`.
* `Correspondence.inv R`: the converse of `R`.
* `Correspondence.comp R S`: the composite of `R` and `S`.
* `Correspondence.ofRel R a b`: the correspondence of a relation `R` between the members of two
  families `a` and `b`.

## Implementation notes

A `Correspondence ι κ` is a `Finset (ι × κ)` for any two position types, as mathlib's `SetRel`
is a `Set`, so that violation counts compute; `Correspondence.rel` is the same relation as a
`SetRel`, in whose vocabulary the characterizations are stated. The positions of a list are
`Fin` of its length.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
* [G. Magri, *Idempotency in Optimality Theory* (2018)][magri-2018]
* [A. Payne, M. H. Vu and J. Heinz, *A Formal Analysis of Correspondence Theory*
  (2017)][payne-vu-heinz-2017]
-/

@[expose] public section

namespace OptimalityTheory

/-- A *correspondence* between two position types is a finite relation between them. -/
abbrev Correspondence (ι κ : Type*) := Finset (ι × κ)

namespace Correspondence

open scoped SetRel

variable {ι κ μ : Type*}

/-! ### The relation, its converse, and composition -/

/-- `R.rel` is the correspondence `R` as a `SetRel`. -/
def rel (R : Correspondence ι κ) : SetRel ι κ := (↑R : Set (ι × κ))

@[simp] theorem mem_rel {R : Correspondence ι κ} {i : ι} {j : κ} : i ~[R.rel] j ↔ (i, j) ∈ R :=
  Iff.rfl

theorem rel_injective : Function.Injective (rel : Correspondence ι κ → SetRel ι κ) :=
  Finset.coe_injective

/-- `R.inv` is the converse of the correspondence `R`. -/
def inv (R : Correspondence ι κ) : Correspondence κ ι := R.map (Equiv.prodComm ι κ).toEmbedding

@[simp] theorem mem_inv {R : Correspondence ι κ} {i : ι} {j : κ} : (j, i) ∈ R.inv ↔ (i, j) ∈ R := by
  simp [inv]

@[simp] theorem inv_inv (R : Correspondence ι κ) : R.inv.inv = R := by
  ext ⟨i, j⟩; simp

@[simp] theorem inv_empty : (∅ : Correspondence ι κ).inv = ∅ := rfl

theorem inv_injective : Function.Injective (inv : Correspondence ι κ → Correspondence κ ι) :=
  Function.LeftInverse.injective inv_inv

@[simp] theorem rel_inv (R : Correspondence ι κ) : R.inv.rel = R.rel.inv := by
  ext ⟨j, i⟩; simp

theorem card_filter_inv (R : Correspondence ι κ) (q : κ × ι → Prop) [DecidablePred q] :
    (R.inv.filter q).card = (R.filter fun p ↦ q p.swap).card := by
  rw [inv, Finset.filter_map, Finset.card_map]
  rfl

theorem image_fst_inv [DecidableEq κ] (R : Correspondence ι κ) :
    R.inv.image Prod.fst = R.image Prod.snd := by
  ext j; simp

theorem dom_rel [DecidableEq ι] (R : Correspondence ι κ) : R.rel.dom = ↑(R.image Prod.fst) := by
  ext i; simp

theorem cod_rel [DecidableEq κ] (R : Correspondence ι κ) : R.rel.cod = ↑(R.image Prod.snd) := by
  ext j; simp

section comp

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- `R.comp S` relates `i` to `k` when `R` relates `i` to some `j` that `S` relates to `k`. -/
def comp (R : Correspondence ι κ) (S : Correspondence κ μ) : Correspondence ι μ :=
  ((R ×ˢ S).filter fun p ↦ p.1.2 = p.2.1).image fun p ↦ (p.1.1, p.2.2)

@[simp] theorem mem_comp {R : Correspondence ι κ} {S : Correspondence κ μ} {i : ι} {k : μ} :
    (i, k) ∈ R.comp S ↔ ∃ j, (i, j) ∈ R ∧ (j, k) ∈ S := by
  simp only [comp, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, b', c, ⟨⟨h₁, h₂⟩, rfl⟩, rfl, rfl⟩
    exact ⟨_, h₁, h₂⟩
  · rintro ⟨j, h₁, h₂⟩
    exact ⟨i, j, j, k, ⟨⟨h₁, h₂⟩, rfl⟩, rfl, rfl⟩

@[simp] theorem rel_comp (R : Correspondence ι κ) (S : Correspondence κ μ) :
    (R.comp S).rel = R.rel ○ S.rel := by
  ext ⟨i, k⟩; simp

theorem inv_comp (R : Correspondence ι κ) (S : Correspondence κ μ) :
    (R.comp S).inv = S.inv.comp R.inv :=
  rel_injective <| by simp [SetRel.inv_comp]

theorem comp_assoc {ν : Type*} [DecidableEq ν] (R : Correspondence ι κ) (S : Correspondence κ μ)
    (T : Correspondence μ ν) : (R.comp S).comp T = R.comp (S.comp T) :=
  rel_injective <| by simp [SetRel.comp_assoc]

@[simp] theorem diag_comp [Fintype ι] (R : Correspondence ι κ) :
    comp (Finset.univ : Finset ι).diag R = R := by
  ext ⟨i, j⟩; simp

@[simp] theorem comp_diag [Fintype κ] (R : Correspondence ι κ) :
    R.comp (Finset.univ : Finset κ).diag = R := by
  ext ⟨i, j⟩; simp

end comp

/-! ### The correspondence of a relation between two families -/

section OfRel

variable {β γ : Type*} [Fintype ι] [Fintype κ] (R S : β → γ → Prop) [DecidableRel R]
  [DecidableRel S] (a : ι → β) (b : κ → γ)

/-- The correspondence of all pairs of positions of two families whose members bear `R`. -/
def ofRel : Correspondence ι κ := Finset.univ.filter fun p ↦ R (a p.1) (b p.2)

variable {R S a b}

@[simp] theorem mem_ofRel {i : ι} {j : κ} : (i, j) ∈ ofRel R a b ↔ R (a i) (b j) := by
  simp [ofRel]

theorem inv_ofRel : (ofRel R a b).inv = ofRel (fun y x ↦ R x y) b a := by
  ext ⟨j, i⟩; simp

theorem ofRel_mono (h : ∀ i j, R (a i) (b j) → S (a i) (b j)) : ofRel R a b ⊆ ofRel S a b :=
  fun ⟨i, j⟩ hp ↦ mem_ofRel.2 (h i j (mem_ofRel.1 hp))

theorem ofRel_and [DecidableEq ι] [DecidableEq κ] :
    ofRel (fun x y ↦ R x y ∧ S x y) a b = ofRel R a b ∩ ofRel S a b := by
  ext ⟨i, j⟩; simp

end OfRel

theorem mem_iff_of_graph {R : Correspondence ι κ} {f : ι → κ} (hf : R.rel = Function.graph f)
    {i : ι} {j : κ} : (i, j) ∈ R ↔ f i = j := by
  rw [← mem_rel, hf, Function.mem_graph]

end Correspondence

end OptimalityTheory
