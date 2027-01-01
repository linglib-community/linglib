/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Concept
public import Linglib.Phonology.Autosegmental.Model.Graph
public import Linglib.Phonology.Autosegmental.Model.Locality
public import Linglib.Phonology.Autosegmental.WithMerge.Basic
public import Linglib.Phonology.Autosegmental.WithMerge.Star
public import Linglib.Phonology.Subregular.Stringset.StrictlyLocal

/-!
# Autosegmental strictly local languages

Let `g` give each symbol of an alphabet, and the boundary marker, a primitive autosegmental
representation. The realization of a string is the concatenation of the primitives of its symbols
between two boundaries, in which equal neighbours on the melody tiers in `M` merge. A language is
autosegmental strictly `k`-local over `g` when it consists of the strings whose realizations
contain none of a set of connected graphs on at most `k` nodes.

Merging is what takes these languages beyond the strictly local ones. Where nothing merges, the
realization of a string is as local as the string, and the languages that forbidden graphs define
are strictly `k`-local. Where one melody node may stand for a span of symbols, a graph relates
symbols at any distance, but strings whose realizations merge nothing still admit the crossover
of strictly local languages, which is the way to show that a language is not in the class.

## Main definitions

* `Language.forbiddenSubgraph M g B`: the strings whose realizations contain no graph of `B`.
* `Language.IsAutosegmentalStrictlyLocal M g k L`: some set of connected graphs on at most `k`
  nodes defines `L`.

## Main results

* `Language.reverse_forbiddenSubgraph`: the reversal of a language defined by forbidden graphs is
  defined by their mirror images.
* `Language.IsAutosegmentalStrictlyLocal.mem_of_isContained`: a string whose realization is
  contained in that of a member is a member.
* `Language.IsAutosegmentalStrictlyLocal.append_append_mem`: crossover of two members that share
  `k - 1` or more symbols, where nothing merges.
* `Language.isStrictlyLocal_of_isExtent_omits`: without merging the languages defined by forbidden
  graphs are strictly `k`-local.

## Implementation notes

One marker stands for both boundaries, as in `Subregular.boundary`, and whatever the size of the
graphs there is one on each side. The boundary has a primitive like any symbol, so that `g` is
defined on `Option α`.

## References

* [jardine-2017]
* [jardine-2019]
-/

@[expose] public section

open Autosegmental Autosegmental.AR FirstOrder.Language Order Subregular

universe u v

namespace Language

variable {ι : Type u} {τ : ι → Type v} {α : Type*} {M : Set ι}
  [DecidablePred (· ∈ M)] [∀ i, DecidableEq (τ i)] {g : Option α → AR τ} {k : ℕ} {L : Language α}

/-! ### Forbidden subgraph grammars -/

variable (M g) in
/-- The strings whose realizations between boundaries contain none of a set of graphs. -/
def forbiddenSubgraph (B : List (Graph τ k)) : Language α :=
  {w | ∀ G ∈ B, ¬ (language τ).IsContained (Fin G.factor.n)
    (WithMerge.realize M g (boundary 2 w)).Model}

theorem mem_forbiddenSubgraph {B : List (Graph τ k)} {w : List α} :
    w ∈ forbiddenSubgraph M g B ↔ ∀ G ∈ B, ¬ (language τ).IsContained (Fin G.factor.n)
      (WithMerge.realize M g (boundary 2 w)).Model :=
  .rfl

instance [DecidableEq ι] (B : List (Graph τ k)) (w : List α) :
    Decidable (w ∈ forbiddenSubgraph M g B) :=
  decidable_of_iff' _ mem_forbiddenSubgraph

theorem map_mem_forbiddenSubgraph {β : Type*} {f : β → α} {B : List (Graph τ k)} {w : List β} :
    w.map f ∈ forbiddenSubgraph M g B ↔ w ∈ forbiddenSubgraph M (fun s ↦ g (s.map f)) B := by
  have h : WithMerge.realize M g (boundary 2 (w.map f)) =
      WithMerge.realize M (fun s ↦ g (s.map f)) (boundary 2 w) := by
    simp [WithMerge.realize, boundary, Function.comp_def]
  rw [mem_forbiddenSubgraph, mem_forbiddenSubgraph, h]

/-- The reversal of a language defined by forbidden graphs is defined by their mirror images, over
the mirror images of the primitives. -/
theorem reverse_forbiddenSubgraph (B : List (Graph τ k)) : (forbiddenSubgraph M g B).reverse =
    forbiddenSubgraph M (fun s ↦ star (g s)) (B.map .reverse) := by
  ext w
  have h : WithMerge.realize M (fun s ↦ star (g s)) (boundary 2 w) =
      star (WithMerge.realize M g (boundary 2 w.reverse)) := by
    rw [WithMerge.star_realize]
    simp [boundary]
  rw [mem_reverse, mem_forbiddenSubgraph, mem_forbiddenSubgraph, h, List.forall_mem_map]
  exact forall₂_congr fun G _ ↦ not_congr G.isContained_reverse_star_iff.symm

/-! ### The class -/

variable (M g k L) in
/-- A language is autosegmental strictly `k`-local when it consists of the strings whose
realizations between boundaries contain none of some set of connected graphs on at most `k`
nodes. -/
def IsAutosegmentalStrictlyLocal : Prop :=
  IsExtent ((language τ).Omits (fun w : List α ↦ (WithMerge.realize M g (boundary 2 w)).Model) k) L

theorem isAutosegmentalStrictlyLocal_forbiddenSubgraph (B : List (Graph τ k)) :
    (forbiddenSubgraph M g B).IsAutosegmentalStrictlyLocal M g k :=
  ⟨{f | ∃ G ∈ B, G.factor = f}, by
    ext w
    simp [forbiddenSubgraph, mem_lowerPolar_iff, Omits]⟩

private theorem boundary_two_append (u x v : List α) : boundary 2 (u ++ x ++ v) =
    none :: u.map some ++ x.map some ++ (v.map some ++ [none]) := by
  simp [boundary]

namespace IsAutosegmentalStrictlyLocal

theorem mem_of_isContained (h : L.IsAutosegmentalStrictlyLocal M g k) {v w : List α}
    (hvw : (language τ).IsContained (WithMerge.realize M g (boundary 2 v)).Model
      (WithMerge.realize M g (boundary 2 w)).Model) (hw : w ∈ L) : v ∈ L := by
  obtain ⟨F, rfl⟩ := h
  exact fun f hf hfv ↦ hw hf (hfv.trans hvw)

/-- Two members that share `k - 1` or more symbols cross over there, if the realization of the
string that results merges nothing. -/
theorem append_append_mem (h : L.IsAutosegmentalStrictlyLocal M g k)
    (hg : ∀ s i, (g s).word i ≠ []) (hgm : ∀ s, ∀ m ∈ M, (g s).IsCleanAt m) {u₁ v₁ u₂ v₂ x : List α}
    (hx : k ≤ x.length + 1) (h₁ : u₁ ++ x ++ v₁ ∈ L) (h₂ : u₂ ++ x ++ v₂ ∈ L)
    (hc : ∀ m ∈ M, ((boundary 2 (u₁ ++ x ++ v₂)).map g).prod.IsCleanAt m) : u₁ ++ x ++ v₂ ∈ L := by
  obtain ⟨F, rfl⟩ := h
  intro f hf hcon
  beta_reduce at hcon
  rw [boundary_two_append] at hc hcon
  rcases WithMerge.isContained_realize_append_append hg hgm (by simpa using hx) hc hcon with h | h
  · refine h₁ hf (h.trans ?_)
    beta_reduce
    rw [boundary_two_append]
    exact WithMerge.isContained_realize_append_right _ _
  · refine h₂ hf (h.trans ?_)
    beta_reduce
    rw [boundary_two_append, List.append_assoc]
    exact WithMerge.isContained_realize_append_left _ _

end IsAutosegmentalStrictlyLocal

/-! ### Concatenation without merging -/

omit [∀ i, DecidableEq (τ i)] in
/-- Without merging, a language defined by forbidden connected graphs on at most `k` nodes is
strictly `k`-local. -/
theorem isStrictlyLocal_of_isExtent_omits (hg : ∀ s i, (g s).word i ≠ []) (hk : 2 ≤ k)
    (h : IsExtent ((language τ).Omits (fun w : List α ↦ ((boundary 2 w).map g).prod.Model) k) L) :
    L.IsStrictlyLocal k := by
  refine (isStrictlyLocal_iff_suffixSubstitutionClosed hk).2 fun u₁ v₁ u₂ v₂ x hx h₁ h₂ ↦ ?_
  obtain ⟨F, rfl⟩ := h
  intro f hf hc
  beta_reduce at hc
  rw [boundary_two_append] at hc
  rcases isContained_prod_map_append_append hg (by simp; omega) hc with h | h
  · refine h₁ hf (h.trans ?_)
    beta_reduce
    rw [boundary_two_append, List.map_append (l₂ := v₁.map some ++ _), List.prod_append]
    exact isContained_mul_right _ _
  · refine h₂ hf (h.trans ?_)
    beta_reduce
    rw [boundary_two_append, List.append_assoc, List.map_append (l₂ := x.map some ++ _),
      List.prod_append]
    exact isContained_mul_left _ _

end Language
