/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Linglib.Phonology.Autosegmental.Model.Basic
public import Linglib.Phonology.Autosegmental.Star

/-!
# Subgraphs of autosegmental representations

A graph of labelled nodes, arcs, and lines need not be an autosegmental representation. Jardine's
subgraphs leave out arcs as well as nodes and lines, so that a tone linked to two slots may say
nothing of the order of the slots, nor two tones linked to one slot of the order of the tones. A
connected graph on at most `k` nodes is a `k`-factor, and a grammar of forbidden subgraphs is a set
of factors that a representation is to omit. Whether a representation contains a graph is decided
by placing the nodes one at a time. The mirror image of a graph turns its arcs around, and a
representation contains a graph exactly when its mirror image contains the mirror image of the
graph.

## Main definitions

* `Autosegmental.Graph τ k`: a connected graph on at most `k` nodes, with labels, arcs, and lines.
* `Autosegmental.Graph.factor`: a graph as a `k`-factor.
* `Autosegmental.Graph.IsPlacement`: an assignment of positions to the nodes of a graph that
  respects its labels, arcs, and lines.
* `Autosegmental.Graph.reverse`: the graph with its arcs turned around.

## Main results

* `Autosegmental.Graph.occurs_factor_iff`, `Autosegmental.Graph.isContained_factor_iff`: a graph
  occurs where its nodes have a placement, and is contained where they have an injective one.
* `Autosegmental.Graph.isContained_reverse_star_iff`: containment of a graph is containment of its
  mirror image in the mirror image.

## Implementation notes

Containment and not the existence of a homomorphism is Jardine's relation between a subgraph and a
representation. The two agree when the subgraph is itself a representation, and differ on graphs
that leave out arcs: a homomorphism may send the two slots of a tone linked to two slots to one.

The arcs and lines of a graph are lists of pairs of nodes, so that a grammar can be written down
as it is drawn and checked by evaluation.

## References

* [jardine-2017]
* [jardine-2019]
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Structure Function

namespace Autosegmental

variable {ι : Type u} {τ : ι → Type v}

/-- A connected graph on at most `k` nodes, each with a tier and a label there, joined by directed
arcs and by lines. -/
structure Graph (τ : ι → Type v) (k : ℕ) where
  /-- The number of nodes. -/
  n : ℕ
  n_le : n ≤ k := by decide
  /-- The tier and the label of a node. -/
  label : Fin n → Σ i, τ i
  /-- The arcs, from a node to the one that immediately follows it. -/
  arcs : List (Fin n × Fin n)
  /-- The association lines. -/
  lines : List (Fin n × Fin n)
  preconnected : (SimpleGraph.fromRel fun x y ↦ (x, y) ∈ arcs ++ lines).Preconnected := by decide

namespace Graph

variable {k : ℕ} (G : Graph τ k) {X : AR τ}

/-- The nodes of a graph as a structure of the signature `language τ`. -/
def Model : Type := Fin G.n

instance : (language τ).Structure G.Model where
  RelMap
    | .label a, x => G.label (x 0) = a
    | .succ, x => (x 0, x 1) ∈ G.arcs
    | .assoc, x => (x 0, x 1) ∈ G.lines

theorem fromRel_le_gaifman :
    SimpleGraph.fromRel (fun x y ↦ (x, y) ∈ G.arcs ++ G.lines) ≤ (language τ).gaifman G.Model := by
  have key {x y : Fin G.n} (h : (x, y) ∈ G.arcs ++ G.lines) :
      ∃ (n : ℕ) (R : (language τ).Relations n) (xs : Fin n → G.Model),
        RelMap R xs ∧ x ∈ Set.range xs ∧ y ∈ Set.range xs := by
    rcases List.mem_append.1 h with h | h
    exacts [⟨2, Rel.succ, ![x, y], h, ⟨0, rfl⟩, ⟨1, rfl⟩⟩,
      ⟨2, Rel.assoc, ![x, y], h, ⟨0, rfl⟩, ⟨1, rfl⟩⟩]
  exact fun x y h ↦ ⟨h.1, h.2.imp key key⟩

/-- A graph as a `k`-factor. -/
def factor : (language τ).Factor k where
  n := G.n
  n_le := G.n_le
  str := inferInstanceAs ((language τ).Structure G.Model)
  preconnected := G.preconnected.mono G.fromRel_le_gaifman

/-! ### Placements -/

variable (X) in
/-- A placement of a graph in a representation gives each node a position of its tier with its
label, the next position to the next node along an arc, and a line to a line. -/
structure IsPlacement (p : Fin G.n → ℕ) : Prop where
  getElem?_eq : ∀ x, (X.word (G.label x).1)[p x]? = some (G.label x).2
  succ : ∀ e ∈ G.arcs, (G.label e.1).1 = (G.label e.2).1 ∧ p e.2 = p e.1 + 1
  link : ∀ e ∈ G.lines, X.Link (G.label e.1).1 (G.label e.2).1 (p e.1) (p e.2)

private theorem exists_hom_iff (P : (Fin G.n → ι × ℕ) → Prop) :
    (∃ φ : G.Model →[language τ] X.Model, P fun x ↦ ((φ x).1, (φ x).2)) ↔
      ∃ p, G.IsPlacement X p ∧ P fun x ↦ ((G.label x).1, p x) := by
  constructor
  · rintro ⟨φ, hφ⟩
    let v (x : Fin G.n) : X.Pos := φ x
    have hl (x : Fin G.n) : G.label x = ⟨(v x).1, X.label (v x)⟩ :=
      (φ.map_rel (Rel.label (G.label x)) ![x] rfl).symm
    refine ⟨fun x ↦ (v x).2, ⟨fun x ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩, ?_⟩
    · rw [hl x]
      exact List.getElem?_eq_getElem _
    · rw [hl, hl]
      exact φ.map_rel Rel.succ ![e.1, e.2] he
    · rw [hl, hl]
      exact φ.map_rel Rel.assoc ![e.1, e.2] he
    · simp only [hl]
      exact hφ
  · rintro ⟨p, hp, hP⟩
    choose hlt hget using fun x ↦ List.getElem?_eq_some_iff.1 (hp.getElem?_eq x)
    refine ⟨⟨fun x ↦ ⟨(G.label x).1, p x, hlt x⟩, fun f ↦ isEmptyElim f, ?_⟩, hP⟩
    rintro _ (a | _ | _) x h
    · obtain rfl : G.label (x 0) = a := h
      exact Sigma.ext rfl (heq_of_eq (hget _))
    · exact hp.succ _ h
    · exact hp.link _ h

/-- A graph occurs in a representation exactly when it has a placement there. -/
theorem occurs_factor_iff : G.factor.Occurs X.Model ↔ ∃ p, G.IsPlacement X p :=
  Iff.trans ⟨fun ⟨φ⟩ ↦ ⟨φ, trivial⟩, fun ⟨φ, _⟩ ↦ ⟨φ⟩⟩ <|
    (G.exists_hom_iff fun _ ↦ True).trans <| by simp

/-- A graph is contained in a representation exactly when it has a placement there
that gives distinct nodes of a tier distinct positions. -/
theorem isContained_factor_iff :
    (language τ).IsContained (Fin G.factor.n) X.Model ↔
      ∃ p, G.IsPlacement X p ∧ Injective fun x ↦ ((G.label x).1, p x) := by
  rw [← G.exists_hom_iff (X := X) Injective]
  refine exists_congr fun φ ↦ ⟨fun hφ x y hxy ↦ hφ ?_, fun hφ x y hxy ↦ hφ ?_⟩
  · exact AR.Pos.ext_val (Prod.ext_iff.1 hxy).1 (Prod.ext_iff.1 hxy).2
  · exact congrArg (fun v : X.Pos ↦ (v.1, (v.2 : ℕ))) hxy

/-! ### Search for a placement -/

section Search

variable (X)

/-- A list of positions places the nodes of a graph up to its length, distinct nodes of a tier at
distinct positions. -/
@[mk_iff]
structure IsPartialPlacement (l : List ℕ) : Prop where
  getElem?_eq : ∀ x : Fin G.n, x < l.length →
    (X.word (G.label x).1)[l.getD x 0]? = some (G.label x).2
  succ : ∀ e ∈ G.arcs, e.1 < l.length → e.2 < l.length →
    (G.label e.1).1 = (G.label e.2).1 ∧ l.getD e.2 0 = l.getD e.1 0 + 1
  link : ∀ e ∈ G.lines, e.1 < l.length → e.2 < l.length →
    X.Link (G.label e.1).1 (G.label e.2).1 (l.getD e.1 0) (l.getD e.2 0)
  ne : ∀ x y : Fin G.n, x < y → y < l.length → (G.label x).1 = (G.label y).1 →
    l.getD x 0 ≠ l.getD y 0

instance [DecidableEq ι] [∀ i, DecidableEq (τ i)] (l : List ℕ) :
    Decidable (G.IsPartialPlacement X l) :=
  have : Decidable (∀ x : Fin G.n, x < l.length →
    (X.word (G.label x).1)[l.getD x 0]? = some (G.label x).2) := inferInstance
  have : Decidable (∀ e ∈ G.arcs, e.1 < l.length → e.2 < l.length →
    (G.label e.1).1 = (G.label e.2).1 ∧ l.getD e.2 0 = l.getD e.1 0 + 1) := inferInstance
  have : Decidable (∀ e ∈ G.lines, e.1 < l.length → e.2 < l.length →
    X.Link (G.label e.1).1 (G.label e.2).1 (l.getD e.1 0) (l.getD e.2 0)) := inferInstance
  have : Decidable (∀ x y : Fin G.n, x < y → y < l.length → (G.label x).1 = (G.label y).1 →
    l.getD x 0 ≠ l.getD y 0) := inferInstance
  decidable_of_iff' _ (G.isPartialPlacement_iff X l)

/-- The partial placements of the first `m` nodes of a graph, each found by placing one more node
after a partial placement of the nodes before it. -/
def partialPlacements [DecidableEq ι] [∀ i, DecidableEq (τ i)] : ℕ → List (List ℕ)
  | 0 => [.nil]
  | m + 1 => (partialPlacements m).flatMap fun l ↦
      if h : m < G.n then
        ((List.range (X.word (G.label ⟨m, h⟩).1).length).map (l ++ [·])).filter
          (G.IsPartialPlacement X ·)
      else []

variable {X}

theorem IsPartialPlacement.of_append {l : List ℕ} {c : ℕ}
    (h : G.IsPartialPlacement X (l ++ [c])) : G.IsPartialPlacement X l := by
  have key {x : ℕ} (hx : x < l.length) : (l ++ [c]).getD x 0 = l.getD x 0 := by
    simp [List.getElem?_append_left hx]
  have hlt {x : ℕ} (hx : x < l.length) : x < (l ++ [c]).length := by simp; omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun x hx ↦ key hx ▸ h₁ x (hlt hx), fun e he h h' ↦ ?_, fun e he h h' ↦ ?_,
    fun x y hxy hy ↦ ?_⟩
  · simpa only [key h, key h'] using h₂ e he (hlt h) (hlt h')
  · simpa only [key h, key h'] using h₃ e he (hlt h) (hlt h')
  · simpa only [key hy, key (Nat.lt_trans hxy hy)] using h₄ x y hxy (hlt hy)

variable [DecidableEq ι] [∀ i, DecidableEq (τ i)]

theorem mem_partialPlacements {m : ℕ} (hm : m ≤ G.n) {l : List ℕ} :
    l ∈ G.partialPlacements X m ↔ l.length = m ∧ G.IsPartialPlacement X l := by
  induction m generalizing l with
  | zero =>
    simp only [partialPlacements, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp [isPartialPlacement_iff], And.left⟩
  | succ m ih =>
    simp only [partialPlacements, List.mem_flatMap, ih (Nat.le_of_lt hm),
      dite_eq_left (Nat.lt_of_succ_le hm), List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨l, ⟨rfl, -⟩, ⟨c, -, rfl⟩, h⟩
      exact ⟨by simp, h⟩
    · rintro ⟨hl, h⟩
      obtain rfl | ⟨l, c, rfl⟩ := List.eq_nil_or_concat' l
      · simp at hl
      obtain rfl : l.length = m := by simpa using hl
      refine ⟨l, ⟨rfl, h.of_append⟩, ⟨c, ?_, rfl⟩, h⟩
      have := h.1 ⟨l.length, Nat.lt_of_succ_le hm⟩ (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length,
        Option.getD_some] at this
      exact (List.getElem?_eq_some_iff.1 this).1

theorem exists_isPlacement_iff_partialPlacements_ne_nil :
    (∃ p, G.IsPlacement X p ∧ Injective fun x ↦ ((G.label x).1, p x)) ↔
      G.partialPlacements X G.n ≠ [] := by
  simp only [ne_eq, List.eq_nil_iff_forall_not_mem, not_forall, not_not,
    G.mem_partialPlacements le_rfl]
  constructor
  · rintro ⟨p, ⟨h₁, h₂, h₃⟩, hinj⟩
    have key (x : Fin G.n) : (List.ofFn p).getD x 0 = p x := by simp
    refine ⟨List.ofFn p, List.length_ofFn, fun x _ ↦ ?_, fun e he _ _ ↦ ?_,
      fun e he _ _ ↦ ?_, fun x y hxy _ hi ↦ ?_⟩
    · simpa only [key] using h₁ x
    · simpa only [key] using h₂ e he
    · simpa only [key] using h₃ e he
    · rw [key, key]
      exact fun h ↦ hxy.ne (hinj (Prod.ext hi h))
  · rintro ⟨l, hl, h₁, h₂, h₃, h₄⟩
    have hlt (x : Fin G.n) : x < l.length := x.2.trans_eq hl.symm
    refine ⟨fun x ↦ l.getD x 0, ⟨fun x ↦ h₁ x (hlt x), fun e he ↦ h₂ e he (hlt _) (hlt _),
      fun e he ↦ h₃ e he (hlt _) (hlt _)⟩, fun x y hxy ↦ ?_⟩
    obtain ⟨hi, hp⟩ := Prod.ext_iff.1 hxy
    rcases lt_trichotomy x y with h | h | h
    exacts [(h₄ x y h (hlt y) hi hp).elim, h, (h₄ y x h (hlt x) hi.symm hp.symm).elim]

instance : Decidable ((language τ).IsContained (Fin G.factor.n) X.Model) :=
  decidable_of_iff (G.partialPlacements X G.n ≠ []) <|
    G.exists_isPlacement_iff_partialPlacements_ne_nil.symm.trans G.isContained_factor_iff.symm

end Search

/-! ### Mirror images -/

section Reverse

variable {k : ℕ} (G : Graph τ k) {X : AR τ}

/-- The mirror image of a graph, its arcs turned around. -/
def reverse : Graph τ k where
  n := G.n
  n_le := G.n_le
  label := G.label
  arcs := G.arcs.map Prod.swap
  lines := G.lines
  preconnected := G.preconnected.mono fun x y h ↦ by
    rw [SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    have (x y : Fin G.n) : (x, y) ∈ G.arcs.map Prod.swap ↔ (y, x) ∈ G.arcs := by simp
    simp only [List.mem_append, this] at h ⊢
    tauto

theorem reverse_reverse : G.reverse.reverse = G := by
  simp [reverse]

theorem IsPlacement.reverse {p : Fin G.n → ℕ} (h : G.IsPlacement X p) :
    G.reverse.IsPlacement (star X) fun x ↦ (X.word (G.label x).1).length - 1 - p x := by
  have hlt (x : Fin G.n) := (List.getElem?_eq_some_iff.1 (h.getElem?_eq x)).1
  have hlabel (x : Fin G.n) : (X.word (G.label x).1).reverse[(X.word (G.label x).1).length - 1 -
      p x]? = some (G.label x).2 := by
    have := hlt x
    rw [List.getElem?_reverse (by omega), Nat.sub_sub_self (by omega)]
    exact h.getElem?_eq x
  have hsucc (e : Fin G.n × Fin G.n) (he : e ∈ G.arcs.map Prod.swap) :
      (G.label e.1).1 = (G.label e.2).1 ∧ (X.word (G.label e.2).1).length - 1 - p e.2 =
        (X.word (G.label e.1).1).length - 1 - p e.1 + 1 := by
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    obtain ⟨h₁, h₂⟩ := h.succ e he'
    have := hlt e.2
    simp only [Prod.fst_swap, Prod.snd_swap]
    refine ⟨h₁.symm, ?_⟩
    rw [h₁]
    omega
  have hlink (e : Fin G.n × Fin G.n) (he : e ∈ G.lines) :
      (star X).Link (G.label e.1).1 (G.label e.2).1 ((X.word (G.label e.1).1).length - 1 - p e.1)
        ((X.word (G.label e.2).1).length - 1 - p e.2) := by
    have h₁ := hlt e.1
    have h₂ := hlt e.2
    refine AR.link_star.2 ⟨by omega, by omega, ?_⟩
    rw [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]
    exact h.link e he
  exact ⟨hlabel, hsucc, hlink⟩

theorem isContained_reverse_star (h : (language τ).IsContained (Fin G.factor.n) X.Model) :
    (language τ).IsContained (Fin G.reverse.factor.n) (star X).Model := by
  obtain ⟨p, hp, hinj⟩ := G.isContained_factor_iff.1 h
  refine G.reverse.isContained_factor_iff.2 ⟨_, hp.reverse, fun x y hxy ↦ hinj ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
  have hx := (List.getElem?_eq_some_iff.1 (hp.getElem?_eq x)).1
  have hy := (List.getElem?_eq_some_iff.1 (hp.getElem?_eq y)).1
  change (G.label x).1 = (G.label y).1 at h₁
  refine Prod.ext h₁ ?_
  change (X.word (G.label x).1).length - 1 - p x = (X.word (G.label y).1).length - 1 - p y at h₂
  change p x = p y
  rw [h₁] at h₂ hx
  omega

/-- A representation contains a graph exactly when its mirror image contains the mirror image of
the graph. -/
theorem isContained_reverse_star_iff :
    (language τ).IsContained (Fin G.reverse.factor.n) (star X).Model ↔
      (language τ).IsContained (Fin G.factor.n) X.Model := by
  refine ⟨fun h ↦ ?_, G.isContained_reverse_star⟩
  have := G.reverse.isContained_reverse_star h
  rwa [star_star, reverse_reverse] at this

end Reverse

end Graph

end Autosegmental
