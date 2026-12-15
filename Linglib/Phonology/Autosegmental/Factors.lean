/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fin.VecNotation
public import Linglib.Core.ModelTheory.Factor
public import Linglib.Phonology.Autosegmental.Basic

/-!
# Autosegmental representations as structures, and their subgraphs

An autosegmental representation is a structure on its positions: each carries a label of its tier,
successor relates the neighbouring positions of one tier, and association the positions a line
joins. One representation is contained in another exactly when each of its words occurs in the
other's at an offset of the tier's own and its lines are lines there. A homomorphism between
representations is always injective, since successor fixes the distance between any two positions
of a tier, and both factors of a concatenation are contained in it.

A graph of labelled nodes, arcs and lines need not be a representation. Jardine's subgraphs leave
out arcs as well as nodes and lines, so that a tone linked to two slots may say nothing of the
order of the slots, nor two tones linked to one slot of the order of the tones. A connected graph
on at most `k` nodes is a `k`-factor, and a banned-subgraph grammar is a set of factors that a
representation is to omit. Whether a representation contains a graph is decided by placing the
nodes one at a time.

## Main definitions

* `Autosegmental.language τ`: the signature of representations with labels `τ`.
* `Autosegmental.AR.Model X`: the positions of `X` as a structure.
* `Autosegmental.Graph τ k`: a connected graph on at most `k` nodes, with labels, arcs and lines.
* `Autosegmental.Graph.factor`: a graph as a `k`-factor.
* `Autosegmental.Graph.IsPlacement`: an assignment of positions to the nodes of a graph that
  respects its labels, arcs and lines.

## Main results

* `Autosegmental.AR.isContained_iff_exists_offset`: containment of representations by the offsets
  of their tiers.
* `Autosegmental.Graph.occurs_factor_iff`, `Autosegmental.Graph.isContained_factor_iff`: a graph
  occurs where its nodes have a placement, and is contained where they have an injective one.

## Implementation notes

Containment and not the existence of a homomorphism is Jardine's relation between a subgraph and a
representation. The two agree when the subgraph is itself a representation, since a homomorphism
between representations is injective. They differ on graphs that leave out arcs: a homomorphism may
send the two slots of a tone linked to two slots to one.

The arcs and lines of a graph are lists of pairs of nodes, so that a grammar can be written down
as it is drawn and checked by evaluation.

## References

* [jardine-2017]
* [jardine-2019]
* [chandlee-eyraud-heinz-jardine-rawski-2019]
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Structure Function

namespace Autosegmental

variable {ι : Type u} {τ : ι → Type v}

/-- The relation symbols of autosegmental representations. -/
inductive Rel (τ : ι → Type v) : ℕ → Type (max u v)
  /-- A position is on a tier and bears a label there. -/
  | label (a : Σ i, τ i) : Rel τ 1
  /-- One position immediately precedes another on their tier. -/
  | succ : Rel τ 2
  /-- A line joins two positions. -/
  | assoc : Rel τ 2

variable (τ) in
/-- The signature of autosegmental representations with labels in `τ i` on tier `i`. -/
def language : FirstOrder.Language := ⟨fun _ ↦ Empty, Rel τ⟩

instance : (language τ).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-! ### Representations as structures -/

namespace AR

variable {X Y : AR τ}

/-- The positions of a representation as a structure of the signature `language τ`. -/
def Model (X : AR τ) : Type u := X.Pos

instance (X : AR τ) : (language τ).Structure X.Model where
  RelMap
    | .label a, x => ⟨(x 0).1, X.label (x 0)⟩ = a
    | .succ, x => (x 0).1 = (x 1).1 ∧ ((x 1).2 : ℕ) = (x 0).2 + 1
    | .assoc, x => X.assoc.Adj (x 0) (x 1)

theorem Pos.ext_val {v w : X.Pos} (h : v.1 = w.1) (h' : (v.2 : ℕ) = w.2) : v = w := by
  obtain ⟨i, p⟩ := v
  obtain ⟨j, q⟩ := w
  obtain rfl : i = j := h
  exact congrArg _ (Fin.ext h')

theorem label_map (φ : X.Model →[language τ] Y.Model) (v : X.Pos) :
    (⟨Sigma.fst (φ v : Y.Pos), Y.label (φ v)⟩ : Σ i, τ i) = ⟨v.1, X.label v⟩ :=
  φ.map_rel (Rel.label ⟨v.1, X.label v⟩) ![v] rfl

/-- A homomorphism of representations moves each tier by an offset of its own. -/
theorem exists_offset (φ : X.Model →[language τ] Y.Model) : ∃ o : ι → ℕ, ∀ i p hp,
    ∃ hq, φ (⟨i, p, hp⟩ : X.Pos) = (⟨i, p + o i, hq⟩ : Y.Pos) := by
  classical
  let f (v : X.Pos) : Y.Pos := φ v
  have tier (v : X.Pos) : (f v).1 = v.1 := congrArg Sigma.fst (label_map φ v)
  refine ⟨fun i ↦ if h : 0 < (X.word i).length then (f ⟨i, 0, h⟩).2 else 0, fun i p hp ↦ ?_⟩
  suffices h : ((f ⟨i, p, hp⟩).2 : ℕ) = p + (f ⟨i, 0, Nat.zero_lt_of_lt hp⟩).2 by
    simp only [Nat.zero_lt_of_lt hp, ↓reduceDIte]
    have hlt := (f ⟨i, p, hp⟩).2.2
    rw [h, show (f ⟨i, p, hp⟩).1 = i from tier _] at hlt
    exact ⟨hlt, Pos.ext_val (tier _) h⟩
  induction p with
  | zero => simp
  | succ p ih =>
    have h : _ ∧ ((f ⟨i, p + 1, hp⟩).2 : ℕ) = (f ⟨i, p, by omega⟩).2 + 1 :=
      φ.map_rel Rel.succ ![(⟨i, p, by omega⟩ : X.Pos), (⟨i, p + 1, hp⟩ : X.Pos)] ⟨rfl, rfl⟩
    rw [h.2, ih (by omega)]
    omega

/-- A homomorphism of representations is injective. -/
theorem injective_of_hom (φ : X.Model →[language τ] Y.Model) : Injective φ := by
  obtain ⟨o, ho⟩ := exists_offset φ
  rintro ⟨i, p, hp⟩ ⟨j, q, hq⟩ h
  obtain ⟨_, hv⟩ := ho i p hp
  obtain ⟨_, hw⟩ := ho j q hq
  have h : (⟨i, p + o i, _⟩ : Y.Pos) = ⟨j, q + o j, _⟩ := hv.symm.trans (h.trans hw)
  obtain rfl : i = j := congrArg Sigma.fst h
  have : p + o i = q + o i := congrArg (fun v : Y.Pos ↦ (v.2 : ℕ)) h
  exact Pos.ext_val rfl (by simpa using this)

/-- One representation is contained in another exactly when its words occur in the other's at
some offset of each tier, at which its lines are lines of the other. -/
theorem isContained_iff_exists_offset : (language τ).IsContained X.Model Y.Model ↔
    ∃ o : ι → ℕ, (∀ i, X.word i <+: (Y.word i).drop (o i)) ∧
      ∀ i j p q, X.Link i j p q → Y.Link i j (p + o i) (q + o j) := by
  constructor
  · rintro ⟨φ, -⟩
    obtain ⟨o, ho⟩ := exists_offset φ
    refine ⟨o, fun i ↦ List.prefix_iff_getElem?.2 fun p hp ↦ ?_, fun i j p q h ↦ ?_⟩
    · obtain ⟨hq, h⟩ := ho i p hp
      have hl := label_map φ ⟨i, p, hp⟩
      rw [h] at hl
      rw [List.getElem?_drop, Nat.add_comm, List.getElem?_eq_getElem hq]
      exact congrArg some (eq_of_heq (Sigma.mk.inj hl).2)
    · obtain ⟨_, hv⟩ := ho i p h.lt_left
      obtain ⟨_, hw⟩ := ho j q h.lt_right
      have hr : Y.assoc.Adj (φ (⟨i, p, h.lt_left⟩ : X.Pos)) (φ (⟨j, q, h.lt_right⟩ : X.Pos)) :=
        φ.map_rel Rel.assoc ![(⟨i, p, h.lt_left⟩ : X.Pos), (⟨j, q, h.lt_right⟩ : X.Pos)] h
      rw [hv, hw] at hr
      exact hr
  · rintro ⟨o, hw, hl⟩
    have hget (i p) (hp : p < (X.word i).length) : (Y.word i)[p + o i]? = some (X.word i)[p] := by
      rw [← List.prefix_iff_getElem?.1 (hw i) p hp, List.getElem?_drop, Nat.add_comm]
    let φ : X.Model →[language τ] Y.Model :=
      { toFun v := ⟨v.1, v.2 + o v.1, (List.getElem?_eq_some_iff.1 (hget _ _ v.2.2)).1⟩
        map_fun' f := isEmptyElim f
        map_rel' := by
          rintro _ (a | _ | _) x h
          · obtain rfl : (⟨(x 0).1, X.label (x 0)⟩ : Σ i, τ i) = a := h
            exact Sigma.ext rfl
              (heq_of_eq (List.getElem?_eq_some_iff.1 (hget _ _ (x 0).2.2)).2)
          · obtain ⟨h₁, h₂⟩ := h
            refine ⟨h₁, ?_⟩
            change ((x 1).2 : ℕ) + o (x 1).1 = (x 0).2 + o (x 0).1 + 1
            have := congrArg o h₁
            omega
          · exact hl _ _ _ _ h }
    exact ⟨φ, injective_of_hom φ⟩

theorem isContained_mul_right (X Y : AR τ) :
    (language τ).IsContained X.Model (X * Y).Model :=
  isContained_iff_exists_offset.2
    ⟨0, fun _ ↦ by simp, fun i j p q h ↦ by simpa using (link_mul i j p q).2 (.inl h)⟩

theorem isContained_mul_left (X Y : AR τ) :
    (language τ).IsContained Y.Model (X * Y).Model :=
  isContained_iff_exists_offset.2 ⟨fun i ↦ (X.word i).length, fun _ ↦ by simp, fun i j p q h ↦
    (link_mul i j _ _).2 <| .inr ⟨Nat.le_add_left .., Nat.le_add_left .., by simpa using h⟩⟩

end AR

/-! ### Graphs -/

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
  | 0 => [[]]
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

end Graph

end Autosegmental
