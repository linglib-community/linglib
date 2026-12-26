/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Digraph.Arborescence
public import Linglib.Syntax.WordOrder.Arrangement
public import Linglib.Syntax.WordOrder.Projectivity

/-!
# Neighbour arrangements

A neighbour arrangement of a tree puts each head in order together with its dependents. It says
where the head stands among its dependents and in what order the dependents come. It determines an
order of the whole sentence: each dependent is replaced by its own phrase, ordered in the same way.
Every phrase of the resulting sentence is unbroken, and every projective order of the tree arises
from exactly one neighbour arrangement.

The projective arrangements of a tree are therefore its neighbour arrangements, and a tree in which
`v` has `deg v` dependents has `∏ v, (deg v + 1)!` of them. The directions of the dependencies are
what remains of a neighbour arrangement when the order of the dependents on one side of the head is
forgotten.

## Main definitions

* `Digraph.NeighborArrangement`: an order of each vertex together with its out-neighbours, and of
  the roots.
* `Digraph.NeighborArrangement.arrangement`: the order of the sentence that a neighbour arrangement
  determines.
* `Digraph.IsBranching.projectiveEquivNeighborArrangement`: the projective arrangements of a
  branching are its neighbour arrangements.

## Main results

* `Digraph.NeighborArrangement.isProjective_arrangement`: the arrangement of the sentence is
  projective.
* `Digraph.NeighborArrangement.arrangement_lt_iff`: it orders each head and its dependents as given.
* `Digraph.IsBranching.card_isProjective`, `Digraph.IsArborescence.card_isProjective`: the number
  of projective arrangements of a branching, and of a tree.

## Implementation notes

A branching may have several roots, whose order no head determines. A neighbour arrangement orders
them as well, at the index `none`, so that the correspondence holds without assuming a single root.

Each word is placed by the list of ranks on the way to it from the root, followed by its rank among
its own dependents, and the sentence is the lexicographic order of these lists. The words of a
phrase are the lists with a common initial part, which is why a phrase is unbroken.

## References

* [kuhlmann-2007]
* [kuhlmann-nivre-2006]
-/

@[expose] public section

open Finset Relation WordOrder

namespace Digraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
  {i : Option V} {a b v w x y : V}

/-- The sets of words that a neighbour arrangement orders: `v` with its dependents at `some v`, and
the roots at `none`. -/
def NeighborArrangement.carrier (G : Digraph V) [DecidableRel G.Adj] : Option V → Finset V
  | none => G.rootFinset
  | some v => insert v (G.outNeighborFinset v)

@[simp] theorem NeighborArrangement.mem_carrier_none :
    w ∈ carrier G none ↔ ∀ v, ¬ G.Adj v w := Digraph.mem_rootFinset

@[simp] theorem NeighborArrangement.mem_carrier_some :
    w ∈ carrier G (some v) ↔ w = v ∨ G.Adj v w := by simp [carrier]

/-- A neighbour arrangement of `G`: an order of each vertex together with its out-neighbours, and of
the roots. -/
abbrev NeighborArrangement (G : Digraph V) [DecidableRel G.Adj] :=
  ∀ i : Option V, Arrangement (NeighborArrangement.carrier G i) #(NeighborArrangement.carrier G i)

open NeighborArrangement (carrier)

/-! ### The words a member of a carrier stands for -/

/-- The words that `a` stands for in the carrier at `i`: itself in its own, and its whole yield in
that of its head. -/
private def block (G : Digraph V) (i : Option V) (a : V) : Set V :=
  {x | (i = some a → x = a) ∧ G.Reachable a x}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem self_mem_block : a ∈ block G i a := ⟨fun _ ↦ rfl, .refl⟩

private theorem not_mem_block_of_ne (hG : G.IsBranching) (ha : a ∈ carrier G i)
    (hb : b ∈ carrier G i) (hab : a ≠ b) (hx : x ∈ block G i a) : x ∉ block G i b := by
  intro hy
  cases i with
  | none =>
    rw [NeighborArrangement.mem_carrier_none] at ha hb
    have key : ∀ {a b}, (∀ v, ¬ G.Adj v b) → a ≠ b → ¬ G.Reachable a b := fun hb hab h ↦
      (ReflTransGen.cases_tail h).elim (fun h ↦ hab h.symm) fun ⟨c, _, hc⟩ ↦ hb c hc
    exact Set.disjoint_left.1 (hG.disjoint_reachSet (key hb hab) (key ha hab.symm)) hx.2 hy.2
  | some v =>
    rw [NeighborArrangement.mem_carrier_some] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hG.not_reachable_of_adj hb (hx.1 rfl ▸ hy.2)
    · exact hG.not_reachable_of_adj ha (hy.1 rfl ▸ hx.2)
    · exact Set.disjoint_left.1 (hG.disjoint_reachSet_of_adj ha hb hab) hx.2 hy.2

private theorem exists_mem_block_of_reachable (hG : G.IsBranching) (h : G.Reachable v x) :
    ∃ a ∈ carrier G (some v), x ∈ block G (some v) a := by
  obtain rfl | ⟨c, hc, hcx⟩ := ReflTransGen.cases_head h
  · exact ⟨v, NeighborArrangement.mem_carrier_some.2 (.inl rfl), self_mem_block⟩
  · exact ⟨c, NeighborArrangement.mem_carrier_some.2 (.inr hc),
      fun e ↦ absurd (Option.some.inj e) (hG.ne_of_adj hc), hcx⟩

private theorem exists_mem_block_none (hG : G.IsBranching) (x : V) :
    ∃ a ∈ carrier G none, x ∈ block G none a := by
  suffices ∃ a, (∀ v, ¬ G.Adj v a) ∧ G.Reachable a x from
    this.imp fun a h ↦ ⟨by simpa using h.1, by simp, h.2⟩
  induction x using hG.wellFounded_transGen.induction with
  | _ x ih =>
  by_cases h : ∃ v, G.Adj v x
  · obtain ⟨v, hv⟩ := h
    exact (ih v (.single hv)).imp fun a h ↦ ⟨h.1, h.2.tail hv⟩
  · exact ⟨x, not_exists.1 h, .refl⟩

/-- Any two words are told apart in one carrier. -/
private theorem exists_separating (hG : G.IsBranching) (hxy : x ≠ y) :
    ∃ i, ∃ a ∈ carrier G i, ∃ b ∈ carrier G i, a ≠ b ∧ x ∈ block G i a ∧ y ∈ block G i b := by
  have below : ∀ v, G.Reachable v x → G.Reachable v y → ∃ i, ∃ a ∈ carrier G i,
      ∃ b ∈ carrier G i, a ≠ b ∧ x ∈ block G i a ∧ y ∈ block G i b := fun v ↦ by
    induction v using hG.wellFounded_flip_transGen.induction with
    | _ v ih =>
    intro hx hy
    obtain ⟨a, ha, hxa⟩ := exists_mem_block_of_reachable hG hx
    obtain ⟨b, hb, hyb⟩ := exists_mem_block_of_reachable hG hy
    by_cases hab : a = b
    · subst hab
      have hav : v ≠ a := fun h ↦
        hxy ((hxa.1 (congrArg some h)).trans (hyb.1 (congrArg some h)).symm)
      have : G.Adj v a := by simpa [hav.symm] using ha
      exact ih a (.single this) hxa.2 hyb.2
    · exact ⟨_, a, ha, b, hb, hab, hxa, hyb⟩
  obtain ⟨a, ha, hxa⟩ := exists_mem_block_none hG x
  obtain ⟨b, hb, hyb⟩ := exists_mem_block_none hG y
  by_cases hab : a = b
  · exact below a hxa.2 (hab ▸ hyb.2)
  · exact ⟨_, a, ha, b, hb, hab, hxa, hyb⟩

/-- In a projective arrangement the words that two members of a carrier stand for are ordered as
the two members. -/
private theorem lt_of_mem_block (hG : G.IsBranching) {σ : Arrangement V n}
    (hσ : (G.comap σ.symm).IsProjective) (ha : a ∈ carrier G i) (hb : b ∈ carrier G i)
    (hab : σ a < σ b) (hx : x ∈ block G i a) (hy : y ∈ block G i b) : σ x < σ y := by
  have hne : a ≠ b := fun h ↦ hab.ne (congrArg σ h)
  have hc : ∀ {c p q z}, p ∈ block G i c → q ∈ block G i c → σ p ≤ σ z → σ z ≤ σ q →
      z ∈ block G i c := fun {c p q z} hp hq hpz hzq ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [hp.1 h] at hpz
      rw [hq.1 h] at hzq
      exact σ.injective (le_antisymm hzq hpz)
    · have := (Digraph.isProjective_iff _).1 hσ (σ c) (σ p)
        ((Digraph.reachable_comap _).2 (by simpa using hp.2)) (σ q)
        ((Digraph.reachable_comap _).2 (by simpa using hq.2)) (σ z) hpz hzq
      simpa using (Digraph.reachable_comap _).1 this
  by_contra h
  rcases lt_or_ge (σ y) (σ a) with h' | h'
  · exact not_mem_block_of_ne hG ha hb hne self_mem_block (hc hy self_mem_block h'.le hab.le)
  · exact not_mem_block_of_ne hG ha hb hne (hc self_mem_block hx h' (not_lt.1 h)) hy

/-! ### The arrangement with a given neighbour arrangement -/

/-- The rank of `a` in the carrier at `i`. -/
private def rank (o : G.NeighborArrangement) (i : Option V) (a : V) : ℕ :=
  if h : a ∈ carrier G i then o i ⟨a, h⟩ else 0

private theorem rank_lt_rank (o : G.NeighborArrangement) (ha : a ∈ carrier G i)
    (hb : b ∈ carrier G i) :
    rank o i a < rank o i b ↔ o i ⟨a, ha⟩ < o i ⟨b, hb⟩ := by
  simp [rank, ha, hb]

/-- The ranks on the way to `v` from the root above it. -/
private noncomputable def path (hG : G.IsBranching) (o : G.NeighborArrangement) : V → List ℕ :=
  hG.wellFounded_transGen.fix fun v ih ↦ open Classical in
    if h : ∃ u, G.Adj u v then ih h.choose (.single h.choose_spec) ++ [rank o (some h.choose) v]
    else [rank o none v]

private theorem path_of_adj (hG : G.IsBranching) (o : G.NeighborArrangement) (h : G.Adj v w) :
    path hG o w = path hG o v ++ [rank o (some v) w] := by
  have h' : ∃ u, G.Adj u w := ⟨v, h⟩
  have e : h'.choose = v := hG.leftUnique_adj h'.choose_spec h
  rw [path, WellFounded.fix_eq, dite_eq_left h']
  exact congrArg (fun u ↦ path hG o u ++ [rank o (some u) w]) e

private theorem path_of_root (hG : G.IsBranching) (o : G.NeighborArrangement)
    (h : ∀ v, ¬ G.Adj v w) :
    path hG o w = [rank o none w] := by
  rw [path, WellFounded.fix_eq, dite_eq_right (not_exists.2 h)]

/-- The place of `v`: the ranks on the way to it, then its rank among its dependents. -/
private noncomputable def place (hG : G.IsBranching) (o : G.NeighborArrangement) (v : V) : List ℕ :=
  path hG o v ++ [rank o (some v) v]

private theorem prefix_place (hG : G.IsBranching) (o : G.NeighborArrangement) (ha : a ∈ carrier G i)
    (hx : x ∈ block G i a) : i.elim [] (path hG o) ++ [rank o i a] <+: place hG o x := by
  have hpath : ∀ {a x}, G.Reachable a x → path hG o a <+: path hG o x := fun h ↦ by
    induction h with
    | refl => exact List.prefix_rfl
    | tail _ h ih => exact ih.trans (path_of_adj hG o h ▸ List.prefix_append _ _)
  by_cases h : i = some a
  · rw [hx.1 h, h]
    exact List.prefix_rfl
  · suffices path hG o a = i.elim [] (path hG o) ++ [rank o i a] from
      this ▸ (hpath hx.2).trans (List.prefix_append _ _)
    cases i with
    | none => exact path_of_root hG o (by simpa using ha)
    | some v =>
      have hav : a ≠ v := fun e ↦ h (congrArg some e.symm)
      exact path_of_adj hG o (by simpa [hav] using ha)

private theorem place_lt_place (hG : G.IsBranching) (o : G.NeighborArrangement)
    (ha : a ∈ carrier G i) (hb : b ∈ carrier G i) (hab : rank o i a < rank o i b)
    (hx : x ∈ block G i a) (hy : y ∈ block G i b) : place hG o x < place hG o y := by
  obtain ⟨s, hs⟩ := prefix_place hG o ha hx
  obtain ⟨t, ht⟩ := prefix_place hG o hb hy
  rw [← hs, ← ht, List.append_assoc, List.append_assoc, List.append_left_lt_iff]
  exact List.cons_lt_cons_of_lt hab

private theorem rank_lt_or_gt (o : G.NeighborArrangement) (ha : a ∈ carrier G i)
    (hb : b ∈ carrier G i) (hab : a ≠ b) : rank o i a < rank o i b ∨ rank o i b < rank o i a := by
  rw [rank_lt_rank o ha hb, rank_lt_rank o hb ha]
  exact lt_or_gt_of_ne fun h ↦ hab (congrArg Subtype.val ((o i).injective h))

private theorem place_injective (hG : G.IsBranching) (o : G.NeighborArrangement) :
    Function.Injective (place hG o) := fun x y h ↦ by
  by_contra hxy
  obtain ⟨i, a, ha, b, hb, hab, hx, hy⟩ := exists_separating hG hxy
  rcases rank_lt_or_gt o ha hb hab with h' | h'
  exacts [(place_lt_place hG o ha hb h' hx hy).ne h, (place_lt_place hG o hb ha h' hy hx).ne' h]

/-- The arrangement in which every head and its dependents have the order `o` gives them and every
yield is unbroken. -/
@[no_expose]
noncomputable def NeighborArrangement.arrangement (hn : Fintype.card V = n) (hG : G.IsBranching)
    (o : G.NeighborArrangement) : Arrangement V n :=
  .ofInjective (place hG o) (place_injective hG o) hn

namespace NeighborArrangement

variable (hn : Fintype.card V = n) (hG : G.IsBranching) (o : G.NeighborArrangement)

theorem isProjective_arrangement : (G.comap (o.arrangement hn hG).symm).IsProjective := by
  refine (Digraph.isProjective_iff _).2 fun v x hx y hy z hxz hzy ↦ ?_
  rw [Digraph.reachable_comap] at hx hy ⊢
  set σ := o.arrangement hn hG
  by_contra hz
  have hvz : σ.symm v ≠ σ.symm z := fun h ↦ hz (h ▸ .refl)
  obtain ⟨i, a, ha, b, hb, hab, hva, hzb⟩ := exists_separating hG hvz
  have hi : i ≠ some a := fun h ↦ by
    subst h
    have : G.Adj a b := by simpa [hab.symm] using hb
    exact hz (hva.1 rfl ▸ (ReflTransGen.single this).trans hzb.2)
  have hmem : ∀ {u}, G.Reachable (σ.symm v) u → u ∈ block G i a := fun h ↦
    ⟨fun h ↦ absurd h hi, hva.2.trans h⟩
  rcases rank_lt_or_gt o ha hb hab with h | h
  · refine hzy.not_gt ?_
    simpa [σ, arrangement] using (Arrangement.ofInjective_lt_iff (place_injective hG o) hn).2
      (place_lt_place hG o ha hb h (hmem hy) hzb)
  · refine hxz.not_gt ?_
    simpa [σ, arrangement] using (Arrangement.ofInjective_lt_iff (place_injective hG o) hn).2
      (place_lt_place hG o hb ha h hzb (hmem hx))

theorem arrangement_lt_iff {x y : carrier G i} :
    o.arrangement hn hG x < o.arrangement hn hG y ↔ o i x < o i y := by
  have key : ∀ {x y : carrier G i}, o i x < o i y →
      o.arrangement hn hG x < o.arrangement hn hG y := fun {x y} h ↦
    (Arrangement.ofInjective_lt_iff (place_injective hG o) hn).2 (place_lt_place hG o x.2 y.2
      ((rank_lt_rank o x.2 y.2).2 h) self_mem_block self_mem_block)
  refine ⟨fun h ↦ ?_, key⟩
  by_contra h'
  rcases (not_lt.1 h').eq_or_lt with e | h'
  exacts [h.ne (congrArg _ (congrArg Subtype.val ((o i).injective e.symm))), h.not_gt (key h')]

end NeighborArrangement

open NeighborArrangement

/-- The projective arrangements of a branching are its neighbour arrangements. -/
noncomputable def IsBranching.projectiveEquivNeighborArrangement (hG : G.IsBranching)
    (hn : Fintype.card V = n) :
    {σ : Arrangement V n // (G.comap σ.symm).IsProjective} ≃ G.NeighborArrangement where
  toFun σ i := σ.1.restrict (carrier G i)
  invFun o := ⟨o.arrangement hn hG, o.isProjective_arrangement hn hG⟩
  left_inv σ := Subtype.ext <| Eq.symm <| Arrangement.ext_of_lt fun x y h ↦ by
    have hxy : x ≠ y := fun e ↦ h.ne (congrArg _ e)
    obtain ⟨i, a, ha, b, hb, hab, hx, hy⟩ := exists_separating hG hxy
    have h' : σ.1 a < σ.1 b := (lt_or_gt_of_ne (σ.1.injective.ne hab)).resolve_right
      fun h' ↦ h.not_gt (lt_of_mem_block hG σ.2 hb ha h' hy hx)
    let o : G.NeighborArrangement := fun i ↦ σ.1.restrict (carrier G i)
    exact (Arrangement.ofInjective_lt_iff (place_injective hG o) hn).2 (place_lt_place hG o ha hb
      ((rank_lt_rank o ha hb).2 ((Arrangement.restrict_lt_iff _ _).2 h')) hx hy)
  right_inv o := funext fun i ↦ Arrangement.ext_of_lt fun x y h ↦
    (o.arrangement_lt_iff hn hG).1 ((Arrangement.restrict_lt_iff _ _).1 h)

@[simp] theorem IsBranching.projectiveEquivNeighborArrangement_apply (hG : G.IsBranching)
    (hn : Fintype.card V = n) (σ : {σ : Arrangement V n // (G.comap σ.symm).IsProjective})
    (i : Option V) :
    hG.projectiveEquivNeighborArrangement hn σ i = σ.1.restrict (carrier G i) := rfl

@[simp] theorem IsBranching.coe_projectiveEquivNeighborArrangement_symm_apply (hG : G.IsBranching)
    (hn : Fintype.card V = n) (o : G.NeighborArrangement) :
    ((hG.projectiveEquivNeighborArrangement hn).symm o : Arrangement V n) =
      o.arrangement hn hG := rfl

/-- A branching has as many projective arrangements as it has neighbour
arrangements. -/
theorem IsBranching.card_isProjective (hG : G.IsBranching) (hn : Fintype.card V = n) :
    Nat.card {σ : Arrangement V n // (G.comap σ.symm).IsProjective} =
      (#G.rootFinset).factorial * ∏ v, (#(G.outNeighborFinset v) + 1).factorial := by
  have hc : ∀ s : Finset V, Nat.card (Arrangement s #s) = (#s).factorial := fun s ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (s.equivFin), Fintype.card_coe]
  simp only [Nat.card_congr (hG.projectiveEquivNeighborArrangement hn), Nat.card_pi,
    Fintype.prod_option, hc, carrier]
  exact congrArg _ (prod_congr rfl fun v _ ↦ by
    rw [card_insert_of_notMem (by simpa using hG.not_adj_self)])

/-- A tree has `∏ v, (deg v + 1)!` projective arrangements, where `deg v` is the number of
dependents of `v`. -/
theorem IsArborescence.card_isProjective {r : V} (hG : G.IsArborescence r)
    (hn : Fintype.card V = n) :
    Nat.card {σ : Arrangement V n // (G.comap σ.symm).IsProjective} =
      ∏ v, (#(G.outNeighborFinset v) + 1).factorial := by
  rw [hG.toIsBranching.card_isProjective hn, hG.rootFinset_eq, card_singleton, Nat.factorial_one,
    one_mul]

end Digraph
