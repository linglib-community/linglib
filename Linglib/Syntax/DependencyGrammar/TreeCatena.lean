/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Digraph.Finite
public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Linglib.Core.Order.SuccPred.OrdConnected

/-!
# Catenae and constituents of a tree

A catena is a set of words connected in the Hasse diagram of the tree, and a constituent is a word
with what lies above it.
-/

@[expose] public section

open Finset

namespace DependencyGrammar

variable {α : Type*} [PartialOrder α]

def IsCatena (s : Set α) : Prop := ((SimpleGraph.hasse α).induce s).Connected
def IsConstituent (s : Set α) : Prop := ∃ a, Set.Ici a = s

variable [Finite α] [PredOrder α] {s t : Set α}

theorem isCatena_iff : IsCatena s ↔ s.OrdConnected ∧ ∃ r, IsLeast s r :=
  SimpleGraph.induce_hasse_connected_iff_exists_isLeast

theorem isCatena_Ici (a : α) : IsCatena (Set.Ici a) :=
  isCatena_iff.2 ⟨Set.ordConnected_Ici, a, isLeast_Ici⟩

theorem IsCatena.inter (hs : IsCatena s) (ht : IsCatena t) (h : (s ∩ t).Nonempty) :
    IsCatena (s ∩ t) := by
  rw [isCatena_iff] at *
  exact ⟨hs.1.inter ht.1, hs.1.exists_isLeast_inter ht.1 hs.2 ht.2 h⟩

instance [DecidableLE α] [Fintype α] [DecidableEq α] (s : Finset α) :
    Decidable (IsCatena (s : Set α)) :=
  decidable_of_iff ((∀ a ∈ s, ∀ b ∈ s, ∀ c, a ≤ c → c ≤ b → c ∈ s) ∧ ∃ r ∈ s, ∀ v ∈ s, r ≤ v) <| by
    simp [isCatena_iff, Set.ordConnected_def, Set.subset_def, IsLeast, mem_lowerBounds]

theorem card_isCatena [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] [DecidableLE α]
    {f : α → ℕ} (hf : ∀ v, f v = ∏ w with v ⋖ w, (f w + 1)) :
    #{s : Finset α | IsCatena (s : Set α)} = ∑ v, f v := by
  classical
  rw [← Order.card_ordConnected_exists_isLeast (f := f) hf]
  exact congrArg card (filter_congr fun s _ ↦ by rw [isCatena_iff])

omit [Finite α] in
theorem card_isConstituent [Fintype α] [DecidableEq α] [DecidableLE α]
    [DecidablePred fun s : Finset α ↦ IsConstituent (s : Set α)] :
    #{s : Finset α | IsConstituent (s : Set α)} = Fintype.card α := by
  classical
  refine (card_bij (fun v _ ↦ ({w | v ≤ w} : Finset α))
    (fun v _ ↦ mem_filter.2 ⟨mem_univ _, v, by ext; simp⟩) (fun v _ w _ h ↦ ?_) fun s hs ↦ ?_).symm
  · exact Set.Ici_injective (by ext x; simpa using Finset.ext_iff.1 h x)
  · obtain ⟨v, hv⟩ := (mem_filter.1 hs).2
    exact ⟨v, mem_univ v, by ext x; simpa using Set.ext_iff.1 hv x⟩

theorem isCatena_iff_existsUnique : IsCatena s ↔ ∃! v, v ∈ s ∧ ∀ u ∈ s, ¬ u ⋖ v := by
  rw [isCatena_iff]
  refine ⟨fun ⟨hs, r, hr, hrs⟩ ↦ ⟨r, ⟨hr, fun u hu h ↦ h.lt.not_ge (hrs hu)⟩, fun v ⟨hv, h⟩ ↦ ?_⟩,
    fun ⟨r, ⟨hr, _⟩, huniq⟩ ↦ ?_⟩
  · by_contra hne
    have hlt := (hrs hv).lt_of_ne' hne
    have hp := Order.pred_covBy_of_not_isMin hlt.not_isMin
    exact h _ (hs.out hr hv ⟨Order.le_pred_of_lt hlt, hp.le⟩) hp
  · have key : ∀ x ∈ s, r ≤ x ∧ ∀ y, r ≤ y → y ≤ x → y ∈ s := fun x ↦ by
      induction x using WellFoundedLT.induction with
      | _ x ih =>
      intro hx
      by_cases h : ∀ u ∈ s, ¬ u ⋖ x
      · obtain rfl := huniq x ⟨hx, h⟩
        exact ⟨le_rfl, fun y h₁ h₂ ↦ h₁.antisymm h₂ ▸ hx⟩
      · push Not at h
        obtain ⟨u, hu, hux⟩ := h
        obtain ⟨h₁, h₂⟩ := ih u hux.lt hu
        refine ⟨h₁.trans hux.le, fun y hy hyx ↦ ?_⟩
        obtain rfl | hyx := hyx.eq_or_lt
        exacts [hx, h₂ y hy (hux.pred_eq ▸ Order.le_pred_of_lt hyx)]
    exact ⟨⟨fun a ha b hb c hc ↦ (key b hb).2 c ((key a ha).1.trans hc.1) hc.2⟩,
      r, hr, fun x hx ↦ (key x hx).1⟩

/-- A set of elements of a tree is a catena exactly when it holds one arc fewer than elements. -/
theorem isCatena_iff_card_arcs [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)]
    {s : Finset α} : IsCatena (s : Set α) ↔
      #{a ∈ (Digraph.hasse α).arcs | a.1 ∈ s ∧ a.2 ∈ s} + 1 = #s := by
  have h : #{a ∈ (Digraph.hasse α).arcs | a.1 ∈ s ∧ a.2 ∈ s} =
      #{v ∈ s | ¬ ∀ u ∈ s, ¬ u ⋖ v} := by
    refine card_bij (fun a _ ↦ a.2) (fun a ha ↦ ?_) (fun a ha b hb e ↦ ?_) fun v hv ↦ ?_
    · simp only [mem_filter, Digraph.mem_arcs, Digraph.hasse_Adj] at ha ⊢
      exact ⟨ha.2.2, fun h ↦ h _ ha.2.1 ha.1⟩
    · simp only [mem_filter, Digraph.mem_arcs, Digraph.hasse_Adj] at ha hb
      exact Prod.ext (ha.1.pred_eq.symm.trans ((congrArg _ e).trans hb.1.pred_eq)) e
    · simp only [mem_filter, not_forall, not_not] at hv
      obtain ⟨hv, u, hu, huv⟩ := hv
      exact ⟨(u, v), by simp [hu, hv, huv], rfl⟩
  rw [isCatena_iff_existsUnique, h, ← card_filter_add_card_filter_not (s := s)
    (fun v ↦ ∀ u ∈ s, ¬ u ⋖ v), add_comm, Nat.add_right_cancel_iff, eq_comm, card_eq_one]
  simp [Finset.eq_singleton_iff_unique_mem, ExistsUnique]

end DependencyGrammar
