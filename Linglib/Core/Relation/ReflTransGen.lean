module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover
public import Mathlib.Order.Monotone.Basic

/-!
# Decidable reachability along a relation

On a finite type with `r` decidable, the reflexive transitive closure `Relation.ReflTransGen r` and
the transitive closure `Relation.TransGen r` are decidable. The set of points reached from `a` is
computed by closing `{a}` under the successors of its members until it stops growing. Mathlib has
the analogue for finite simple graphs, `SimpleGraph.Reachable`, not for an arbitrary relation.

A relation is *acyclic* when its transitive closure is irreflexive. On a finite type an acyclic
relation is well founded, so its well-foundedness can be decided.

## Main definitions

* `Relation.ReflTransGen.reach`: the points reached from a point, as a `Finset`.
* `Relation.reachIn`: whether a point is reached within a number of steps, by structural
  recursion.

## Main results

* `Relation.ReflTransGen.mem_reach_iff`: `reach` is the set of points reached.
* `Relation.reflTransGen_iff_reachIn`: along a relation that lowers a natural-number rank,
  reachability is reachability within the rank of the source.
* `Finite.wellFounded_of_irrefl_transGen`: on a finite type, an acyclic relation is well
  founded.

## Implementation notes

`reach` iterates one round of closure `(insert a s).card` times without testing for the fixed
point, so that `by decide` evaluates a plain `Nat.iterate`. The bound comes from cardinality alone:
a strictly growing chain of subsets of a finite set is no longer than the set.
-/

@[expose] public section

open Function

variable {α : Type*} {r : α → α → Prop} {a b c : α}

/-- On a finite carrier, a relation whose transitive closure is irreflexive is well founded. -/
theorem Finite.wellFounded_of_irrefl_transGen [Finite α] (h : ∀ a, ¬ Relation.TransGen r a a) :
    WellFounded r :=
  have : Std.Irrefl (Relation.TransGen r) := ⟨h⟩
  Subrelation.wf (fun h ↦ Relation.TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl _)

namespace Relation

theorem not_transGen_lt [Preorder α] (a : α) : ¬ TransGen (· < ·) a a := by
  simp [transGen_eq_self]

theorem not_transGen_covBy [Preorder α] (a : α) : ¬ TransGen (· ⋖ ·) a a :=
  fun h ↦ lt_irrefl a (transGen_minimal (r' := (· < ·)) (fun _ _ ↦ CovBy.lt) a a h)

/-! ### Decidability -/

instance [DecidableEq α] [DecidableRel r] : DecidableRel (ReflGen r) := fun _ _ ↦
  decidable_of_iff' _ (reflGen_iff ..)

instance {β γ : Type*} [Fintype β] {s : α → β → Prop} {t : β → γ → Prop} [DecidableRel s]
    [DecidableRel t] : DecidableRel (Relation.Comp s t) := fun _ _ ↦
  inferInstanceAs (Decidable (∃ _, _ ∧ _))

namespace ReflTransGen

section Reach

variable [DecidableEq α] {step : α → Finset α} {s : Finset α}

/-- One round of closing a set under a successor function. -/
def closeStep (step : α → Finset α) (S : Finset α) : Finset α := S ∪ S.biUnion step

/-- The nodes reached from `a` along `step`, when every successor lies in the finite set `s`. -/
def reach (step : α → Finset α) (s : Finset α) (a : α) : Finset α :=
  (closeStep step)^[(insert a s).card] {a}

theorem mem_iterate_closeStep_self (n : ℕ) : a ∈ (closeStep step)^[n] {a} := by
  induction n with
  | zero => exact Finset.mem_singleton_self a
  | succ n ih => rw [iterate_succ_apply']; exact Finset.mem_union_left _ ih

theorem of_mem_iterate_closeStep :
    ∀ (n : ℕ) {b : α}, b ∈ (closeStep step)^[n] {a} → ReflTransGen (fun x y ↦ y ∈ step x) a b
  | 0, _, h => by rw [iterate_zero_apply, Finset.mem_singleton] at h; exact h ▸ .refl
  | n + 1, _, h => by
    rw [iterate_succ_apply', closeStep, Finset.mem_union, Finset.mem_biUnion] at h
    obtain h | ⟨c, hc, hcb⟩ := h
    · exact of_mem_iterate_closeStep n h
    · exact (of_mem_iterate_closeStep n hc).tail hcb

theorem mem_reach_iff (hs : ∀ x, step x ⊆ s) :
    b ∈ reach step s a ↔ ReflTransGen (fun x y ↦ y ∈ step x) a b := by
  refine ⟨of_mem_iterate_closeStep _, fun h ↦ ?_⟩
  have hsub (n : ℕ) : (closeStep step)^[n] {a} ⊆ (closeStep step)^[n + 1] {a} := by
    rw [iterate_succ_apply']; exact Finset.subset_union_left
  have hle (n : ℕ) : (closeStep step)^[n] {a} ⊆ insert a s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      exact Finset.union_subset ih <| Finset.biUnion_subset.2 fun x _ ↦
        (hs x).trans (Finset.subset_insert _ _)
  have heq (n : ℕ) (h : ((closeStep step)^[n] {a}).card = ((closeStep step)^[n + 1] {a}).card) :
      (closeStep step)^[n] {a} = (closeStep step)^[n + 1] {a} :=
    Finset.eq_of_subset_of_card_le (hsub n) h.ge
  have hfix : closeStep step (reach step s a) = reach step s a := by
    rw [reach, ← iterate_succ_apply' (closeStep step)]
    exact (heq _ (Nat.stabilises_of_monotone
      (monotone_nat_of_le_succ fun n ↦ Finset.card_le_card (hsub n))
      (fun n ↦ Finset.card_le_card (hle n))
      (fun n h ↦ congrArg Finset.card <| by
        rw [iterate_succ_apply' _ (n + 1), ← heq n h, ← iterate_succ_apply' (closeStep step)]
        exact heq n h)
      (Nat.le_succ _)).symm).symm
  induction h with
  | refl => exact mem_iterate_closeStep_self _
  | tail _ hcb ih =>
    rw [← hfix]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, ih, hcb⟩)

end Reach

variable [Fintype α] [DecidableEq α] [DecidableRel r]

/-- Reachability on a `Fintype` is decidable, the analogue for a relation of mathlib's
`DecidableRel G.Reachable` for finite simple graphs. Concrete `decide`s over this instance may
need `+kernel`. -/
instance : DecidableRel (ReflTransGen r) := fun a b ↦
  decidable_of_iff (b ∈ reach (fun a ↦ Finset.univ.filter (r a ·)) Finset.univ a) <| by
    rw [mem_reach_iff fun _ ↦ Finset.subset_univ _]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

instance : DecidableRel (TransGen r) := fun _ _ ↦
  decidable_of_iff _ TransGen.head'_iff.symm

end ReflTransGen

/-! ### Search to the depth of a rank -/

section ReachIn

variable [DecidableEq α] {step : α → List α} {rank : α → ℕ} {n : ℕ}

/-- Whether `b` is reachable from `a` in at most `n` steps along the successor lists `step`. -/
def reachIn (step : α → List α) : ℕ → α → α → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || (step a).any fun c ↦ reachIn step n c b

/-- Along edges that decrease a natural-number rank, `b` is reachable from `a` exactly when it is
reachable within `rank a` steps. -/
theorem reflTransGen_iff_reachIn (hstep : ∀ a b, r a b ↔ b ∈ step a)
    (hrank : ∀ a b, r a b → rank b < rank a) (h : rank a ≤ n) :
    ReflTransGen r a b ↔ reachIn step n a b = true := by
  induction n generalizing a with
  | zero =>
    rw [ReflTransGen.cases_head_iff]
    simp only [reachIn, beq_iff_eq]
    exact or_iff_left fun ⟨c, hc, _⟩ ↦ by have := hrank a c hc; omega
  | succ n ih =>
    rw [ReflTransGen.cases_head_iff]
    simp only [reachIn, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    refine or_congr_right <| exists_congr fun c ↦ ⟨fun ⟨hc, hcb⟩ ↦ ⟨(hstep a c).1 hc, ?_⟩,
      fun ⟨hc, hcb⟩ ↦ ⟨(hstep a c).2 hc, ?_⟩⟩
    · exact (ih (by have := hrank a c hc; omega)).1 hcb
    · exact (ih (by have := hrank a c ((hstep a c).2 hc); omega)).2 hcb

/-- Reachability along edges listed by `step` that decrease a natural-number rank is decidable by
searching from `a` to the depth of its rank. The search is structurally recursive, so `decide`
and `rfl` evaluate it on carriers where the closure computation of the `Fintype` instance is too
deep. -/
@[reducible] def ReflTransGen.decidableOfRank (step : α → List α) (rank : α → ℕ)
    (hstep : ∀ a b, r a b ↔ b ∈ step a) (hrank : ∀ a b, r a b → rank b < rank a) (a b : α) :
    Decidable (ReflTransGen r a b) :=
  decidable_of_iff _ (reflTransGen_iff_reachIn hstep hrank le_rfl).symm

end ReachIn

end Relation
