module

public import Linglib.Logic.Truthmaker.Possibility
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Exclusion

An exclusion relation `excl` on a state space relates a state to the states it rules out, each
wholly relevant to the other. Two states conflict when a part of one excludes a part of the
other, `Conflict excl s t ↔ ∃ s' ≤ s, ∃ t' ≤ t, excl s' t'`, so that conflict is isotone in both
positions. A state is possible when it does not conflict with itself.

Conversely, a lower set `P` of possible states gives an exclusion relation, the incompatibility of
two states whose fusion is not in `P`, and the states possible under it are again those of `P`. An
exclusion relation relates only states incompatible over `P` exactly when every state of `P` is
possible under it, so the two passages form a Galois insertion.

The states that every member of a set `P` conflicts with are `upperPolar (Conflict excl) P`, and
those that conflict with every member of `P` are `lowerPolar (Conflict excl) P`; the two agree
when exclusion is symmetric. These are the states at which a proposition with verifiers `P` is
inexactly false.

## Main definitions

* `Truthmaker.Conflict`: two states conflict when a part of one excludes a part of the other.
* `Truthmaker.possible`: the lower set of states that do not conflict with themselves.
* `Truthmaker.MaximalCompat`: every state that does not conflict with the state is part of it.
* `Truthmaker.PossibleFusion`: two possible states that do not conflict have a possible fusion.

## Main results

* `Truthmaker.isGreatest_setOf_not_conflict_iff`: a possible state is maximal with respect to
  compatibility exactly when it is the greatest state that does not conflict with it.
* `Truthmaker.mem_upperClosure_upperPolar_conflict_iff`: such a state contains a state that every
  member of `P` conflicts with exactly when it contains no member of `P`.
* `Truthmaker.giPossible`: the possible states of an exclusion relation and the incompatibility
  over a lower set of states form a Galois insertion.
* `Truthmaker.possibleFusion_iff`: Possible Fusion says that two possible states conflict exactly
  when their fusion is impossible.

## Implementation notes

Fine takes the possible states as given and constrains exclusion against them. Plebani, Rosella and
Saitta, and Champollion and Bernard, derive them from exclusion, which is what `possible` does.
Fine's conditions on exclusion and his negations are in `Studies/Fine2017a.lean`. A state space
with `Conflict excl` is a perp frame in Dunn's sense, the polars are his two Galois connected
negations, and a possible state maximal with respect to compatibility is one that is its own star.

## References

* [J. M. Dunn, *Star and Perp: Two Treatments of Negation* (1993)][dunn-1993]
* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [M. Plebani, G. Rosella and V. Saitta, *Truthmakers, Incompatibility, and Modality*
  (2022)][plebani-rosella-saitta-2022]
* [L. Champollion and T. Bernard, *Negation and modality in unilateral truthmaker semantics*
  (2024)][champollion-bernard-2024]
-/

@[expose] public section

open SetFamily

namespace Truthmaker

variable {S : Type*}

/-! ### Conflict and possibility -/

section Preorder

variable [Preorder S] {excl : S → S → Prop} {s t : S}

variable (excl) in
/-- Two states conflict when some part of the first excludes some part of the second. -/
def Conflict (s t : S) : Prop :=
  ∃ s' ≤ s, ∃ t' ≤ t, excl s' t'

theorem Conflict.of_excl (h : excl s t) : Conflict excl s t :=
  ⟨s, le_rfl, t, le_rfl, h⟩

@[gcongr]
theorem Conflict.mono {s' t' : S} (h : Conflict excl s t) (hs : s ≤ s') (ht : t ≤ t') :
    Conflict excl s' t' :=
  let ⟨a, ha, b, hb, hx⟩ := h
  ⟨a, ha.trans hs, b, hb.trans ht, hx⟩

theorem Conflict.symm [Std.Symm excl] (h : Conflict excl s t) : Conflict excl t s :=
  let ⟨a, ha, b, hb, hx⟩ := h
  ⟨b, hb, a, ha, Std.Symm.symm _ _ hx⟩

instance [Std.Symm excl] : Std.Symm (Conflict excl) :=
  ⟨fun _ _ ↦ Conflict.symm⟩

theorem conflict_monotone : Monotone (Conflict excl) :=
  fun _ _ h _ hc ↦ hc.mono h le_rfl

variable (excl) in
/-- A state is possible when it does not conflict with itself, and every part of a possible state
is possible. -/
def possible : LowerSet S where
  carrier := {s | ¬ Conflict excl s s}
  lower' := by
    intro s t hts hs hc
    exact hs (hc.mono hts hts)

theorem mem_possible : s ∈ possible excl ↔ ¬ Conflict excl s s :=
  Iff.rfl

/-- A state is possible exactly when no two of its parts conflict. -/
theorem mem_possible_iff_forall : s ∈ possible excl ↔ ∀ t ≤ s, ∀ u ≤ s, ¬ Conflict excl t u :=
  ⟨fun hs _ ht _ hu hc ↦ hs (hc.mono ht hu), fun h ↦ h s le_rfl s le_rfl⟩

variable (excl) in
/-- A state is maximal with respect to compatibility when it is an upper bound of the states that
do not conflict with it. -/
def MaximalCompat (s : S) : Prop :=
  s ∈ upperBounds {u | ¬ Conflict excl u s}

/-- A possible state is maximal with respect to compatibility exactly when it is the greatest
state that does not conflict with it. -/
theorem isGreatest_setOf_not_conflict_iff :
    IsGreatest {u | ¬ Conflict excl u s} s ↔ s ∈ possible excl ∧ MaximalCompat excl s :=
  Iff.rfl

/-- A possible state that is maximal with respect to compatibility contains a state that every
member of `P` conflicts with exactly when it contains no member of `P`. -/
theorem mem_upperClosure_upperPolar_conflict_iff (hs : s ∈ possible excl)
    (h : MaximalCompat excl s) {P : Set S} :
    s ∈ upperClosure (upperPolar (Conflict excl) P) ↔ s ∉ upperClosure P :=
  ⟨fun ⟨_, hu, hus⟩ ⟨_, ht, hts⟩ ↦ hs ((hu ht).mono hts hus),
    fun hP ↦ subset_upperClosure fun t ht ↦ by_contra fun hc ↦ hP ⟨t, ht, h hc⟩⟩

end Preorder

section SemilatticeSup

variable [SemilatticeSup S] {excl : S → S → Prop} {s t : S}

/-- Two states that conflict have an impossible fusion. -/
theorem conflict_le_incompatible : Conflict excl ≤ Incompatible (possible excl) :=
  fun _ _ hc h ↦ h (hc.mono le_sup_left le_sup_right)

/-- Conflict under the incompatibility over `P` is that incompatibility. -/
@[simp] theorem conflict_incompatible (P : LowerSet S) :
    Conflict (Incompatible P) = Incompatible P := by
  ext s t
  exact ⟨fun ⟨_, ha, _, hb, h⟩ hP ↦ h (P.lower (sup_le_sup ha hb) hP), .of_excl⟩

/-- The states possible under the incompatibility over `P` are the states of `P`. -/
@[simp] theorem possible_incompatible (P : LowerSet S) : possible (Incompatible P) = P :=
  SetLike.ext fun _ ↦ by simp [mem_possible]

theorem possible_antitone : Antitone (possible : (S → S → Prop) → LowerSet S) :=
  fun _ _ h _ hs ⟨a, ha, b, hb, hx⟩ ↦ hs ⟨a, ha, b, hb, h _ _ hx⟩

/-- An exclusion relation relates only states incompatible over `P` exactly when every state of `P`
is possible under it. -/
theorem le_incompatible_iff {P : LowerSet S} : excl ≤ Incompatible P ↔ P ≤ possible excl :=
  ⟨fun h ↦ possible_incompatible P ▸ possible_antitone h,
    fun h _ _ hx hP ↦ conflict_le_incompatible _ _ (.of_excl hx) (h hP)⟩

/-- The possible states of an exclusion relation and the incompatibility over a lower set of states
form a Galois insertion. -/
def giPossible : GaloisInsertion (OrderDual.toDual ∘ possible : (S → S → Prop) → (LowerSet S)ᵒᵈ)
    (Incompatible ∘ OrderDual.ofDual) :=
  GaloisConnection.toGaloisInsertion (fun _ _ ↦ le_incompatible_iff.symm)
    fun P ↦ (possible_incompatible (OrderDual.ofDual P)).le

variable (excl) in
/-- Possible Fusion holds when two possible states that do not conflict have a possible
fusion. -/
def PossibleFusion : Prop :=
  ∀ ⦃s : S⦄, s ∈ possible excl → ∀ ⦃t : S⦄, t ∈ possible excl → ¬ Conflict excl s t →
    s ⊔ t ∈ possible excl

/-- Possible Fusion says that two possible states conflict exactly when their fusion is
impossible. -/
theorem possibleFusion_iff : PossibleFusion excl ↔ ∀ s ∈ possible excl, ∀ t ∈ possible excl,
    (Conflict excl s t ↔ Incompatible (possible excl) s t) :=
  ⟨fun h _ hs _ ht ↦ ⟨conflict_le_incompatible _ _, fun hi ↦ by_contra fun hc ↦ hi (h hs ht hc)⟩,
    fun h _ hs _ ht hc ↦ not_not.1 (mt (h _ hs _ ht).2 hc)⟩

end SemilatticeSup

end Truthmaker
