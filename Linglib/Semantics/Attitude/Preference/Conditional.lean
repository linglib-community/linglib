module

public import Linglib.Core.Order.Minimals
public import Mathlib.Data.Set.Finite.Basic

/-!
# Conditional desire semantics

On Heim's *conditional* semantics *a wants p* compares the `p`-worlds with the non-`p`-worlds most
similar to each world that the subject believes possible. It is true if, for every belief world
`w'`, every `p`-world maximally similar to `w'` is more desirable than every non-`p`-world maximally
similar to `w'`. The similar worlds are drawn from a *domain of comparison*.

A domain is *contingent* on `p` if it contains both `p`-worlds and non-`p`-worlds. On a domain that
is not contingent on `p` the comparison is trivial, and Heim's amendment requires the belief worlds
to be contingent on `p`.

## Main definitions

* `Desire.Conditional.Frame`: similarity preorders with comparative desirability at each world.
* `Desire.Conditional.Frame.closest`: the `p`-worlds of a domain maximally similar to a world.
* `Desire.Conditional.Want`: Heim's rule over a domain of comparison.
* `Desire.IsContingent`: contingency of a domain on a proposition.

## Main results

* `Desire.Conditional.Want.of_not_isContingent`: on a domain not contingent on `p`, `p` is trivially
  wanted.
* `Desire.Conditional.Want.not_compl`: under the amendment `p` and `¬p` are not both wanted.

## Implementation notes

Similarity to a world is a preorder and the closest worlds of a set are its minimal elements, as in
the ordering semantics of conditionals. Heim's selection function takes the worlds that resemble the
world no less than any other, which are the minimal elements if similarity is total.

The domain of comparison is an argument, since Heim draws the similar worlds from all worlds in the
first rule and from the belief worlds alone in the context change rule.

## References

* [heim-1992]
* [stalnaker-1968]
* [lewis-1973b]
* [von-fintel-1999]
-/

@[expose] public section


namespace Desire

variable {W : Type*}

/-- A domain `D` is **contingent** on `p` if it contains both `p`-worlds and non-`p`-worlds. Heim's
(40) requires this of the belief worlds. -/
def IsContingent (D p : Set W) : Prop := (D ∩ p).Nonempty ∧ (D \ p).Nonempty

instance [Fintype W] {D p : Set W} [DecidablePred (· ∈ D)] [DecidablePred (· ∈ p)] :
    Decidable (IsContingent D p) :=
  inferInstanceAs (Decidable ((∃ x, x ∈ D ∩ p) ∧ ∃ x, x ∈ D \ p))

variable {D p : Set W}

theorem isContingent_compl : IsContingent D pᶜ ↔ IsContingent D p := by
  rw [IsContingent, IsContingent, Set.sdiff_compl, ← Set.sdiff_eq, and_comm]

theorem IsContingent.nonempty (h : IsContingent D p) : D.Nonempty :=
  h.1.mono Set.inter_subset_left

end Desire

namespace Desire.Conditional

variable {W : Type*}

/-- A **frame** has a similarity preorder for each world and a relation of comparative desirability.
`pref w x y` says that `x` is more desirable than `y` at the evaluation world `w`. -/
structure Frame (W : Type*) where
  /-- Similarity to each world. -/
  sim : W → Preorder W
  /-- Comparative desirability at each evaluation world. -/
  pref : W → W → W → Prop

variable (F : Frame W) (D bel : Set W) (w : W) (p : Set W)

/-- The **closest** `p`-worlds to `w'` in a domain are the `p`-worlds of the domain that are
maximally similar to `w'`. -/
def Frame.closest (w' : W) : Set W := (F.sim w').minimals (D ∩ p)

variable {F D p} in
theorem Frame.mem_closest_iff {w' x : W} [Std.Total (F.sim w').le] :
    x ∈ F.closest D p w' ↔ x ∈ D ∩ p ∧ ∀ y ∈ D ∩ p, (F.sim w').le x y :=
  Preorder.mem_minimals_iff_forall_le

variable {F D p} in
theorem Frame.closest_congr {q : Set W} (h : D ∩ p = D ∩ q) (w' : W) :
    F.closest D p w' = F.closest D q w' := by
  rw [Frame.closest, h, Frame.closest]

variable {F D} in
theorem Frame.closest_singleton {x : W} (hx : x ∈ D) (w' : W) : F.closest D {x} w' = {x} := by
  ext y
  simp only [Frame.closest, Preorder.mem_minimals_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨h ▸ hx, h⟩, fun b hb _ ↦ by
    rw [h, hb.2]
    exact (F.sim w').le_refl x⟩⟩

/-- `p` is **better** than `q` at `w` if, for every belief world `w'`, every closest `p`-world to
`w'` is more desirable than every closest `q`-world to `w'`. -/
def Better (q : Set W) : Prop :=
  ∀ w' ∈ bel, ∀ x ∈ F.closest D p w', ∀ y ∈ F.closest D q w', F.pref w x y

/-- `a` **wants** `p` at `w` if `p` is better than `¬p`. Heim's (31) draws the similar worlds from
all worlds, `D = univ`, and the context change rule (39) from the belief worlds, `D = bel`. -/
def Want : Prop := Better F D bel w p pᶜ

section Decidable

instance [Fintype W] [∀ w, DecidableRel (F.sim w).le] [DecidablePred (· ∈ D)]
    [DecidablePred (· ∈ p)] (w' : W) : DecidablePred (· ∈ F.closest D p w') :=
  inferInstanceAs (DecidablePred (· ∈ (F.sim w').minimals (D ∩ p)))

instance [Fintype W] [∀ w, DecidableRel (F.sim w).le] [DecidablePred (· ∈ D)]
    [DecidablePred (· ∈ bel)] [DecidablePred (· ∈ p)] [∀ w, DecidableRel (F.pref w)] :
    Decidable (Want F D bel w p) :=
  inferInstanceAs
    (Decidable (∀ w' ∈ bel, ∀ x ∈ F.closest D p w', ∀ y ∈ F.closest D pᶜ w', F.pref w x y))

end Decidable

variable {F D bel p w}

theorem better_congr {p' q q' : Set W} (hp : D ∩ p = D ∩ p') (hq : D ∩ q = D ∩ q') :
    Better F D bel w p q ↔ Better F D bel w p' q' := by
  simp only [Better, Frame.closest_congr hp, Frame.closest_congr hq]

theorem better_singleton_iff {x y : W} (hx : x ∈ D) (hy : y ∈ D) :
    Better F D bel w {x} {y} ↔ bel.Nonempty → F.pref w x y := by
  simp only [Better, Frame.closest_singleton hx, Frame.closest_singleton hy,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h ⟨w', hw'⟩ ↦ h w' hw', fun h w' hw' ↦ h ⟨w', hw'⟩⟩

theorem want_congr {q : Set W} (h : D ∩ p = D ∩ q) : Want F D bel w p ↔ Want F D bel w q :=
  better_congr h <| Set.ext fun x ↦ by
    have := congrArg (x ∈ ·) h
    simp only [Set.mem_inter_iff, eq_iff_iff] at this
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    tauto

/-- On a domain of comparison that is not contingent on `p`, `p` is trivially wanted. -/
theorem Want.of_not_isContingent (h : ¬ IsContingent D p) : Want F D bel w p :=
  fun _ _ x hx y hy ↦ (h ⟨⟨x, hx.1⟩, y, hy.1⟩).elim

/-- On a domain of comparison that is contingent on `p`, an antisymmetric desirability relation
cannot make both `p` and `¬p` wanted. -/
theorem Want.not_compl [Finite W] [Std.Antisymm (F.pref w)] (hb : bel.Nonempty)
    (hd : IsContingent D p) (hp : Want F D bel w p) : ¬ Want F D bel w pᶜ := by
  intro hnp
  obtain ⟨w', hw'⟩ := hb
  obtain ⟨x, hx⟩ := (F.sim w').minimals_nonempty_of_finite (Set.toFinite _) hd.1
  obtain ⟨y, hy⟩ := (F.sim w').minimals_nonempty_of_finite (Set.toFinite _) hd.2
  have hxy : x = y :=
    antisymm (hp w' hw' x hx y hy) (hnp w' hw' y hy x (by simpa [Frame.closest] using hx))
  exact (Preorder.minimals_subset _ _ hy).2 (hxy ▸ (Preorder.minimals_subset _ _ hx).2)

end Desire.Conditional
