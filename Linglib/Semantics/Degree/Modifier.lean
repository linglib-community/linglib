module

public import Mathlib.Order.UpperLower.Principal
public import Linglib.Semantics.Degree.PositiveStandard.Basic

/-!
# Degree modifiers

The positive form of a gradable predicate holds of what measures to a degree in its standard, an
upper set `U` of the scale. A *degree modifier* such as *completely*, *slightly* or *very* restricts
the positive form to some of the degrees in `U`. On several accounts a modifier is odd with a
predicate when it leaves no degree.

*Completely full* holds of what measures to the greatest degree in the standard. A standard that has
some degree in it has a greatest degree exactly when the scale has one, so whether *completely* is
acceptable depends on the scale and not on which standard the predicate takes. *Completely open* and
*completely closed* are both acceptable, though *open* takes the minimum standard and *closed* the
maximum.

*Slightly wet* holds of what exceeds the standard by a small amount. The degrees that **exceed** a
standard `U` are those above some degree in `U`, whether or not the threshold of `U` belongs to it,
and there is one exactly when `U` has at least two. Nothing exceeds a maximum standard, whose
one degree is the greatest. How small an amount *slightly* allows takes a distance between degrees
and is not stated here.

Examples [solt-2012]: (1a); (13)

A context need not determine one standard. Of the standards a predicate may take in a context, a
degree exceeds every one only if the predicate takes the minimum standard, since no degree exceeds
every threshold of a scale. This is one account of why *slightly tall* is odd.

Examples [solt-2012]: (2a)

## Main definitions

* `UpperSet.exceeding`: the degrees that exceed a standard.

## Main results

* `UpperSet.exists_isGreatest_iff`: a nonempty standard has a greatest degree exactly when the
  scale has.
* `UpperSet.nonempty_exceeding_iff`: some degree exceeds a standard exactly when the standard has
  at least two.
* `PositiveStandard.exists_forall_mem_exceeding_iff`: some degree exceeds every standard of a kind
  only for the minimum standard.

## Implementation notes

That a modifier is odd where it leaves no degree is a hypothesis about judgments, which each study
states for the modifiers it treats. Kennedy relates *slightly* to a minimum of the scale, and Solt
and Sassoon relate it to the standard.

A standard set by a purpose, on which *slightly tall* has the sense of *slightly too tall*, is not
among the kinds of standard.

## References

* [kennedy-2007]
* [rotstein-winter-2004]
* [sassoon-2012]
* [solt-2012]
-/

@[expose] public section

namespace UpperSet

variable {D : Type*}

/-! ### The greatest degree in a standard -/

section LinearOrder
variable [LinearOrder D] {U : UpperSet D}

/-- A standard with some degree in it has a greatest degree exactly when the scale has one. -/
theorem exists_isGreatest_iff (hU : (U : Set D).Nonempty) :
    (∃ d, IsGreatest (U : Set D) d) ↔ ∃ m : D, IsTop m := by
  refine ⟨fun ⟨m, hm, hmax⟩ ↦ ⟨m, fun d ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · exact (le_total d m).elim id fun h ↦ hmax (U.upper h hm)
  · obtain ⟨d, hd⟩ := hU
    exact ⟨m, U.upper (hm d) hd, fun _ _ ↦ hm _⟩

end LinearOrder

/-! ### The degrees that exceed a standard -/

section Preorder
variable [Preorder D] {U V : UpperSet D} {d a : D}

/-- The degrees that **exceed** a standard are those above some degree in it. -/
def exceeding (U : UpperSet D) : UpperSet D where
  carrier := {d | ∃ e ∈ U, e < d}
  upper' := fun _ _ h ⟨e, he, hd⟩ ↦ ⟨e, he, hd.trans_le h⟩

@[simp] theorem mem_exceeding : d ∈ U.exceeding ↔ ∃ e ∈ U, e < d := Iff.rfl

theorem le_exceeding (U : UpperSet D) : U ≤ U.exceeding :=
  fun _ ⟨_, he, hd⟩ ↦ U.upper hd.le he

theorem exceeding_mono : Monotone (exceeding : UpperSet D → UpperSet D) :=
  fun _ _ h _ ⟨e, he, hd⟩ ↦ ⟨e, h he, hd⟩

/-- What exceeds the degrees from `a` on are the degrees above `a`. -/
@[simp] theorem exceeding_Ici (a : D) : (Ici a).exceeding = Ioi a :=
  SetLike.ext fun _ ↦ mem_exceeding.trans
    ⟨fun ⟨_, he, hd⟩ ↦ lt_of_le_of_lt he hd, fun h ↦ ⟨a, le_rfl, h⟩⟩

/-- On a dense scale every degree above `a` exceeds some other. -/
@[simp] theorem exceeding_Ioi [DenselyOrdered D] (a : D) : (Ioi a).exceeding = Ioi a :=
  SetLike.ext fun _ ↦ mem_exceeding.trans
    ⟨fun ⟨_, he, hd⟩ ↦ lt_trans he hd, fun h ↦ exists_between h⟩

end Preorder

/-- Some degree exceeds a standard exactly when the standard has at least two. -/
theorem nonempty_exceeding_iff [LinearOrder D] {U : UpperSet D} :
    (U.exceeding : Set D).Nonempty ↔ (U : Set D).Nontrivial := by
  rw [Set.nontrivial_iff_exists_lt]
  exact ⟨fun ⟨d, e, he, h⟩ ↦ ⟨e, he, d, U.upper h.le he, h⟩, fun ⟨e, he, d, _, h⟩ ↦ ⟨d, e, he, h⟩⟩

end UpperSet

/-! ### Exceeding every standard of a kind -/

namespace PositiveStandard

/-- On a scale that has a standard of a kind, some degree exceeds every standard of the kind exactly
when the kind is the minimum and the scale has at least two degrees above its least one. -/
theorem exists_forall_mem_exceeding_iff {D : Type*} [LinearOrder D] {s : PositiveStandard}
    (hs : (s.standards D).Nonempty) :
    (∃ d, ∀ U ∈ s.standards D, d ∈ U.exceeding) ↔
      s = .minEndpoint ∧ ∃ a b : D, ¬ IsBot a ∧ a < b := by
  cases s
  case minEndpoint =>
    obtain ⟨_, m, hm, rfl⟩ := hs
    have key {a : D} : m < a ↔ ¬ IsBot a :=
      ⟨fun h h' ↦ (h' m).not_gt h, fun h ↦ (hm a).lt_of_ne fun e ↦ h (e ▸ hm)⟩
    refine ⟨fun ⟨d, h⟩ ↦ ?_, fun ⟨_, a, b, ha, hab⟩ ↦ ⟨b, ?_⟩⟩
    · obtain ⟨a, ha, had⟩ := h _ ⟨m, hm, rfl⟩
      exact ⟨rfl, a, d, key.1 ha, had⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact ⟨a, (hn m).trans_lt (key.2 ha), hab⟩
  case maxEndpoint =>
    obtain ⟨_, m, hm, rfl⟩ := hs
    refine iff_of_false (fun ⟨d, h⟩ ↦ ?_) (by simp)
    obtain ⟨e, he, hd⟩ := h _ ⟨m, hm, rfl⟩
    exact (hm d).not_gt (lt_of_le_of_lt he hd)
  all_goals
    refine iff_of_false (fun ⟨d, h⟩ ↦ ?_) (by simp)
    obtain ⟨e, he, hd⟩ := h _ ⟨d, .inr rfl⟩
    exact lt_irrefl d (lt_of_le_of_lt he hd)

end PositiveStandard
