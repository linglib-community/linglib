module

public import Linglib.Semantics.Degree.PositiveStandard.Excess

/-!
# Degree modifiers

The positive form of a gradable predicate holds of what measures to a degree in its standard, an
upper set `U` of the scale. A *degree modifier* such as *completely*, *slightly* or *very* restricts
the positive form to some of the degrees in `U`.

*Completely full* holds of what measures to the greatest degree in the standard. A standard that has
some degree in it has a greatest degree exactly when the scale has one, so whether there is one
depends on the scale and not on which standard the predicate takes. *Completely open* and
*completely closed* are both acceptable, though *open* takes the minimum standard and *closed* the
maximum.

*Slightly wet* holds of what exceeds the standard by a small amount. It has been proposed that
*slightly* combines only with a predicate that places an object above a threshold and not at it.
Every degree in the standard of such a predicate is above another one in it, so the standard has no
least degree. On a dense scale this is so of the minimum standard and of the standards of the
comparative and of *too*. It is not so of the maximum standard, nor of the necessity standard of
*decent*, each of which has its threshold as its least degree.

Examples [solt-2012]: (1a); (13)

The standard of *tall* can be any threshold, and no degree exceeds every threshold of a scale. On
one account this is why *slightly tall* is odd. A purpose determines the threshold, and *slightly
deep for a three-year-old*, said of a pool, is acceptable.

Examples [solt-2012]: (2a)

Examples [bylinina-2012]: (28a)

## Main results

* `UpperSet.exists_isGreatest_iff`: a nonempty standard has a greatest degree exactly when the
  scale has.
* `PositiveStandard.forall_not_exists_isLeast_iff`: the kinds of standard that have no least degree
  on a dense scale are the minimum and the excess standard.
* `PositiveStandard.exists_forall_exists_lt_iff`: some degree exceeds every standard of a kind only
  for the minimum standard.

## Implementation notes

A degree exceeds a standard when it is above some degree in the standard. That a modifier is odd
with some standards is a hypothesis about judgments, which each study states for the modifiers it
treats. Kennedy relates *slightly* to a minimum of the scale. How small an amount *slightly* allows
takes a distance between degrees and is not stated here.

## References

* [beltrama-2025]
* [bylinina-2012]
* [kennedy-2007]
* [sassoon-2012]
* [solt-2012]
-/

@[expose] public section

variable {D : Type*} [LinearOrder D]

/-! ### The greatest degree in a standard -/

/-- A standard with some degree in it has a greatest degree exactly when the scale has one. -/
theorem UpperSet.exists_isGreatest_iff {U : UpperSet D} (hU : (U : Set D).Nonempty) :
    (∃ d, IsGreatest (U : Set D) d) ↔ ∃ m : D, IsTop m := by
  refine ⟨fun ⟨m, hm, hmax⟩ ↦ ⟨m, fun d ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · exact (le_total d m).elim id fun h ↦ hmax (U.upper h hm)
  · obtain ⟨d, hd⟩ := hU
    exact ⟨m, U.upper (hm d) hd, fun _ _ ↦ hm _⟩

/-! ### The degrees that exceed a standard -/

namespace PositiveStandard

variable {s : PositiveStandard}

/-- On a dense scale that has a standard of a kind, every standard of the kind lacks a least degree
exactly when the kind is the minimum or the excess standard. -/
theorem forall_not_exists_isLeast_iff [DenselyOrdered D] (hs : (s.standards D).Nonempty) :
    (∀ U ∈ s.standards D, ¬ ∃ d, IsLeast (U : Set D) d) ↔ s = .minEndpoint ∨ s = .excess := by
  have key (m : D) : ¬ ∃ d, IsLeast (Set.Ioi m) d := fun ⟨d, hd, hl⟩ ↦
    let ⟨e, hme, hed⟩ := exists_between (Set.mem_Ioi.1 hd); (hl hme).not_gt hed
  obtain ⟨U, hU⟩ := hs
  cases s
  case minEndpoint =>
    refine iff_of_true ?_ (.inl rfl)
    rintro _ ⟨m, -, rfl⟩
    exact key m
  case excess =>
    refine iff_of_true ?_ (.inr rfl)
    rintro _ ⟨m, rfl⟩
    exact key m
  case maxEndpoint =>
    obtain ⟨m, hm, rfl⟩ := hU
    exact iff_of_false (fun h ↦ h _ ⟨m, hm, rfl⟩ ⟨m, isLeast_Ici⟩) (by simp)
  case necessity =>
    obtain ⟨m, rfl⟩ := hU
    exact iff_of_false (fun h ↦ h _ ⟨m, rfl⟩ ⟨m, isLeast_Ici⟩) (by simp)
  all_goals
    obtain ⟨m, -⟩ := hU
    exact iff_of_false (fun h ↦ h _ ⟨m, .inr rfl⟩ ⟨m, isLeast_Ici⟩) (by simp)

/-- On a scale that has a standard of a kind, some degree exceeds every standard of the kind exactly
when the kind is the minimum and the scale has at least two degrees above its least one. -/
theorem exists_forall_exists_lt_iff (hs : (s.standards D).Nonempty) :
    (∃ d, ∀ U ∈ s.standards D, ∃ e ∈ U, e < d) ↔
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
  case excess =>
    refine iff_of_false (fun ⟨d, h⟩ ↦ ?_) (by simp)
    obtain ⟨e, he, hd⟩ := h _ ⟨d, rfl⟩
    exact lt_asymm he hd
  case necessity =>
    refine iff_of_false (fun ⟨d, h⟩ ↦ ?_) (by simp)
    obtain ⟨e, he, hd⟩ := h _ ⟨d, rfl⟩
    exact lt_irrefl d (lt_of_le_of_lt he hd)
  all_goals
    refine iff_of_false (fun ⟨d, h⟩ ↦ ?_) (by simp)
    obtain ⟨e, he, hd⟩ := h _ ⟨d, .inr rfl⟩
    exact lt_irrefl d (lt_of_le_of_lt he hd)

end PositiveStandard
