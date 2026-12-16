module

public import Linglib.Semantics.Degree.Comparative
public import Linglib.Semantics.Degree.Modifier
public import Linglib.Data.Examples.Bylinina2012

/-!
# Bylinina (2012): Functional Standards and the Absolute/Relative Distinction

[bylinina-2012] studies the *for*-phrase of *This hat is expensive for a 3-year old*, which neither
names a class the hat belongs to nor a person whose taste is at issue. It supplies a purpose, such
as buying the hat for the child. The prices the hat has in the worlds where it fits the purpose form
a set, and the hat is expensive for a 3-year old when its price exceeds the greatest of them.

*Too expensive* compares the same prices. On the analysis of von Stechow and others it is a
comparative, true when the degrees the hat reaches in some such world are properly included in the
degrees it reaches. Where the prices have a greatest one, the two constructions hold of the same
objects. The paper keeps them apart by their composition, since only *too* combines with a measure
phrase.

A purpose fixes one standard, and what meets the purpose does not exceed it. The degrees above the
standard have no least one on a dense scale, as for the minimum standard of *wet*, and low degree
modifiers are acceptable: *slightly deep for a 3-year old*. With a comparison class or a judge the
standard stays contextual, and they are not. An infinitival clause can also give the purpose, as in
*a slightly long book to assign*.

## Implementation notes

The formula of the positive form is printed with `≥`, and the text says that the price needs to
exceed the maximum. The standard here is exceeded.

The paper calls a functional standard absolute because it is determinate. In the library an absolute
standard is one that every automorphism of the scale preserves, and a standard set by a purpose is
of the kind `PositiveStandard.excess`, which is not absolute in that sense.

The paper explains the acceptability of low degree modifiers by the determinacy of the standard. The
prediction here is that the standard has no least degree, which agrees on the paper's examples.

## TODO

* The contrast between *$5000 too expensive* and *$5000 expensive for someone like me*, which the
  paper derives from the types of the two constructions.

## References

* [bylinina-2012]
* [kennedy-2007]
-/

@[expose] public section

namespace Bylinina2012

open Set PositiveStandard

/-! ### The standard set by a purpose (§4) -/

section Purpose

variable {W E F D : Type*} {H : Set W} {μ : W → E → D} {R : W → E → F → Prop} {x : E} {y : F}
  [LinearOrder D] {a m : D}

-- the set of (35) holds the degrees up to some degree `x` has in a world that fits the purpose
theorem setOf_eq_lowerClosure :
    {d | ∃ w ∈ H, d ≤ μ w x ∧ R w x y} =
      lowerClosure ((μ · x) '' {w ∈ H | R w x y}) := by
  ext d
  simp only [mem_ofPred_eq, SetLike.mem_coe, mem_lowerClosure, exists_mem_image]
  exact exists_congr fun _ ↦ ⟨fun ⟨hw, hd, hR⟩ ↦ ⟨⟨hw, hR⟩, hd⟩, fun ⟨⟨hw, hR⟩, hd⟩ ↦ ⟨hw, hd, hR⟩⟩

/-- Where the degrees of (35) have a greatest one, *too expensive*, the comparative of (30), and
*expensive for a 3-year old*, the positive form of (35), hold of the same objects. -/
theorem comparative_iff_lt (h : IsGreatest {d | ∃ w ∈ H, d ≤ μ w x ∧ R w x y} m) :
    Polarity.Comparative .positive {d | ∃ w ∈ H, d ≤ μ w x ∧ R w x y} (Iic a) ↔ m < a := by
  have hS : IsGreatest ((μ · x) '' {w ∈ H | R w x y}) m := by
    rw [setOf_eq_lowerClosure] at h
    obtain ⟨⟨s, hs, hms⟩, hm⟩ := h
    exact ⟨(hm (subset_lowerClosure hs)).antisymm hms ▸ hs, fun _ hd ↦ hm (subset_lowerClosure hd)⟩
  rw [setOf_eq_lowerClosure, Polarity.comparative_positive_lowerClosure, hS.strictUpperBounds_eq,
    mem_Ioi]

end Purpose

/-! ### Low degree modifiers (§5–§6) -/

/-- The kind of standard each construction gives a relative adjective. -/
def standard : Examples.Construction → PositiveStandard
  | .comparisonClass | .judge => .contextual
  | .functionalStandard | .attributiveInfinitive => .excess

/-- A low degree modifier is predicted acceptable where the kind of standard is the minimum or an
excess standard. -/
def predicted (c : Examples.Construction) : Judgment.Band :=
  .ofProp (standard c = .minEndpoint ∨ standard c = .excess)

/-- On a dense scale a low degree modifier is predicted acceptable exactly where no standard of the
construction's kind has a least degree. -/
theorem predicted_eq_iff {D : Type*} [LinearOrder D] [DenselyOrdered D] [Nonempty D]
    (c : Examples.Construction) :
    predicted c = .ofProp True ↔
      ∀ U ∈ (standard c).standards D, ¬ ∃ d, IsLeast (U : Set D) d := by
  obtain ⟨x⟩ := ‹Nonempty D›
  rw [forall_not_exists_isLeast_iff
    (by cases c <;> first | exact ⟨_, x, .inl rfl⟩ | exact ⟨_, x, rfl⟩)]
  cases c <;> decide

/-- The judgments on low degree modifiers in (27), (28) and (39) are those the standards predict. -/
theorem judgments_check : Datum.Checks Examples.construction predicted Examples.all 13 := by
  decide +kernel

end Bylinina2012
