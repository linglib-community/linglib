/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Chain

/-!
# The Obligatory Contour Principle

The Obligatory Contour Principle (OCP) bans two identical adjacent autosegments on one tier. Here it
is categorical and bans strict identity, either on the tier itself, after Leben and McCarthy, or on
a projection of it. *Fusion* repairs a violation by merging each run of identical elements into one,
so the tier HHL becomes HL; it is `List.destutter`. On a tier of morphs the OCP is the repeated
morph constraint, which a language obeys by blocking the derivation, by fusion (affix haplology), or
by suppletion, or else tolerates.

The gradient OCP of Frisch, Pierrehumbert, and Broe, which scales with the similarity of the two
consonants, is a different object.

## Main definitions

* `OCP.IsClean`, `OCP.IsCleanOn`: no two identical adjacent elements, on the tier or on a projection
  of it.

## References

* [leben-1973]
* [goldsmith-1976]
* [mccarthy-1986]
* [frisch-pierrehumbert-broe-2004]
* [menn-macwhinney-1984]
-/

@[expose] public section

namespace OCP

variable {α β : Type*}

/-! ### The constraint -/

/-- A tier is **OCP-clean** when no two adjacent elements are identical. This is weaker than
`List.Nodup`, since `[1, 2, 1]` is clean. It is a reducible alias of `List.IsChain (· ≠ ·)`, so
that API applies. -/
abbrev IsClean (xs : List α) : Prop :=
  List.IsChain (· ≠ ·) xs

@[simp] theorem isClean_nil : IsClean ([] : List α) := List.isChain_nil

@[simp] theorem isClean_singleton (x : α) : IsClean [x] := List.isChain_singleton x

/-- The OCP on the tier projected from `xs` by keeping the `p`-elements and reading them
through `proj`. Flat `IsClean` is the case `p = ⊤`, `proj = id`. -/
def IsCleanOn (p : α → Prop) [DecidablePred p] (proj : α → β) (xs : List α) : Prop :=
  IsClean ((xs.filter (fun a ↦ decide (p a))).map proj)

instance decidableIsCleanOn [DecidableEq β] (p : α → Prop)
    [DecidablePred p] (proj : α → β) : DecidablePred (IsCleanOn p proj) :=
  fun _ ↦ inferInstanceAs (Decidable (IsClean _))

end OCP
