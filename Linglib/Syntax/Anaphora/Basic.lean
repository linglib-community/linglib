/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# Deep and surface anaphora

Hankamer and Sag divide anaphoric processes into two kinds. A *surface* anaphor is derived by
deletion under identity with a linguistic antecedent, so its site keeps the syntactic structure of
the elided phrase. VP-ellipsis, sluicing, NP-ellipsis, and argument ellipsis are surface anaphora. A
*deep* anaphor is a pro-form with no internal structure, interpreted as a pronoun is. Null
complement anaphora, *pro*, empty nouns, and *do it* are deep.

The classification is of anaphoric processes and not of nominals, and is independent of the binding
classes.

## Main definitions

* `Anaphor.Depth`: the depth of an anaphoric process, deep or surface.
* `Anaphor.Depth.HasInternalStructure`: the site of the anaphor contains syntactic structure, which
  holds of surface anaphora and of no others.

## Implementation notes

The classification is defined by internal structure alone. The other properties that Hankamer and
Sag associated with depth, such as pragmatic control and the missing-antecedent phenomenon, are
tests for that structure. Merchant keeps extraction, agreement, and inverse scope as diagnostics of
ellipsis and sets pragmatic control aside, since an ellipsis can be pragmatically controlled under
limited conditions. Landau adds a test that decides depth where extraction and agreement cannot.

## References

* [hankamer-sag-1976]
* [merchant-2013-diagnosing]
* [landau-2026]
-/

@[expose] public section

namespace Anaphor

/-- The depth of an anaphoric process [hankamer-sag-1976]. A `surface` anaphor is derived by
deletion under identity and keeps the structure of the elided phrase; a `deep` anaphor is a
pro-form without internal structure. -/
inductive Depth where
  | deep
  | surface
  deriving DecidableEq, Repr, Fintype

namespace Depth

/-- The site of an anaphor has internal structure when the anaphor is surface: deletion leaves
the structure of the elided phrase in place, and a deep anaphor has none. -/
def HasInternalStructure (d : Depth) : Prop := d = .surface

instance : DecidablePred HasInternalStructure := fun _ ↦ inferInstanceAs (Decidable (_ = _))

end Depth

end Anaphor
