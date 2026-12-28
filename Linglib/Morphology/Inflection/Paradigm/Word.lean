/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Morphology.Word.Agree

/-!
# The tokens of an agreement paradigm

The tokens of an agreement paradigm of forms are the words of its forms, one for each entry, all of
one category. Each bears the agreement features of its cell beside the features that the whole
paradigm shares, such as the tense of a finite verb.

## Main definitions

* `Agreement.Paradigm.words`: the tokens of a paradigm of forms.

## References

* [de-marneffe-zeman-2021]
-/

@[expose] public section

/-- The tokens of a paradigm of forms: each form with the category `cat` and with the features
`f` beside the agreement features of its cell. -/
def Agreement.Paradigm.words (p : Paradigm String) (cat : UD.UPOS) (f : Word.Features) :
    List Word :=
  p.map fun c ↦ { form := c.2, cat, features := f.withAgreement c.1 }

