module

public import Linglib.Syntax.Agreement.Target
public import Linglib.Languages.HindiUrdu.Case
public import Linglib.Languages.HindiUrdu.Gender

/-!
# Hindi-Urdu agreement targets

This file defines the declined adjective and the genitive postposition *kaa* as agreement targets,
by their ending in each cell, and derives what they inflect for.

An adjective such as *acchaa* 'good' agrees with the noun it modifies in gender, number and case,
its vocative being its oblique (Spencer (2)–(3)). *Kaa* is the one simple postposition that
agrees: it takes the gender, number and case of the possessed noun, and with it a possessor has
the agreement of an adjective (Spencer; Mohanan p. 63). The two have the same endings, *-aa* in
the masculine singular direct, *-e* elsewhere in the masculine and *-ii* in the feminine.

## Main definitions

* `HindiUrdu.Agreement.declined`: the declined modifier on a stem.
* `HindiUrdu.Agreement.adjective`, `HindiUrdu.Agreement.genitive`: the two targets.

## Main results

* `HindiUrdu.Agreement.genitive_form_direct`: `HindiUrdu.Adpositions.kaa` is the genitive in the
  masculine singular direct.

## Implementation notes

Both are attributive. The sources describe modifiers, and the predicate agrees only with a
noun phrase in the direct case, which leaves it no case to show.

## References

* [mohanan-1994]
* [spencer-2005]
-/

@[expose] public section

namespace HindiUrdu.Agreement

open _root_.Agreement Function

/-! ### Cells -/

/-- Hindi-Urdu distinguishes the singular and the plural. -/
def numberSystem : Finset Number := {.singular, .plural}

/-- The values Hindi-Urdu distinguishes in each dimension are the three persons, the singular and
the plural, the two genders and the three inflected cases, and it distinguishes no
definiteness. -/
abbrev Value : Dimension → Type
  | .person => Person
  | .number => numberSystem
  | .gender => Gender.Value
  | .case => HindiUrdu.Case
  | .definiteness => Unit

/-- A cell of a Hindi-Urdu paradigm, a value in each dimension. -/
abbrev Cell := (d : Dimension) → Value d

instance : ∀ d, Fintype (Value d) := by
  intro d; cases d <;> dsimp only [Value] <;> infer_instance

instance : ∀ d, DecidableEq (Value d) := by
  intro d; cases d <;> dsimp only [Value] <;> infer_instance

/-! ### The declined modifiers -/

/-- The ending of a declined modifier by gender, number and case ([spencer-2005] (2)). -/
def ending (g : Gender.Value) (n : numberSystem) (c : HindiUrdu.Case) : String :=
  match g with
  | .feminine => "ii"
  | .masculine =>
    Number.elim numberSystem (n := n) (match c with | .direct => "aa" | _ => "e") "e"

/-- The declined modifier on `stem`, which inflects for gender, number and case. -/
def declined (stem : String) : Target Value String where
  positions := {.attributive}
  form x := stem ++ ending (x .gender) (x .number) (x .case)
  inflection := {.gender, .number, .case}
  mem_inflection := by
    simp only [ne_eq, String.append_right_inj]
    decide

/-- The declined adjective *acchaa* 'good'. -/
def adjective : Target Value String := declined "acch"

/-- The genitive postposition *kaa*, *ke*, *kii* ([mohanan-1994] p. 63). -/
def genitive : Target Value String := declined "k"

/-- The entry `HindiUrdu.Adpositions.kaa` is the genitive in the masculine singular direct. -/
theorem genitive_form_direct : ∀ x : Cell, x .gender = .masculine →
    (x .number : Number) = .singular → x .case = .direct →
      Adpositions.kaa.morphs = [.encl (genitive.form x)] := by
  decide

end HindiUrdu.Agreement
