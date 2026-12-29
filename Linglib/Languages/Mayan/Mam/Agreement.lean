module

public import Linglib.Languages.Mayan.Agreement

/-!
# Mam agreement

Mam person markers fall into two sets. Set A, the prefixes *n-* (*w-* before a vowel), *t-*, *q-*,
and *ky-*, marks the transitive subject and, on a noun, the possessor. Set B marks the
intransitive subject; it is a word before a consonant, *chin*, zero, *qo*, and *chi*, and a
proclitic before a vowel, *chn=*, *tz'=*, *qw=*, and *chj=*. Both sets distinguish the first person
from the second and third, which share every form, and the singular from the plural. The verbal
complex runs negation, aspect, Set B, a directional, Set A, the root, and its suffixes, as in
*nti' ma tz'=ok ky-ke'y-an qa xjal jun ja* 'the people did not see a house', so Set B precedes
the stem and Mam is a high-absolutive language. Scott's grammar of the San Juan Atitán variety
is the source.

## Main definitions

* `Mam.template`: the verbal complex before the stem.
* `Mam.setAExponent`, `Mam.setBExponent`: the Set A and Set B paradigms.

## Main statements

* `Mam.absPosition_template`: Mam is a high-absolutive language.
* `Mam.setAExponent_realize_second`, `Mam.setBExponent_realize_second`: the second person takes
  the form of the third.

## Implementation notes

The paradigms have one first person plural cell. Scott distinguishes the inclusive from the
exclusive, which share their Set A and Set B forms and differ in the enclitic pronoun *=i* of the
exclusive. Before a vowel the second and third person singular Set B is *tz'=* in general, *tz=*
with a few irregular verbs and *k'=* in the potential aspect, and it is zero after the imperfective
aspect; the paradigm holds the general form. Scott prints the first person singular Set B before a
consonant as *chi(n)* in her grammar sketch and as *chin* in her analysis of the paradigm, and the
paradigm holds *chin*. A transitive verb usually carries the default third person singular Set B,
the features of its object realized by a pronoun after the subject, and the agreeing Set B of the
paradigm is acceptable for objects too. Unlike the other Mayan languages, Mam has no overt status
suffix, and the suffixes after the root carry voice and the transitivity of the stem; the template
records the position classes from the aspect marker to Set A and leaves out negation.

## References

* [scott-2023]
-/

@[expose] public section

namespace Mam

open Mayan (ExponentTable)

/-! ### The verbal complex -/

/-- The position classes of the verbal complex from the aspect marker to the stem are the aspect
marker, Set B, the directional, and Set A ([scott-2023] Table 2.23). Mam has no status suffix
([scott-2023] p. 113). -/
def template : Morphotactics.Template Mayan.VerbSlot :=
  { prefixSlots := [.aspect, .setB, .directional, .setA], suffixSlots := [] }

theorem absPosition_template : Mayan.absPosition template = .high := rfl

/-! ### Set A -/

/-- The Set A prefixes, with *w-* for the first person singular before a vowel
([scott-2023] Tables 2.8, 4.5). -/
def setAExponent : Mayan.StemInitial → ExponentTable
  | .consonant =>
    [(.personNumber .first .singular, [.pref "n"]), (.personNumber .second .singular, [.pref "t"]),
     (.personNumber .third .singular, [.pref "t"]), (.personNumber .first .plural, [.pref "q"]),
     (.personNumber .second .plural, [.pref "ky"]), (.personNumber .third .plural, [.pref "ky"])]
  | .vowel =>
    [(.personNumber .first .singular, [.pref "w"]), (.personNumber .second .singular, [.pref "t"]),
     (.personNumber .third .singular, [.pref "t"]), (.personNumber .first .plural, [.pref "q"]),
     (.personNumber .second .plural, [.pref "ky"]), (.personNumber .third .plural, [.pref "ky"])]

/-! ### Set B -/

/-- The Set B markers, words before a consonant with a zero third person singular, and proclitics
before a vowel ([scott-2023] Tables 2.10, 2.11). -/
def setBExponent : Mayan.StemInitial → ExponentTable
  | .consonant =>
    [(.personNumber .first .singular, [.free "chin"]), (.personNumber .second .singular, []),
     (.personNumber .third .singular, []), (.personNumber .first .plural, [.free "qo"]),
     (.personNumber .second .plural, [.free "chi"]), (.personNumber .third .plural, [.free "chi"])]
  | .vowel =>
    [(.personNumber .first .singular, [.procl "chn"]),
     (.personNumber .second .singular, [.procl "tz'"]),
     (.personNumber .third .singular, [.procl "tz'"]),
     (.personNumber .first .plural, [.procl "qw"]),
     (.personNumber .second .plural, [.procl "chj"]),
     (.personNumber .third .plural, [.procl "chj"])]

theorem isThirdSgZero_setBExponent_consonant : (setBExponent .consonant).IsThirdSgZero := by
  decide

theorem not_isThirdSgZero_setBExponent_vowel : ¬ (setBExponent .vowel).IsThirdSgZero := by
  decide

/-! ### The first person against the rest -/

/-- Set A distinguishes the first person from the rest: the second person takes the form of the
third in either number, Scott's single vocabulary item for the second and third persons
([scott-2023] Table 4.7). -/
theorem setAExponent_realize_second (s : Mayan.StemInitial) (n : Number) :
    (setAExponent s).realize (.personNumber .second n) =
      (setAExponent s).realize (.personNumber .third n) := by
  cases s <;> cases n <;> decide

/-- Set B distinguishes the first person from the rest as Set A does ([scott-2023] Table 4.6). -/
theorem setBExponent_realize_second (s : Mayan.StemInitial) (n : Number) :
    (setBExponent s).realize (.personNumber .second n) =
      (setBExponent s).realize (.personNumber .third n) := by
  cases s <;> cases n <;> decide

/-- The first person forms are not those of the rest: Set A *n-* is not *t-*. -/
theorem setAExponent_realize_first_ne :
    (setAExponent .consonant).realize (.personNumber .first .singular) ≠
      (setAExponent .consonant).realize (.personNumber .third .singular) := by
  decide

end Mam
