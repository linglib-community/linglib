/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/

module

/-!
# Tangale tense–aspect morphology

Tangale (Kaltungo dialect) has six tense–aspect categories, in Kidda's summary diagram. The
perfective and imperative are verb-final suffixes. The four imperfective non-imperatives share the
suffix *-é* and are distinguished by a preposed particle (*wa* future, *né* continuous), the subject
clitic *-n* (habitual), or nothing (subjunctive). Suffix alternants are conditioned by voicing of
the preceding segment and tense–lax vowel harmony (§1.19–1.20).

In Kidda's examples the subject's final vowel elides before the verb in the perfective and not where
*wa*, *né*, or *-n* intervenes, the morphological ground for the focus-marking asymmetry between
perfective and progressive clauses that Hartmann and Zimmermann describe.

## References

* [kidda-1985]
* [hartmann-zimmermann-2004]
* [jungraithmayr-1991]
-/

@[expose] public section

namespace Tangale

/-- The six tense–aspect categories ([kidda-1985] §1.20). -/
inductive TAM where
  | perfective | imperative | future | continuous | habitual | subjunctive
  deriving DecidableEq, Repr

/-- The distinctive marker accompanying an aspect beyond the verb-final
suffix ([kidda-1985] §1.20). -/
inductive Marker where
  | none
  | preposed (form : String)
  | subjectClitic (form : String)
  deriving DecidableEq, Repr

/-- One row of [kidda-1985]'s tense–aspect paradigm: the verb-final suffix alternants, the
distinctive marker, and whether the preceding subject's final vowel elides where an example shows
it, (23) and (24a–c). -/
structure TAMEntry where
  tam : TAM
  suffixAlternants : List String
  marker : Marker
  subjectVE : Option Bool
  deriving DecidableEq, Repr

/-- Perfective, singular-object suffix set (voicing × harmony
alternants). -/
def perfectiveSg : TAMEntry :=
  ⟨.perfective, ["kó", "kọ́", "gó", "gọ́"], .none, some true⟩

/-- The perfective suffixes with a plural object, the variant of the singular ones that raises *o*
to *u*. -/
def perfectivePl : TAMEntry :=
  ⟨.perfective, ["kú", "kụ́", "gú", "gụ́"], .none, some true⟩

/-- Perfective for action performed at a location different from the
speaker's. -/
def perfectiveDistal : TAMEntry := ⟨.perfective, ["ná"], .none, none⟩

/-- Imperfective imperative, which has no overt subject. -/
def imperative : TAMEntry := ⟨.imperative, ["u", "ụ"], .none, none⟩

/-- Future: *-é* plus preposed *wa*. -/
def future : TAMEntry := ⟨.future, ["é", "ẹ́"], .preposed "wa", some false⟩

/-- The continuous, *-é* with preposed *né*, is the progressive of the focus examples of
[hartmann-zimmermann-2004]. -/
def continuous : TAMEntry := ⟨.continuous, ["é", "ẹ́"], .preposed "né", some false⟩

/-- Habitual: *-é* plus *-n* cliticized to the subject. -/
def habitual : TAMEntry := ⟨.habitual, ["é", "ẹ́"], .subjectClitic "n", some false⟩

/-- Subjunctive: *-é* with no distinctive marker. Its example (24d) has no overt subject of its
own, the elided *Lak* standing before the matrix verb. -/
def subjunctive : TAMEntry := ⟨.subjunctive, ["é", "ẹ́"], .none, none⟩

/-- The full tense–aspect paradigm. -/
def tamEntries : List TAMEntry :=
  [perfectiveSg, perfectivePl, perfectiveDistal, imperative,
   future, continuous, habitual, subjunctive]

theorem imperfectives_share_suffix :
    ∀ e ∈ tamEntries,
      (e.tam = .future ∨ e.tam = .continuous ∨ e.tam = .habitual ∨
       e.tam = .subjunctive) →
      e.suffixAlternants = ["é", "ẹ́"] := by decide

/-- Where an example shows it, the subject's final vowel elides exactly when no marker
intervenes: it elides in the perfective (23) and not before *wa*, *né*, or *-n* (24a–c), p. 37. -/
theorem subjectVE_iff_no_marker :
    ∀ e ∈ tamEntries, ∀ b ∈ e.subjectVE, b = true ↔ e.marker = .none := by decide

end Tangale
