module

public import Linglib.Syntax.Category.Verb.Basic

/-!
# Mam verbs

Most transitive clauses of Mam contain a directional, and omitting it is ungrammatical: *ma ∅
tzaj q-i-n lan* 'we brought the wool thread' loses its grammaticality without *tzaj*. A handful of
transitive verbs cannot combine with a directional: *tzqin* 'know', *aj* 'want', *ach* 'like',
*ky'i* 'not like, not want' and *il* 'see'. Scott suggests that their semantics may contribute
to their inability to take a directional, though *il* 'see' never takes one while *ke'y* 'see,
watch, look at' must. Elkins, Royer, and Scott count *il* as the only transitive verb that cannot
take a directional.

## Main definitions

* `Mam.Verbs.withoutDirectionals`: the transitive verbs that cannot combine with a directional.

## Implementation notes

The entries record the transitive frame and no entailment profile. The forms are those of the
San Juan Atitán variety, where *ke'y* corresponds to *che'y* of Todos Santos.

## References

* [scott-2023]
* [elkins-royer-scott-2026]
-/

@[expose] public section

namespace Mam.Verbs

/-- *tzqin* 'know'. -/
def tzqin : Verb where
  morphs := [.root "tzqin"]
  valency := .ofFrame ArgumentFrame.np [none, none]

/-- *aj* 'want'. -/
def aj : Verb where
  morphs := [.root "aj"]
  valency := .ofFrame ArgumentFrame.np [none, none]

/-- *ach* 'like'. -/
def ach : Verb where
  morphs := [.root "ach"]
  valency := .ofFrame ArgumentFrame.np [none, none]

/-- *ky'i* 'not like, not want'. -/
def ky'i : Verb where
  morphs := [.root "ky'i"]
  valency := .ofFrame ArgumentFrame.np [none, none]

/-- *il* 'see', which never takes a directional, as in *ma w-il=i a=y* 'I saw you'. -/
def il : Verb where
  morphs := [.root "il"]
  valency := .ofFrame ArgumentFrame.np [none, none]

/-- *ke'y* 'see, watch, look at', which must take a directional, by default *ok* 'in', as in
*ma tz'=ok n-ke'y-n=i a=y* 'I saw you'. -/
def ke'y : Verb where
  morphs := [.root "ke'y"]
  valency := .ofFrame ArgumentFrame.np [none, none]

/-- The transitive verbs that cannot combine with a directional ([scott-2023] (132)). -/
def withoutDirectionals : List Verb := [tzqin, aj, ach, ky'i, il]

theorem ke'y_not_mem_withoutDirectionals : ke'y ∉ withoutDirectionals := by decide

end Mam.Verbs
