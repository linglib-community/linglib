module

public import Linglib.Syntax.ArgumentFrame.Basic

/-!
# The English infinitive

The frames of a *to*-infinitive, the complement of verbs such as *try* and *believe* and of
adjectives such as *able*, and of a bare infinitive, the complement of *make* and *let*. An
English infinitive has a subject of its own only when *for* introduces it, so the subject of a
*to*-infinitive without *for* is unpronounced.

## References

* [huddleston-pullum-2002]
* [noonan-2007]
-/

@[expose] public section

namespace English.Verbs

/-- The marker *to* of an infinitive. -/
def infinitivalTo : Clause.Marker where
  morphs := [.free "to"]

/-- The English *to*-infinitive, as after *want*, which requires *to* ([noonan-2007] (15)). Its
subject is unpronounced, since an infinitive has a subject of its own only when *for* introduces
one ([huddleston-pullum-2002] p. 1178). -/
def toInfinitive : ArgumentFrame :=
  ⟨some .nominal,
    [.clausal { coding := {.infinitive}, types := {.declarative}, subject := {.null} }
      (marker := some (some infinitivalTo))]⟩

/-- The English bare infinitive, which *make* and *let* take in place of one with *to*
([noonan-2007] (18), (19)). -/
def bareInfinitive : ArgumentFrame := toInfinitive.bare

theorem bareInfinitive_ne : bareInfinitive ≠ toInfinitive := by decide

end English.Verbs
