module

public import Linglib.Syntax.Category.Verb.ArgumentFrame.Basic

/-!
# The English *to*-infinitive

The frame of a *to*-infinitive, the complement of verbs such as *try* and *believe* and of
adjectives such as *able*. An English infinitive has a subject of its own only when *for*
introduces it, so the subject of a bare *to*-infinitive is unpronounced.

## References

* [huddleston-pullum-2002]
* [noonan-2007]
-/

@[expose] public section

namespace English.Verbs

/-- The English *to*-infinitive. Its subject is unpronounced, since an infinitive has a subject
of its own only when *for* introduces one ([huddleston-pullum-2002] p. 1178). -/
def toInfinitive : ArgumentFrame :=
  ⟨some .nominal,
    [.clausal { coding := {.infinitive}, types := {.declarative}, subject := {.null} }]⟩

/-- The English bare infinitive, which *make* and *let* take in place of one with *to*
([noonan-2007] (18), (19)). A frame does not record the marker *to*, so its position is that of
`toInfinitive`. -/
def bareInfinitive : ArgumentFrame := toInfinitive

end English.Verbs
