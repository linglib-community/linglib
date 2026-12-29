module

public import Linglib.Semantics.Polarity.Basic
public import Linglib.Semantics.Presupposition.Trigger

/-!
# The classification of attitude predicates

The lexical entry of a clause-embedding predicate records a semantic classification, from which its
combinatorial properties are derived. A *doxastic* predicate quantifies over epistemic or doxastic
alternatives, Hintikka's knowledge and belief. It is *veridical* if it is factive or its
alternatives are epistemic, as *know* is and *believe* is not. A *preferential* predicate has an
evaluative valence, the polarity of the preference it expresses: *hope* expresses preference for its
complement and is positive, *fear* expresses dispreference and is negative.

## Main definitions

* `Doxastic.Alternatives`: epistemic and doxastic alternatives.
* `Attitude`: the class of a doxastic or a preferential predicate.
* `Attitude.IsVeridical`: veridical predicates.

## Implementation notes

For a factive the factivity alone decides `IsVeridical`, so the alternatives of a factive entry do
not bear on its veridicality. Entries classify them by Hintikka's knowledge: a factive whose meaning
entails that the holder knows its complement, as *know*, *realize*, *discover*, *notice*,
*remember*, *forget*, and *see* do, quantifies over epistemic alternatives.

The binary cut between veridical and non-veridical is the classical default; Giannakidou's three-way
veridical, nonveridical, and antiveridical taxonomy and finer attitude typologies such as Anand and
Hacquard's cut the space differently. Speech-act predicates are outside the classification.

## References

* [karttunen-1971b]
* [anand-hacquard-2013]
* [giannakidou-1998]
* [hintikka-1962]
* [qing-uegaki-2025]
-/

@[expose] public section

/-- The alternatives a doxastic predicate quantifies over ([hintikka-1962]) are the epistemic or the
doxastic alternatives of a holder. The epistemic ones are compatible with what the holder knows, and
the actual world is always among them. The doxastic ones are compatible with what the holder
believes, and the actual world need not be among them. -/
inductive Doxastic.Alternatives
  | epistemic
  | doxastic
  deriving DecidableEq, Repr

/-- An attitude predicate is doxastic, with an accessibility semantics over its alternatives
([hintikka-1962]), or preferential, with an evaluative valence: whether it is evaluatively
positive, expressing preference, or negative, expressing dispreference ([qing-uegaki-2025]). -/
inductive Attitude
  | doxastic (alternatives : Doxastic.Alternatives)
  | preferential (valence : Polarity)
  deriving DecidableEq, Repr

namespace Attitude

/-- The attitude is doxastic and veridical, entailing its complement: a predicate of factivity
class `fac` is, when it is factive or quantifies over epistemic alternatives, as *know* and
*discover* do and *believe* and *think* do not. -/
def IsVeridical (fac : Option Presupposition.Factivity) : Attitude → Prop
  | .doxastic b => fac ≠ none ∨ b = .epistemic
  | .preferential _ => False

instance (fac : Option Presupposition.Factivity) : DecidablePred (IsVeridical fac)
  | .doxastic _ => inferInstanceAs (Decidable (_ ∨ _))
  | .preferential _ => isFalse id

/-- The attitude is preferential. -/
def IsPreferential : Attitude → Prop
  | .doxastic _ => False
  | .preferential _ => True

instance : DecidablePred IsPreferential
  | .doxastic _ => isFalse id
  | .preferential _ => isTrue trivial

/-- The valence of a preferential predicate. -/
def valence : Attitude → Option Polarity
  | .doxastic _ => none
  | .preferential v => some v

end Attitude
