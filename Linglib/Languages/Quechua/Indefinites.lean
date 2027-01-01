module

public import Linglib.Languages.Quechua.Pronouns
public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Ancash Quechua indefinite pronouns

Ancash Quechua uses its bare interrogatives as indefinites, as *pi* 'who', and derives one series
from them, the non-specific *-pis*-series (*pi-pis*), with *-pis* 'also, even'. The members are
those of Haspelmath's table (A.37). The *-pis*-series is used in all the non-specific functions:
questions, conditionals, both negation functions (direct negation with the discontinuous negator
*mana … -tsu*, A279), comparatives (A277), and free choice (A278). It is thus both a negative
polarity item and a free-choice item, on Lahiri's pattern of an indefinite with 'even'.

## References

* [haspelmath-1997]
* [lahiri-1998]
-/

@[expose] public section

namespace Quechua.Indefinites

/-- The *-pis* marker attaches *-pis* to the interrogative. -/
def pis : InterrogativePronoun → IndefinitePronoun :=
  IndefinitePronoun.ofInterrogative (· ++ [.suff "pis"])

/-- Bare *pi* 'who' used as an indefinite. -/
def pi : IndefinitePronoun := ⟨Pronouns.pi.toProForm⟩

/-- *pi-pis*, the interrogative *pi* with *-pis*. -/
def piPis : IndefinitePronoun := pis Pronouns.pi

/-! ### The series -/

/-- The bare interrogatives used as indefinites. -/
def interrogativeSeries : IndefinitePronoun.Series :=
  .ofMarker "bare interrogative" (⟨·.toProForm⟩) Pronouns.interrogatives

/-- The *-pis*-series. -/
def pisSeries : IndefinitePronoun.Series := .ofMarker "-pis" pis Pronouns.interrogatives

end Quechua.Indefinites
