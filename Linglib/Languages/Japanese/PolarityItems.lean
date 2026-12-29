module

public import Linglib.Semantics.Polarity.Item
public import Linglib.Languages.Japanese.Indefinites

/-!
# Japanese polarity items

Two Japanese indefinites are polarity items (Kratzer and Shimoyama). *Dare-mo* with clausemate
negation is a negative-concord item, and *dare-demo* is a free-choice item.

## References

* [haspelmath-1997]
* [kratzer-shimoyama-2002]
* [shimoyama-2006]
* [shimoyama-2011]
* [watanabe-2004]
-/

@[expose] public section

namespace Japanese.PolarityItems

open PolarityItem

/-! ### NPI -/

/-- *dare-mo* with clausemate negation is an n-word, as in *dare-mo ko-nakat-ta* 'nobody came'. It
requires clausemate sentential negation and is ungrammatical in weakly downward-entailing contexts
like questions and conditionals, which take *dare-ka* or bare indeterminates instead
([shimoyama-2011]). [watanabe-2004] analyzes it as a negative-concord item. On the Hamblin-universal
analysis of *-mo* ([shimoyama-2006], [kratzer-shimoyama-2002]), *dare-mo…nai* is ∀ scoping over
negation. The rival negative-indefinite tradition posits ¬∃, which is equivalent under plain
clausemate negation and is teased apart by the scope diagnostics of [shimoyama-2011]. The
affirmative *dare-mo* 'everyone' is the same formation of a *wh*-word and *mo* without negation. -/
def dareMo : PolarityItem :=
  { form := Indefinites.dareMo.form }

/-! ### FCI -/

/-- *dare-demo* is a free choice item, as in *dare-demo dekiru* 'anyone can do it'. It is formed
from a *wh*-word and *demo*, built on the additive particle *mo* 'even', and has free choice and
concessive-conditional uses ([kratzer-shimoyama-2002]). -/
def dareDemo : PolarityItem :=
  { form := Indefinites.dareDemo.form }

end Japanese.PolarityItems
