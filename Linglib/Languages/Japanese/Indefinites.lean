module

public import Linglib.Languages.Japanese.Pronouns
public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Japanese indefinite pronouns

Japanese builds its indefinite series on the indeterminate pronouns with a particle: *-ka*
(*dare-ka* 'someone'), *-mo* (*dare-mo* 'nobody' with clausemate negation, and without negation the
universal 'everyone') and *-demo* (*dare-demo* 'anyone'). A member of a series is its marker applied
to an indeterminate of `Japanese.Pronouns`, which derives its form and category. The *-mo* series
is the unaccented one of negative contexts, which Shimoyama sets apart from the accented
universal *dare-mo* 'everyone' of `Languages/Japanese/Determiners.lean`. The members are
those of Haspelmath's table, in the Hepburn spelling of the interrogatives where he writes *itu*,
*doo*, and *ikutu*.

## References

* [haspelmath-1997]
* [kratzer-shimoyama-2002]
* [shimoyama-2006]
* [shimoyama-2011]
* [watanabe-2004]
-/

@[expose] public section

namespace Japanese.Indefinites

open Pronouns

/-! ### The markers -/

/-- The *-ka* marker puts *-ka* after the indeterminate. -/
def ka : ProForm → IndefinitePronoun :=
  IndefinitePronoun.ofProForm (· ++ [.suff "ka"])

/-- The *-mo* marker puts *-mo* after the indeterminate. -/
def mo : ProForm → IndefinitePronoun :=
  IndefinitePronoun.ofProForm (· ++ [.suff "mo"])

/-- The *-demo* marker puts *-demo* after the indeterminate. -/
def demo : ProForm → IndefinitePronoun :=
  IndefinitePronoun.ofProForm (· ++ [.suff "demo"])

/-! ### The person row -/

/-- *dare-ka* 'someone'. -/
def dareKa : IndefinitePronoun := ka Pronouns.dare

/-- *dare-mo* 'nobody' under clausemate negation, as in *dare-mo ko-nakat-ta* 'nobody came'. It
requires clausemate sentential negation and is ungrammatical in weakly downward-entailing contexts
like questions and conditionals, which take *dare-ka* or bare indeterminates instead
([shimoyama-2011]). [watanabe-2004] analyzes it as a negative-concord item. On the Hamblin-universal
analysis of *-mo* ([shimoyama-2006], [kratzer-shimoyama-2002]), *dare-mo…nai* is ∀ scoping over
negation. The rival negative-indefinite tradition posits ¬∃, which is equivalent under plain
clausemate negation and is teased apart by the scope diagnostics of [shimoyama-2011]. -/
def dareMo : IndefinitePronoun := mo Pronouns.dare

/-- *dare-demo* 'anyone', a free-choice item, as in *dare-demo dekiru* 'anyone can do it'. Its
*demo* is built on the additive particle *mo* 'even', and it has free-choice and
concessive-conditional uses ([kratzer-shimoyama-2002]). -/
def dareDemo : IndefinitePronoun := demo Pronouns.dare

/-! ### The series -/

/-- The *-ka* series. -/
def kaSeries : IndefinitePronoun.Series :=
  .ofMarker "-ka" ka ({dare, nani, doko, itsu, doo, ikura, ikutsu, dore} : Finset _)

/-- The *-mo* series, which has members only for a person, a thing, a place, and a
determiner. -/
def moSeries : IndefinitePronoun.Series := .ofMarker "-mo" mo ({dare, nani, doko, dore} : Finset _)

/-- The *-demo* series. -/
def demoSeries : IndefinitePronoun.Series :=
  .ofMarker "-demo" demo ({dare, nani, doko, itsu, doo, ikura, ikutsu, dore} : Finset _)

end Japanese.Indefinites
