/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module


/-!
# Categories

The categories that label heads are those of the clausal spine and of the nominal and adpositional
extended projections.

## Main definitions

* `Minimalist.Cat`: the categories.
* `Minimalist.Cat.IsCategorizer`: the categorizers n, v, and a.
* `Minimalist.Cat.lexical`: the lexical category of the extended projection a head belongs to.

## Implementation notes

Grimshaw takes nouns, determiners, and prepositions to share their categorial features, so that a
prepositional phrase is the top of a nominal extended projection. Here `P` is lexical, with an
extended projection of its own above it, made of `Place` and `Path`. The nominalizer `Nmlz` counts
as a head of the clausal spine, since what it heads is a type of clause.

## References

* [chomsky-2013]
* [grimshaw-2000]
* [marantz-2001]
* [pietraszko-2019]
* [arregi-pietraszko-2021]
-/

@[expose] public section

namespace Minimalist

/-- The categories that label heads, those of the clausal spine and of the nominal and
adpositional extended projections. -/
inductive Cat where
  /-- The verb. -/
  | V
  /-- The noun. -/
  | N
  /-- The adjective. -/
  | A
  /-- The adposition. -/
  | P
  /-- The determiner. -/
  | D
  /-- Tense. -/
  | T
  /-- The complementizer. -/
  | C
  /-- Little v, the verbal categorizer or the light verb above the root. -/
  | v
  /-- Little n, the nominal categorizer ([marantz-2001]), also the head that bears gender. -/
  | n
  /-- Little a, the adjectival categorizer ([panagiotidis-2015]). -/
  | a
  /-- The locational head of the adposition ([dendikken-2010]). -/
  | Place
  /-- The directional head of the adposition, above Place ([dendikken-2010], [svenonius-2010]). -/
  | Path
  /-- Number ([ritter-1991]), Borer's counting head, above the dividing head `Q`
  ([borer-2005]). -/
  | Num
  /-- The possessive head, which introduces a possessor inside the noun phrase, below number
  ([myler-2016], [thoms-etal-2026]). -/
  | Poss
  /-- The demonstrative, above number ([cinque-2005]). -/
  | Dem
  /-- Borer's dividing head, the classifier position, below `Num` ([borer-2005]). -/
  | Q
  /-- Voice, which introduces the external argument ([kratzer-1996], [schaefer-2008]). -/
  | Voice
  /-- The applicative head ([pylkkanen-2008], [cuervo-2003]). -/
  | Appl
  /-- The directional auxiliary of the Mayan clause, above Voice
  ([elkins-torrence-brown-2026]). -/
  | Dir
  /-- Focus, in Rizzi's split complementizer system ([rizzi-1997]). -/
  | Foc
  /-- Topic, in Rizzi's split complementizer system ([rizzi-1997]). -/
  | Top
  /-- Finiteness, the lowest head of Rizzi's split complementizer system ([rizzi-1997]). -/
  | Fin
  /-- The speech-act head, which hosts the speaker and the addressee ([speas-tenny-2003]). -/
  | SA
  /-- The say/assertion layer ([major-2021], [krifka-2023], [moulton-2009]), embedding the
  content of a verbal or representational sign. Unlike the root illocutionary layer `SA`, it is
  clause-internal, in the embedded left periphery with Say > Foc > T, and requires no CP
  ([kiss-2023], [egressy-2026]). -/
  | Say
  /-- Force, the clause-typing head at the top of Rizzi's split complementizer system
  ([rizzi-1997]). -/
  | Force
  /-- Negation ([pollock-1989], [zanuttini-1997]). -/
  | Neg
  /-- Modality ([cinque-1999]). -/
  | Mod
  /-- Polarity, Laka's Σ, for affirmation and negation ([laka-1990]). -/
  | Pol
  /-- Outer aspect, inflectional and above Voice ([cinque-1999]). -/
  | Asp
  /-- Inner aspect ([travis-2010]): Aktionsart in the v shell, below Voice. -/
  | InnerAsp
  /-- Evidential mood, inflectional ([cinque-1999]). -/
  | Evid
  /-- Mood ([cinque-1999]): the speech-act, evaluative, and irrealis moods, inflectional. -/
  | Mood
  /-- The nominalizer ([keine-2020]): the Hindi nominalized clause, a clause type distinct from
  CP. -/
  | Nmlz
  /-- The inherent-case shell ([newman-2024]): KP wraps DP for oblique or inherent case. -/
  | K
  /-- The associative linker, above the determiner, which introduces a possessor or a relative
  clause modifying a noun in Bantu ([pietraszko-2019], [arregi-pietraszko-2021]). -/
  | Lnk
  deriving Repr, DecidableEq, Inhabited

/-- The categorizers, little n, v, and a, one of which merges with every root ([marantz-2001]). -/
def Cat.IsCategorizer : Cat → Prop
  | .n | .v | .a => True
  | _ => False

instance : DecidablePred Cat.IsCategorizer := fun c ↦ by
  cases c <;> unfold Cat.IsCategorizer <;> infer_instance

/-- The lexical category at the bottom of the extended projection a head belongs to: the noun for
the nominal heads, the adjective for the adjectival, the adposition for the adpositional, and the
verb for the heads of the clausal spine. -/
def Cat.lexical : Cat → Cat
  | .N | .n | .Num | .Q | .Poss | .Dem | .D | .K | .Lnk => .N
  | .A | .a => .A
  | .P | .Place | .Path => .P
  | _ => .V

end Minimalist
