module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Haspelmath1997` — typed example data

Auto-generated from `Linglib/Data/Examples/Haspelmath1997.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Haspelmath1997.Examples`.
-/

@[expose] public section

namespace Haspelmath1997.Examples

def en_102a : Datum :=
  { id := "haspelmath1997_en_102a"
    source := ⟨"warfel-1972", "pp. 43–4"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is looking for some book on reserve."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.4"), ("function", "specificUnknown"), ("item", "some (determiner)"), ("method", "description")] }

def en_102a_known : Datum :=
  { id := "haspelmath1997_en_102a_known"
    source := ⟨"warfel-1972", "pp. 43–4"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is looking for some book on reserve and I know which one."
    judgment := .ungrammatical
    paperFeatures := [("section", "3.2.4"), ("function", "specificKnown"), ("item", "some (determiner)"), ("method", "description")] }

def en_151a : Datum :=
  { id := "haspelmath1997_en_151a"
    source := ⟨"lakoff-1969", "pp. 609–11"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Do you think those men want to do some work?"
    context := "Because my road needs to be repaired."
    judgment := .acceptable
    paperFeatures := [("section", "4.7.4"), ("function", "question"), ("series", "some-"), ("method", "description")] }

def en_151b : Datum :=
  { id := "haspelmath1997_en_151b"
    source := ⟨"lakoff-1969", "pp. 609–11"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Do you think those men want to do any work?"
    context := "Because they have been standing around all morning telling dirty jokes."
    judgment := .acceptable
    paperFeatures := [("section", "4.7.4"), ("function", "question"), ("series", "any-"), ("method", "description")] }

def en_154a : Datum :=
  { id := "haspelmath1997_en_154a"
    source := ⟨"lakoff-1969", "p. 611"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I promise you that, if you eat some spinach, I'll give you ten dollars."
    context := "A promise: the speaker hopes the hearer will fulfil the condition."
    judgment := .acceptable
    paperFeatures := [("section", "4.7.4"), ("function", "conditional"), ("series", "some-"), ("method", "description")] }

def en_154a_any : Datum :=
  { id := "haspelmath1997_en_154a_any"
    source := ⟨"lakoff-1969", "p. 611"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I promise you that, if you eat any spinach, I'll give you ten dollars."
    context := "A promise: the speaker hopes the hearer will fulfil the condition."
    judgment := .ungrammatical
    paperFeatures := [("section", "4.7.4"), ("function", "conditional"), ("series", "any-"), ("method", "description")] }

def en_154b : Datum :=
  { id := "haspelmath1997_en_154b"
    source := ⟨"lakoff-1969", "p. 611"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I warn you that, if you eat any candy, I'll whip you."
    context := "A warning: the speaker hopes the hearer will not fulfil the condition."
    judgment := .acceptable
    paperFeatures := [("section", "4.7.4"), ("function", "conditional"), ("series", "any-"), ("method", "description")] }

def en_154b_some : Datum :=
  { id := "haspelmath1997_en_154b_some"
    source := ⟨"lakoff-1969", "p. 611"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I warn you that, if you eat some candy, I'll whip you."
    context := "A warning: the speaker hopes the hearer will not fulfil the condition."
    judgment := .ungrammatical
    paperFeatures := [("section", "4.7.4"), ("function", "conditional"), ("series", "some-"), ("method", "description")] }

def en_44b : Datum :=
  { id := "haspelmath1997_en_44b"
    source := ⟨"haspelmath-1997", "(44b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Have you heard anything new about the ozone hole?"
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "question"), ("series", "any-")] }

def en_45b : Datum :=
  { id := "haspelmath1997_en_45b"
    source := ⟨"haspelmath-1997", "(45b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "If you tell anybody, we'll punish you."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "conditional"), ("series", "any-")] }

def en_49b : Datum :=
  { id := "haspelmath1997_en_49b"
    source := ⟨"haspelmath-1997", "(49b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "We doubt that Juan applied anywhere."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "indirectNeg"), ("series", "any-")] }

def en_50b : Datum :=
  { id := "haspelmath1997_en_50b"
    source := ⟨"haspelmath-1997", "(50b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Hannu is getting by without doing anything."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "indirectNeg"), ("series", "any-")] }

def en_51b : Datum :=
  { id := "haspelmath1997_en_51b"
    source := ⟨"haspelmath-1997", "(51b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "The boy can run faster than anyone in his class."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "comparative"), ("series", "any-")] }

def en_52 : Datum :=
  { id := "haspelmath1997_en_52"
    source := ⟨"haspelmath-1997", "(52)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "The boy runs as fast as anyone in his class."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "comparative"), ("series", "any-")] }

def en_43b : Datum :=
  { id := "haspelmath1997_en_43b"
    source := ⟨"haspelmath-1997", "(43b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "He didn't do anything to help her."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.2"), ("function", "directNeg"), ("series", "any-")] }

def en_103a : Datum :=
  { id := "haspelmath1997_en_103a"
    source := ⟨"haspelmath-1997", "(103a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "After the fall of the Wall, East Germans were free to travel anywhere."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.5"), ("function", "freeChoice"), ("series", "any-")] }

def en_34b : Datum :=
  { id := "haspelmath1997_en_34b"
    source := ⟨"haspelmath-1997", "(34b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I noticed nothing."
    judgment := .acceptable
    paperFeatures := [("section", "3.2.1"), ("function", "directNeg"), ("series", "no-")] }

def de_A1a_etwas : Datum :=
  { id := "haspelmath1997_de_A1a_etwas"
    source := ⟨"haspelmath-1997", "(A1a)"⟩
    language := "stan1295"
    primaryText := "Ich habe etwas verloren. Rate mal, was!"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "specificKnown"), ("series", "etwas-")] }

def de_A1a_irgend : Datum :=
  { id := "haspelmath1997_de_A1a_irgend"
    source := ⟨"haspelmath-1997", "(A1a)"⟩
    language := "stan1295"
    primaryText := "Ich habe irgend etwas verloren. Rate mal, was!"
    judgment := .ungrammatical
    paperFeatures := [("section", "A.1"), ("function", "specificKnown"), ("series", "irgend-")] }

def de_A1b_etwas : Datum :=
  { id := "haspelmath1997_de_A1b_etwas"
    source := ⟨"haspelmath-1997", "(A1b)"⟩
    language := "stan1295"
    primaryText := "Ich habe etwas verloren, aber ich weiss nicht, was."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "specificUnknown"), ("series", "etwas-")] }

def de_A1b_irgend : Datum :=
  { id := "haspelmath1997_de_A1b_irgend"
    source := ⟨"haspelmath-1997", "(A1b)"⟩
    language := "stan1295"
    primaryText := "Ich habe irgend etwas verloren, aber ich weiss nicht, was."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "specificUnknown"), ("series", "irgend-")] }

def de_A2_etwas : Datum :=
  { id := "haspelmath1997_de_A2_etwas"
    source := ⟨"haspelmath-1997", "(A2)"⟩
    language := "stan1295"
    primaryText := "Sie möchte jemanden mit schwarzen Haaren heiraten."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "irrealis"), ("series", "etwas-")] }

def de_A2_irgend : Datum :=
  { id := "haspelmath1997_de_A2_irgend"
    source := ⟨"haspelmath-1997", "(A2)"⟩
    language := "stan1295"
    primaryText := "Sie möchte irgend jemanden mit schwarzen Haaren heiraten."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "irrealis"), ("series", "irgend-")] }

def de_A3a_etwas : Datum :=
  { id := "haspelmath1997_de_A3a_etwas"
    source := ⟨"haspelmath-1997", "(A3a)"⟩
    language := "stan1295"
    primaryText := "Hast du etwas gehört?"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "question"), ("series", "etwas-")] }

def de_A3a_irgend : Datum :=
  { id := "haspelmath1997_de_A3a_irgend"
    source := ⟨"haspelmath-1997", "(A3a)"⟩
    language := "stan1295"
    primaryText := "Hast du irgend etwas gehört?"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "question"), ("series", "irgend-")] }

def de_A3b_irgend : Datum :=
  { id := "haspelmath1997_de_A3b_irgend"
    source := ⟨"haspelmath-1997", "(A3b)"⟩
    language := "stan1295"
    primaryText := "Ist sie irgend-wann in Chittagong gewesen?"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "question"), ("series", "irgend-")] }

def de_A3b_je : Datum :=
  { id := "haspelmath1997_de_A3b_je"
    source := ⟨"haspelmath-1997", "(A3b)"⟩
    language := "stan1295"
    primaryText := "Ist sie je in Chittagong gewesen?"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "question"), ("series", "je")] }

def de_A3c_etwas : Datum :=
  { id := "haspelmath1997_de_A3c_etwas"
    source := ⟨"haspelmath-1997", "(A3c)"⟩
    language := "stan1295"
    primaryText := "Wenn jemand anruft, sag mir Bescheid!"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "conditional"), ("series", "etwas-")] }

def de_A3c_irgend : Datum :=
  { id := "haspelmath1997_de_A3c_irgend"
    source := ⟨"haspelmath-1997", "(A3c)"⟩
    language := "stan1295"
    primaryText := "Wenn irgend jemand anruft, sag mir Bescheid!"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "conditional"), ("series", "irgend-")] }

def de_A4_je_etwas : Datum :=
  { id := "haspelmath1997_de_A4_je_etwas"
    source := ⟨"haspelmath-1997", "(A4)"⟩
    language := "stan1295"
    primaryText := "Ich glaube nicht, dass hier je jemand war."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "je"), ("series", "etwas-")] }

def de_A4_je_irgend : Datum :=
  { id := "haspelmath1997_de_A4_je_irgend"
    source := ⟨"haspelmath-1997", "(A4)"⟩
    language := "stan1295"
    primaryText := "Ich glaube nicht, dass hier je irgend jemand war."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "je"), ("series", "irgend-")] }

def de_A4_irgend_etwas : Datum :=
  { id := "haspelmath1997_de_A4_irgend_etwas"
    source := ⟨"haspelmath-1997", "(A4)"⟩
    language := "stan1295"
    primaryText := "Ich glaube nicht, dass hier irgend-wann jemand war."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "irgend-"), ("series", "etwas-")] }

def de_A4_irgend_irgend : Datum :=
  { id := "haspelmath1997_de_A4_irgend_irgend"
    source := ⟨"haspelmath-1997", "(A4)"⟩
    language := "stan1295"
    primaryText := "Ich glaube nicht, dass hier irgend-wann irgend jemand war."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "irgend-")] }

def de_A5 : Datum :=
  { id := "haspelmath1997_de_A5"
    source := ⟨"haspelmath-1997", "(A5)"⟩
    language := "stan1295"
    primaryText := "Joan Baez sang besser als IRGEND JEMAND JE zuvor."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "comparative"), ("series", "irgend-"), ("series", "je")] }

def de_A6 : Datum :=
  { id := "haspelmath1997_de_A6"
    source := ⟨"haspelmath-1997", "(A6)"⟩
    language := "stan1295"
    primaryText := "Dieses Problem kann IRGEND JEMAND lösen."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "freeChoice"), ("series", "irgend-")] }

def de_A7 : Datum :=
  { id := "haspelmath1997_de_A7"
    source := ⟨"haspelmath-1997", "(A7)"⟩
    language := "stan1295"
    primaryText := "Dieses Problem kann jeder lösen."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "freeChoice"), ("series", "jeder")] }

def de_A8 : Datum :=
  { id := "haspelmath1997_de_A8"
    source := ⟨"haspelmath-1997", "(A8)"⟩
    language := "stan1295"
    primaryText := "Joan Baez singt besser als jede andere Sängerin."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "comparative"), ("series", "jeder")] }

def de_A9a_jeder : Datum :=
  { id := "haspelmath1997_de_A9a_jeder"
    source := ⟨"haspelmath-1997", "(A9a)"⟩
    language := "stan1295"
    primaryText := "ohne jede Hilfe"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "jeder")] }

def de_A9a_irgend : Datum :=
  { id := "haspelmath1997_de_A9a_irgend"
    source := ⟨"haspelmath-1997", "(A9a)"⟩
    language := "stan1295"
    primaryText := "ohne irgend-welche Hilfe"
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "irgend-")] }

def de_A9b_jeder : Datum :=
  { id := "haspelmath1997_de_A9b_jeder"
    source := ⟨"haspelmath-1997", "(A9b)"⟩
    language := "stan1295"
    primaryText := "Sie stritt jede Beteiligung ab."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "jeder")] }

def de_A9b_irgend : Datum :=
  { id := "haspelmath1997_de_A9b_irgend"
    source := ⟨"haspelmath-1997", "(A9b)"⟩
    language := "stan1295"
    primaryText := "Sie stritt irgend-eine Beteiligung ab."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "indirectNeg"), ("series", "irgend-")] }

def de_A10a : Datum :=
  { id := "haspelmath1997_de_A10a"
    source := ⟨"haspelmath-1997", "(A10a)"⟩
    language := "stan1295"
    primaryText := "Niemand ist gekommen."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "directNeg"), ("series", "n-")] }

def de_A10b_etwas : Datum :=
  { id := "haspelmath1997_de_A10b_etwas"
    source := ⟨"haspelmath-1997", "(A10b)"⟩
    language := "stan1295"
    primaryText := "Ich habe niemandem etwas gesagt."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "directNeg"), ("series", "n-")] }

def de_A10b_irgend : Datum :=
  { id := "haspelmath1997_de_A10b_irgend"
    source := ⟨"haspelmath-1997", "(A10b)"⟩
    language := "stan1295"
    primaryText := "Ich habe niemandem irgend etwas gesagt."
    judgment := .acceptable
    paperFeatures := [("section", "A.1"), ("function", "directNeg"), ("series", "n-")] }

def fr_A64a : Datum :=
  { id := "haspelmath1997_fr_A64a"
    source := ⟨"haspelmath-1997", "(A64a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Quelqu'un m'attend. C'est lui que j'épouserai."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "specificKnown"), ("series", "quelque-")] }

def fr_A64b : Datum :=
  { id := "haspelmath1997_fr_A64b"
    source := ⟨"haspelmath-1997", "(A64b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Quelqu'un est à la porte. Je ne sais pas qui."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "specificUnknown"), ("series", "quelque-")] }

def fr_A65 : Datum :=
  { id := "haspelmath1997_fr_A65"
    source := ⟨"haspelmath-1997", "(A65)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Elle veut épouser quelqu'un aux cheveux noirs."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "irrealis"), ("series", "quelque-")] }

def fr_A66a : Datum :=
  { id := "haspelmath1997_fr_A66a"
    source := ⟨"haspelmath-1997", "(A66a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "As-tu écouté quelque chose?"
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "question"), ("series", "quelque-")] }

def fr_A66b : Datum :=
  { id := "haspelmath1997_fr_A66b"
    source := ⟨"haspelmath-1997", "(A66b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Si l'art n'était vraiment qu'un prolongement de la vie, valait-il de lui rien sacrifier?"
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "question"), ("series", "personne"), ("method", "description")] }

def fr_A66c : Datum :=
  { id := "haspelmath1997_fr_A66c"
    source := ⟨"haspelmath-1997", "(A66c)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Comment peut-on en conclure quoi que ce soit sur l'ordre de la pensée?"
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "question"), ("series", "que ce soit")] }

def fr_A67a_rien : Datum :=
  { id := "haspelmath1997_fr_A67a_rien"
    source := ⟨"haspelmath-1997", "(A67a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Je vous rends responsable si rien s'ébruite dans la presse."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "conditional"), ("series", "personne")] }

def fr_A67a_quelque : Datum :=
  { id := "haspelmath1997_fr_A67a_quelque"
    source := ⟨"haspelmath-1997", "(A67a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Je vous rends responsable si quelque chose s'ébruite dans la presse."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "conditional"), ("series", "quelque-")] }

def fr_A67b : Datum :=
  { id := "haspelmath1997_fr_A67b"
    source := ⟨"haspelmath-1997", "(A67b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Éveillez-moi s'il arrive quoi que ce soit."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "conditional"), ("series", "que ce soit")] }

def fr_A68a : Datum :=
  { id := "haspelmath1997_fr_A68a"
    source := ⟨"haspelmath-1997", "(A68a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Je ne vois rien."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "directNeg"), ("series", "personne")] }

def fr_A68b : Datum :=
  { id := "haspelmath1997_fr_A68b"
    source := ⟨"haspelmath-1997", "(A68b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Personne n'a jamais dit rien."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "directNeg"), ("series", "personne")] }

def fr_A68c : Datum :=
  { id := "haspelmath1997_fr_A68c"
    source := ⟨"haspelmath-1997", "(A68c)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Je n'ai vu qui que ce soit."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "directNeg"), ("series", "que ce soit"), ("method", "description")] }

def fr_A69a : Datum :=
  { id := "haspelmath1997_fr_A69a"
    source := ⟨"haspelmath-1997", "(A69a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Je doute que personne y réussisse."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "indirectNeg"), ("series", "personne")] }

def fr_A69b_rien : Datum :=
  { id := "haspelmath1997_fr_A69b_rien"
    source := ⟨"haspelmath-1997", "(A69b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "J'hésite à rien écrire sur cela."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "indirectNeg"), ("series", "personne")] }

def fr_A69b_que : Datum :=
  { id := "haspelmath1997_fr_A69b_que"
    source := ⟨"haspelmath-1997", "(A69b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "J'hésite à écrire quoi que ce soit sur cela."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "indirectNeg"), ("series", "que ce soit")] }

def fr_A70a : Datum :=
  { id := "haspelmath1997_fr_A70a"
    source := ⟨"haspelmath-1997", "(A70a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Il parle mieux qu'aucun orateur."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "comparative"), ("series", "personne")] }

def fr_A70b : Datum :=
  { id := "haspelmath1997_fr_A70b"
    source := ⟨"haspelmath-1997", "(A70b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Je préfère de beaucoup fermer les yeux que lui reprocher quoi que ce soit qui puisse vous ennuyer."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "comparative"), ("series", "que ce soit")] }

def fr_A71 : Datum :=
  { id := "haspelmath1997_fr_A71"
    source := ⟨"haspelmath-1997", "(A71)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Vous pouvez dire quoi que ce soit."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "freeChoice"), ("series", "que ce soit")] }

def fr_A73a : Datum :=
  { id := "haspelmath1997_fr_A73a"
    source := ⟨"haspelmath-1997", "(A73a)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Tu peux dire n'importe quoi."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "freeChoice"), ("series", "n'importe")] }

def fr_A73b : Datum :=
  { id := "haspelmath1997_fr_A73b"
    source := ⟨"haspelmath-1997", "(A73b)"⟩
    method := some .elicitation
    language := "stan1290"
    primaryText := "Le général avait compris assez tôt que cette guerre, plus que n'importe quelle guerre dans le passé, était une guerre de réserves d'hommes et de matériel."
    judgment := .acceptable
    paperFeatures := [("section", "A.9"), ("function", "comparative"), ("series", "n'importe")] }

def it_A74 : Datum :=
  { id := "haspelmath1997_it_A74"
    source := ⟨"haspelmath-1997", "(A74)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Qualcuno è venuto—indovina chi!"
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "specificKnown"), ("series", "qualche-")] }

def it_A75 : Datum :=
  { id := "haspelmath1997_it_A75"
    source := ⟨"haspelmath-1997", "(A75)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Non trovo la penna, eppure in qualche parte l'avrò messa."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "specificUnknown"), ("series", "qualche-")] }

def it_A76 : Datum :=
  { id := "haspelmath1997_it_A76"
    source := ⟨"haspelmath-1997", "(A76)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Compra qualcosa per me."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "irrealis"), ("series", "qualche-")] }

def it_A77_qualche : Datum :=
  { id := "haspelmath1997_it_A77_qualche"
    source := ⟨"haspelmath-1997", "(A77)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Vedi qualcosa?"
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "question"), ("series", "qualche-")] }

def it_A77_nessuno : Datum :=
  { id := "haspelmath1997_it_A77_nessuno"
    source := ⟨"haspelmath-1997", "(A77)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Vedi niente?"
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "question"), ("series", "nessuno")] }

def it_A78 : Datum :=
  { id := "haspelmath1997_it_A78"
    source := ⟨"haspelmath-1997", "(A78)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Se senti qualcosa, svegliami."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "conditional"), ("series", "qualche-")] }

def it_A78_nessuno : Datum :=
  { id := "haspelmath1997_it_A78_nessuno"
    source := ⟨"haspelmath-1997", "(A78)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Se senti niente, svegliami."
    judgment := .ungrammatical
    paperFeatures := [("section", "A.10"), ("function", "conditional"), ("series", "nessuno")] }

def it_A79_nessuno : Datum :=
  { id := "haspelmath1997_it_A79_nessuno"
    source := ⟨"haspelmath-1997", "(A79)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Non è necessario che venga nessuno."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "indirectNeg"), ("series", "nessuno")] }

def it_A79_qualche : Datum :=
  { id := "haspelmath1997_it_A79_qualche"
    source := ⟨"haspelmath-1997", "(A79)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Non è necessario che qualcuno venga."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "indirectNeg"), ("series", "qualche-")] }

def it_A80 : Datum :=
  { id := "haspelmath1997_it_A80"
    source := ⟨"haspelmath-1997", "(A80)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Puoi andare dovunque."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "freeChoice"), ("series", "-unque")] }

def it_A81 : Datum :=
  { id := "haspelmath1997_it_A81"
    source := ⟨"haspelmath-1997", "(A81)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Christie ha scritto più romanzi che chiunque altro in questo secolo."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "comparative"), ("series", "-unque")] }

def it_A82a : Datum :=
  { id := "haspelmath1997_it_A82a"
    source := ⟨"haspelmath-1997", "(A82a)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Non ho veduto nulla."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "directNeg"), ("series", "nessuno")] }

def it_A82b : Datum :=
  { id := "haspelmath1997_it_A82b"
    source := ⟨"haspelmath-1997", "(A82b)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Nessuno è venuto."
    judgment := .acceptable
    contrasts := [("Nessuno non è venuto.", .ungrammatical)]
    paperFeatures := [("section", "A.10"), ("function", "directNeg"), ("series", "nessuno")] }

def it_A82c : Datum :=
  { id := "haspelmath1997_it_A82c"
    source := ⟨"haspelmath-1997", "(A82c)"⟩
    method := some .elicitation
    language := "ital1282"
    primaryText := "Nessun professore ha scritto mai nessun libro."
    judgment := .acceptable
    paperFeatures := [("section", "A.10"), ("function", "directNeg"), ("series", "nessuno")] }

def ru_A121 : Datum :=
  { id := "haspelmath1997_ru_A121"
    source := ⟨"haspelmath-1997", "(A121)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Kto-to postučal v dver'."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "specificUnknown"), ("series", "-to")] }

def ru_A122a_nibud : Datum :=
  { id := "haspelmath1997_ru_A122a_nibud"
    source := ⟨"haspelmath-1997", "(A122a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Spojte nam kakoj-nibud' romans."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "irrealis"), ("series", "-nibud'")] }

def ru_A122a_libo : Datum :=
  { id := "haspelmath1997_ru_A122a_libo"
    source := ⟨"haspelmath-1997", "(A122a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Spojte nam kakoj-libo romans."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "irrealis"), ("series", "-libo")] }

def ru_A122b_nibud : Datum :=
  { id := "haspelmath1997_ru_A122b_nibud"
    source := ⟨"haspelmath-1997", "(A122b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "My vstretimsja gde-nibud'."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "irrealis"), ("series", "-nibud'")] }

def ru_A122b_libo : Datum :=
  { id := "haspelmath1997_ru_A122b_libo"
    source := ⟨"haspelmath-1997", "(A122b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "My vstretimsja gde-libo."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "irrealis"), ("series", "-libo")] }

def ru_A123a_nibud : Datum :=
  { id := "haspelmath1997_ru_A123a_nibud"
    source := ⟨"haspelmath-1997", "(A123a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Zvonil li mne kto-nibud'?"
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "question"), ("series", "-nibud'")] }

def ru_A123a_libo : Datum :=
  { id := "haspelmath1997_ru_A123a_libo"
    source := ⟨"haspelmath-1997", "(A123a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Zvonil li mne kto-libo?"
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "question"), ("series", "-libo")] }

def ru_A123b_nibud : Datum :=
  { id := "haspelmath1997_ru_A123b_nibud"
    source := ⟨"haspelmath-1997", "(A123b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Esli čto-nibud' slučitsja, ja skažu mame."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "conditional"), ("series", "-nibud'")] }

def ru_A123b_libo : Datum :=
  { id := "haspelmath1997_ru_A123b_libo"
    source := ⟨"haspelmath-1997", "(A123b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Esli čto-libo slučitsja, ja skažu mame."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "conditional"), ("series", "-libo")] }

def ru_A124a : Datum :=
  { id := "haspelmath1997_ru_A124a"
    source := ⟨"haspelmath-1997", "(A124a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Ona xočet vyjti zamuž za kogo-to iz Ameriki."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "specificUnknown"), ("series", "-to")] }

def ru_A124b_nibud : Datum :=
  { id := "haspelmath1997_ru_A124b_nibud"
    source := ⟨"haspelmath-1997", "(A124b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Ona xočet vyjti zamuž za kogo-nibud' iz Ameriki."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "irrealis"), ("series", "-nibud'")] }

def ru_A124b_to : Datum :=
  { id := "haspelmath1997_ru_A124b_to"
    source := ⟨"haspelmath-1997", "(A124b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Ona xočet vyjti zamuž za kogo-to iz Ameriki."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "irrealis"), ("series", "-to")] }

def ru_A125_libo : Datum :=
  { id := "haspelmath1997_ru_A125_libo"
    source := ⟨"haspelmath-1997", "(A125)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Zdes' prijatnee žit' čem gde-libo v mire."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "comparative"), ("series", "-libo")] }

def ru_A125_byToNiBylo : Datum :=
  { id := "haspelmath1997_ru_A125_byToNiBylo"
    source := ⟨"haspelmath-1997", "(A125)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Zdes' prijatnee žit' čem gde by to ni bylo v mire."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "comparative"), ("series", "by to ni bylo")] }

def ru_A126a_libo : Datum :=
  { id := "haspelmath1997_ru_A126a_libo"
    source := ⟨"haspelmath-1997", "(A126a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Otsutstvujut kakie-libo ukazanija o sposobe ix primenenija."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "indirectNeg"), ("series", "-libo")] }

def ru_A126a_byToNiBylo : Datum :=
  { id := "haspelmath1997_ru_A126a_byToNiBylo"
    source := ⟨"haspelmath-1997", "(A126a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Otsutstvujut kakie by to ni bylo ukazanija o sposobe ix primenenija."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "indirectNeg"), ("series", "by to ni bylo")] }

def ru_A126b_libo : Datum :=
  { id := "haspelmath1997_ru_A126b_libo"
    source := ⟨"haspelmath-1997", "(A126b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "bez kakoj-libo pomošči"
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "indirectNeg"), ("series", "-libo")] }

def ru_A126b_byToNiBylo : Datum :=
  { id := "haspelmath1997_ru_A126b_byToNiBylo"
    source := ⟨"haspelmath-1997", "(A126b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "bez kakoj by to ni bylo pomošči"
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "indirectNeg"), ("series", "by to ni bylo")] }

def ru_A127a : Datum :=
  { id := "haspelmath1997_ru_A127a"
    source := ⟨"haspelmath-1997", "(A127a)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Esli ty uslyšiš' čto by to ni bylo, razbudi menja."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "conditional"), ("series", "by to ni bylo")] }

def ru_A127b : Datum :=
  { id := "haspelmath1997_ru_A127b"
    source := ⟨"haspelmath-1997", "(A127b)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Slyšala li ty čto by to ni bylo?"
    judgment := .ungrammatical
    paperFeatures := [("section", "A.16"), ("function", "question"), ("series", "by to ni bylo")] }

def ru_A128_ljuboj : Datum :=
  { id := "haspelmath1997_ru_A128_ljuboj"
    source := ⟨"haspelmath-1997", "(A128)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Ty možeš' kupit' ljubuju knigu."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "freeChoice"), ("series", "ljuboj")] }

def ru_A128_ugodno : Datum :=
  { id := "haspelmath1997_ru_A128_ugodno"
    source := ⟨"haspelmath-1997", "(A128)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Ty možeš' kupit' kakuju ugodno knigu."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "freeChoice"), ("series", "ugodno")] }

def ru_A128_byToNiBylo : Datum :=
  { id := "haspelmath1997_ru_A128_byToNiBylo"
    source := ⟨"haspelmath-1997", "(A128)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Ty možeš' kupit' kakuju by to ni bylo knigu."
    judgment := .questionable
    paperFeatures := [("section", "A.16"), ("function", "freeChoice"), ("series", "by to ni bylo")] }

def ru_A129 : Datum :=
  { id := "haspelmath1997_ru_A129"
    source := ⟨"haspelmath-1997", "(A129)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Nikogda ja ne zabudu tebja."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "directNeg"), ("series", "ni-")] }

def ru_A130 : Datum :=
  { id := "haspelmath1997_ru_A130"
    source := ⟨"haspelmath-1997", "(A130)"⟩
    method := some .elicitation
    language := "russ1263"
    primaryText := "Nam nado pogovorit' s toboj koe o čem."
    judgment := .acceptable
    paperFeatures := [("section", "A.16"), ("function", "specificKnown"), ("series", "koe-")] }

def lv_A138 : Datum :=
  { id := "haspelmath1997_lv_A138"
    source := ⟨"haspelmath-1997", "(A138)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Viņš kaut kur aizgājis."
    glossedWords := [⟨['V', 'i', 'ņ', 'š'], ['h', 'e'], [⟨['V', 'i', 'ņ', 'š'], ['h', 'e'], none⟩]⟩, ⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], [⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], [⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['a', 'i', 'z', 'g', 'ā', 'j', 'i', 's'], ['l', 'e', 'f', 't'], [⟨['a', 'i', 'z', 'g', 'ā', 'j', 'i', 's'], ['l', 'e', 'f', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "specificUnknown"), ("series", "kaut")] }

def lv_A139 : Datum :=
  { id := "haspelmath1997_lv_A139"
    source := ⟨"haspelmath-1997", "(A139)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Nopērc kaut ko."
    glossedWords := [⟨['N', 'o', 'p', 'ē', 'r', 'c'], ['b', 'u', 'y'], [⟨['N', 'o', 'p', 'ē', 'r', 'c'], ['b', 'u', 'y'], none⟩]⟩, ⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], [⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'o'], ['w', 'h', 'a', 't'], [⟨['k', 'o'], ['w', 'h', 'a', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "irrealis"), ("series", "kaut")] }

def lv_A140a : Datum :=
  { id := "haspelmath1997_lv_A140a"
    source := ⟨"haspelmath-1997", "(A140a)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Vai tu gatavojies kaut kur braukt?"
    glossedWords := [⟨['V', 'a', 'i'], ['Q'], [⟨['V', 'a', 'i'], ['Q'], none⟩]⟩, ⟨['t', 'u'], ['y', 'o', 'u'], [⟨['t', 'u'], ['y', 'o', 'u'], none⟩]⟩, ⟨['g', 'a', 't', 'a', 'v', 'o', 'j', 'i', 'e', 's'], ['y', 'o', 'u', ':', 'a', 'r', 'e', ':', 'p', 'r', 'e', 'p', 'a', 'r', 'e', 'd'], [⟨['g', 'a', 't', 'a', 'v', 'o', 'j', 'i', 'e', 's'], ['y', 'o', 'u', ':', 'a', 'r', 'e', ':', 'p', 'r', 'e', 'p', 'a', 'r', 'e', 'd'], none⟩]⟩, ⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], [⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], [⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['b', 'r', 'a', 'u', 'k', 't'], ['t', 'o', ':', 'g', 'o'], [⟨['b', 'r', 'a', 'u', 'k', 't'], ['t', 'o', ':', 'g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "question"), ("series", "kaut")] }

def lv_A140b : Datum :=
  { id := "haspelmath1997_lv_A140b"
    source := ⟨"haspelmath-1997", "(A140b)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Ja kāds atnāk(tu), saki, lai viņš pagaida."
    glossedWords := [⟨['J', 'a'], ['i', 'f'], [⟨['J', 'a'], ['i', 'f'], none⟩]⟩, ⟨['k', 'ā', 'd', 's'], ['w', 'h', 'o'], [⟨['k', 'ā', 'd', 's'], ['w', 'h', 'o'], none⟩]⟩, ⟨['a', 't', 'n', 'ā', 'k', '(', 't', 'u', ')'], ['a', 'r', 'r', 'i', 'v', 'e', 's'], [⟨['a', 't', 'n', 'ā', 'k', 't', 'u'], ['a', 'r', 'r', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['s', 'a', 'k', 'i'], ['s', 'a', 'y', ':', 'I', 'M', 'P', 'V'], [⟨['s', 'a', 'k', 'i'], ['s', 'a', 'y', ':', 'I', 'M', 'P', 'V'], none⟩]⟩, ⟨['l', 'a', 'i'], ['l', 'e', 't'], [⟨['l', 'a', 'i'], ['l', 'e', 't'], none⟩]⟩, ⟨['v', 'i', 'ņ', 'š'], ['h', 'e'], [⟨['v', 'i', 'ņ', 'š'], ['h', 'e'], none⟩]⟩, ⟨['p', 'a', 'g', 'a', 'i', 'd', 'a'], ['w', 'a', 'i', 't'], [⟨['p', 'a', 'g', 'a', 'i', 'd', 'a'], ['w', 'a', 'i', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "conditional"), ("item", "kāds (bare interrogative)")] }

def lv_A140c_kaut : Datum :=
  { id := "haspelmath1997_lv_A140c_kaut"
    source := ⟨"haspelmath-1997", "(A140c)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Ja kaut kur ejat, tad pasakiet man."
    glossedWords := [⟨['J', 'a'], ['i', 'f'], [⟨['J', 'a'], ['i', 'f'], none⟩]⟩, ⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], [⟨['k', 'a', 'u', 't'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], [⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['e', 'j', 'a', 't'], ['y', 'o', 'u', ':', 'g', 'o'], [⟨['e', 'j', 'a', 't'], ['y', 'o', 'u', ':', 'g', 'o'], none⟩]⟩, ⟨['t', 'a', 'd'], ['t', 'h', 'e', 'n'], [⟨['t', 'a', 'd'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['p', 'a', 's', 'a', 'k', 'i', 'e', 't'], ['t', 'e', 'l', 'l', ':', 'I', 'M', 'P', 'V'], [⟨['p', 'a', 's', 'a', 'k', 'i', 'e', 't'], ['t', 'e', 'l', 'l', ':', 'I', 'M', 'P', 'V'], none⟩]⟩, ⟨['m', 'a', 'n'], ['m', 'e'], [⟨['m', 'a', 'n'], ['m', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "conditional"), ("series", "kaut")] }

def lv_A140c_jeb : Datum :=
  { id := "haspelmath1997_lv_A140c_jeb"
    source := ⟨"haspelmath-1997", "(A140c)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Ja jeb-kur ejat, tad pasakiet man."
    glossedWords := [⟨['J', 'a'], ['i', 'f'], [⟨['J', 'a'], ['i', 'f'], none⟩]⟩, ⟨['j', 'e', 'b', '-', 'k', 'u', 'r'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'e', 'r', 'e'], [⟨['j', 'e', 'b'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'u', 'r'], ['w', 'h', 'e', 'r', 'e'], some '-'⟩]⟩, ⟨['e', 'j', 'a', 't'], ['y', 'o', 'u', ':', 'g', 'o'], [⟨['e', 'j', 'a', 't'], ['y', 'o', 'u', ':', 'g', 'o'], none⟩]⟩, ⟨['t', 'a', 'd'], ['t', 'h', 'e', 'n'], [⟨['t', 'a', 'd'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['p', 'a', 's', 'a', 'k', 'i', 'e', 't'], ['t', 'e', 'l', 'l', ':', 'I', 'M', 'P', 'V'], [⟨['p', 'a', 's', 'a', 'k', 'i', 'e', 't'], ['t', 'e', 'l', 'l', ':', 'I', 'M', 'P', 'V'], none⟩]⟩, ⟨['m', 'a', 'n'], ['m', 'e'], [⟨['m', 'a', 'n'], ['m', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.18"), ("function", "conditional"), ("series", "jeb-")] }

def lv_A141 : Datum :=
  { id := "haspelmath1997_lv_A141"
    source := ⟨"haspelmath-1997", "(A141)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Varat nākt jeb-kurā laikā."
    glossedWords := [⟨['V', 'a', 'r', 'a', 't'], ['y', 'o', 'u', ':', 'c', 'a', 'n'], [⟨['V', 'a', 'r', 'a', 't'], ['y', 'o', 'u', ':', 'c', 'a', 'n'], none⟩]⟩, ⟨['n', 'ā', 'k', 't'], ['t', 'o', ':', 'c', 'o', 'm', 'e'], [⟨['n', 'ā', 'k', 't'], ['t', 'o', ':', 'c', 'o', 'm', 'e'], none⟩]⟩, ⟨['j', 'e', 'b', '-', 'k', 'u', 'r', 'ā'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'i', 'c', 'h'], [⟨['j', 'e', 'b'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'u', 'r', 'ā'], ['w', 'h', 'i', 'c', 'h'], some '-'⟩]⟩, ⟨['l', 'a', 'i', 'k', 'ā'], ['t', 'i', 'm', 'e', ':', 'L', 'O', 'C'], [⟨['l', 'a', 'i', 'k', 'ā'], ['t', 'i', 'm', 'e', ':', 'L', 'O', 'C'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "freeChoice"), ("series", "jeb-")] }

def lv_A142 : Datum :=
  { id := "haspelmath1997_lv_A142"
    source := ⟨"haspelmath-1997", "(A142)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Tas viņu iepriecināja vairāk nekā jeb-kas cits."
    glossedWords := [⟨['T', 'a', 's'], ['t', 'h', 'a', 't'], [⟨['T', 'a', 's'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'i', 'ņ', 'u'], ['h', 'i', 'm'], [⟨['v', 'i', 'ņ', 'u'], ['h', 'i', 'm'], none⟩]⟩, ⟨['i', 'e', 'p', 'r', 'i', 'e', 'c', 'i', 'n', 'ā', 'j', 'a'], ['d', 'e', 'l', 'i', 'g', 'h', 't', 'e', 'd'], [⟨['i', 'e', 'p', 'r', 'i', 'e', 'c', 'i', 'n', 'ā', 'j', 'a'], ['d', 'e', 'l', 'i', 'g', 'h', 't', 'e', 'd'], none⟩]⟩, ⟨['v', 'a', 'i', 'r', 'ā', 'k'], ['m', 'o', 'r', 'e'], [⟨['v', 'a', 'i', 'r', 'ā', 'k'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'k', 'ā'], ['t', 'h', 'a', 'n'], [⟨['n', 'e', 'k', 'ā'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['j', 'e', 'b', '-', 'k', 'a', 's'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't'], [⟨['j', 'e', 'b'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'a', 's'], ['w', 'h', 'a', 't'], some '-'⟩]⟩, ⟨['c', 'i', 't', 's'], ['o', 't', 'h', 'e', 'r'], [⟨['c', 'i', 't', 's'], ['o', 't', 'h', 'e', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "comparative"), ("series", "jeb-")] }

def lv_A143a : Datum :=
  { id := "haspelmath1997_lv_A143a"
    source := ⟨"haspelmath-1997", "(A143a)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "bez jeb-kādām pārmaiņām"
    glossedWords := [⟨['b', 'e', 'z'], ['w', 'i', 't', 'h', 'o', 'u', 't'], [⟨['b', 'e', 'z'], ['w', 'i', 't', 'h', 'o', 'u', 't'], none⟩]⟩, ⟨['j', 'e', 'b', '-', 'k', 'ā', 'd', 'ā', 'm'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'i', 'c', 'h'], [⟨['j', 'e', 'b'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'ā', 'd', 'ā', 'm'], ['w', 'h', 'i', 'c', 'h'], some '-'⟩]⟩, ⟨['p', 'ā', 'r', 'm', 'a', 'i', 'ņ', 'ā', 'm'], ['c', 'h', 'a', 'n', 'g', 'e', 's'], [⟨['p', 'ā', 'r', 'm', 'a', 'i', 'ņ', 'ā', 'm'], ['c', 'h', 'a', 'n', 'g', 'e', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "indirectNeg"), ("series", "jeb-")] }

def lv_A143b : Datum :=
  { id := "haspelmath1997_lv_A143b"
    source := ⟨"haspelmath-1997", "(A143b)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Es nedomāju, ka kāds atnāks."
    glossedWords := [⟨['E', 's'], ['I'], [⟨['E', 's'], ['I'], none⟩]⟩, ⟨['n', 'e', 'd', 'o', 'm', 'ā', 'j', 'u'], ['n', 'o', 't', '.', 't', 'h', 'i', 'n', 'k'], [⟨['n', 'e', 'd', 'o', 'm', 'ā', 'j', 'u'], ['n', 'o', 't', '.', 't', 'h', 'i', 'n', 'k'], none⟩]⟩, ⟨['k', 'a'], ['t', 'h', 'a', 't'], [⟨['k', 'a'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'ā', 'd', 's'], ['w', 'h', 'o'], [⟨['k', 'ā', 'd', 's'], ['w', 'h', 'o'], none⟩]⟩, ⟨['a', 't', 'n', 'ā', 'k', 's'], ['c', 'a', 'm', 'e'], [⟨['a', 't', 'n', 'ā', 'k', 's'], ['c', 'a', 'm', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "indirectNeg"), ("item", "kāds (bare interrogative)")] }

def lv_A144 : Datum :=
  { id := "haspelmath1997_lv_A144"
    source := ⟨"haspelmath-1997", "(A144)"⟩
    method := some .elicitation
    language := "latv1249"
    primaryText := "Viņu ne-kas ne-interesē."
    glossedWords := [⟨['V', 'i', 'ņ', 'u'], ['h', 'i', 'm'], [⟨['V', 'i', 'ņ', 'u'], ['h', 'i', 'm'], none⟩]⟩, ⟨['n', 'e', '-', 'k', 'a', 's'], ['N', 'E', 'G', '-', 'w', 'h', 'a', 't'], [⟨['n', 'e'], ['N', 'E', 'G'], none⟩, ⟨['k', 'a', 's'], ['w', 'h', 'a', 't'], some '-'⟩]⟩, ⟨['n', 'e', '-', 'i', 'n', 't', 'e', 'r', 'e', 's', 'ē'], ['N', 'E', 'G', '-', 'i', 'n', 't', 'e', 'r', 'e', 's', 't', 's'], [⟨['n', 'e'], ['N', 'E', 'G'], none⟩, ⟨['i', 'n', 't', 'e', 'r', 'e', 's', 'ē'], ['i', 'n', 't', 'e', 'r', 'e', 's', 't', 's'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.18"), ("function", "directNeg"), ("series", "ne-")] }

def hi_A167_known : Datum :=
  { id := "haspelmath1997_hi_A167_known"
    source := ⟨"haspelmath-1997", "(A167)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ne fon kiy-aa thaa, par mãĩ tumhẽ nahĩ bataaũgii, kis-ne."
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'n', 'e'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'E', 'R', 'G'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'i', 'y', '-', 'a', 'a'], ['d', 'o', '-', 'P', 'F', 'V'], [⟨['k', 'i', 'y'], ['d', 'o'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩, ⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], [⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], none⟩]⟩, ⟨['p', 'a', 'r'], ['b', 'u', 't'], [⟨['p', 'a', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['m', 'ã', 'ĩ'], ['I'], [⟨['m', 'ã', 'ĩ'], ['I'], none⟩]⟩, ⟨['t', 'u', 'm', 'h', 'ẽ'], ['y', 'o', 'u'], [⟨['t', 'u', 'm', 'h', 'ẽ'], ['y', 'o', 'u'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['b', 'a', 't', 'a', 'a', 'ũ', 'g', 'i', 'i'], ['I', ':', 'w', 'i', 'l', 'l', ':', 't', 'e', 'l', 'l'], [⟨['b', 'a', 't', 'a', 'a', 'ũ', 'g', 'i', 'i'], ['I', ':', 'w', 'i', 'l', 'l', ':', 't', 'e', 'l', 'l'], none⟩]⟩, ⟨['k', 'i', 's', '-', 'n', 'e'], ['w', 'h', 'o', '-', 'E', 'R', 'G'], [⟨['k', 'i', 's'], ['w', 'h', 'o'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "specificKnown"), ("series", "koii")] }

def hi_A167_unknown : Datum :=
  { id := "haspelmath1997_hi_A167_unknown"
    source := ⟨"haspelmath-1997", "(A167)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ne fon kiy-aa thaa, par mujhe nahĩ maaluum, kis-ne."
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'n', 'e'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'E', 'R', 'G'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'i', 'y', '-', 'a', 'a'], ['d', 'o', '-', 'P', 'F', 'V'], [⟨['k', 'i', 'y'], ['d', 'o'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩, ⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], [⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], none⟩]⟩, ⟨['p', 'a', 'r'], ['b', 'u', 't'], [⟨['p', 'a', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], [⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['m', 'a', 'a', 'l', 'u', 'u', 'm'], ['k', 'n', 'o', 'w', 'n'], [⟨['m', 'a', 'a', 'l', 'u', 'u', 'm'], ['k', 'n', 'o', 'w', 'n'], none⟩]⟩, ⟨['k', 'i', 's', '-', 'n', 'e'], ['w', 'h', 'o', '-', 'E', 'R', 'G'], [⟨['k', 'i', 's'], ['w', 'h', 'o'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "specificUnknown"), ("series", "koii")] }

def hi_A167_bhii : Datum :=
  { id := "haspelmath1997_hi_A167_bhii"
    source := ⟨"haspelmath-1997", "(A167)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ne bhii fon kiy-aa thaa, par mãĩ tumhẽ nahĩ bataaũgii, kis-ne."
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'n', 'e'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'E', 'R', 'G'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'i', 'y', '-', 'a', 'a'], ['d', 'o', '-', 'P', 'F', 'V'], [⟨['k', 'i', 'y'], ['d', 'o'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩, ⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], [⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], none⟩]⟩, ⟨['p', 'a', 'r'], ['b', 'u', 't'], [⟨['p', 'a', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['m', 'ã', 'ĩ'], ['I'], [⟨['m', 'ã', 'ĩ'], ['I'], none⟩]⟩, ⟨['t', 'u', 'm', 'h', 'ẽ'], ['y', 'o', 'u'], [⟨['t', 'u', 'm', 'h', 'ẽ'], ['y', 'o', 'u'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['b', 'a', 't', 'a', 'a', 'ũ', 'g', 'i', 'i'], ['I', ':', 'w', 'i', 'l', 'l', ':', 't', 'e', 'l', 'l'], [⟨['b', 'a', 't', 'a', 'a', 'ũ', 'g', 'i', 'i'], ['I', ':', 'w', 'i', 'l', 'l', ':', 't', 'e', 'l', 'l'], none⟩]⟩, ⟨['k', 'i', 's', '-', 'n', 'e'], ['w', 'h', 'o', '-', 'E', 'R', 'G'], [⟨['k', 'i', 's'], ['w', 'h', 'o'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.22"), ("function", "specificKnown"), ("series", "bhii")] }

def hi_A167_bhii_unknown : Datum :=
  { id := "haspelmath1997_hi_A167_bhii_unknown"
    source := ⟨"haspelmath-1997", "(A167)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ne bhii fon kiy-aa thaa, par mujhe nahĩ maaluum, kis-ne."
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'n', 'e'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'E', 'R', 'G'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'i', 'y', '-', 'a', 'a'], ['d', 'o', '-', 'P', 'F', 'V'], [⟨['k', 'i', 'y'], ['d', 'o'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩, ⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], [⟨['t', 'h', 'a', 'a'], ['w', 'a', 's'], none⟩]⟩, ⟨['p', 'a', 'r'], ['b', 'u', 't'], [⟨['p', 'a', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], [⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['m', 'a', 'a', 'l', 'u', 'u', 'm'], ['k', 'n', 'o', 'w', 'n'], [⟨['m', 'a', 'a', 'l', 'u', 'u', 'm'], ['k', 'n', 'o', 'w', 'n'], none⟩]⟩, ⟨['k', 'i', 's', '-', 'n', 'e'], ['w', 'h', 'o', '-', 'E', 'R', 'G'], [⟨['k', 'i', 's'], ['w', 'h', 'o'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.22"), ("function", "specificUnknown"), ("series", "bhii")] }

def hi_A168_koii : Datum :=
  { id := "haspelmath1997_hi_A168_koii"
    source := ⟨"davison-1978", "p. 37"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Mujhe nahĩ lag-taa hai ki kal koii aaege."
    glossedWords := [⟨['M', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], [⟨['M', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['l', 'a', 'g', '-', 't', 'a', 'a'], ['s', 'e', 'e', 'm', '-', 'I', 'M', 'P', 'F'], [⟨['l', 'a', 'g'], ['s', 'e', 'e', 'm'], none⟩, ⟨['t', 'a', 'a'], ['I', 'M', 'P', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'a', 'l'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['k', 'a', 'l'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['a', 'a', 'e', 'g', 'e'], ['h', 'e', ':', 'w', 'i', 'l', 'l', ':', 'c', 'o', 'm', 'e'], [⟨['a', 'a', 'e', 'g', 'e'], ['h', 'e', ':', 'w', 'i', 'l', 'l', ':', 'c', 'o', 'm', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "indirectNeg"), ("series", "koii"), ("method", "description")] }

def hi_A168_bhii : Datum :=
  { id := "haspelmath1997_hi_A168_bhii"
    source := ⟨"davison-1978", "p. 37"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Mujhe nahĩ lag-taa hai ki kal koii bhii aaege."
    glossedWords := [⟨['M', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], [⟨['M', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['l', 'a', 'g', '-', 't', 'a', 'a'], ['s', 'e', 'e', 'm', '-', 'I', 'M', 'P', 'F'], [⟨['l', 'a', 'g'], ['s', 'e', 'e', 'm'], none⟩, ⟨['t', 'a', 'a'], ['I', 'M', 'P', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'a', 'l'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['k', 'a', 'l'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['a', 'a', 'e', 'g', 'e'], ['h', 'e', ':', 'w', 'i', 'l', 'l', ':', 'c', 'o', 'm', 'e'], [⟨['a', 'a', 'e', 'g', 'e'], ['h', 'e', ':', 'w', 'i', 'l', 'l', ':', 'c', 'o', 'm', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "indirectNeg"), ("series", "bhii"), ("method", "description")] }

def hi_A169a_koii : Datum :=
  { id := "haspelmath1997_hi_A169a_koii"
    source := ⟨"bhatia-1978", "p. 69"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Ghar mẽ koii nahĩ hai."
    glossedWords := [⟨['G', 'h', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], [⟨['G', 'h', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'ẽ'], ['i', 'n'], [⟨['m', 'ẽ'], ['i', 'n'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "directNeg"), ("series", "koii"), ("method", "description")] }

def hi_A169a_bhii : Datum :=
  { id := "haspelmath1997_hi_A169a_bhii"
    source := ⟨"bhatia-1978", "p. 69"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Ghar mẽ koii bhii nahĩ hai."
    glossedWords := [⟨['G', 'h', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], [⟨['G', 'h', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'ẽ'], ['i', 'n'], [⟨['m', 'ẽ'], ['i', 'n'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "directNeg"), ("series", "bhii"), ("method", "description")] }

def hi_A169b : Datum :=
  { id := "haspelmath1997_hi_A169b"
    source := ⟨"davison-1978", "p. 29"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ne kuch nahĩ dekh-aa."
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'n', 'e'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'E', 'R', 'G'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['k', 'u', 'c', 'h'], ['s', 'o', 'm', 'e', 't', 'h', 'i', 'n', 'g'], [⟨['k', 'u', 'c', 'h'], ['s', 'o', 'm', 'e', 't', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], [⟨['n', 'a', 'h', 'ĩ'], ['N', 'E', 'G'], none⟩]⟩, ⟨['d', 'e', 'k', 'h', '-', 'a', 'a'], ['s', 'e', 'e', '-', 'P', 'F', 'V'], [⟨['d', 'e', 'k', 'h'], ['s', 'e', 'e'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "directNeg"), ("series", "koii"), ("method", "description")] }

def hi_A170a_koii : Datum :=
  { id := "haspelmath1997_hi_A170a_koii"
    source := ⟨"haspelmath-1997", "(A170a)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Wah kisii-ko fon kar-naa caah-tii hai."
    glossedWords := [⟨['W', 'a', 'h'], ['s', 'h', 'e'], [⟨['W', 'a', 'h'], ['s', 'h', 'e'], none⟩]⟩, ⟨['k', 'i', 's', 'i', 'i', '-', 'k', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'D', 'A', 'T'], [⟨['k', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['k', 'o'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', '-', 'n', 'a', 'a'], ['d', 'o', '-', 'I', 'N', 'F'], [⟨['k', 'a', 'r'], ['d', 'o'], none⟩, ⟨['n', 'a', 'a'], ['I', 'N', 'F'], some '-'⟩]⟩, ⟨['c', 'a', 'a', 'h', '-', 't', 'i', 'i'], ['w', 'a', 'n', 't', '-', 'I', 'M', 'P', 'F'], [⟨['c', 'a', 'a', 'h'], ['w', 'a', 'n', 't'], none⟩, ⟨['t', 'i', 'i'], ['I', 'M', 'P', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "irrealis"), ("series", "koii")] }

def hi_A170a_bhii : Datum :=
  { id := "haspelmath1997_hi_A170a_bhii"
    source := ⟨"haspelmath-1997", "(A170a)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Wah kisii-ko bhii fon kar-naa caah-tii hai."
    glossedWords := [⟨['W', 'a', 'h'], ['s', 'h', 'e'], [⟨['W', 'a', 'h'], ['s', 'h', 'e'], none⟩]⟩, ⟨['k', 'i', 's', 'i', 'i', '-', 'k', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'D', 'A', 'T'], [⟨['k', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['k', 'o'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', '-', 'n', 'a', 'a'], ['d', 'o', '-', 'I', 'N', 'F'], [⟨['k', 'a', 'r'], ['d', 'o'], none⟩, ⟨['n', 'a', 'a'], ['I', 'N', 'F'], some '-'⟩]⟩, ⟨['c', 'a', 'a', 'h', '-', 't', 'i', 'i'], ['w', 'a', 'n', 't', '-', 'I', 'M', 'P', 'F'], [⟨['c', 'a', 'a', 'h'], ['w', 'a', 'n', 't'], none⟩, ⟨['t', 'i', 'i'], ['I', 'M', 'P', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "irrealis"), ("series", "bhii")] }

def hi_A170b_koii : Datum :=
  { id := "haspelmath1997_hi_A170b_koii"
    source := ⟨"haspelmath-1997", "(A170b)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ko fon kar-o!"
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'k', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'D', 'A', 'T'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['k', 'o'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', '-', 'o'], ['d', 'o', '-', 'I', 'M', 'P', 'V'], [⟨['k', 'a', 'r'], ['d', 'o'], none⟩, ⟨['o'], ['I', 'M', 'P', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "irrealis"), ("series", "koii")] }

def hi_A170b_bhii : Datum :=
  { id := "haspelmath1997_hi_A170b_bhii"
    source := ⟨"haspelmath-1997", "(A170b)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kisii-ko bhii fon kar-o!"
    glossedWords := [⟨['K', 'i', 's', 'i', 'i', '-', 'k', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'D', 'A', 'T'], [⟨['K', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['k', 'o'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', '-', 'o'], ['d', 'o', '-', 'I', 'M', 'P', 'V'], [⟨['k', 'a', 'r'], ['d', 'o'], none⟩, ⟨['o'], ['I', 'M', 'P', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "irrealis"), ("series", "bhii")] }

def hi_A171a_koii : Datum :=
  { id := "haspelmath1997_hi_A171a_koii"
    source := ⟨"davison-1978", "pp. 27–8"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kyaa aap-ne kisii-ko dekh-aa?"
    glossedWords := [⟨['K', 'y', 'a', 'a'], ['Q'], [⟨['K', 'y', 'a', 'a'], ['Q'], none⟩]⟩, ⟨['a', 'a', 'p', '-', 'n', 'e'], ['y', 'o', 'u', '-', 'E', 'R', 'G'], [⟨['a', 'a', 'p'], ['y', 'o', 'u'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['k', 'i', 's', 'i', 'i', '-', 'k', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '-', 'D', 'A', 'T'], [⟨['k', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩, ⟨['k', 'o'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['d', 'e', 'k', 'h', '-', 'a', 'a'], ['s', 'e', 'e', '-', 'P', 'F', 'V'], [⟨['d', 'e', 'k', 'h'], ['s', 'e', 'e'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "question"), ("series", "koii"), ("method", "description")] }

def hi_A171a_bhii : Datum :=
  { id := "haspelmath1997_hi_A171a_bhii"
    source := ⟨"davison-1978", "pp. 27–8"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Kyaa aap-ne kisii-ko bhii dekh-aa?"
    glossedWords := [⟨['K', 'y', 'a', 'a'], ['Q'], [⟨['K', 'y', 'a', 'a'], ['Q'], none⟩]⟩, ⟨['a', 'a', 'p', '-', 'n', 'e'], ['y', 'o', 'u', '-', 'E', 'R', 'G'], [⟨['a', 'a', 'p'], ['y', 'o', 'u'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['k', 'i', 's', 'i', 'i', '-', 'k', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], []⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['d', 'e', 'k', 'h', '-', 'a', 'a'], ['s', 'e', 'e', '-', 'P', 'F', 'V'], [⟨['d', 'e', 'k', 'h'], ['s', 'e', 'e'], none⟩, ⟨['a', 'a'], ['P', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "question"), ("series", "bhii"), ("method", "description")] }

def hi_A171b_koii : Datum :=
  { id := "haspelmath1997_hi_A171b_koii"
    source := ⟨"haspelmath-1997", "(A171b)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Agar koii fon kare, mujhe bataanaa."
    glossedWords := [⟨['A', 'g', 'a', 'r'], ['i', 'f'], [⟨['A', 'g', 'a', 'r'], ['i', 'f'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', 'e'], ['c', 'a', 'l', 'l', 's'], [⟨['k', 'a', 'r', 'e'], ['c', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], [⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], none⟩]⟩, ⟨['b', 'a', 't', 'a', 'a', 'n', 'a', 'a'], ['t', 'e', 'l', 'l'], [⟨['b', 'a', 't', 'a', 'a', 'n', 'a', 'a'], ['t', 'e', 'l', 'l'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "conditional"), ("series", "koii")] }

def hi_A171b_bhii : Datum :=
  { id := "haspelmath1997_hi_A171b_bhii"
    source := ⟨"haspelmath-1997", "(A171b)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Agar koii bhii fon kare, mujhe bataanaa."
    glossedWords := [⟨['A', 'g', 'a', 'r'], ['i', 'f'], [⟨['A', 'g', 'a', 'r'], ['i', 'f'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', 'e'], ['c', 'a', 'l', 'l', 's'], [⟨['k', 'a', 'r', 'e'], ['c', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], [⟨['m', 'u', 'j', 'h', 'e'], ['I', ':', 'D', 'A', 'T'], none⟩]⟩, ⟨['b', 'a', 't', 'a', 'a', 'n', 'a', 'a'], ['t', 'e', 'l', 'l'], [⟨['b', 'a', 't', 'a', 'a', 'n', 'a', 'a'], ['t', 'e', 'l', 'l'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "conditional"), ("series", "bhii")] }

def hi_A172 : Datum :=
  { id := "haspelmath1997_hi_A172"
    source := ⟨"haspelmath-1997", "(A172)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Yeh laṛkaa apne vidyaalay ke kisii bhii laṛke se zyaada tez dauṛ-taa hai."
    glossedWords := [⟨['Y', 'e', 'h'], ['t', 'h', 'i', 's'], [⟨['Y', 'e', 'h'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'a', 'a'], ['b', 'o', 'y'], [⟨['l', 'a', 'ṛ', 'k', 'a', 'a'], ['b', 'o', 'y'], none⟩]⟩, ⟨['a', 'p', 'n', 'e'], ['h', 'i', 's'], [⟨['a', 'p', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩, ⟨['v', 'i', 'd', 'y', 'a', 'a', 'l', 'a', 'y'], ['c', 'l', 'a', 's', 's'], [⟨['v', 'i', 'd', 'y', 'a', 'a', 'l', 'a', 'y'], ['c', 'l', 'a', 's', 's'], none⟩]⟩, ⟨['k', 'e'], ['o', 'f'], [⟨['k', 'e'], ['o', 'f'], none⟩]⟩, ⟨['k', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'i', 's', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'e'], ['b', 'o', 'y'], [⟨['l', 'a', 'ṛ', 'k', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['s', 'e'], ['f', 'r', 'o', 'm'], [⟨['s', 'e'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['z', 'y', 'a', 'a', 'd', 'a'], ['m', 'o', 'r', 'e'], [⟨['z', 'y', 'a', 'a', 'd', 'a'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['t', 'e', 'z'], ['f', 'a', 's', 't'], [⟨['t', 'e', 'z'], ['f', 'a', 's', 't'], none⟩]⟩, ⟨['d', 'a', 'u', 'ṛ', '-', 't', 'a', 'a'], ['r', 'u', 'n', '-', 'I', 'M', 'P', 'F'], [⟨['d', 'a', 'u', 'ṛ'], ['r', 'u', 'n'], none⟩, ⟨['t', 'a', 'a'], ['I', 'M', 'P', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "comparative"), ("series", "bhii")] }

def hi_A173 : Datum :=
  { id := "haspelmath1997_hi_A173"
    source := ⟨"bhatia-1978", "p. 70"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "Ghar mẽ koii bhii aa sak-taa hai."
    glossedWords := [⟨['G', 'h', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], [⟨['G', 'h', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'ẽ'], ['i', 'n'], [⟨['m', 'ẽ'], ['i', 'n'], none⟩]⟩, ⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['k', 'o', 'i', 'i'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], [⟨['b', 'h', 'i', 'i'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['a', 'a'], ['c', 'o', 'm', 'e'], [⟨['a', 'a'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['s', 'a', 'k', '-', 't', 'a', 'a'], ['c', 'a', 'n', '-', 'I', 'M', 'P', 'F'], [⟨['s', 'a', 'k'], ['c', 'a', 'n'], none⟩, ⟨['t', 'a', 'a'], ['I', 'M', 'P', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'i'], ['i', 's'], [⟨['h', 'a', 'i'], ['i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.22"), ("function", "freeChoice"), ("series", "bhii"), ("method", "description")] }

def tr_A174 : Datum :=
  { id := "haspelmath1997_tr_A174"
    source := ⟨"haspelmath-1997", "(A174)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "San-a biri(si) telefon et-ti. Bil, bakalım, kim."
    glossedWords := [⟨['S', 'a', 'n', '-', 'a'], ['y', 'o', 'u', '-', 'D', 'A', 'T'], [⟨['S', 'a', 'n'], ['y', 'o', 'u'], none⟩, ⟨['a'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['b', 'i', 'r', 'i', '(', 's', 'i', ')'], ['o', 'n', 'e'], [⟨['b', 'i', 'r', 'i', 's', 'i'], ['o', 'n', 'e'], none⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 't', '-', 't', 'i'], ['d', 'o', '-', 'P', 'A', 'S', 'T'], [⟨['e', 't'], ['d', 'o'], none⟩, ⟨['t', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['B', 'i', 'l'], ['k', 'n', 'o', 'w'], [⟨['B', 'i', 'l'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['b', 'a', 'k', 'a', 'l', 'ı', 'm'], ['w', 'e', '\'', 'l', 'l', '.', 's', 'e', 'e'], [⟨['b', 'a', 'k', 'a', 'l', 'ı', 'm'], ['w', 'e', '\'', 'l', 'l', '.', 's', 'e', 'e'], none⟩]⟩, ⟨['k', 'i', 'm'], ['w', 'h', 'o'], [⟨['k', 'i', 'm'], ['w', 'h', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "specificKnown"), ("series", "bir-")] }

def tr_A175_bir : Datum :=
  { id := "haspelmath1997_tr_A175_bir"
    source := ⟨"haspelmath-1997", "(A175)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "San-a biri(si) telefon et-ti. Kim ol-duğ-u-nu bil-m-iyor-um."
    glossedWords := [⟨['S', 'a', 'n', '-', 'a'], ['y', 'o', 'u', '-', 'D', 'A', 'T'], [⟨['S', 'a', 'n'], ['y', 'o', 'u'], none⟩, ⟨['a'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['b', 'i', 'r', 'i', '(', 's', 'i', ')'], ['o', 'n', 'e'], [⟨['b', 'i', 'r', 'i', 's', 'i'], ['o', 'n', 'e'], none⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 't', '-', 't', 'i'], ['d', 'o', '-', 'P', 'A', 'S', 'T'], [⟨['e', 't'], ['d', 'o'], none⟩, ⟨['t', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['K', 'i', 'm'], ['w', 'h', 'o'], [⟨['K', 'i', 'm'], ['w', 'h', 'o'], none⟩]⟩, ⟨['o', 'l', '-', 'd', 'u', 'ğ', '-', 'u', '-', 'n', 'u'], ['b', 'e', '-', 'R', 'E', 'L', '-', '3', 'S', 'G', '-', 'A', 'C', 'C'], [⟨['o', 'l'], ['b', 'e'], none⟩, ⟨['d', 'u', 'ğ'], ['R', 'E', 'L'], some '-'⟩, ⟨['u'], ['3', 'S', 'G'], some '-'⟩, ⟨['n', 'u'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['b', 'i', 'l', '-', 'm', '-', 'i', 'y', 'o', 'r', '-', 'u', 'm'], ['k', 'n', 'o', 'w', '-', 'N', 'E', 'G', '-', 'I', 'M', 'P', 'F', '-', '1', 'S', 'G'], [⟨['b', 'i', 'l'], ['k', 'n', 'o', 'w'], none⟩, ⟨['m'], ['N', 'E', 'G'], some '-'⟩, ⟨['i', 'y', 'o', 'r'], ['I', 'M', 'P', 'F'], some '-'⟩, ⟨['u', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "specificUnknown"), ("series", "bir-")] }

def tr_A175_herhangi : Datum :=
  { id := "haspelmath1997_tr_A175_herhangi"
    source := ⟨"haspelmath-1997", "(A175)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "San-a herhangi biri telefon et-ti. Kim ol-duğ-u-nu bil-m-iyor-um."
    glossedWords := [⟨['S', 'a', 'n', '-', 'a'], ['y', 'o', 'u', '-', 'D', 'A', 'T'], [⟨['S', 'a', 'n'], ['y', 'o', 'u'], none⟩, ⟨['a'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['h', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['h', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], [⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], none⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 't', '-', 't', 'i'], ['d', 'o', '-', 'P', 'A', 'S', 'T'], [⟨['e', 't'], ['d', 'o'], none⟩, ⟨['t', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['K', 'i', 'm'], ['w', 'h', 'o'], [⟨['K', 'i', 'm'], ['w', 'h', 'o'], none⟩]⟩, ⟨['o', 'l', '-', 'd', 'u', 'ğ', '-', 'u', '-', 'n', 'u'], ['b', 'e', '-', 'R', 'E', 'L', '-', '3', 'S', 'G', '-', 'A', 'C', 'C'], [⟨['o', 'l'], ['b', 'e'], none⟩, ⟨['d', 'u', 'ğ'], ['R', 'E', 'L'], some '-'⟩, ⟨['u'], ['3', 'S', 'G'], some '-'⟩, ⟨['n', 'u'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['b', 'i', 'l', '-', 'm', '-', 'i', 'y', 'o', 'r', '-', 'u', 'm'], ['k', 'n', 'o', 'w', '-', 'N', 'E', 'G', '-', 'I', 'M', 'P', 'F', '-', '1', 'S', 'G'], [⟨['b', 'i', 'l'], ['k', 'n', 'o', 'w'], none⟩, ⟨['m'], ['N', 'E', 'G'], some '-'⟩, ⟨['i', 'y', 'o', 'r'], ['I', 'M', 'P', 'F'], some '-'⟩, ⟨['u', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "specificUnknown"), ("series", "herhangi")] }

def tr_A176_herhangi : Datum :=
  { id := "haspelmath1997_tr_A176_herhangi"
    source := ⟨"haspelmath-1997", "(A176)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Herhangi bir yer-e telefon et!"
    glossedWords := [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r'], ['o', 'n', 'e'], [⟨['b', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['y', 'e', 'r', '-', 'e'], ['p', 'l', 'a', 'c', 'e', '-', 'D', 'A', 'T'], [⟨['y', 'e', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['e'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 't'], ['d', 'o', '(', 'I', 'M', 'P', 'V', ')'], [⟨['e', 't'], ['d', 'o', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "irrealis"), ("series", "herhangi")] }

def tr_A176_bir : Datum :=
  { id := "haspelmath1997_tr_A176_bir"
    source := ⟨"haspelmath-1997", "(A176)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Bir yer-e telefon et!"
    glossedWords := [⟨['B', 'i', 'r'], ['o', 'n', 'e'], [⟨['B', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['y', 'e', 'r', '-', 'e'], ['p', 'l', 'a', 'c', 'e', '-', 'D', 'A', 'T'], [⟨['y', 'e', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['e'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 't'], ['d', 'o', '(', 'I', 'M', 'P', 'V', ')'], [⟨['e', 't'], ['d', 'o', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "irrealis"), ("series", "bir-")] }

def tr_A177a_herhangi : Datum :=
  { id := "haspelmath1997_tr_A177a_herhangi"
    source := ⟨"haspelmath-1997", "(A177a)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Herhangi bir şey duy-du-n mu?"
    glossedWords := [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r'], ['o', 'n', 'e'], [⟨['b', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], [⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['d', 'u', 'y', '-', 'd', 'u', '-', 'n'], ['h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G'], [⟨['d', 'u', 'y'], ['h', 'e', 'a', 'r'], none⟩, ⟨['d', 'u'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['m', 'u'], ['Q'], [⟨['m', 'u'], ['Q'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "question"), ("series", "herhangi")] }

def tr_A177a_bir : Datum :=
  { id := "haspelmath1997_tr_A177a_bir"
    source := ⟨"haspelmath-1997", "(A177a)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Bir şey duy-du-n mu?"
    glossedWords := [⟨['B', 'i', 'r'], ['o', 'n', 'e'], [⟨['B', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], [⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['d', 'u', 'y', '-', 'd', 'u', '-', 'n'], ['h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G'], [⟨['d', 'u', 'y'], ['h', 'e', 'a', 'r'], none⟩, ⟨['d', 'u'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['m', 'u'], ['Q'], [⟨['m', 'u'], ['Q'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "question"), ("series", "bir-")] }

def tr_A177a_hic : Datum :=
  { id := "haspelmath1997_tr_A177a_hic"
    source := ⟨"haspelmath-1997", "(A177a)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Hiç bir şey duy-du-n mu?"
    glossedWords := [⟨['H', 'i', 'ç'], ['I', 'N', 'D', 'E', 'F'], [⟨['H', 'i', 'ç'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['b', 'i', 'r'], ['o', 'n', 'e'], [⟨['b', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], [⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['d', 'u', 'y', '-', 'd', 'u', '-', 'n'], ['h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G'], [⟨['d', 'u', 'y'], ['h', 'e', 'a', 'r'], none⟩, ⟨['d', 'u'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['m', 'u'], ['Q'], [⟨['m', 'u'], ['Q'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "question"), ("series", "hiç")] }

def tr_A177b_herhangi : Datum :=
  { id := "haspelmath1997_tr_A177b_herhangi"
    source := ⟨"haspelmath-1997", "(A177b)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Herhangi biri telefon ed-er-se, ban-a hemen söyle."
    glossedWords := [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], [⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], none⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 'd', '-', 'e', 'r', '-', 's', 'e'], ['d', 'o', '-', 'A', 'O', 'R', '-', 'C', 'O', 'N', 'D'], [⟨['e', 'd'], ['d', 'o'], none⟩, ⟨['e', 'r'], ['A', 'O', 'R'], some '-'⟩, ⟨['s', 'e'], ['C', 'O', 'N', 'D'], some '-'⟩]⟩, ⟨['b', 'a', 'n', '-', 'a'], ['I', '-', 'D', 'A', 'T'], [⟨['b', 'a', 'n'], ['I'], none⟩, ⟨['a'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['h', 'e', 'm', 'e', 'n'], ['s', 't', 'r', 'a', 'i', 'g', 'h', 't', '.', 'a', 'w', 'a', 'y'], [⟨['h', 'e', 'm', 'e', 'n'], ['s', 't', 'r', 'a', 'i', 'g', 'h', 't', '.', 'a', 'w', 'a', 'y'], none⟩]⟩, ⟨['s', 'ö', 'y', 'l', 'e'], ['s', 'a', 'y', '(', 'I', 'M', 'P', 'V', ')'], [⟨['s', 'ö', 'y', 'l', 'e'], ['s', 'a', 'y', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "conditional"), ("series", "herhangi")] }

def tr_A177b_bir : Datum :=
  { id := "haspelmath1997_tr_A177b_bir"
    source := ⟨"haspelmath-1997", "(A177b)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Biri telefon ed-er-se, ban-a hemen söyle."
    glossedWords := [⟨['B', 'i', 'r', 'i'], ['o', 'n', 'e'], [⟨['B', 'i', 'r', 'i'], ['o', 'n', 'e'], none⟩]⟩, ⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], [⟨['t', 'e', 'l', 'e', 'f', 'o', 'n'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 'd', '-', 'e', 'r', '-', 's', 'e'], ['d', 'o', '-', 'A', 'O', 'R', '-', 'C', 'O', 'N', 'D'], [⟨['e', 'd'], ['d', 'o'], none⟩, ⟨['e', 'r'], ['A', 'O', 'R'], some '-'⟩, ⟨['s', 'e'], ['C', 'O', 'N', 'D'], some '-'⟩]⟩, ⟨['b', 'a', 'n', '-', 'a'], ['I', '-', 'D', 'A', 'T'], [⟨['b', 'a', 'n'], ['I'], none⟩, ⟨['a'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['h', 'e', 'm', 'e', 'n'], ['s', 't', 'r', 'a', 'i', 'g', 'h', 't', '.', 'a', 'w', 'a', 'y'], [⟨['h', 'e', 'm', 'e', 'n'], ['s', 't', 'r', 'a', 'i', 'g', 'h', 't', '.', 'a', 'w', 'a', 'y'], none⟩]⟩, ⟨['s', 'ö', 'y', 'l', 'e'], ['s', 'a', 'y', '(', 'I', 'M', 'P', 'V', ')'], [⟨['s', 'ö', 'y', 'l', 'e'], ['s', 'a', 'y', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "conditional"), ("series", "bir-")] }

def tr_A178_kimse : Datum :=
  { id := "haspelmath1997_tr_A178_kimse"
    source := ⟨"haspelmath-1997", "(A178)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Kimse-nin gel-me-si gerekli değil."
    glossedWords := [⟨['K', 'i', 'm', 's', 'e', '-', 'n', 'i', 'n'], ['a', 'n', 'y', 'o', 'n', 'e', '-', 'G', 'E', 'N'], [⟨['K', 'i', 'm', 's', 'e'], ['a', 'n', 'y', 'o', 'n', 'e'], none⟩, ⟨['n', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['g', 'e', 'l', '-', 'm', 'e', '-', 's', 'i'], ['c', 'o', 'm', 'e', '-', 'M', 'A', 'S', 'D', '-', '3', 'S', 'G'], [⟨['g', 'e', 'l'], ['c', 'o', 'm', 'e'], none⟩, ⟨['m', 'e'], ['M', 'A', 'S', 'D'], some '-'⟩, ⟨['s', 'i'], ['3', 'S', 'G'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'e', 'k', 'l', 'i'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], [⟨['g', 'e', 'r', 'e', 'k', 'l', 'i'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], none⟩]⟩, ⟨['d', 'e', 'ğ', 'i', 'l'], ['N', 'E', 'G', '.', 'i', 's'], [⟨['d', 'e', 'ğ', 'i', 'l'], ['N', 'E', 'G', '.', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "indirectNeg"), ("item", "kimse")] }

def tr_A178_herhangi : Datum :=
  { id := "haspelmath1997_tr_A178_herhangi"
    source := ⟨"haspelmath-1997", "(A178)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Herhangi biri-nin gel-me-si gerekli değil."
    glossedWords := [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r', 'i', '-', 'n', 'i', 'n'], ['o', 'n', 'e', '-', 'G', 'E', 'N'], [⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], none⟩, ⟨['n', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['g', 'e', 'l', '-', 'm', 'e', '-', 's', 'i'], ['c', 'o', 'm', 'e', '-', 'M', 'A', 'S', 'D', '-', '3', 'S', 'G'], [⟨['g', 'e', 'l'], ['c', 'o', 'm', 'e'], none⟩, ⟨['m', 'e'], ['M', 'A', 'S', 'D'], some '-'⟩, ⟨['s', 'i'], ['3', 'S', 'G'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'e', 'k', 'l', 'i'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], [⟨['g', 'e', 'r', 'e', 'k', 'l', 'i'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], none⟩]⟩, ⟨['d', 'e', 'ğ', 'i', 'l'], ['N', 'E', 'G', '.', 'i', 's'], [⟨['d', 'e', 'ğ', 'i', 'l'], ['N', 'E', 'G', '.', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "indirectNeg"), ("series", "herhangi")] }

def tr_A178_hic : Datum :=
  { id := "haspelmath1997_tr_A178_hic"
    source := ⟨"haspelmath-1997", "(A178)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Hiç kimse-nin gel-me-si gerekli değil."
    glossedWords := [⟨['H', 'i', 'ç'], ['I', 'N', 'D', 'E', 'F'], [⟨['H', 'i', 'ç'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'i', 'm', 's', 'e', '-', 'n', 'i', 'n'], ['a', 'n', 'y', 'o', 'n', 'e', '-', 'G', 'E', 'N'], [⟨['k', 'i', 'm', 's', 'e'], ['a', 'n', 'y', 'o', 'n', 'e'], none⟩, ⟨['n', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['g', 'e', 'l', '-', 'm', 'e', '-', 's', 'i'], ['c', 'o', 'm', 'e', '-', 'M', 'A', 'S', 'D', '-', '3', 'S', 'G'], [⟨['g', 'e', 'l'], ['c', 'o', 'm', 'e'], none⟩, ⟨['m', 'e'], ['M', 'A', 'S', 'D'], some '-'⟩, ⟨['s', 'i'], ['3', 'S', 'G'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'e', 'k', 'l', 'i'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], [⟨['g', 'e', 'r', 'e', 'k', 'l', 'i'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], none⟩]⟩, ⟨['d', 'e', 'ğ', 'i', 'l'], ['N', 'E', 'G', '.', 'i', 's'], [⟨['d', 'e', 'ğ', 'i', 'l'], ['N', 'E', 'G', '.', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "indirectNeg"), ("series", "hiç")] }

def tr_A179_hic : Datum :=
  { id := "haspelmath1997_tr_A179_hic"
    source := ⟨"haspelmath-1997", "(A179)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Hiç bir şey gör-me-di-m."
    glossedWords := [⟨['H', 'i', 'ç'], ['I', 'N', 'D', 'E', 'F'], [⟨['H', 'i', 'ç'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['b', 'i', 'r'], ['o', 'n', 'e'], [⟨['b', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], [⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['g', 'ö', 'r', '-', 'm', 'e', '-', 'd', 'i', '-', 'm'], ['s', 'e', 'e', '-', 'N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['g', 'ö', 'r'], ['s', 'e', 'e'], none⟩, ⟨['m', 'e'], ['N', 'E', 'G'], some '-'⟩, ⟨['d', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['m'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "directNeg"), ("series", "hiç")] }

def tr_A179_herhangi : Datum :=
  { id := "haspelmath1997_tr_A179_herhangi"
    source := ⟨"haspelmath-1997", "(A179)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Herhangi bir şey gör-me-di-m."
    glossedWords := [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r'], ['o', 'n', 'e'], [⟨['b', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], [⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['g', 'ö', 'r', '-', 'm', 'e', '-', 'd', 'i', '-', 'm'], ['s', 'e', 'e', '-', 'N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['g', 'ö', 'r'], ['s', 'e', 'e'], none⟩, ⟨['m', 'e'], ['N', 'E', 'G'], some '-'⟩, ⟨['d', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['m'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "directNeg"), ("series", "herhangi")] }

def tr_A179_bir : Datum :=
  { id := "haspelmath1997_tr_A179_bir"
    source := ⟨"haspelmath-1997", "(A179)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Bir şey gör-me-di-m."
    glossedWords := [⟨['B', 'i', 'r'], ['o', 'n', 'e'], [⟨['B', 'i', 'r'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], [⟨['ş', 'e', 'y'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['g', 'ö', 'r', '-', 'm', 'e', '-', 'd', 'i', '-', 'm'], ['s', 'e', 'e', '-', 'N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['g', 'ö', 'r'], ['s', 'e', 'e'], none⟩, ⟨['m', 'e'], ['N', 'E', 'G'], some '-'⟩, ⟨['d', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['m'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "directNeg"), ("series", "bir-")] }

def tr_A180 : Datum :=
  { id := "haspelmath1997_tr_A180"
    source := ⟨"haspelmath-1997", "(A180)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Herhangi biri bu problem-i çöz-ebil-ir."
    glossedWords := [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['H', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], [⟨['b', 'i', 'r', 'i'], ['o', 'n', 'e'], none⟩]⟩, ⟨['b', 'u'], ['t', 'h', 'i', 's'], [⟨['b', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'i'], ['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'A', 'C', 'C'], [⟨['p', 'r', 'o', 'b', 'l', 'e', 'm'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩, ⟨['i'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['ç', 'ö', 'z', '-', 'e', 'b', 'i', 'l', '-', 'i', 'r'], ['s', 'o', 'l', 'v', 'e', '-', 'A', 'B', 'I', 'L', '-', 'A', 'O', 'R', '(', '3', 'S', 'G', ')'], [⟨['ç', 'ö', 'z'], ['s', 'o', 'l', 'v', 'e'], none⟩, ⟨['e', 'b', 'i', 'l'], ['A', 'B', 'I', 'L'], some '-'⟩, ⟨['i', 'r'], ['A', 'O', 'R', '(', '3', 'S', 'G', ')'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "freeChoice"), ("series", "herhangi")] }

def tr_A181 : Datum :=
  { id := "haspelmath1997_tr_A181"
    source := ⟨"haspelmath-1997", "(A181)"⟩
    method := some .elicitation
    language := "nucl1301"
    primaryText := "Murat sınıf-ın-da-ki herhangi birin-den daha hızlı koş-ar."
    glossedWords := [⟨['M', 'u', 'r', 'a', 't'], ['M', 'u', 'r', 'a', 't'], [⟨['M', 'u', 'r', 'a', 't'], ['M', 'u', 'r', 'a', 't'], none⟩]⟩, ⟨['s', 'ı', 'n', 'ı', 'f', '-', 'ı', 'n', '-', 'd', 'a', '-', 'k', 'i'], ['c', 'l', 'a', 's', 's', '-', '3', 'S', 'G', '-', 'L', 'O', 'C', '-', 'A', 'T', 'T', 'R'], [⟨['s', 'ı', 'n', 'ı', 'f'], ['c', 'l', 'a', 's', 's'], none⟩, ⟨['ı', 'n'], ['3', 'S', 'G'], some '-'⟩, ⟨['d', 'a'], ['L', 'O', 'C'], some '-'⟩, ⟨['k', 'i'], ['A', 'T', 'T', 'R'], some '-'⟩]⟩, ⟨['h', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], [⟨['h', 'e', 'r', 'h', 'a', 'n', 'g', 'i'], ['a', 'n', 'y'], none⟩]⟩, ⟨['b', 'i', 'r', 'i', 'n', '-', 'd', 'e', 'n'], ['o', 'n', 'e', '-', 'A', 'B', 'L'], [⟨['b', 'i', 'r', 'i', 'n'], ['o', 'n', 'e'], none⟩, ⟨['d', 'e', 'n'], ['A', 'B', 'L'], some '-'⟩]⟩, ⟨['d', 'a', 'h', 'a'], ['m', 'o', 'r', 'e'], [⟨['d', 'a', 'h', 'a'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['h', 'ı', 'z', 'l', 'ı'], ['f', 'a', 's', 't'], [⟨['h', 'ı', 'z', 'l', 'ı'], ['f', 'a', 's', 't'], none⟩]⟩, ⟨['k', 'o', 'ş', '-', 'a', 'r'], ['r', 'u', 'n', '-', 'A', 'O', 'R'], [⟨['k', 'o', 'ş'], ['r', 'u', 'n'], none⟩, ⟨['a', 'r'], ['A', 'O', 'R'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.23"), ("function", "comparative"), ("series", "herhangi")] }

def hu_A196 : Datum :=
  { id := "haspelmath1997_hu_A196"
    source := ⟨"haspelmath-1997", "(A196)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Vala-hol már talál-koz-t-unk."
    glossedWords := [⟨['V', 'a', 'l', 'a', '-', 'h', 'o', 'l'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'e', 'r', 'e'], [⟨['V', 'a', 'l', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['h', 'o', 'l'], ['w', 'h', 'e', 'r', 'e'], some '-'⟩]⟩, ⟨['m', 'á', 'r'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], [⟨['m', 'á', 'r'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], none⟩]⟩, ⟨['t', 'a', 'l', 'á', 'l', '-', 'k', 'o', 'z', '-', 't', '-', 'u', 'n', 'k'], ['m', 'e', 'e', 't', '-', 'R', 'E', 'F', 'L', '-', 'P', 'A', 'S', 'T', '-', '1', 'P', 'L'], [⟨['t', 'a', 'l', 'á', 'l'], ['m', 'e', 'e', 't'], none⟩, ⟨['k', 'o', 'z'], ['R', 'E', 'F', 'L'], some '-'⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['u', 'n', 'k'], ['1', 'P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "specificUnknown"), ("series", "vala-")] }

def hu_A197 : Datum :=
  { id := "haspelmath1997_hu_A197"
    source := ⟨"haspelmath-1997", "(A197)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Mester, lát-ánk vala-ki-t, a ki a te nev-ed-del ördög-ök-et űz."
    glossedWords := [⟨['M', 'e', 's', 't', 'e', 'r'], ['m', 'a', 's', 't', 'e', 'r'], [⟨['M', 'e', 's', 't', 'e', 'r'], ['m', 'a', 's', 't', 'e', 'r'], none⟩]⟩, ⟨['l', 'á', 't', '-', 'á', 'n', 'k'], ['s', 'e', 'e', '-', '1', 'P', 'L'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['á', 'n', 'k'], ['1', 'P', 'L'], some '-'⟩]⟩, ⟨['v', 'a', 'l', 'a', '-', 'k', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'o', '-', 'A', 'C', 'C'], [⟨['v', 'a', 'l', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'i'], ['w', 'h', 'o'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['a', ' ', 'k', 'i'], ['w', 'h', 'o'], [⟨['a', ' ', 'k', 'i'], ['w', 'h', 'o'], none⟩]⟩, ⟨['a'], ['A', 'R', 'T'], [⟨['a'], ['A', 'R', 'T'], none⟩]⟩, ⟨['t', 'e'], ['y', 'o', 'u'], [⟨['t', 'e'], ['y', 'o', 'u'], none⟩]⟩, ⟨['n', 'e', 'v', '-', 'e', 'd', '-', 'd', 'e', 'l'], ['n', 'a', 'm', 'e', '-', '2', 'S', 'G', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['n', 'e', 'v'], ['n', 'a', 'm', 'e'], none⟩, ⟨['e', 'd'], ['2', 'S', 'G'], some '-'⟩, ⟨['d', 'e', 'l'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['ö', 'r', 'd', 'ö', 'g', '-', 'ö', 'k', '-', 'e', 't'], ['d', 'e', 'v', 'i', 'l', '-', 'P', 'L', '-', 'A', 'C', 'C'], [⟨['ö', 'r', 'd', 'ö', 'g'], ['d', 'e', 'v', 'i', 'l'], none⟩, ⟨['ö', 'k'], ['P', 'L'], some '-'⟩, ⟨['e', 't'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['ű', 'z'], ['d', 'r', 'i', 'v', 'e'], [⟨['ű', 'z'], ['d', 'r', 'i', 'v', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "specificKnown"), ("series", "vala-")] }

def hu_A198 : Datum :=
  { id := "haspelmath1997_hu_A198"
    source := ⟨"haspelmath-1997", "(A198)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Majd csak meglesz-ünk vala-hogy."
    glossedWords := [⟨['M', 'a', 'j', 'd'], ['l', 'a', 't', 'e', 'r'], [⟨['M', 'a', 'j', 'd'], ['l', 'a', 't', 'e', 'r'], none⟩]⟩, ⟨['c', 's', 'a', 'k'], ['o', 'n', 'l', 'y'], [⟨['c', 's', 'a', 'k'], ['o', 'n', 'l', 'y'], none⟩]⟩, ⟨['m', 'e', 'g', 'l', 'e', 's', 'z', '-', 'ü', 'n', 'k'], ['m', 'a', 'n', 'a', 'g', 'e', '-', '1', 'P', 'L'], [⟨['m', 'e', 'g', 'l', 'e', 's', 'z'], ['m', 'a', 'n', 'a', 'g', 'e'], none⟩, ⟨['ü', 'n', 'k'], ['1', 'P', 'L'], some '-'⟩]⟩, ⟨['v', 'a', 'l', 'a', '-', 'h', 'o', 'g', 'y'], ['I', 'N', 'D', 'E', 'F', '-', 'h', 'o', 'w'], [⟨['v', 'a', 'l', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['h', 'o', 'g', 'y'], ['h', 'o', 'w'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "irrealis"), ("series", "vala-")] }

def hu_A199a : Datum :=
  { id := "haspelmath1997_hu_A199a"
    source := ⟨"haspelmath-1997", "(A199a)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Nem lát-t-am sem-mi-t."
    glossedWords := [⟨['N', 'e', 'm'], ['N', 'E', 'G'], [⟨['N', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['l', 'á', 't', '-', 't', '-', 'a', 'm'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['a', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩, ⟨['s', 'e', 'm', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['s', 'e', 'm'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "directNeg"), ("series", "sem-")] }

def hu_A199a_akar : Datum :=
  { id := "haspelmath1997_hu_A199a_akar"
    source := ⟨"haspelmath-1997", "(A199a)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Nem lát-t-am akár-mi-t."
    glossedWords := [⟨['N', 'e', 'm'], ['N', 'E', 'G'], [⟨['N', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['l', 'á', 't', '-', 't', '-', 'a', 'm'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['a', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩, ⟨['a', 'k', 'á', 'r', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['a', 'k', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.26"), ("function", "directNeg"), ("series", "akár-")] }

def hu_A199a_bar : Datum :=
  { id := "haspelmath1997_hu_A199a_bar"
    source := ⟨"haspelmath-1997", "(A199a)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Nem lát-t-am bár-mi-t."
    glossedWords := [⟨['N', 'e', 'm'], ['N', 'E', 'G'], [⟨['N', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['l', 'á', 't', '-', 't', '-', 'a', 'm'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['a', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩, ⟨['b', 'á', 'r', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['b', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.26"), ("function", "directNeg"), ("series", "bár-")] }

def hu_A199b : Datum :=
  { id := "haspelmath1997_hu_A199b"
    source := ⟨"haspelmath-1997", "(A199b)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Sen-ki-nek sem-mi-t sem szólának."
    glossedWords := [⟨['S', 'e', 'n', '-', 'k', 'i', '-', 'n', 'e', 'k'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'o', '-', 'D', 'A', 'T'], [⟨['S', 'e', 'n'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'i'], ['w', 'h', 'o'], some '-'⟩, ⟨['n', 'e', 'k'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['s', 'e', 'm', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['s', 'e', 'm'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['s', 'e', 'm'], ['N', 'E', 'G'], [⟨['s', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['s', 'z', 'ó', 'l', 'á', 'n', 'a', 'k'], ['s', 'a', 'y', ':', '3', 'P', 'L'], [⟨['s', 'z', 'ó', 'l', 'á', 'n', 'a', 'k'], ['s', 'a', 'y', ':', '3', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "directNeg"), ("series", "sem-")] }

def hu_A200 : Datum :=
  { id := "haspelmath1997_hu_A200"
    source := ⟨"haspelmath-1997", "(A200)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Akár-ki tanul-hat-ott."
    glossedWords := [⟨['A', 'k', 'á', 'r', '-', 'k', 'i'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'o'], [⟨['A', 'k', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'i'], ['w', 'h', 'o'], some '-'⟩]⟩, ⟨['t', 'a', 'n', 'u', 'l', '-', 'h', 'a', 't', '-', 'o', 't', 't'], ['l', 'e', 'a', 'r', 'n', '-', 'P', 'O', 'T', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], [⟨['t', 'a', 'n', 'u', 'l'], ['l', 'e', 'a', 'r', 'n'], none⟩, ⟨['h', 'a', 't'], ['P', 'O', 'T'], some '-'⟩, ⟨['o', 't', 't'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "freeChoice"), ("series", "akár-")] }

def hu_A201_akar : Datum :=
  { id := "haspelmath1997_hu_A201_akar"
    source := ⟨"haspelmath-1997", "(A201)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Itt jobb a klíma, mint akár-hol Európá-ban."
    glossedWords := [⟨['I', 't', 't'], ['h', 'e', 'r', 'e'], [⟨['I', 't', 't'], ['h', 'e', 'r', 'e'], none⟩]⟩, ⟨['j', 'o', 'b', 'b'], ['b', 'e', 't', 't', 'e', 'r'], [⟨['j', 'o', 'b', 'b'], ['b', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['a'], ['A', 'R', 'T'], [⟨['a'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'l', 'í', 'm', 'a'], ['c', 'l', 'i', 'm', 'a', 't', 'e'], [⟨['k', 'l', 'í', 'm', 'a'], ['c', 'l', 'i', 'm', 'a', 't', 'e'], none⟩]⟩, ⟨['m', 'i', 'n', 't'], ['t', 'h', 'a', 'n'], [⟨['m', 'i', 'n', 't'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['a', 'k', 'á', 'r', '-', 'h', 'o', 'l'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'e', 'r', 'e'], [⟨['a', 'k', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['h', 'o', 'l'], ['w', 'h', 'e', 'r', 'e'], some '-'⟩]⟩, ⟨['E', 'u', 'r', 'ó', 'p', 'á', '-', 'b', 'a', 'n'], ['E', 'u', 'r', 'o', 'p', 'e', '-', 'I', 'N', 'E', 'S', 'S'], [⟨['E', 'u', 'r', 'ó', 'p', 'á'], ['E', 'u', 'r', 'o', 'p', 'e'], none⟩, ⟨['b', 'a', 'n'], ['I', 'N', 'E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "comparative"), ("series", "akár-")] }

def hu_A201_bar : Datum :=
  { id := "haspelmath1997_hu_A201_bar"
    source := ⟨"haspelmath-1997", "(A201)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Itt jobb a klíma, mint bár-hol Európá-ban."
    glossedWords := [⟨['I', 't', 't'], ['h', 'e', 'r', 'e'], [⟨['I', 't', 't'], ['h', 'e', 'r', 'e'], none⟩]⟩, ⟨['j', 'o', 'b', 'b'], ['b', 'e', 't', 't', 'e', 'r'], [⟨['j', 'o', 'b', 'b'], ['b', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['a'], ['A', 'R', 'T'], [⟨['a'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'l', 'í', 'm', 'a'], ['c', 'l', 'i', 'm', 'a', 't', 'e'], [⟨['k', 'l', 'í', 'm', 'a'], ['c', 'l', 'i', 'm', 'a', 't', 'e'], none⟩]⟩, ⟨['m', 'i', 'n', 't'], ['t', 'h', 'a', 'n'], [⟨['m', 'i', 'n', 't'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['b', 'á', 'r', '-', 'h', 'o', 'l'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'e', 'r', 'e'], [⟨['b', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['h', 'o', 'l'], ['w', 'h', 'e', 'r', 'e'], some '-'⟩]⟩, ⟨['E', 'u', 'r', 'ó', 'p', 'á', '-', 'b', 'a', 'n'], ['E', 'u', 'r', 'o', 'p', 'e', '-', 'I', 'N', 'E', 'S', 'S'], [⟨['E', 'u', 'r', 'ó', 'p', 'á'], ['E', 'u', 'r', 'o', 'p', 'e'], none⟩, ⟨['b', 'a', 'n'], ['I', 'N', 'E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "comparative"), ("series", "bár-")] }

def hu_A202_vala : Datum :=
  { id := "haspelmath1997_hu_A202_vala"
    source := ⟨"haspelmath-1997", "(A202)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Nem hisz-em, hogy vala-ki lát-t-a volna."
    glossedWords := [⟨['N', 'e', 'm'], ['N', 'E', 'G'], [⟨['N', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['h', 'i', 's', 'z', '-', 'e', 'm'], ['t', 'h', 'i', 'n', 'k', '-', '1', 'S', 'G'], [⟨['h', 'i', 's', 'z'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['e', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩, ⟨['h', 'o', 'g', 'y'], ['t', 'h', 'a', 't'], [⟨['h', 'o', 'g', 'y'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'a', 'l', 'a', '-', 'k', 'i'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'o'], [⟨['v', 'a', 'l', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'i'], ['w', 'h', 'o'], some '-'⟩]⟩, ⟨['l', 'á', 't', '-', 't', '-', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '3', 'S', 'G'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['a'], ['3', 'S', 'G'], some '-'⟩]⟩, ⟨['v', 'o', 'l', 'n', 'a'], ['S', 'B', 'J', 'V'], [⟨['v', 'o', 'l', 'n', 'a'], ['S', 'B', 'J', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "indirectNeg"), ("series", "vala-")] }

def hu_A202_bar : Datum :=
  { id := "haspelmath1997_hu_A202_bar"
    source := ⟨"haspelmath-1997", "(A202)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Nem hisz-em, hogy bár-ki lát-t-a volna."
    glossedWords := [⟨['N', 'e', 'm'], ['N', 'E', 'G'], [⟨['N', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['h', 'i', 's', 'z', '-', 'e', 'm'], ['t', 'h', 'i', 'n', 'k', '-', '1', 'S', 'G'], [⟨['h', 'i', 's', 'z'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['e', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩, ⟨['h', 'o', 'g', 'y'], ['t', 'h', 'a', 't'], [⟨['h', 'o', 'g', 'y'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'á', 'r', '-', 'k', 'i'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'o'], [⟨['b', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'i'], ['w', 'h', 'o'], some '-'⟩]⟩, ⟨['l', 'á', 't', '-', 't', '-', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '3', 'S', 'G'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['a'], ['3', 'S', 'G'], some '-'⟩]⟩, ⟨['v', 'o', 'l', 'n', 'a'], ['S', 'B', 'J', 'V'], [⟨['v', 'o', 'l', 'n', 'a'], ['S', 'B', 'J', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "indirectNeg"), ("series", "bár-")] }

def hu_A202_akar : Datum :=
  { id := "haspelmath1997_hu_A202_akar"
    source := ⟨"haspelmath-1997", "(A202)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Nem hisz-em, hogy akár-ki lát-t-a volna."
    glossedWords := [⟨['N', 'e', 'm'], ['N', 'E', 'G'], [⟨['N', 'e', 'm'], ['N', 'E', 'G'], none⟩]⟩, ⟨['h', 'i', 's', 'z', '-', 'e', 'm'], ['t', 'h', 'i', 'n', 'k', '-', '1', 'S', 'G'], [⟨['h', 'i', 's', 'z'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['e', 'm'], ['1', 'S', 'G'], some '-'⟩]⟩, ⟨['h', 'o', 'g', 'y'], ['t', 'h', 'a', 't'], [⟨['h', 'o', 'g', 'y'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['a', 'k', 'á', 'r', '-', 'k', 'i'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'o'], [⟨['a', 'k', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['k', 'i'], ['w', 'h', 'o'], some '-'⟩]⟩, ⟨['l', 'á', 't', '-', 't', '-', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '3', 'S', 'G'], [⟨['l', 'á', 't'], ['s', 'e', 'e'], none⟩, ⟨['t'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['a'], ['3', 'S', 'G'], some '-'⟩]⟩, ⟨['v', 'o', 'l', 'n', 'a'], ['S', 'B', 'J', 'V'], [⟨['v', 'o', 'l', 'n', 'a'], ['S', 'B', 'J', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "indirectNeg"), ("series", "akár-")] }

def hu_A203_bar : Datum :=
  { id := "haspelmath1997_hu_A203_bar"
    source := ⟨"haspelmath-1997", "(A203)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Ha bár-mi-t hall-asz, ébressz fel."
    glossedWords := [⟨['H', 'a'], ['i', 'f'], [⟨['H', 'a'], ['i', 'f'], none⟩]⟩, ⟨['b', 'á', 'r', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['b', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['h', 'a', 'l', 'l', '-', 'a', 's', 'z'], ['h', 'e', 'a', 'r', '-', '2', 'S', 'G'], [⟨['h', 'a', 'l', 'l'], ['h', 'e', 'a', 'r'], none⟩, ⟨['a', 's', 'z'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['é', 'b', 'r', 'e', 's', 's', 'z'], ['w', 'a', 'k', 'e'], [⟨['é', 'b', 'r', 'e', 's', 's', 'z'], ['w', 'a', 'k', 'e'], none⟩]⟩, ⟨['f', 'e', 'l'], ['u', 'p'], [⟨['f', 'e', 'l'], ['u', 'p'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "conditional"), ("series", "bár-")] }

def hu_A203_akar : Datum :=
  { id := "haspelmath1997_hu_A203_akar"
    source := ⟨"haspelmath-1997", "(A203)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Ha akár-mi-t hall-asz, ébressz fel."
    glossedWords := [⟨['H', 'a'], ['i', 'f'], [⟨['H', 'a'], ['i', 'f'], none⟩]⟩, ⟨['a', 'k', 'á', 'r', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['a', 'k', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['h', 'a', 'l', 'l', '-', 'a', 's', 'z'], ['h', 'e', 'a', 'r', '-', '2', 'S', 'G'], [⟨['h', 'a', 'l', 'l'], ['h', 'e', 'a', 'r'], none⟩, ⟨['a', 's', 'z'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['é', 'b', 'r', 'e', 's', 's', 'z'], ['w', 'a', 'k', 'e'], [⟨['é', 'b', 'r', 'e', 's', 's', 'z'], ['w', 'a', 'k', 'e'], none⟩]⟩, ⟨['f', 'e', 'l'], ['u', 'p'], [⟨['f', 'e', 'l'], ['u', 'p'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "conditional"), ("series", "akár-")] }

def hu_A203_vala : Datum :=
  { id := "haspelmath1997_hu_A203_vala"
    source := ⟨"haspelmath-1997", "(A203)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Ha vala-mi-t hall-asz, ébressz fel."
    glossedWords := [⟨['H', 'a'], ['i', 'f'], [⟨['H', 'a'], ['i', 'f'], none⟩]⟩, ⟨['v', 'a', 'l', 'a', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['v', 'a', 'l', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['h', 'a', 'l', 'l', '-', 'a', 's', 'z'], ['h', 'e', 'a', 'r', '-', '2', 'S', 'G'], [⟨['h', 'a', 'l', 'l'], ['h', 'e', 'a', 'r'], none⟩, ⟨['a', 's', 'z'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['é', 'b', 'r', 'e', 's', 's', 'z'], ['w', 'a', 'k', 'e'], [⟨['é', 'b', 'r', 'e', 's', 's', 'z'], ['w', 'a', 'k', 'e'], none⟩]⟩, ⟨['f', 'e', 'l'], ['u', 'p'], [⟨['f', 'e', 'l'], ['u', 'p'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "conditional"), ("series", "vala-")] }

def hu_A204 : Datum :=
  { id := "haspelmath1997_hu_A204"
    source := ⟨"haspelmath-1997", "(A204)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Hall-ott-ál vala-mi-t?"
    glossedWords := [⟨['H', 'a', 'l', 'l', '-', 'o', 't', 't', '-', 'á', 'l'], ['h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G'], [⟨['H', 'a', 'l', 'l'], ['h', 'e', 'a', 'r'], none⟩, ⟨['o', 't', 't'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['á', 'l'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['v', 'a', 'l', 'a', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['v', 'a', 'l', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.26"), ("function", "question"), ("series", "vala-")] }

def hu_A204_akar : Datum :=
  { id := "haspelmath1997_hu_A204_akar"
    source := ⟨"haspelmath-1997", "(A204)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Hall-ott-ál akár-mi-t?"
    glossedWords := [⟨['H', 'a', 'l', 'l', '-', 'o', 't', 't', '-', 'á', 'l'], ['h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G'], [⟨['H', 'a', 'l', 'l'], ['h', 'e', 'a', 'r'], none⟩, ⟨['o', 't', 't'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['á', 'l'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['a', 'k', 'á', 'r', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['a', 'k', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.26"), ("function", "question"), ("series", "akár-")] }

def hu_A204_bar : Datum :=
  { id := "haspelmath1997_hu_A204_bar"
    source := ⟨"haspelmath-1997", "(A204)"⟩
    method := some .elicitation
    language := "hung1274"
    primaryText := "Hall-ott-ál bár-mi-t?"
    glossedWords := [⟨['H', 'a', 'l', 'l', '-', 'o', 't', 't', '-', 'á', 'l'], ['h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G'], [⟨['H', 'a', 'l', 'l'], ['h', 'e', 'a', 'r'], none⟩, ⟨['o', 't', 't'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['á', 'l'], ['2', 'S', 'G'], some '-'⟩]⟩, ⟨['b', 'á', 'r', '-', 'm', 'i', '-', 't'], ['I', 'N', 'D', 'E', 'F', '-', 'w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['b', 'á', 'r'], ['I', 'N', 'D', 'E', 'F'], none⟩, ⟨['m', 'i'], ['w', 'h', 'a', 't'], some '-'⟩, ⟨['t'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.26"), ("function", "question"), ("series", "bár-")] }

def fi_A205a : Datum :=
  { id := "haspelmath1997_fi_A205a"
    source := ⟨"haspelmath-1997", "(A205a)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Joku soitt-i. Arvaa kuka (se oli)?"
    glossedWords := [⟨['J', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['J', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['s', 'o', 'i', 't', 't', '-', 'i'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], [⟨['s', 'o', 'i', 't', 't'], ['c', 'a', 'l', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩]⟩, ⟨['A', 'r', 'v', 'a', 'a'], ['g', 'u', 'e', 's', 's', ':', 'I', 'M', 'P', 'V'], [⟨['A', 'r', 'v', 'a', 'a'], ['g', 'u', 'e', 's', 's', ':', 'I', 'M', 'P', 'V'], none⟩]⟩, ⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], [⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩]⟩, ⟨['(', 's', 'e'], ['i', 't'], [⟨['s', 'e'], ['i', 't'], none⟩]⟩, ⟨['o', 'l', 'i', ')'], ['w', 'a', 's'], [⟨['o', 'l', 'i'], ['w', 'a', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.27"), ("function", "specificKnown"), ("series", "-kin")] }

def fi_A205b : Datum :=
  { id := "haspelmath1997_fi_A205b"
    source := ⟨"haspelmath-1997", "(A205b)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Eräs ystäväni kerto-i sen."
    glossedWords := [⟨['E', 'r', 'ä', 's'], ['c', 'e', 'r', 't', 'a', 'i', 'n'], [⟨['E', 'r', 'ä', 's'], ['c', 'e', 'r', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['y', 's', 't', 'ä', 'v', 'ä', 'n', 'i'], ['f', 'r', 'i', 'e', 'n', 'd'], [⟨['y', 's', 't', 'ä', 'v', 'ä', 'n', 'i'], ['f', 'r', 'i', 'e', 'n', 'd'], none⟩]⟩, ⟨['k', 'e', 'r', 't', 'o', '-', 'i'], ['t', 'e', 'l', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], [⟨['k', 'e', 'r', 't', 'o'], ['t', 'e', 'l', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩]⟩, ⟨['s', 'e', 'n'], ['i', 't'], [⟨['s', 'e', 'n'], ['i', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "specificKnown"), ("series", "eräs")] }

def fi_A206 : Datum :=
  { id := "haspelmath1997_fi_A206"
    source := ⟨"haspelmath-1997", "(A206)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Joku soitt-i, mutta en saa-nut nime-stä selvää."
    glossedWords := [⟨['J', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['J', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['s', 'o', 'i', 't', 't', '-', 'i'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], [⟨['s', 'o', 'i', 't', 't'], ['c', 'a', 'l', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩]⟩, ⟨['m', 'u', 't', 't', 'a'], ['b', 'u', 't'], [⟨['m', 'u', 't', 't', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['e', 'n'], ['N', 'E', 'G', ':', '1', 'S', 'G'], [⟨['e', 'n'], ['N', 'E', 'G', ':', '1', 'S', 'G'], none⟩]⟩, ⟨['s', 'a', 'a', '-', 'n', 'u', 't'], ['g', 'e', 't', '-', 'P', 'A', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n', 'u', 't'], ['P', 'A', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['n', 'i', 'm', 'e', '-', 's', 't', 'ä'], ['n', 'a', 'm', 'e', '-', 'E', 'L', 'A', 'T'], [⟨['n', 'i', 'm', 'e'], ['n', 'a', 'm', 'e'], none⟩, ⟨['s', 't', 'ä'], ['E', 'L', 'A', 'T'], some '-'⟩]⟩, ⟨['s', 'e', 'l', 'v', 'ä', 'ä'], ['c', 'l', 'e', 'a', 'r', ':', 'P', 'R', 'T', 'V'], [⟨['s', 'e', 'l', 'v', 'ä', 'ä'], ['c', 'l', 'e', 'a', 'r', ':', 'P', 'R', 'T', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "specificUnknown"), ("series", "-kin")] }

def fi_A207 : Datum :=
  { id := "haspelmath1997_fi_A207"
    source := ⟨"haspelmath-1997", "(A207)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Hän haluaa mennä naimisiin jonkun kanssa, jolla on tumma tukka."
    glossedWords := [⟨['H', 'ä', 'n'], ['s', 'h', 'e'], [⟨['H', 'ä', 'n'], ['s', 'h', 'e'], none⟩]⟩, ⟨['h', 'a', 'l', 'u', 'a', 'a'], ['w', 'a', 'n', 't', 's'], [⟨['h', 'a', 'l', 'u', 'a', 'a'], ['w', 'a', 'n', 't', 's'], none⟩]⟩, ⟨['m', 'e', 'n', 'n', 'ä'], ['g', 'o'], [⟨['m', 'e', 'n', 'n', 'ä'], ['g', 'o'], none⟩]⟩, ⟨['n', 'a', 'i', 'm', 'i', 's', 'i', 'i', 'n'], ['m', 'a', 'r', 'r', 'i', 'a', 'g', 'e'], [⟨['n', 'a', 'i', 'm', 'i', 's', 'i', 'i', 'n'], ['m', 'a', 'r', 'r', 'i', 'a', 'g', 'e'], none⟩]⟩, ⟨['j', 'o', 'n', 'k', 'u', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'o', 'n', 'k', 'u', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['k', 'a', 'n', 's', 's', 'a'], ['w', 'i', 't', 'h'], [⟨['k', 'a', 'n', 's', 's', 'a'], ['w', 'i', 't', 'h'], none⟩]⟩, ⟨['j', 'o', 'l', 'l', 'a'], ['w', 'h', 'o', '-', 'o', 'n'], []⟩, ⟨['o', 'n'], ['i', 's'], [⟨['o', 'n'], ['i', 's'], none⟩]⟩, ⟨['t', 'u', 'm', 'm', 'a'], ['d', 'a', 'r', 'k'], [⟨['t', 'u', 'm', 'm', 'a'], ['d', 'a', 'r', 'k'], none⟩]⟩, ⟨['t', 'u', 'k', 'k', 'a'], ['h', 'a', 'i', 'r'], [⟨['t', 'u', 'k', 'k', 'a'], ['h', 'a', 'i', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "irrealis"), ("series", "-kin")] }

def fi_A208_kin : Datum :=
  { id := "haspelmath1997_fi_A208_kin"
    source := ⟨"haspelmath-1997", "(A208)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Soitt-i-ko joku?"
    glossedWords := [⟨['S', 'o', 'i', 't', 't', '-', 'i', '-', 'k', 'o'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')', '-', 'Q'], [⟨['S', 'o', 'i', 't', 't'], ['c', 'a', 'l', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩, ⟨['k', 'o'], ['Q'], some '-'⟩]⟩, ⟨['j', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "question"), ("series", "-kin")] }

def fi_A208_kaan : Datum :=
  { id := "haspelmath1997_fi_A208_kaan"
    source := ⟨"haspelmath-1997", "(A208)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Soitt-i-ko kuka-an?"
    glossedWords := [⟨['S', 'o', 'i', 't', 't', '-', 'i', '-', 'k', 'o'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')', '-', 'Q'], [⟨['S', 'o', 'i', 't', 't'], ['c', 'a', 'l', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩, ⟨['k', 'o'], ['Q'], some '-'⟩]⟩, ⟨['k', 'u', 'k', 'a', '-', 'a', 'n'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩, ⟨['a', 'n'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "question"), ("series", "-kaan")] }

def fi_A208_hyvansa : Datum :=
  { id := "haspelmath1997_fi_A208_hyvansa"
    source := ⟨"haspelmath-1997", "(A208)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Soitt-i-ko kuka hyvänsä?"
    glossedWords := [⟨['S', 'o', 'i', 't', 't', '-', 'i', '-', 'k', 'o'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')', '-', 'Q'], [⟨['S', 'o', 'i', 't', 't'], ['c', 'a', 'l', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩, ⟨['k', 'o'], ['Q'], some '-'⟩]⟩, ⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], [⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩]⟩, ⟨['h', 'y', 'v', 'ä', 'n', 's', 'ä'], ['I', 'N', 'D', 'E', 'F'], [⟨['h', 'y', 'v', 'ä', 'n', 's', 'ä'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.27"), ("function", "question"), ("series", "hyvänsä")] }

def fi_A209_kin : Datum :=
  { id := "haspelmath1997_fi_A209_kin"
    source := ⟨"haspelmath-1997", "(A209)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Jos joku soittaa, sano minulle."
    glossedWords := [⟨['J', 'o', 's'], ['i', 'f'], [⟨['J', 'o', 's'], ['i', 'f'], none⟩]⟩, ⟨['j', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'o', 'k', 'u'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['s', 'o', 'i', 't', 't', 'a', 'a'], ['c', 'a', 'l', 'l', 's'], [⟨['s', 'o', 'i', 't', 't', 'a', 'a'], ['c', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['s', 'a', 'n', 'o'], ['t', 'e', 'l', 'l', '(', 'I', 'M', 'P', 'V', ')'], [⟨['s', 'a', 'n', 'o'], ['t', 'e', 'l', 'l', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩, ⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], [⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "conditional"), ("series", "-kin")] }

def fi_A209_hyvansa : Datum :=
  { id := "haspelmath1997_fi_A209_hyvansa"
    source := ⟨"haspelmath-1997", "(A209)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Jos kuka hyvänsä soittaa, sano minulle."
    glossedWords := [⟨['J', 'o', 's'], ['i', 'f'], [⟨['J', 'o', 's'], ['i', 'f'], none⟩]⟩, ⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], [⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩]⟩, ⟨['h', 'y', 'v', 'ä', 'n', 's', 'ä'], ['I', 'N', 'D', 'E', 'F'], [⟨['h', 'y', 'v', 'ä', 'n', 's', 'ä'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['s', 'o', 'i', 't', 't', 'a', 'a'], ['c', 'a', 'l', 'l', 's'], [⟨['s', 'o', 'i', 't', 't', 'a', 'a'], ['c', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['s', 'a', 'n', 'o'], ['t', 'e', 'l', 'l', '(', 'I', 'M', 'P', 'V', ')'], [⟨['s', 'a', 'n', 'o'], ['t', 'e', 'l', 'l', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩, ⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], [⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "conditional"), ("series", "hyvänsä")] }

def fi_A209_kaan : Datum :=
  { id := "haspelmath1997_fi_A209_kaan"
    source := ⟨"haspelmath-1997", "(A209)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Jos kuka-an soittaa, sano minulle."
    glossedWords := [⟨['J', 'o', 's'], ['i', 'f'], [⟨['J', 'o', 's'], ['i', 'f'], none⟩]⟩, ⟨['k', 'u', 'k', 'a', '-', 'a', 'n'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['k', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩, ⟨['a', 'n'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['s', 'o', 'i', 't', 't', 'a', 'a'], ['c', 'a', 'l', 'l', 's'], [⟨['s', 'o', 'i', 't', 't', 'a', 'a'], ['c', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['s', 'a', 'n', 'o'], ['t', 'e', 'l', 'l', '(', 'I', 'M', 'P', 'V', ')'], [⟨['s', 'a', 'n', 'o'], ['t', 'e', 'l', 'l', '(', 'I', 'M', 'P', 'V', ')'], none⟩]⟩, ⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], [⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.27"), ("function", "conditional"), ("series", "-kaan")] }

def fi_A210 : Datum :=
  { id := "haspelmath1997_fi_A210"
    source := ⟨"haspelmath-1997", "(A210)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Kuka-an ei kerto-nut minulle mitä-än."
    glossedWords := [⟨['K', 'u', 'k', 'a', '-', 'a', 'n'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['K', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩, ⟨['a', 'n'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['e', 'i'], ['N', 'E', 'G', ':', '3', 'S', 'G'], [⟨['e', 'i'], ['N', 'E', 'G', ':', '3', 'S', 'G'], none⟩]⟩, ⟨['k', 'e', 'r', 't', 'o', '-', 'n', 'u', 't'], ['t', 'e', 'l', 'l', '-', 'P', 'A', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['k', 'e', 'r', 't', 'o'], ['t', 'e', 'l', 'l'], none⟩, ⟨['n', 'u', 't'], ['P', 'A', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], [⟨['m', 'i', 'n', 'u', 'l', 'l', 'e'], ['I', ':', 'o', 'n'], none⟩]⟩, ⟨['m', 'i', 't', 'ä', '-', 'ä', 'n'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'i', 't', 'ä'], ['w', 'h', 'a', 't'], none⟩, ⟨['ä', 'n'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "directNeg"), ("series", "-kaan")] }

def fi_A211 : Datum :=
  { id := "haspelmath1997_fi_A211"
    source := ⟨"haspelmath-1997", "(A211)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Epäilen että poika varast-i mitä-än."
    glossedWords := [⟨['E', 'p', 'ä', 'i', 'l', 'e', 'n'], ['I', ':', 'd', 'o', 'u', 'b', 't'], [⟨['E', 'p', 'ä', 'i', 'l', 'e', 'n'], ['I', ':', 'd', 'o', 'u', 'b', 't'], none⟩]⟩, ⟨['e', 't', 't', 'ä'], ['t', 'h', 'a', 't'], [⟨['e', 't', 't', 'ä'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['p', 'o', 'i', 'k', 'a'], ['b', 'o', 'y'], [⟨['p', 'o', 'i', 'k', 'a'], ['b', 'o', 'y'], none⟩]⟩, ⟨['v', 'a', 'r', 'a', 's', 't', '-', 'i'], ['s', 't', 'e', 'a', 'l', '-', 'P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], [⟨['v', 'a', 'r', 'a', 's', 't'], ['s', 't', 'e', 'a', 'l'], none⟩, ⟨['i'], ['P', 'A', 'S', 'T', '(', '3', 'S', 'G', ')'], some '-'⟩]⟩, ⟨['m', 'i', 't', 'ä', '-', 'ä', 'n'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'i', 't', 'ä'], ['w', 'h', 'a', 't'], none⟩, ⟨['ä', 'n'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "indirectNeg"), ("series", "-kaan")] }

def fi_A212 : Datum :=
  { id := "haspelmath1997_fi_A212"
    source := ⟨"haspelmath-1997", "(A212)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Ilmasto on täällä miellyttävä-mpi kuin missä-än muualla Euroopa-ssa."
    glossedWords := [⟨['I', 'l', 'm', 'a', 's', 't', 'o'], ['c', 'l', 'i', 'm', 'a', 't', 'e'], [⟨['I', 'l', 'm', 'a', 's', 't', 'o'], ['c', 'l', 'i', 'm', 'a', 't', 'e'], none⟩]⟩, ⟨['o', 'n'], ['i', 's'], [⟨['o', 'n'], ['i', 's'], none⟩]⟩, ⟨['t', 'ä', 'ä', 'l', 'l', 'ä'], ['h', 'e', 'r', 'e'], [⟨['t', 'ä', 'ä', 'l', 'l', 'ä'], ['h', 'e', 'r', 'e'], none⟩]⟩, ⟨['m', 'i', 'e', 'l', 'l', 'y', 't', 't', 'ä', 'v', 'ä', '-', 'm', 'p', 'i'], ['p', 'l', 'e', 'a', 's', 'a', 'n', 't', '-', 'C', 'O', 'M', 'P', 'R'], [⟨['m', 'i', 'e', 'l', 'l', 'y', 't', 't', 'ä', 'v', 'ä'], ['p', 'l', 'e', 'a', 's', 'a', 'n', 't'], none⟩, ⟨['m', 'p', 'i'], ['C', 'O', 'M', 'P', 'R'], some '-'⟩]⟩, ⟨['k', 'u', 'i', 'n'], ['t', 'h', 'a', 'n'], [⟨['k', 'u', 'i', 'n'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['m', 'i', 's', 's', 'ä', '-', 'ä', 'n'], ['w', 'h', 'e', 'r', 'e', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'i', 's', 's', 'ä'], ['w', 'h', 'e', 'r', 'e'], none⟩, ⟨['ä', 'n'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['m', 'u', 'u', 'a', 'l', 'l', 'a'], ['e', 'l', 's', 'e'], [⟨['m', 'u', 'u', 'a', 'l', 'l', 'a'], ['e', 'l', 's', 'e'], none⟩]⟩, ⟨['E', 'u', 'r', 'o', 'o', 'p', 'a', '-', 's', 's', 'a'], ['E', 'u', 'r', 'o', 'p', 'e', '-', 'I', 'N', 'E', 'S', 'S'], [⟨['E', 'u', 'r', 'o', 'o', 'p', 'a'], ['E', 'u', 'r', 'o', 'p', 'e'], none⟩, ⟨['s', 's', 'a'], ['I', 'N', 'E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "comparative"), ("series", "-kaan")] }

def fi_A213 : Datum :=
  { id := "haspelmath1997_fi_A213"
    source := ⟨"haspelmath-1997", "(A213)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Kuka tahansa osaa ratkaista tämän ongelman."
    glossedWords := [⟨['K', 'u', 'k', 'a'], ['w', 'h', 'o'], [⟨['K', 'u', 'k', 'a'], ['w', 'h', 'o'], none⟩]⟩, ⟨['t', 'a', 'h', 'a', 'n', 's', 'a'], ['I', 'N', 'D', 'E', 'F'], [⟨['t', 'a', 'h', 'a', 'n', 's', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['o', 's', 'a', 'a'], ['c', 'a', 'n'], [⟨['o', 's', 'a', 'a'], ['c', 'a', 'n'], none⟩]⟩, ⟨['r', 'a', 't', 'k', 'a', 'i', 's', 't', 'a'], ['s', 'o', 'l', 'v', 'e'], [⟨['r', 'a', 't', 'k', 'a', 'i', 's', 't', 'a'], ['s', 'o', 'l', 'v', 'e'], none⟩]⟩, ⟨['t', 'ä', 'm', 'ä', 'n'], ['t', 'h', 'i', 's'], [⟨['t', 'ä', 'm', 'ä', 'n'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['o', 'n', 'g', 'e', 'l', 'm', 'a', 'n'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], [⟨['o', 'n', 'g', 'e', 'l', 'm', 'a', 'n'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "freeChoice"), ("series", "hyvänsä")] }

def fi_A214 : Datum :=
  { id := "haspelmath1997_fi_A214"
    source := ⟨"haspelmath-1997", "(A214)"⟩
    method := some .elicitation
    language := "finn1318"
    primaryText := "Täällä on yhtä mukavaa kuin missä tahansa muualla."
    glossedWords := [⟨['T', 'ä', 'ä', 'l', 'l', 'ä'], ['h', 'e', 'r', 'e'], [⟨['T', 'ä', 'ä', 'l', 'l', 'ä'], ['h', 'e', 'r', 'e'], none⟩]⟩, ⟨['o', 'n'], ['i', 's'], [⟨['o', 'n'], ['i', 's'], none⟩]⟩, ⟨['y', 'h', 't', 'ä'], ['a', 's'], [⟨['y', 'h', 't', 'ä'], ['a', 's'], none⟩]⟩, ⟨['m', 'u', 'k', 'a', 'v', 'a', 'a'], ['p', 'l', 'e', 'a', 's', 'a', 'n', 't'], [⟨['m', 'u', 'k', 'a', 'v', 'a', 'a'], ['p', 'l', 'e', 'a', 's', 'a', 'n', 't'], none⟩]⟩, ⟨['k', 'u', 'i', 'n'], ['a', 's'], [⟨['k', 'u', 'i', 'n'], ['a', 's'], none⟩]⟩, ⟨['m', 'i', 's', 's', 'ä'], ['w', 'h', 'e', 'r', 'e'], [⟨['m', 'i', 's', 's', 'ä'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['t', 'a', 'h', 'a', 'n', 's', 'a'], ['I', 'N', 'D', 'E', 'F'], [⟨['t', 'a', 'h', 'a', 'n', 's', 'a'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['m', 'u', 'u', 'a', 'l', 'l', 'a'], ['e', 'l', 's', 'e'], [⟨['m', 'u', 'u', 'a', 'l', 'l', 'a'], ['e', 'l', 's', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.27"), ("function", "comparative"), ("series", "hyvänsä")] }

def sw_A243a : Datum :=
  { id := "haspelmath1997_sw_A243a"
    source := ⟨"haspelmath-1997", "(A243a)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Mtu a-li-ni-gusa."
    glossedWords := [⟨['M', 't', 'u'], ['m', 'a', 'n'], [⟨['M', 't', 'u'], ['m', 'a', 'n'], none⟩]⟩, ⟨['a', '-', 'l', 'i', '-', 'n', 'i', '-', 'g', 'u', 's', 'a'], ['3', 'S', 'G', '-', 'P', 'A', 'S', 'T', '-', 'm', 'e', '-', 't', 'o', 'u', 'c', 'h'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['l', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'i'], ['m', 'e'], some '-'⟩, ⟨['g', 'u', 's', 'a'], ['t', 'o', 'u', 'c', 'h'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "specificUnknown"), ("series", "generic noun"), ("method", "description")] }

def sw_A243b : Datum :=
  { id := "haspelmath1997_sw_A243b"
    source := ⟨"haspelmath-1997", "(A243b)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "A-na neno la ku-mw-arifu."
    glossedWords := [⟨['A', '-', 'n', 'a'], ['3', 'S', 'G', '-', 'h', 'a', 's'], [⟨['A'], ['3', 'S', 'G'], none⟩, ⟨['n', 'a'], ['h', 'a', 's'], some '-'⟩]⟩, ⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], [⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], none⟩]⟩, ⟨['l', 'a'], ['o', 'f'], [⟨['l', 'a'], ['o', 'f'], none⟩]⟩, ⟨['k', 'u', '-', 'm', 'w', '-', 'a', 'r', 'i', 'f', 'u'], ['I', 'N', 'F', '-', 'h', 'i', 'm', '-', 't', 'e', 'l', 'l'], [⟨['k', 'u'], ['I', 'N', 'F'], none⟩, ⟨['m', 'w'], ['h', 'i', 'm'], some '-'⟩, ⟨['a', 'r', 'i', 'f', 'u'], ['t', 'e', 'l', 'l'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "specificUnknown"), ("series", "generic noun"), ("method", "description")] }

def sw_A244 : Datum :=
  { id := "haspelmath1997_sw_A244"
    source := ⟨"haspelmath-1997", "(A244)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Yesu a-li-mw-ambia ... kwamba a-wa-pe maskini kitu."
    glossedWords := [⟨['Y', 'e', 's', 'u'], ['J', 'e', 's', 'u', 's'], [⟨['Y', 'e', 's', 'u'], ['J', 'e', 's', 'u', 's'], none⟩]⟩, ⟨['a', '-', 'l', 'i', '-', 'm', 'w', '-', 'a', 'm', 'b', 'i', 'a'], ['3', 'S', 'G', '-', 'P', 'A', 'S', 'T', '-', 'h', 'i', 'm', '-', 't', 'e', 'l', 'l'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['l', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['m', 'w'], ['h', 'i', 'm'], some '-'⟩, ⟨['a', 'm', 'b', 'i', 'a'], ['t', 'e', 'l', 'l'], some '-'⟩]⟩, ⟨['k', 'w', 'a', 'm', 'b', 'a'], ['t', 'h', 'a', 't'], [⟨['k', 'w', 'a', 'm', 'b', 'a'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['a', '-', 'w', 'a', '-', 'p', 'e'], ['3', 'S', 'G', '-', 't', 'h', 'e', 'm', '-', 'g', 'i', 'v', 'e', ':', 'S', 'B', 'J', 'V'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['w', 'a'], ['t', 'h', 'e', 'm'], some '-'⟩, ⟨['p', 'e'], ['g', 'i', 'v', 'e', ':', 'S', 'B', 'J', 'V'], some '-'⟩]⟩, ⟨['m', 'a', 's', 'k', 'i', 'n', 'i'], ['p', 'o', 'o', 'r'], [⟨['m', 'a', 's', 'k', 'i', 'n', 'i'], ['p', 'o', 'o', 'r'], none⟩]⟩, ⟨['k', 'i', 't', 'u'], ['t', 'h', 'i', 'n', 'g'], [⟨['k', 'i', 't', 'u'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "irrealis"), ("series", "generic noun"), ("method", "description")] }

def sw_A245a : Datum :=
  { id := "haspelmath1997_sw_A245a"
    source := ⟨"haspelmath-1997", "(A245a)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Wa-ona kitu?"
    glossedWords := [⟨['W', 'a', '-', 'o', 'n', 'a'], ['2', 'S', 'G', '-', 's', 'e', 'e'], [⟨['W', 'a'], ['2', 'S', 'G'], none⟩, ⟨['o', 'n', 'a'], ['s', 'e', 'e'], some '-'⟩]⟩, ⟨['k', 'i', 't', 'u'], ['t', 'h', 'i', 'n', 'g'], [⟨['k', 'i', 't', 'u'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "question"), ("series", "generic noun"), ("method", "description")] }

def sw_A245b : Datum :=
  { id := "haspelmath1997_sw_A245b"
    source := ⟨"haspelmath-1997", "(A245b)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Kama mtu a-ki-wa-ambia neno, seme-ni, Bwana a-na haja na-o."
    glossedWords := [⟨['K', 'a', 'm', 'a'], ['i', 'f'], [⟨['K', 'a', 'm', 'a'], ['i', 'f'], none⟩]⟩, ⟨['m', 't', 'u'], ['m', 'a', 'n'], [⟨['m', 't', 'u'], ['m', 'a', 'n'], none⟩]⟩, ⟨['a', '-', 'k', 'i', '-', 'w', 'a', '-', 'a', 'm', 'b', 'i', 'a'], ['3', 'S', 'G', '-', 'i', 'f', '-', 'y', 'o', 'u', '-', 't', 'e', 'l', 'l'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['k', 'i'], ['i', 'f'], some '-'⟩, ⟨['w', 'a'], ['y', 'o', 'u'], some '-'⟩, ⟨['a', 'm', 'b', 'i', 'a'], ['t', 'e', 'l', 'l'], some '-'⟩]⟩, ⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], [⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], none⟩]⟩, ⟨['s', 'e', 'm', 'e', '-', 'n', 'i'], ['s', 'a', 'y', '-', 'P', 'L'], [⟨['s', 'e', 'm', 'e'], ['s', 'a', 'y'], none⟩, ⟨['n', 'i'], ['P', 'L'], some '-'⟩]⟩, ⟨['B', 'w', 'a', 'n', 'a'], ['L', 'o', 'r', 'd'], [⟨['B', 'w', 'a', 'n', 'a'], ['L', 'o', 'r', 'd'], none⟩]⟩, ⟨['a', '-', 'n', 'a'], ['3', 'S', 'G', '-', 'h', 'a', 's'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['n', 'a'], ['h', 'a', 's'], some '-'⟩]⟩, ⟨['h', 'a', 'j', 'a'], ['n', 'e', 'e', 'd'], [⟨['h', 'a', 'j', 'a'], ['n', 'e', 'e', 'd'], none⟩]⟩, ⟨['n', 'a', '-', 'o'], ['w', 'i', 't', 'h', '-', '3', 'P', 'L'], [⟨['n', 'a'], ['w', 'i', 't', 'h'], none⟩, ⟨['o'], ['3', 'P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "conditional"), ("series", "generic noun"), ("method", "description")] }

def sw_A246 : Datum :=
  { id := "haspelmath1997_sw_A246"
    source := ⟨"haspelmath-1997", "(A246)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Tokea hapo ha-i-ja-siki-wa ya kuwa mtu a-me-ya-fumbua macho ya kipofu"
    glossedWords := [⟨['T', 'o', 'k', 'e', 'a'], ['s', 'i', 'n', 'c', 'e'], [⟨['T', 'o', 'k', 'e', 'a'], ['s', 'i', 'n', 'c', 'e'], none⟩]⟩, ⟨['h', 'a', 'p', 'o'], ['t', 'h', 'e', 'n'], [⟨['h', 'a', 'p', 'o'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['h', 'a', '-', 'i', '-', 'j', 'a', '-', 's', 'i', 'k', 'i', '-', 'w', 'a'], ['N', 'E', 'G', '-', 'h', 'e', 'a', 'r', '-', 'P', 'A', 'S', 'S'], []⟩, ⟨['y', 'a', ' ', 'k', 'u', 'w', 'a'], ['t', 'h', 'a', 't'], [⟨['y', 'a', ' ', 'k', 'u', 'w', 'a'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['m', 't', 'u'], ['m', 'a', 'n'], [⟨['m', 't', 'u'], ['m', 'a', 'n'], none⟩]⟩, ⟨['a', '-', 'm', 'e', '-', 'y', 'a', '-', 'f', 'u', 'm', 'b', 'u', 'a'], ['3', 'S', 'G', '-', 'P', 'E', 'R', 'F', '-', 't', 'h', 'e', 'm', '-', 'o', 'p', 'e', 'n'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['m', 'e'], ['P', 'E', 'R', 'F'], some '-'⟩, ⟨['y', 'a'], ['t', 'h', 'e', 'm'], some '-'⟩, ⟨['f', 'u', 'm', 'b', 'u', 'a'], ['o', 'p', 'e', 'n'], some '-'⟩]⟩, ⟨['m', 'a', 'c', 'h', 'o'], ['e', 'y', 'e', 's'], [⟨['m', 'a', 'c', 'h', 'o'], ['e', 'y', 'e', 's'], none⟩]⟩, ⟨['y', 'a'], ['o', 'f'], [⟨['y', 'a'], ['o', 'f'], none⟩]⟩, ⟨['k', 'i', 'p', 'o', 'f', 'u'], ['b', 'l', 'i', 'n', 'd'], [⟨['k', 'i', 'p', 'o', 'f', 'u'], ['b', 'l', 'i', 'n', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "indirectNeg"), ("series", "generic noun"), ("method", "description")] }

def sw_A247 : Datum :=
  { id := "haspelmath1997_sw_A247"
    source := ⟨"haspelmath-1997", "(A247)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Wala ha-wa-kumw-ambia mtu neno."
    glossedWords := [⟨['W', 'a', 'l', 'a'], ['a', 'n', 'd'], [⟨['W', 'a', 'l', 'a'], ['a', 'n', 'd'], none⟩]⟩, ⟨['h', 'a', '-', 'w', 'a', '-', 'k', 'u', 'm', 'w', '-', 'a', 'm', 'b', 'i', 'a'], ['N', 'E', 'G', '-', 't', 'h', 'e', 'm', '-', 'h', 'i', 'm', '-', 's', 'a', 'y'], [⟨['h', 'a'], ['N', 'E', 'G'], none⟩, ⟨['w', 'a'], ['t', 'h', 'e', 'm'], some '-'⟩, ⟨['k', 'u', 'm', 'w'], ['h', 'i', 'm'], some '-'⟩, ⟨['a', 'm', 'b', 'i', 'a'], ['s', 'a', 'y'], some '-'⟩]⟩, ⟨['m', 't', 'u'], ['m', 'a', 'n'], [⟨['m', 't', 'u'], ['m', 'a', 'n'], none⟩]⟩, ⟨['n', 'e', 'n', 'o'], ['t', 'h', 'i', 'n', 'g'], [⟨['n', 'e', 'n', 'o'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "directNeg"), ("series", "generic noun"), ("method", "description")] }

def sw_A248 : Datum :=
  { id := "haspelmath1997_sw_A248"
    source := ⟨"haspelmath-1997", "(A248)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Daktari yule a-ta-ponya magonjwa yo yote."
    glossedWords := [⟨['D', 'a', 'k', 't', 'a', 'r', 'i'], ['d', 'o', 'c', 't', 'o', 'r'], [⟨['D', 'a', 'k', 't', 'a', 'r', 'i'], ['d', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['y', 'u', 'l', 'e'], ['t', 'h', 'a', 't'], [⟨['y', 'u', 'l', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['a', '-', 't', 'a', '-', 'p', 'o', 'n', 'y', 'a'], ['3', 'S', 'G', '-', 'F', 'U', 'T', '-', 'c', 'u', 'r', 'e'], [⟨['a'], ['3', 'S', 'G'], none⟩, ⟨['t', 'a'], ['F', 'U', 'T'], some '-'⟩, ⟨['p', 'o', 'n', 'y', 'a'], ['c', 'u', 'r', 'e'], some '-'⟩]⟩, ⟨['m', 'a', 'g', 'o', 'n', 'j', 'w', 'a'], ['d', 'i', 's', 'e', 'a', 's', 'e'], [⟨['m', 'a', 'g', 'o', 'n', 'j', 'w', 'a'], ['d', 'i', 's', 'e', 'a', 's', 'e'], none⟩]⟩, ⟨['y', 'o', ' ', 'y', 'o', 't', 'e'], ['a', 'n', 'y'], [⟨['y', 'o', ' ', 'y', 'o', 't', 'e'], ['a', 'n', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "freeChoice"), ("series", "CL-o CL-ote"), ("method", "description")] }

def sw_A249 : Datum :=
  { id := "haspelmath1997_sw_A249"
    source := ⟨"haspelmath-1997", "(A249)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "Ninyi ha-m-jui neno lo lote."
    glossedWords := [⟨['N', 'i', 'n', 'y', 'i'], ['y', 'o', 'u'], [⟨['N', 'i', 'n', 'y', 'i'], ['y', 'o', 'u'], none⟩]⟩, ⟨['h', 'a', '-', 'm', '-', 'j', 'u', 'i'], ['N', 'E', 'G', '-', 'i', 't', '-', 'k', 'n', 'o', 'w'], [⟨['h', 'a'], ['N', 'E', 'G'], none⟩, ⟨['m'], ['i', 't'], some '-'⟩, ⟨['j', 'u', 'i'], ['k', 'n', 'o', 'w'], some '-'⟩]⟩, ⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], [⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], none⟩]⟩, ⟨['l', 'o', ' ', 'l', 'o', 't', 'e'], ['a', 'n', 'y'], [⟨['l', 'o', ' ', 'l', 'o', 't', 'e'], ['a', 'n', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "directNeg"), ("series", "CL-o CL-ote"), ("method", "description")] }

def sw_A250a : Datum :=
  { id := "haspelmath1997_sw_A250a"
    source := ⟨"haspelmath-1997", "(A250a)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "A-li-mw-ambia malaika yupi wakati wo wote, Ndi-we mwana-ngu?"
    glossedWords := [⟨['A', '-', 'l', 'i', '-', 'm', 'w', '-', 'a', 'm', 'b', 'i', 'a'], ['3', 'S', 'G', '-', 'p', 'a', 's', 't', '-', 'h', 'i', 'm', '-', 's', 'a', 'y'], [⟨['A'], ['3', 'S', 'G'], none⟩, ⟨['l', 'i'], ['p', 'a', 's', 't'], some '-'⟩, ⟨['m', 'w'], ['h', 'i', 'm'], some '-'⟩, ⟨['a', 'm', 'b', 'i', 'a'], ['s', 'a', 'y'], some '-'⟩]⟩, ⟨['m', 'a', 'l', 'a', 'i', 'k', 'a'], ['a', 'n', 'g', 'e', 'l'], [⟨['m', 'a', 'l', 'a', 'i', 'k', 'a'], ['a', 'n', 'g', 'e', 'l'], none⟩]⟩, ⟨['y', 'u', 'p', 'i'], ['w', 'h', 'i', 'c', 'h'], [⟨['y', 'u', 'p', 'i'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['w', 'a', 'k', 'a', 't', 'i'], ['t', 'i', 'm', 'e'], [⟨['w', 'a', 'k', 'a', 't', 'i'], ['t', 'i', 'm', 'e'], none⟩]⟩, ⟨['w', 'o', ' ', 'w', 'o', 't', 'e'], ['a', 'n', 'y'], [⟨['w', 'o', ' ', 'w', 'o', 't', 'e'], ['a', 'n', 'y'], none⟩]⟩, ⟨['N', 'd', 'i', '-', 'w', 'e'], ['y', 'o', 'u', '-', 'a', 'r', 'e'], [⟨['N', 'd', 'i'], ['y', 'o', 'u'], none⟩, ⟨['w', 'e'], ['a', 'r', 'e'], some '-'⟩]⟩, ⟨['m', 'w', 'a', 'n', 'a', '-', 'n', 'g', 'u'], ['s', 'o', 'n', '-', '1', 'S', 'G'], [⟨['m', 'w', 'a', 'n', 'a'], ['s', 'o', 'n'], none⟩, ⟨['n', 'g', 'u'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "question"), ("series", "CL-o CL-ote"), ("method", "description")] }

def sw_A250b : Datum :=
  { id := "haspelmath1997_sw_A250b"
    source := ⟨"haspelmath-1997", "(A250b)"⟩
    method := some .elicitation
    language := "swah1253"
    primaryText := "M-ki-ni-omba neno lo lote kwa jina langu, ni-ta-li-fanya."
    glossedWords := [⟨['M', '-', 'k', 'i', '-', 'n', 'i', '-', 'o', 'm', 'b', 'a'], ['y', 'o', 'u', '-', 'C', 'O', 'N', 'D', '-', 'm', 'e', '-', 'a', 's', 'k'], [⟨['M'], ['y', 'o', 'u'], none⟩, ⟨['k', 'i'], ['C', 'O', 'N', 'D'], some '-'⟩, ⟨['n', 'i'], ['m', 'e'], some '-'⟩, ⟨['o', 'm', 'b', 'a'], ['a', 's', 'k'], some '-'⟩]⟩, ⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], [⟨['n', 'e', 'n', 'o'], ['w', 'o', 'r', 'd'], none⟩]⟩, ⟨['l', 'o', ' ', 'l', 'o', 't', 'e'], ['a', 'n', 'y'], [⟨['l', 'o', ' ', 'l', 'o', 't', 'e'], ['a', 'n', 'y'], none⟩]⟩, ⟨['k', 'w', 'a'], ['b', 'y'], [⟨['k', 'w', 'a'], ['b', 'y'], none⟩]⟩, ⟨['j', 'i', 'n', 'a'], ['n', 'a', 'm', 'e'], [⟨['j', 'i', 'n', 'a'], ['n', 'a', 'm', 'e'], none⟩]⟩, ⟨['l', 'a', 'n', 'g', 'u'], ['m', 'i', 'n', 'e'], [⟨['l', 'a', 'n', 'g', 'u'], ['m', 'i', 'n', 'e'], none⟩]⟩, ⟨['n', 'i', '-', 't', 'a', '-', 'l', 'i', '-', 'f', 'a', 'n', 'y', 'a'], ['1', 'S', 'G', '-', 'F', 'U', 'T', '-', 'i', 't', '-', 'd', 'o'], [⟨['n', 'i'], ['1', 'S', 'G'], none⟩, ⟨['t', 'a'], ['F', 'U', 'T'], some '-'⟩, ⟨['l', 'i'], ['i', 't'], some '-'⟩, ⟨['f', 'a', 'n', 'y', 'a'], ['d', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.33"), ("function", "conditional"), ("series", "CL-o CL-ote"), ("method", "description")] }

def ka_A251a : Datum :=
  { id := "haspelmath1997_ka_A251a"
    source := ⟨"vogt-1971", "p. 47"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Es c'igni sad-γac v-išove."
    glossedWords := [⟨['E', 's'], ['t', 'h', 'i', 's'], [⟨['E', 's'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['c', '\'', 'i', 'g', 'n', 'i'], ['b', 'o', 'o', 'k'], [⟨['c', '\'', 'i', 'g', 'n', 'i'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['s', 'a', 'd', '-', 'γ', 'a', 'c'], ['w', 'h', 'e', 'r', 'e', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['s', 'a', 'd'], ['w', 'h', 'e', 'r', 'e'], none⟩, ⟨['γ', 'a', 'c'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['v', '-', 'i', 'š', 'o', 'v', 'e'], ['1', 'S', 'G', '-', 'f', 'o', 'u', 'n', 'd'], [⟨['v'], ['1', 'S', 'G'], none⟩, ⟨['i', 'š', 'o', 'v', 'e'], ['f', 'o', 'u', 'n', 'd'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "specificKnown"), ("series", "-γac"), ("method", "description")] }

def ka_A251b : Datum :=
  { id := "haspelmath1997_ka_A251b"
    source := ⟨"vogt-1971", "p. 47"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Movida vi-γac rusi."
    glossedWords := [⟨['M', 'o', 'v', 'i', 'd', 'a'], ['c', 'a', 'm', 'e'], [⟨['M', 'o', 'v', 'i', 'd', 'a'], ['c', 'a', 'm', 'e'], none⟩]⟩, ⟨['v', 'i', '-', 'γ', 'a', 'c'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['v', 'i'], ['w', 'h', 'o'], none⟩, ⟨['γ', 'a', 'c'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['r', 'u', 's', 'i'], ['R', 'u', 's', 's', 'i', 'a', 'n'], [⟨['r', 'u', 's', 'i'], ['R', 'u', 's', 's', 'i', 'a', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "specificUnknown"), ("series", "-γac"), ("method", "description")] }

def ka_A251b_me : Datum :=
  { id := "haspelmath1997_ka_A251b_me"
    source := ⟨"haspelmath-1997", "(A251b)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Movida vin-me rusi."
    glossedWords := [⟨['M', 'o', 'v', 'i', 'd', 'a'], ['c', 'a', 'm', 'e'], [⟨['M', 'o', 'v', 'i', 'd', 'a'], ['c', 'a', 'm', 'e'], none⟩]⟩, ⟨['v', 'i', 'n', '-', 'm', 'e'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['v', 'i', 'n'], ['w', 'h', 'o'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['r', 'u', 's', 'i'], ['R', 'u', 's', 's', 'i', 'a', 'n'], [⟨['r', 'u', 's', 'i'], ['R', 'u', 's', 's', 'i', 'a', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.34"), ("function", "specificUnknown"), ("series", "-me")] }

def ka_A252a : Datum :=
  { id := "haspelmath1997_ka_A252a"
    source := ⟨"haspelmath-1997", "(A252a)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Dauʒaxet vi-s-me!"
    glossedWords := [⟨['D', 'a', 'u', 'ʒ', 'a', 'x', 'e', 't'], ['c', 'a', 'l', 'l', ':', 'I', 'M', 'P', 'V', ':', 'P', 'L'], [⟨['D', 'a', 'u', 'ʒ', 'a', 'x', 'e', 't'], ['c', 'a', 'l', 'l', ':', 'I', 'M', 'P', 'V', ':', 'P', 'L'], none⟩]⟩, ⟨['v', 'i', '-', 's', '-', 'm', 'e'], ['w', 'h', 'o', '-', 'D', 'A', 'T', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['v', 'i'], ['w', 'h', 'o'], none⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "irrealis"), ("series", "-me")] }

def ka_A252b : Datum :=
  { id := "haspelmath1997_ka_A252b"
    source := ⟨"vogt-1971", "p. 47"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Es c'igni sad-me unda v-išovo."
    glossedWords := [⟨['E', 's'], ['t', 'h', 'i', 's'], [⟨['E', 's'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['c', '\'', 'i', 'g', 'n', 'i'], ['b', 'o', 'o', 'k'], [⟨['c', '\'', 'i', 'g', 'n', 'i'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['s', 'a', 'd', '-', 'm', 'e'], ['w', 'h', 'e', 'r', 'e', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['s', 'a', 'd'], ['w', 'h', 'e', 'r', 'e'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['u', 'n', 'd', 'a'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], [⟨['u', 'n', 'd', 'a'], ['n', 'e', 'c', 'e', 's', 's', 'a', 'r', 'y'], none⟩]⟩, ⟨['v', '-', 'i', 'š', 'o', 'v', 'o'], ['1', 'S', 'G', '-', 'f', 'i', 'n', 'd', ':', 'S', 'B', 'J', 'V'], [⟨['v'], ['1', 'S', 'G'], none⟩, ⟨['i', 'š', 'o', 'v', 'o'], ['f', 'i', 'n', 'd', ':', 'S', 'B', 'J', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "irrealis"), ("series", "-me"), ("method", "description")] }

def ka_A253a : Datum :=
  { id := "haspelmath1997_ka_A253a"
    source := ⟨"vogt-1971", "p. 47"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Mosula vin-me?"
    glossedWords := [⟨['M', 'o', 's', 'u', 'l', 'a'], ['c', 'a', 'm', 'e'], [⟨['M', 'o', 's', 'u', 'l', 'a'], ['c', 'a', 'm', 'e'], none⟩]⟩, ⟨['v', 'i', 'n', '-', 'm', 'e'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['v', 'i', 'n'], ['w', 'h', 'o'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "question"), ("series", "-me"), ("method", "description")] }

def ka_A253a_yac : Datum :=
  { id := "haspelmath1997_ka_A253a_yac"
    source := ⟨"haspelmath-1997", "(A253a)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Mosula vi-γac?"
    glossedWords := [⟨['M', 'o', 's', 'u', 'l', 'a'], ['c', 'a', 'm', 'e'], [⟨['M', 'o', 's', 'u', 'l', 'a'], ['c', 'a', 'm', 'e'], none⟩]⟩, ⟨['v', 'i', '-', 'γ', 'a', 'c'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['v', 'i'], ['w', 'h', 'o'], none⟩, ⟨['γ', 'a', 'c'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.34"), ("function", "question"), ("series", "-γac")] }

def ka_A253b : Datum :=
  { id := "haspelmath1997_ka_A253b"
    source := ⟨"haspelmath-1997", "(A253b)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Tu vin-me movides, utxari."
    glossedWords := [⟨['T', 'u'], ['i', 'f'], [⟨['T', 'u'], ['i', 'f'], none⟩]⟩, ⟨['v', 'i', 'n', '-', 'm', 'e'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['v', 'i', 'n'], ['w', 'h', 'o'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['m', 'o', 'v', 'i', 'd', 'e', 's'], ['c', 'o', 'm', 'e', 's'], [⟨['m', 'o', 'v', 'i', 'd', 'e', 's'], ['c', 'o', 'm', 'e', 's'], none⟩]⟩, ⟨['u', 't', 'x', 'a', 'r', 'i'], ['t', 'e', 'l', 'l', ':', 'I', 'M', 'P', 'V'], [⟨['u', 't', 'x', 'a', 'r', 'i'], ['t', 'e', 'l', 'l', ':', 'I', 'M', 'P', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "conditional"), ("series", "-me")] }

def ka_A254 : Datum :=
  { id := "haspelmath1997_ka_A254"
    source := ⟨"haspelmath-1997", "(A254)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Vera-prit ver daitanxmes rom rogor-me sad-me sc'avla ganegrʒo."
    glossedWords := [⟨['V', 'e', 'r', 'a', '-', 'p', 'r', 'i', 't'], ['N', 'E', 'G', '-', 'w', 'a', 'y'], [⟨['V', 'e', 'r', 'a'], ['N', 'E', 'G'], none⟩, ⟨['p', 'r', 'i', 't'], ['w', 'a', 'y'], some '-'⟩]⟩, ⟨['v', 'e', 'r'], ['N', 'E', 'G'], [⟨['v', 'e', 'r'], ['N', 'E', 'G'], none⟩]⟩, ⟨['d', 'a', 'i', 't', 'a', 'n', 'x', 'm', 'e', 's'], ['p', 'e', 'r', 's', 'u', 'a', 'd', 'e', ':', 'h', 'i', 'm'], [⟨['d', 'a', 'i', 't', 'a', 'n', 'x', 'm', 'e', 's'], ['p', 'e', 'r', 's', 'u', 'a', 'd', 'e', ':', 'h', 'i', 'm'], none⟩]⟩, ⟨['r', 'o', 'm'], ['t', 'h', 'a', 't'], [⟨['r', 'o', 'm'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['r', 'o', 'g', 'o', 'r', '-', 'm', 'e'], ['h', 'o', 'w', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['r', 'o', 'g', 'o', 'r'], ['h', 'o', 'w'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['s', 'a', 'd', '-', 'm', 'e'], ['w', 'h', 'e', 'r', 'e', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['s', 'a', 'd'], ['w', 'h', 'e', 'r', 'e'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['s', 'c', '\'', 'a', 'v', 'l', 'a'], ['s', 't', 'u', 'd', 'y'], [⟨['s', 'c', '\'', 'a', 'v', 'l', 'a'], ['s', 't', 'u', 'd', 'y'], none⟩]⟩, ⟨['g', 'a', 'n', 'e', 'g', 'r', 'ʒ', 'o'], ['h', 'e', ':', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ':', 'S', 'B', 'J', 'V'], [⟨['g', 'a', 'n', 'e', 'g', 'r', 'ʒ', 'o'], ['h', 'e', ':', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ':', 'S', 'B', 'J', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "indirectNeg"), ("series", "-me"), ("item", "vera-")] }

def ka_A255 : Datum :=
  { id := "haspelmath1997_ka_A255"
    source := ⟨"haspelmath-1997", "(A255)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Man kartuli ena uk'et icis vidre sxva vin-me-m."
    glossedWords := [⟨['M', 'a', 'n'], ['h', 'e', ':', 'E', 'R', 'G'], [⟨['M', 'a', 'n'], ['h', 'e', ':', 'E', 'R', 'G'], none⟩]⟩, ⟨['k', 'a', 'r', 't', 'u', 'l', 'i'], ['G', 'e', 'o', 'r', 'g', 'i', 'a', 'n'], [⟨['k', 'a', 'r', 't', 'u', 'l', 'i'], ['G', 'e', 'o', 'r', 'g', 'i', 'a', 'n'], none⟩]⟩, ⟨['e', 'n', 'a'], ['l', 'a', 'n', 'g', 'u', 'a', 'g', 'e'], [⟨['e', 'n', 'a'], ['l', 'a', 'n', 'g', 'u', 'a', 'g', 'e'], none⟩]⟩, ⟨['u', 'k', '\'', 'e', 't'], ['b', 'e', 't', 't', 'e', 'r'], [⟨['u', 'k', '\'', 'e', 't'], ['b', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['i', 'c', 'i', 's'], ['k', 'n', 'o', 'w', 's'], [⟨['i', 'c', 'i', 's'], ['k', 'n', 'o', 'w', 's'], none⟩]⟩, ⟨['v', 'i', 'd', 'r', 'e'], ['t', 'h', 'a', 'n'], [⟨['v', 'i', 'd', 'r', 'e'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['s', 'x', 'v', 'a'], ['o', 't', 'h', 'e', 'r'], [⟨['s', 'x', 'v', 'a'], ['o', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['v', 'i', 'n', '-', 'm', 'e', '-', 'm'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F', '-', 'E', 'R', 'G'], [⟨['v', 'i', 'n'], ['w', 'h', 'o'], none⟩, ⟨['m', 'e'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['m'], ['E', 'R', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "comparative"), ("series", "-me")] }

def ka_A256a : Datum :=
  { id := "haspelmath1997_ka_A256a"
    source := ⟨"tschenkeli-1958", "p. 223"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Me ara-sodes ara-vis-gan ara-pers ar mi-v-iγeb."
    glossedWords := [⟨['M', 'e'], ['I'], [⟨['M', 'e'], ['I'], none⟩]⟩, ⟨['a', 'r', 'a', '-', 's', 'o', 'd', 'e', 's'], ['N', 'E', 'G', '-', 'w', 'h', 'e', 'n'], [⟨['a', 'r', 'a'], ['N', 'E', 'G'], none⟩, ⟨['s', 'o', 'd', 'e', 's'], ['w', 'h', 'e', 'n'], some '-'⟩]⟩, ⟨['a', 'r', 'a', '-', 'v', 'i', 's', '-', 'g', 'a', 'n'], ['N', 'E', 'G', '-', 'w', 'h', 'o', '-', 'f', 'r', 'o', 'm'], [⟨['a', 'r', 'a'], ['N', 'E', 'G'], none⟩, ⟨['v', 'i', 's'], ['w', 'h', 'o'], some '-'⟩, ⟨['g', 'a', 'n'], ['f', 'r', 'o', 'm'], some '-'⟩]⟩, ⟨['a', 'r', 'a', '-', 'p', 'e', 'r', 's'], ['N', 'E', 'G', '-', 't', 'h', 'i', 'n', 'g'], [⟨['a', 'r', 'a'], ['N', 'E', 'G'], none⟩, ⟨['p', 'e', 'r', 's'], ['t', 'h', 'i', 'n', 'g'], some '-'⟩]⟩, ⟨['a', 'r'], ['N', 'E', 'G'], [⟨['a', 'r'], ['N', 'E', 'G'], none⟩]⟩, ⟨['m', 'i', '-', 'v', '-', 'i', 'γ', 'e', 'b'], ['P', 'R', 'E', 'V', '-', '1', 'S', 'G', '-', 'g', 'e', 't'], [⟨['m', 'i'], ['P', 'R', 'E', 'V'], none⟩, ⟨['v'], ['1', 'S', 'G'], some '-'⟩, ⟨['i', 'γ', 'e', 'b'], ['g', 'e', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "directNeg"), ("series", "ara-"), ("method", "description")] }

def ka_A256b : Datum :=
  { id := "haspelmath1997_ka_A256b"
    source := ⟨"haspelmath-1997", "(A256b)"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Mas ara-vis-tvis utkvams."
    glossedWords := [⟨['M', 'a', 's'], ['h', 'e'], [⟨['M', 'a', 's'], ['h', 'e'], none⟩]⟩, ⟨['a', 'r', 'a', '-', 'v', 'i', 's', '-', 't', 'v', 'i', 's'], ['N', 'E', 'G', '-', 'w', 'h', 'o', '-', 'f', 'o', 'r'], [⟨['a', 'r', 'a'], ['N', 'E', 'G'], none⟩, ⟨['v', 'i', 's'], ['w', 'h', 'o'], some '-'⟩, ⟨['t', 'v', 'i', 's'], ['f', 'o', 'r'], some '-'⟩]⟩, ⟨['u', 't', 'k', 'v', 'a', 'm', 's'], ['h', 'a', 's', ':', 't', 'o', 'l', 'd'], [⟨['u', 't', 'k', 'v', 'a', 'm', 's'], ['h', 'a', 's', ':', 't', 'o', 'l', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "directNeg"), ("series", "ara-")] }

def ka_A256c : Datum :=
  { id := "haspelmath1997_ka_A256c"
    source := ⟨"vogt-1971", "p. 48"⟩
    method := some .elicitation
    language := "nucl1302"
    primaryText := "Nura-vi-s nu et'q'vi!"
    glossedWords := [⟨['N', 'u', 'r', 'a', '-', 'v', 'i', '-', 's'], ['N', 'E', 'G', '-', 'w', 'h', 'o', '-', 'D', 'A', 'T'], [⟨['N', 'u', 'r', 'a'], ['N', 'E', 'G'], none⟩, ⟨['v', 'i'], ['w', 'h', 'o'], some '-'⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['n', 'u'], ['N', 'E', 'G'], [⟨['n', 'u'], ['N', 'E', 'G'], none⟩]⟩, ⟨['e', 't', '\'', 'q', '\'', 'v', 'i'], ['t', 'e', 'l', 'l'], [⟨['e', 't', '\'', 'q', '\'', 'v', 'i'], ['t', 'e', 'l', 'l'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.34"), ("function", "directNeg"), ("item", "nura-"), ("method", "description")] }

def zh_A264 : Datum :=
  { id := "haspelmath1997_zh_A264"
    source := ⟨"li-1992", "p. 152"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Chī diǎn shénme zài zǒu ba!"
    glossedWords := [⟨['C', 'h', 'ī'], ['e', 'a', 't'], [⟨['C', 'h', 'ī'], ['e', 'a', 't'], none⟩]⟩, ⟨['d', 'i', 'ǎ', 'n'], ['(', 'a', ')', '.', 'b', 'i', 't'], [⟨['d', 'i', 'ǎ', 'n'], ['(', 'a', ')', '.', 'b', 'i', 't'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['z', 'à', 'i'], ['t', 'h', 'e', 'n'], [⟨['z', 'à', 'i'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['z', 'ǒ', 'u'], ['g', 'o'], [⟨['z', 'ǒ', 'u'], ['g', 'o'], none⟩]⟩, ⟨['b', 'a'], ['P', 'T'], [⟨['b', 'a'], ['P', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "irrealis"), ("series", "bare interrogative"), ("method", "description")] }

def zh_A265a : Datum :=
  { id := "haspelmath1997_zh_A265a"
    source := ⟨"li-1992", "p. 131"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā hǎoxiàng xǐhuan shénme."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['h', 'ǎ', 'o', 'x', 'i', 'à', 'n', 'g'], ['s', 'e', 'e', 'm'], [⟨['h', 'ǎ', 'o', 'x', 'i', 'à', 'n', 'g'], ['s', 'e', 'e', 'm'], none⟩]⟩, ⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], [⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "irrealis"), ("series", "bare interrogative"), ("method", "description")] }

def zh_A265b_le : Datum :=
  { id := "haspelmath1997_zh_A265b_le"
    source := ⟨"li-1992", "p. 133"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā kàndao le shénme le."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['k', 'à', 'n', 'd', 'a', 'o'], ['s', 'e', 'e'], [⟨['k', 'à', 'n', 'd', 'a', 'o'], ['s', 'e', 'e'], none⟩]⟩, ⟨['l', 'e'], ['P', 'E', 'R', 'F'], [⟨['l', 'e'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['l', 'e'], ['P', 'E', 'R', 'F'], [⟨['l', 'e'], ['P', 'E', 'R', 'F'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "irrealis"), ("series", "bare interrogative"), ("method", "description")] }

def zh_A265b_bare : Datum :=
  { id := "haspelmath1997_zh_A265b_bare"
    source := ⟨"li-1992", "p. 133"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā kàndao shénme le."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['k', 'à', 'n', 'd', 'a', 'o'], ['s', 'e', 'e'], [⟨['k', 'à', 'n', 'd', 'a', 'o'], ['s', 'e', 'e'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['l', 'e'], ['P', 'E', 'R', 'F'], [⟨['l', 'e'], ['P', 'E', 'R', 'F'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "irrealis"), ("series", "bare interrogative"), ("method", "description")] }

def zh_A266a : Datum :=
  { id := "haspelmath1997_zh_A266a"
    source := ⟨"li-1992", "p. 128"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Shéi xǐhuan tā ma?"
    glossedWords := [⟨['S', 'h', 'é', 'i'], ['w', 'h', 'o'], [⟨['S', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩]⟩, ⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], [⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['t', 'ā'], ['h', 'i', 'm'], [⟨['t', 'ā'], ['h', 'i', 'm'], none⟩]⟩, ⟨['m', 'a'], ['Q'], [⟨['m', 'a'], ['Q'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "question"), ("series", "bare interrogative"), ("method", "description")] }

def zh_A266b : Datum :=
  { id := "haspelmath1997_zh_A266b"
    source := ⟨"haspelmath-1997", "(A266b)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Nǐ yàoshì yào shénme dehuà, èn língr zhòu xíngle."
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "conditional"), ("series", "bare interrogative")] }

def zh_A267a : Datum :=
  { id := "haspelmath1997_zh_A267a"
    source := ⟨"li-1992", "p. 127"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā bù wèi shénme rén zuò shì."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'è', 'i'], ['f', 'o', 'r'], [⟨['w', 'è', 'i'], ['f', 'o', 'r'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['r', 'é', 'n'], ['m', 'a', 'n'], [⟨['r', 'é', 'n'], ['m', 'a', 'n'], none⟩]⟩, ⟨['z', 'u', 'ò'], ['d', 'o'], [⟨['z', 'u', 'ò'], ['d', 'o'], none⟩]⟩, ⟨['s', 'h', 'ì'], ['t', 'h', 'i', 'n', 'g'], [⟨['s', 'h', 'ì'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "bare interrogative"), ("method", "description")] }

def zh_A267b : Datum :=
  { id := "haspelmath1997_zh_A267b"
    source := ⟨"haspelmath-1997", "(A267b)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā bù xǐhuan shénme."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], [⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "bare interrogative")] }

def zh_A267c : Datum :=
  { id := "haspelmath1997_zh_A267c"
    source := ⟨"haspelmath-1997", "(A267c)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā bù xǐhuan shéi."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], [⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], [⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩]⟩]
    judgment := .questionable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "bare interrogative")] }

def zh_A267d_ren : Datum :=
  { id := "haspelmath1997_zh_A267d_ren"
    source := ⟨"haspelmath-1997", "(A267d)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā bù xǐhuan nǎge rén."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], [⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['n', 'ǎ', 'g', 'e'], ['w', 'h', 'i', 'c', 'h'], [⟨['n', 'ǎ', 'g', 'e'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['r', 'é', 'n'], ['m', 'a', 'n'], [⟨['r', 'é', 'n'], ['m', 'a', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("item", "nǎge")] }

def zh_A267d_bare : Datum :=
  { id := "haspelmath1997_zh_A267d_bare"
    source := ⟨"haspelmath-1997", "(A267d)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā bù xǐhuan nǎge."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], [⟨['x', 'ǐ', 'h', 'u', 'a', 'n'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['n', 'ǎ', 'g', 'e'], ['w', 'h', 'i', 'c', 'h'], [⟨['n', 'ǎ', 'g', 'e'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("item", "nǎge")] }

def zh_A268_unknown : Datum :=
  { id := "haspelmath1997_zh_A268_unknown"
    source := ⟨"haspelmath-1997", "(A268)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Yǒu rén dǎ diànhuà le. Wo bù zhīdao shì shéi."
    glossedWords := [⟨['Y', 'ǒ', 'u'], ['e', 'x', 'i', 's', 't'], [⟨['Y', 'ǒ', 'u'], ['e', 'x', 'i', 's', 't'], none⟩]⟩, ⟨['r', 'é', 'n'], ['m', 'a', 'n'], [⟨['r', 'é', 'n'], ['m', 'a', 'n'], none⟩]⟩, ⟨['d', 'ǎ'], ['h', 'i', 't'], [⟨['d', 'ǎ'], ['h', 'i', 't'], none⟩]⟩, ⟨['d', 'i', 'à', 'n', 'h', 'u', 'à'], ['p', 'h', 'o', 'n', 'e'], [⟨['d', 'i', 'à', 'n', 'h', 'u', 'à'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['l', 'e'], ['P', 'E', 'R', 'F'], [⟨['l', 'e'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['W', 'o'], ['I'], [⟨['W', 'o'], ['I'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['z', 'h', 'ī', 'd', 'a', 'o'], ['k', 'n', 'o', 'w'], [⟨['z', 'h', 'ī', 'd', 'a', 'o'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['s', 'h', 'ì'], ['i', 's'], [⟨['s', 'h', 'ì'], ['i', 's'], none⟩]⟩, ⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], [⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "specificUnknown"), ("series", "generic noun")] }

def zh_A268_known : Datum :=
  { id := "haspelmath1997_zh_A268_known"
    source := ⟨"haspelmath-1997", "(A268)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Yǒu rén dǎ diànhuà le. Cāi yī cāi shì shéi."
    glossedWords := [⟨['Y', 'ǒ', 'u'], ['e', 'x', 'i', 's', 't'], [⟨['Y', 'ǒ', 'u'], ['e', 'x', 'i', 's', 't'], none⟩]⟩, ⟨['r', 'é', 'n'], ['m', 'a', 'n'], [⟨['r', 'é', 'n'], ['m', 'a', 'n'], none⟩]⟩, ⟨['d', 'ǎ'], ['h', 'i', 't'], [⟨['d', 'ǎ'], ['h', 'i', 't'], none⟩]⟩, ⟨['d', 'i', 'à', 'n', 'h', 'u', 'à'], ['p', 'h', 'o', 'n', 'e'], [⟨['d', 'i', 'à', 'n', 'h', 'u', 'à'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['l', 'e'], ['P', 'E', 'R', 'F'], [⟨['l', 'e'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['C', 'ā', 'i'], ['g', 'u', 'e', 's', 's'], [⟨['C', 'ā', 'i'], ['g', 'u', 'e', 's', 's'], none⟩]⟩, ⟨['y', 'ī'], ['o', 'n', 'e'], [⟨['y', 'ī'], ['o', 'n', 'e'], none⟩]⟩, ⟨['c', 'ā', 'i'], ['g', 'u', 'e', 's', 's'], [⟨['c', 'ā', 'i'], ['g', 'u', 'e', 's', 's'], none⟩]⟩, ⟨['s', 'h', 'ì'], ['i', 's'], [⟨['s', 'h', 'ì'], ['i', 's'], none⟩]⟩, ⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], [⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "specificKnown"), ("series", "generic noun")] }

def zh_A269a : Datum :=
  { id := "haspelmath1997_zh_A269a"
    source := ⟨"li-thompson-1981", "p. 529"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Wǒ shéi-yě bù rènshi."
    glossedWords := [⟨['W', 'ǒ'], ['I'], [⟨['W', 'ǒ'], ['I'], none⟩]⟩, ⟨['s', 'h', 'é', 'i', '-', 'y', 'ě'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩, ⟨['y', 'ě'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['r', 'è', 'n', 's', 'h', 'i'], ['k', 'n', 'o', 'w'], [⟨['r', 'è', 'n', 's', 'h', 'i'], ['k', 'n', 'o', 'w'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "yě"), ("method", "description")] }

def zh_A269b : Datum :=
  { id := "haspelmath1997_zh_A269b"
    source := ⟨"li-thompson-1981", "p. 528"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā shéi-dōu bù xìnren."
    glossedWords := [⟨['T', 'ā'], ['s', 'h', 'e'], [⟨['T', 'ā'], ['s', 'h', 'e'], none⟩]⟩, ⟨['s', 'h', 'é', 'i', '-', 'd', 'ō', 'u'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['s', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩, ⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['x', 'ì', 'n', 'r', 'e', 'n'], ['t', 'r', 'u', 's', 't'], [⟨['x', 'ì', 'n', 'r', 'e', 'n'], ['t', 'r', 'u', 's', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "dōu"), ("method", "description")] }

def zh_A269c_dou : Datum :=
  { id := "haspelmath1997_zh_A269c_dou"
    source := ⟨"haspelmath-1997", "(A269c)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Wǒ shénme dìfang dōu bù qù."
    glossedWords := [⟨['W', 'ǒ'], ['I'], [⟨['W', 'ǒ'], ['I'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'i', 'c', 'h'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['d', 'ì', 'f', 'a', 'n', 'g'], ['p', 'l', 'a', 'c', 'e'], [⟨['d', 'ì', 'f', 'a', 'n', 'g'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩, ⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], [⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['q', 'ù'], ['g', 'o'], [⟨['q', 'ù'], ['g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "dōu")] }

def zh_A269c_ye : Datum :=
  { id := "haspelmath1997_zh_A269c_ye"
    source := ⟨"haspelmath-1997", "(A269c)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Wǒ shénme dìfang yě bù qù."
    glossedWords := [⟨['W', 'ǒ'], ['I'], [⟨['W', 'ǒ'], ['I'], none⟩]⟩, ⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'i', 'c', 'h'], [⟨['s', 'h', 'é', 'n', 'm', 'e'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['d', 'ì', 'f', 'a', 'n', 'g'], ['p', 'l', 'a', 'c', 'e'], [⟨['d', 'ì', 'f', 'a', 'n', 'g'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩, ⟨['y', 'ě'], ['I', 'N', 'D', 'E', 'F'], [⟨['y', 'ě'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['q', 'ù'], ['g', 'o'], [⟨['q', 'ù'], ['g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "yě")] }

def zh_A269d : Datum :=
  { id := "haspelmath1997_zh_A269d"
    source := ⟨"haspelmath-1997", "(A269d)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Shéi-dōu bù cōngmíng."
    glossedWords := [⟨['S', 'h', 'é', 'i', '-', 'd', 'ō', 'u'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['S', 'h', 'é', 'i'], ['w', 'h', 'o'], none⟩, ⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['c', 'ō', 'n', 'g', 'm', 'í', 'n', 'g'], ['i', 'n', 't', 'e', 'l', 'l', 'i', 'g', 'e', 'n', 't'], [⟨['c', 'ō', 'n', 'g', 'm', 'í', 'n', 'g'], ['i', 'n', 't', 'e', 'l', 'l', 'i', 'g', 'e', 'n', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "dōu")] }

def zh_A270 : Datum :=
  { id := "haspelmath1997_zh_A270"
    source := ⟨"haspelmath-1997", "(A270)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Rènhé shíhou nǐ dōu kěyǐ lái."
    glossedWords := [⟨['R', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], [⟨['R', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], none⟩]⟩, ⟨['s', 'h', 'í', 'h', 'o', 'u'], ['t', 'i', 'm', 'e'], [⟨['s', 'h', 'í', 'h', 'o', 'u'], ['t', 'i', 'm', 'e'], none⟩]⟩, ⟨['n', 'ǐ'], ['y', 'o', 'u'], [⟨['n', 'ǐ'], ['y', 'o', 'u'], none⟩]⟩, ⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], [⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'ě', 'y', 'ǐ'], ['c', 'a', 'n'], [⟨['k', 'ě', 'y', 'ǐ'], ['c', 'a', 'n'], none⟩]⟩, ⟨['l', 'á', 'i'], ['c', 'o', 'm', 'e'], [⟨['l', 'á', 'i'], ['c', 'o', 'm', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "freeChoice"), ("series", "rènhé")] }

def zh_A271 : Datum :=
  { id := "haspelmath1997_zh_A271"
    source := ⟨"haspelmath-1997", "(A271)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā pǎo de bǐ rènhé yīge nánshēng dōu kuài."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['p', 'ǎ', 'o'], ['r', 'u', 'n'], [⟨['p', 'ǎ', 'o'], ['r', 'u', 'n'], none⟩]⟩, ⟨['d', 'e'], ['P', 'T'], [⟨['d', 'e'], ['P', 'T'], none⟩]⟩, ⟨['b', 'ǐ'], ['t', 'h', 'a', 'n'], [⟨['b', 'ǐ'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['r', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], [⟨['r', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], none⟩]⟩, ⟨['y', 'ī', 'g', 'e'], ['o', 'n', 'e'], [⟨['y', 'ī', 'g', 'e'], ['o', 'n', 'e'], none⟩]⟩, ⟨['n', 'á', 'n', 's', 'h', 'ē', 'n', 'g'], ['b', 'o', 'y'], [⟨['n', 'á', 'n', 's', 'h', 'ē', 'n', 'g'], ['b', 'o', 'y'], none⟩]⟩, ⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], [⟨['d', 'ō', 'u'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['k', 'u', 'à', 'i'], ['f', 'a', 's', 't'], [⟨['k', 'u', 'à', 'i'], ['f', 'a', 's', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "comparative"), ("series", "rènhé")] }

def zh_A272 : Datum :=
  { id := "haspelmath1997_zh_A272"
    source := ⟨"haspelmath-1997", "(A272)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Tā bù néng táo dào rènhé dìfang qu."
    glossedWords := [⟨['T', 'ā'], ['h', 'e'], [⟨['T', 'ā'], ['h', 'e'], none⟩]⟩, ⟨['b', 'ù'], ['N', 'E', 'G'], [⟨['b', 'ù'], ['N', 'E', 'G'], none⟩]⟩, ⟨['n', 'é', 'n', 'g'], ['c', 'a', 'n'], [⟨['n', 'é', 'n', 'g'], ['c', 'a', 'n'], none⟩]⟩, ⟨['t', 'á', 'o'], ['e', 's', 'c', 'a', 'p', 'e'], [⟨['t', 'á', 'o'], ['e', 's', 'c', 'a', 'p', 'e'], none⟩]⟩, ⟨['d', 'à', 'o'], ['t', 'o'], [⟨['d', 'à', 'o'], ['t', 'o'], none⟩]⟩, ⟨['r', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], [⟨['r', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], none⟩]⟩, ⟨['d', 'ì', 'f', 'a', 'n', 'g'], ['p', 'l', 'a', 'c', 'e'], [⟨['d', 'ì', 'f', 'a', 'n', 'g'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩, ⟨['q', 'u'], ['g', 'o'], [⟨['q', 'u'], ['g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "directNeg"), ("series", "rènhé")] }

def zh_A273 : Datum :=
  { id := "haspelmath1997_zh_A273"
    source := ⟨"haspelmath-1997", "(A273)"⟩
    method := some .elicitation
    language := "mand1415"
    primaryText := "Wǒ bù xiāngxìn rènhé rén lái le."
    glossedWords := [⟨['W', 'ǒ'], ['I'], [⟨['W', 'ǒ'], ['I'], none⟩]⟩, ⟨['b', 'ù'], ['n', 'o', 't'], [⟨['b', 'ù'], ['n', 'o', 't'], none⟩]⟩, ⟨['x', 'i', 'ā', 'n', 'g', 'x', 'ì', 'n'], ['t', 'h', 'i', 'n', 'k'], [⟨['x', 'i', 'ā', 'n', 'g', 'x', 'ì', 'n'], ['t', 'h', 'i', 'n', 'k'], none⟩]⟩, ⟨['r', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], [⟨['r', 'è', 'n', 'h', 'é'], ['a', 'n', 'y'], none⟩]⟩, ⟨['r', 'é', 'n'], ['m', 'a', 'n'], [⟨['r', 'é', 'n'], ['m', 'a', 'n'], none⟩]⟩, ⟨['l', 'á', 'i'], ['c', 'o', 'm', 'e'], [⟨['l', 'á', 'i'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['l', 'e'], ['P', 'E', 'R', 'F'], [⟨['l', 'e'], ['P', 'E', 'R', 'F'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.36"), ("function", "indirectNeg"), ("series", "rènhé")] }

def qu_A274a : Datum :=
  { id := "haspelmath1997_qu_A274a"
    source := ⟨"haspelmath-1997", "(A274a)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Ima-ta-chi wambra yurapa waqta-n-chaw riqa-rqa-n."
    glossedWords := [⟨['I', 'm', 'a', '-', 't', 'a', '-', 'c', 'h', 'i'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C', '-', 'V', 'A', 'L'], [⟨['I', 'm', 'a'], ['w', 'h', 'a', 't'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩, ⟨['c', 'h', 'i'], ['V', 'A', 'L'], some '-'⟩]⟩, ⟨['w', 'a', 'm', 'b', 'r', 'a'], ['b', 'o', 'y'], [⟨['w', 'a', 'm', 'b', 'r', 'a'], ['b', 'o', 'y'], none⟩]⟩, ⟨['y', 'u', 'r', 'a', 'p', 'a'], ['t', 'r', 'e', 'e'], [⟨['y', 'u', 'r', 'a', 'p', 'a'], ['t', 'r', 'e', 'e'], none⟩]⟩, ⟨['w', 'a', 'q', 't', 'a', '-', 'n', '-', 'c', 'h', 'a', 'w'], ['b', 'e', 'h', 'i', 'n', 'd', '-', '3', 'S', 'G', '-', 'L', 'O', 'C'], [⟨['w', 'a', 'q', 't', 'a'], ['b', 'e', 'h', 'i', 'n', 'd'], none⟩, ⟨['n'], ['3', 'S', 'G'], some '-'⟩, ⟨['c', 'h', 'a', 'w'], ['L', 'O', 'C'], some '-'⟩]⟩, ⟨['r', 'i', 'q', 'a', '-', 'r', 'q', 'a', '-', 'n'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '3', 'S', 'G'], [⟨['r', 'i', 'q', 'a'], ['s', 'e', 'e'], none⟩, ⟨['r', 'q', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n'], ['3', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "specificUnknown"), ("series", "bare interrogative")] }

def qu_A274b : Datum :=
  { id := "haspelmath1997_qu_A274b"
    source := ⟨"haspelmath-1997", "(A274b)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Pi-wan-chi qanyan awtobus-chaw parla-rqu-u."
    glossedWords := [⟨['P', 'i', '-', 'w', 'a', 'n', '-', 'c', 'h', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T', '-', 'V', 'A', 'L'], [⟨['P', 'i'], ['w', 'h', 'o'], none⟩, ⟨['w', 'a', 'n'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩, ⟨['c', 'h', 'i'], ['V', 'A', 'L'], some '-'⟩]⟩, ⟨['q', 'a', 'n', 'y', 'a', 'n'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['q', 'a', 'n', 'y', 'a', 'n'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['a', 'w', 't', 'o', 'b', 'u', 's', '-', 'c', 'h', 'a', 'w'], ['b', 'u', 's', '-', 'L', 'O', 'C'], [⟨['a', 'w', 't', 'o', 'b', 'u', 's'], ['b', 'u', 's'], none⟩, ⟨['c', 'h', 'a', 'w'], ['L', 'O', 'C'], some '-'⟩]⟩, ⟨['p', 'a', 'r', 'l', 'a', '-', 'r', 'q', 'u', '-', 'u'], ['t', 'a', 'l', 'k', '-', 'P', 'A', 'S', 'T', '-', '1', 'S', 'G'], [⟨['p', 'a', 'r', 'l', 'a'], ['t', 'a', 'l', 'k'], none⟩, ⟨['r', 'q', 'u'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['u'], ['1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "specificUnknown"), ("series", "bare interrogative")] }

def qu_A275a : Datum :=
  { id := "haspelmath1997_qu_A275a"
    source := ⟨"haspelmath-1997", "(A275a)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Mana musya-pti-iki-qa pi-ta-pis tapuku-y."
    glossedWords := [⟨['M', 'a', 'n', 'a'], ['n', 'o', 't'], [⟨['M', 'a', 'n', 'a'], ['n', 'o', 't'], none⟩]⟩, ⟨['m', 'u', 's', 'y', 'a', '-', 'p', 't', 'i', '-', 'i', 'k', 'i', '-', 'q', 'a'], ['k', 'n', 'o', 'w', '-', 'C', 'O', 'N', 'V', '-', '2', 'S', 'G', '-', 'T', 'O', 'P'], [⟨['m', 'u', 's', 'y', 'a'], ['k', 'n', 'o', 'w'], none⟩, ⟨['p', 't', 'i'], ['C', 'O', 'N', 'V'], some '-'⟩, ⟨['i', 'k', 'i'], ['2', 'S', 'G'], some '-'⟩, ⟨['q', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['p', 'i', '-', 't', 'a', '-', 'p', 'i', 's'], ['w', 'h', 'o', '-', 'A', 'C', 'C', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['p', 'i'], ['w', 'h', 'o'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['t', 'a', 'p', 'u', 'k', 'u', '-', 'y'], ['a', 's', 'k', '-', 'I', 'M', 'P', 'V'], [⟨['t', 'a', 'p', 'u', 'k', 'u'], ['a', 's', 'k'], none⟩, ⟨['y'], ['I', 'M', 'P', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "irrealis"), ("series", "-pis")] }

def qu_A275b : Datum :=
  { id := "haspelmath1997_qu_A275b"
    source := ⟨"haspelmath-1997", "(A275b)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Imay-pis Afrika-man-mi aywa-shaq."
    glossedWords := [⟨['I', 'm', 'a', 'y', '-', 'p', 'i', 's'], ['w', 'h', 'e', 'n', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['I', 'm', 'a', 'y'], ['w', 'h', 'e', 'n'], none⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'a', '-', 'm', 'a', 'n', '-', 'm', 'i'], ['A', 'f', 'r', 'i', 'c', 'a', '-', 'A', 'L', 'L', '-', 'V', 'A', 'L'], [⟨['A', 'f', 'r', 'i', 'k', 'a'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩, ⟨['m', 'a', 'n'], ['A', 'L', 'L'], some '-'⟩, ⟨['m', 'i'], ['V', 'A', 'L'], some '-'⟩]⟩, ⟨['a', 'y', 'w', 'a', '-', 's', 'h', 'a', 'q'], ['g', 'o', '-', 'F', 'U', 'T', '.', '1', 'S', 'G'], [⟨['a', 'y', 'w', 'a'], ['g', 'o'], none⟩, ⟨['s', 'h', 'a', 'q'], ['F', 'U', 'T', '.', '1', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "irrealis"), ("series", "-pis")] }

def qu_A276a : Datum :=
  { id := "haspelmath1997_qu_A276a"
    source := ⟨"haspelmath-1997", "(A276a)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Ima-ta-pis rika-rqu-nki-ku?"
    glossedWords := [⟨['I', 'm', 'a', '-', 't', 'a', '-', 'p', 'i', 's'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['I', 'm', 'a'], ['w', 'h', 'a', 't'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['r', 'i', 'k', 'a', '-', 'r', 'q', 'u', '-', 'n', 'k', 'i', '-', 'k', 'u'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', '2', 'S', 'G', '-', 'Q'], [⟨['r', 'i', 'k', 'a'], ['s', 'e', 'e'], none⟩, ⟨['r', 'q', 'u'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'k', 'i'], ['2', 'S', 'G'], some '-'⟩, ⟨['k', 'u'], ['Q'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "question"), ("series", "-pis")] }

def qu_A276b : Datum :=
  { id := "haspelmath1997_qu_A276b"
    source := ⟨"haspelmath-1997", "(A276b)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Ima-ta-pis rika-rnin-qa willa-ma-y."
    glossedWords := [⟨['I', 'm', 'a', '-', 't', 'a', '-', 'p', 'i', 's'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['I', 'm', 'a'], ['w', 'h', 'a', 't'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['r', 'i', 'k', 'a', '-', 'r', 'n', 'i', 'n', '-', 'q', 'a'], ['s', 'e', 'e', '-', '2', 'S', 'G', '-', 'T', 'O', 'P'], [⟨['r', 'i', 'k', 'a'], ['s', 'e', 'e'], none⟩, ⟨['r', 'n', 'i', 'n'], ['2', 'S', 'G'], some '-'⟩, ⟨['q', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['w', 'i', 'l', 'l', 'a', '-', 'm', 'a', '-', 'y'], ['t', 'e', 'l', 'l', '-', '1', 'S', 'G', '-', 'I', 'M', 'P', 'V'], [⟨['w', 'i', 'l', 'l', 'a'], ['t', 'e', 'l', 'l'], none⟩, ⟨['m', 'a'], ['1', 'S', 'G'], some '-'⟩, ⟨['y'], ['I', 'M', 'P', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "conditional"), ("series", "-pis")] }

def qu_A277 : Datum :=
  { id := "haspelmath1997_qu_A277"
    source := ⟨"haspelmath-1997", "(A277)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Ollqu wambra-m pi-piq-pis ras ayqiqninmi."
    glossedWords := [⟨['O', 'l', 'l', 'q', 'u'], ['m', 'a', 'l', 'e'], [⟨['O', 'l', 'l', 'q', 'u'], ['m', 'a', 'l', 'e'], none⟩]⟩, ⟨['w', 'a', 'm', 'b', 'r', 'a', '-', 'm'], ['b', 'o', 'y', '-', 'V', 'A', 'L'], [⟨['w', 'a', 'm', 'b', 'r', 'a'], ['b', 'o', 'y'], none⟩, ⟨['m'], ['V', 'A', 'L'], some '-'⟩]⟩, ⟨['p', 'i', '-', 'p', 'i', 'q', '-', 'p', 'i', 's'], ['w', 'h', 'o', '-', 'A', 'B', 'L', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['p', 'i'], ['w', 'h', 'o'], none⟩, ⟨['p', 'i', 'q'], ['A', 'B', 'L'], some '-'⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['r', 'a', 's'], ['f', 'a', 's', 't'], [⟨['r', 'a', 's'], ['f', 'a', 's', 't'], none⟩]⟩, ⟨['a', 'y', 'q', 'i', 'q', 'n', 'i', 'n', 'm', 'i'], ['r', 'u', 'n', 's'], [⟨['a', 'y', 'q', 'i', 'q', 'n', 'i', 'n', 'm', 'i'], ['r', 'u', 'n', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "comparative"), ("series", "-pis")] }

def qu_A278 : Datum :=
  { id := "haspelmath1997_qu_A278"
    source := ⟨"haspelmath-1997", "(A278)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Pi-pis kay problema-ta-qa atinman-mi."
    glossedWords := [⟨['P', 'i', '-', 'p', 'i', 's'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['P', 'i'], ['w', 'h', 'o'], none⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'a', 'y'], ['t', 'h', 'i', 's'], [⟨['k', 'a', 'y'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['p', 'r', 'o', 'b', 'l', 'e', 'm', 'a', '-', 't', 'a', '-', 'q', 'a'], ['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'A', 'C', 'C', '-', 'T', 'O', 'P'], [⟨['p', 'r', 'o', 'b', 'l', 'e', 'm', 'a'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩, ⟨['q', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['a', 't', 'i', 'n', 'm', 'a', 'n', '-', 'm', 'i'], ['s', 'o', 'l', 'v', 'e', 's'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "freeChoice"), ("series", "-pis")] }

def qu_A279a : Datum :=
  { id := "haspelmath1997_qu_A279a"
    source := ⟨"weber-1989", "p. 21"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Ama ima-pis ni-y-chu."
    glossedWords := [⟨['A', 'm', 'a'], ['n', 'o', 't'], [⟨['A', 'm', 'a'], ['n', 'o', 't'], none⟩]⟩, ⟨['i', 'm', 'a', '-', 'p', 'i', 's'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['i', 'm', 'a'], ['w', 'h', 'a', 't'], none⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['n', 'i', '-', 'y', '-', 'c', 'h', 'u'], ['s', 'a', 'y', '-', 'I', 'M', 'P', 'V', '.', '2', 'S', 'G', '-', 'N', 'E', 'G'], [⟨['n', 'i'], ['s', 'a', 'y'], none⟩, ⟨['y'], ['I', 'M', 'P', 'V', '.', '2', 'S', 'G'], some '-'⟩, ⟨['c', 'h', 'u'], ['N', 'E', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "directNeg"), ("series", "-pis"), ("method", "description")] }

def qu_A279b : Datum :=
  { id := "haspelmath1997_qu_A279b"
    source := ⟨"haspelmath-1997", "(A279b)"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Pi-pis ni ima-ta-pis ni-ma-rqa-n-tsu."
    glossedWords := [⟨['P', 'i', '-', 'p', 'i', 's'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['P', 'i'], ['w', 'h', 'o'], none⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['n', 'i'], ['n', 'o', 't', '.', 'e', 'v', 'e', 'n'], [⟨['n', 'i'], ['n', 'o', 't', '.', 'e', 'v', 'e', 'n'], none⟩]⟩, ⟨['i', 'm', 'a', '-', 't', 'a', '-', 'p', 'i', 's'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['i', 'm', 'a'], ['w', 'h', 'a', 't'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['n', 'i', '-', 'm', 'a', '-', 'r', 'q', 'a', '-', 'n', '-', 't', 's', 'u'], ['t', 'e', 'l', 'l', '-', '1', 'S', 'G', '-', 'P', 'A', 'S', 'T', '-', '3', 'S', 'G', '-', 'N', 'E', 'G'], [⟨['n', 'i'], ['t', 'e', 'l', 'l'], none⟩, ⟨['m', 'a'], ['1', 'S', 'G'], some '-'⟩, ⟨['r', 'q', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n'], ['3', 'S', 'G'], some '-'⟩, ⟨['t', 's', 'u'], ['N', 'E', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "directNeg"), ("series", "-pis")] }

def qu_A280 : Datum :=
  { id := "haspelmath1997_qu_A280"
    source := ⟨"weber-1989", "p. 340"⟩
    method := some .elicitation
    language := "huay1240"
    primaryText := "Mana muna-shkaa-chu pi-pis musyanan-ta."
    glossedWords := [⟨['M', 'a', 'n', 'a'], ['n', 'o', 't'], [⟨['M', 'a', 'n', 'a'], ['n', 'o', 't'], none⟩]⟩, ⟨['m', 'u', 'n', 'a', '-', 's', 'h', 'k', 'a', 'a', '-', 'c', 'h', 'u'], ['w', 'a', 'n', 't', '-', 'P', 'E', 'R', 'F', '.', '1', 'S', 'G', '-', 'N', 'E', 'G'], [⟨['m', 'u', 'n', 'a'], ['w', 'a', 'n', 't'], none⟩, ⟨['s', 'h', 'k', 'a', 'a'], ['P', 'E', 'R', 'F', '.', '1', 'S', 'G'], some '-'⟩, ⟨['c', 'h', 'u'], ['N', 'E', 'G'], some '-'⟩]⟩, ⟨['p', 'i', '-', 'p', 'i', 's'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['p', 'i'], ['w', 'h', 'o'], none⟩, ⟨['p', 'i', 's'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['m', 'u', 's', 'y', 'a', 'n', 'a', 'n', '-', 't', 'a'], ['k', 'n', 'o', 'w', '-', 'A', 'C', 'C'], [⟨['m', 'u', 's', 'y', 'a', 'n', 'a', 'n'], ['k', 'n', 'o', 'w'], none⟩, ⟨['t', 'a'], ['A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.37"), ("function", "indirectNeg"), ("series", "-pis"), ("method", "description")] }

def ja_A281_unknown : Datum :=
  { id := "haspelmath1997_ja_A281_unknown"
    source := ⟨"haspelmath-1997", "(A281)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Dare-ka kara denwa at-ta kedo, dare kara da ka wakara-na-i."
    glossedWords := [⟨['D', 'a', 'r', 'e', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['D', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['d', 'e', 'n', 'w', 'a'], ['p', 'h', 'o', 'n', 'e'], [⟨['d', 'e', 'n', 'w', 'a'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['a', 't', '-', 't', 'a'], ['b', 'e', '-', 'P', 'A', 'S', 'T'], [⟨['a', 't'], ['b', 'e'], none⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['k', 'e', 'd', 'o'], ['t', 'h', 'o', 'u', 'g', 'h'], [⟨['k', 'e', 'd', 'o'], ['t', 'h', 'o', 'u', 'g', 'h'], none⟩]⟩, ⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], [⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩]⟩, ⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['d', 'a'], ['b', 'e', ':', 'P', 'R', 'E', 'S'], [⟨['d', 'a'], ['b', 'e', ':', 'P', 'R', 'E', 'S'], none⟩]⟩, ⟨['k', 'a'], ['Q'], [⟨['k', 'a'], ['Q'], none⟩]⟩, ⟨['w', 'a', 'k', 'a', 'r', 'a', '-', 'n', 'a', '-', 'i'], ['k', 'n', 'o', 'w', '-', 'N', 'E', 'G', '-', 'P', 'R', 'E', 'S'], [⟨['w', 'a', 'k', 'a', 'r', 'a'], ['k', 'n', 'o', 'w'], none⟩, ⟨['n', 'a'], ['N', 'E', 'G'], some '-'⟩, ⟨['i'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "specificUnknown"), ("series", "-ka")] }

def ja_A281_known : Datum :=
  { id := "haspelmath1997_ja_A281_known"
    source := ⟨"haspelmath-1997", "(A281)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Dare-ka kara denwa at-ta kedo, dare kara da ka ate-te goran."
    glossedWords := [⟨['D', 'a', 'r', 'e', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['D', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['d', 'e', 'n', 'w', 'a'], ['p', 'h', 'o', 'n', 'e'], [⟨['d', 'e', 'n', 'w', 'a'], ['p', 'h', 'o', 'n', 'e'], none⟩]⟩, ⟨['a', 't', '-', 't', 'a'], ['b', 'e', '-', 'P', 'A', 'S', 'T'], [⟨['a', 't'], ['b', 'e'], none⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['k', 'e', 'd', 'o'], ['t', 'h', 'o', 'u', 'g', 'h'], [⟨['k', 'e', 'd', 'o'], ['t', 'h', 'o', 'u', 'g', 'h'], none⟩]⟩, ⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], [⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩]⟩, ⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['k', 'a', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['d', 'a'], ['b', 'e', ':', 'P', 'R', 'E', 'S'], [⟨['d', 'a'], ['b', 'e', ':', 'P', 'R', 'E', 'S'], none⟩]⟩, ⟨['k', 'a'], ['Q'], [⟨['k', 'a'], ['Q'], none⟩]⟩, ⟨['a', 't', 'e', '-', 't', 'e'], ['f', 'i', 'g', 'u', 'r', 'e', '.', 'o', 'u', 't', '-', 'C', 'O', 'N', 'V'], [⟨['a', 't', 'e'], ['f', 'i', 'g', 'u', 'r', 'e', '.', 'o', 'u', 't'], none⟩, ⟨['t', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['g', 'o', 'r', 'a', 'n'], ['t', 'r', 'y', ':', 'I', 'M', 'P', 'V'], [⟨['g', 'o', 'r', 'a', 'n'], ['t', 'r', 'y', ':', 'I', 'M', 'P', 'V'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "specificKnown"), ("series", "-ka")] }

def ja_A282a : Datum :=
  { id := "haspelmath1997_ja_A282a"
    source := ⟨"haspelmath-1997", "(A282a)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Dare-ka ni ki-ite mi-masyoo."
    glossedWords := [⟨['D', 'a', 'r', 'e', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['D', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['n', 'i'], ['D', 'A', 'T'], [⟨['n', 'i'], ['D', 'A', 'T'], none⟩]⟩, ⟨['k', 'i', '-', 'i', 't', 'e'], ['a', 's', 'k', '-', 'C', 'O', 'N', 'V'], [⟨['k', 'i'], ['a', 's', 'k'], none⟩, ⟨['i', 't', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['m', 'i', '-', 'm', 'a', 's', 'y', 'o', 'o'], ['t', 'r', 'y', '-', 'P', 'O', 'L', ':', 'H', 'O', 'R', 'T'], [⟨['m', 'i'], ['t', 'r', 'y'], none⟩, ⟨['m', 'a', 's', 'y', 'o', 'o'], ['P', 'O', 'L', ':', 'H', 'O', 'R', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "irrealis"), ("series", "-ka")] }

def ja_A282b : Datum :=
  { id := "haspelmath1997_ja_A282b"
    source := ⟨"ohno-1984", "p. 238"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Minna-ga nani-ka-o tabe-ta."
    glossedWords := [⟨['M', 'i', 'n', 'n', 'a', '-', 'g', 'a'], ['e', 'v', 'e', 'r', 'y', '-', 'N', 'O', 'M'], [⟨['M', 'i', 'n', 'n', 'a'], ['e', 'v', 'e', 'r', 'y'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['n', 'a', 'n', 'i', '-', 'k', 'a', '-', 'o'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F', '-', 'A', 'C', 'C'], [⟨['n', 'a', 'n', 'i'], ['w', 'h', 'a', 't'], none⟩, ⟨['k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'a', 'b', 'e', '-', 't', 'a'], ['e', 'a', 't', '-', 'P', 'A', 'S', 'T'], [⟨['t', 'a', 'b', 'e'], ['e', 'a', 't'], none⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "irrealis"), ("series", "-ka"), ("method", "description")] }

def ja_A283a : Datum :=
  { id := "haspelmath1997_ja_A283a"
    source := ⟨"mcgloin-1976", "p. 409"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Rusutyuu-ni dare-ka ki-masi-ta ka?"
    glossedWords := [⟨['R', 'u', 's', 'u', 't', 'y', 'u', 'u', '-', 'n', 'i'], ['a', 'b', 's', 'e', 'n', 'c', 'e', '.', 'd', 'u', 'r', 'a', 't', 'i', 'o', 'n', '-', 'D', 'A', 'T'], [⟨['R', 'u', 's', 'u', 't', 'y', 'u', 'u'], ['a', 'b', 's', 'e', 'n', 'c', 'e', '.', 'd', 'u', 'r', 'a', 't', 'i', 'o', 'n'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['d', 'a', 'r', 'e', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'i', '-', 'm', 'a', 's', 'i', '-', 't', 'a'], ['c', 'o', 'm', 'e', '-', 'P', 'O', 'L', '-', 'P', 'A', 'S', 'T'], [⟨['k', 'i'], ['c', 'o', 'm', 'e'], none⟩, ⟨['m', 'a', 's', 'i'], ['P', 'O', 'L'], some '-'⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['k', 'a'], ['Q'], [⟨['k', 'a'], ['Q'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "question"), ("series", "-ka"), ("method", "description")] }

def ja_A283a_mo : Datum :=
  { id := "haspelmath1997_ja_A283a_mo"
    source := ⟨"haspelmath-1997", "(A283a)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Rusutyuu-ni dare-mo ki-masi-ta ka?"
    glossedWords := [⟨['R', 'u', 's', 'u', 't', 'y', 'u', 'u', '-', 'n', 'i'], ['a', 'b', 's', 'e', 'n', 'c', 'e', '.', 'd', 'u', 'r', 'a', 't', 'i', 'o', 'n', '-', 'D', 'A', 'T'], [⟨['R', 'u', 's', 'u', 't', 'y', 'u', 'u'], ['a', 'b', 's', 'e', 'n', 'c', 'e', '.', 'd', 'u', 'r', 'a', 't', 'i', 'o', 'n'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['d', 'a', 'r', 'e', '-', 'm', 'o'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['m', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'i', '-', 'm', 'a', 's', 'i', '-', 't', 'a'], ['c', 'o', 'm', 'e', '-', 'P', 'O', 'L', '-', 'P', 'A', 'S', 'T'], [⟨['k', 'i'], ['c', 'o', 'm', 'e'], none⟩, ⟨['m', 'a', 's', 'i'], ['P', 'O', 'L'], some '-'⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['k', 'a'], ['Q'], [⟨['k', 'a'], ['Q'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.38"), ("function", "question"), ("series", "-mo")] }

def ja_A283b : Datum :=
  { id := "haspelmath1997_ja_A283b"
    source := ⟨"mcgloin-1976", "p. 415"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Nani-ka tabe-tara, eiga e ture-te it-te age-na-i yo."
    glossedWords := [⟨['N', 'a', 'n', 'i', '-', 'k', 'a'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['N', 'a', 'n', 'i'], ['w', 'h', 'a', 't'], none⟩, ⟨['k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['t', 'a', 'b', 'e', '-', 't', 'a', 'r', 'a'], ['e', 'a', 't', '-', 'C', 'O', 'N', 'D'], [⟨['t', 'a', 'b', 'e'], ['e', 'a', 't'], none⟩, ⟨['t', 'a', 'r', 'a'], ['C', 'O', 'N', 'D'], some '-'⟩]⟩, ⟨['e', 'i', 'g', 'a'], ['m', 'o', 'v', 'i', 'e'], [⟨['e', 'i', 'g', 'a'], ['m', 'o', 'v', 'i', 'e'], none⟩]⟩, ⟨['e'], ['t', 'o'], [⟨['e'], ['t', 'o'], none⟩]⟩, ⟨['t', 'u', 'r', 'e', '-', 't', 'e'], ['t', 'a', 'k', 'e', '-', 'C', 'O', 'N', 'V'], [⟨['t', 'u', 'r', 'e'], ['t', 'a', 'k', 'e'], none⟩, ⟨['t', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['i', 't', '-', 't', 'e'], ['g', 'o', '-', 'C', 'O', 'N', 'V'], [⟨['i', 't'], ['g', 'o'], none⟩, ⟨['t', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['a', 'g', 'e', '-', 'n', 'a', '-', 'i'], ['g', 'i', 'v', 'e', '-', 'N', 'E', 'G', '-', 'P', 'R', 'E', 'S'], [⟨['a', 'g', 'e'], ['g', 'i', 'v', 'e'], none⟩, ⟨['n', 'a'], ['N', 'E', 'G'], some '-'⟩, ⟨['i'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩, ⟨['y', 'o'], ['A', 'S', 'S'], [⟨['y', 'o'], ['A', 'S', 'S'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "conditional"), ("series", "-ka"), ("method", "description")] }

def ja_A283b_mo : Datum :=
  { id := "haspelmath1997_ja_A283b_mo"
    source := ⟨"haspelmath-1997", "(A283b)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Nani-mo tabe-tara, eiga e ture-te it-te age-na-i yo."
    glossedWords := [⟨['N', 'a', 'n', 'i', '-', 'm', 'o'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['N', 'a', 'n', 'i'], ['w', 'h', 'a', 't'], none⟩, ⟨['m', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['t', 'a', 'b', 'e', '-', 't', 'a', 'r', 'a'], ['e', 'a', 't', '-', 'C', 'O', 'N', 'D'], [⟨['t', 'a', 'b', 'e'], ['e', 'a', 't'], none⟩, ⟨['t', 'a', 'r', 'a'], ['C', 'O', 'N', 'D'], some '-'⟩]⟩, ⟨['e', 'i', 'g', 'a'], ['m', 'o', 'v', 'i', 'e'], [⟨['e', 'i', 'g', 'a'], ['m', 'o', 'v', 'i', 'e'], none⟩]⟩, ⟨['e'], ['t', 'o'], [⟨['e'], ['t', 'o'], none⟩]⟩, ⟨['t', 'u', 'r', 'e', '-', 't', 'e'], ['t', 'a', 'k', 'e', '-', 'C', 'O', 'N', 'V'], [⟨['t', 'u', 'r', 'e'], ['t', 'a', 'k', 'e'], none⟩, ⟨['t', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['i', 't', '-', 't', 'e'], ['g', 'o', '-', 'C', 'O', 'N', 'V'], [⟨['i', 't'], ['g', 'o'], none⟩, ⟨['t', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['a', 'g', 'e', '-', 'n', 'a', '-', 'i'], ['g', 'i', 'v', 'e', '-', 'N', 'E', 'G', '-', 'P', 'R', 'E', 'S'], [⟨['a', 'g', 'e'], ['g', 'i', 'v', 'e'], none⟩, ⟨['n', 'a'], ['N', 'E', 'G'], some '-'⟩, ⟨['i'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩, ⟨['y', 'o'], ['A', 'S', 'S'], [⟨['y', 'o'], ['A', 'S', 'S'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.38"), ("function", "conditional"), ("series", "-mo")] }

def ja_A284 : Datum :=
  { id := "haspelmath1997_ja_A284"
    source := ⟨"haspelmath-1997", "(A284)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Kono syoonen-wa kono kurasu-no dare-yori-mo hayaku hasir-u."
    glossedWords := [⟨['K', 'o', 'n', 'o'], ['t', 'h', 'i', 's'], [⟨['K', 'o', 'n', 'o'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'y', 'o', 'o', 'n', 'e', 'n', '-', 'w', 'a'], ['b', 'o', 'y', '-', 'T', 'O', 'P'], [⟨['s', 'y', 'o', 'o', 'n', 'e', 'n'], ['b', 'o', 'y'], none⟩, ⟨['w', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['k', 'o', 'n', 'o'], ['t', 'h', 'i', 's'], [⟨['k', 'o', 'n', 'o'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['k', 'u', 'r', 'a', 's', 'u', '-', 'n', 'o'], ['c', 'l', 'a', 's', 's', '-', 'G', 'E', 'N'], [⟨['k', 'u', 'r', 'a', 's', 'u'], ['c', 'l', 'a', 's', 's'], none⟩, ⟨['n', 'o'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['d', 'a', 'r', 'e', '-', 'y', 'o', 'r', 'i', '-', 'm', 'o'], ['w', 'h', 'o', '-', 'f', 'r', 'o', 'm', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['y', 'o', 'r', 'i'], ['f', 'r', 'o', 'm'], some '-'⟩, ⟨['m', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['h', 'a', 'y', 'a', 'k', 'u'], ['f', 'a', 's', 't'], [⟨['h', 'a', 'y', 'a', 'k', 'u'], ['f', 'a', 's', 't'], none⟩]⟩, ⟨['h', 'a', 's', 'i', 'r', '-', 'u'], ['r', 'u', 'n', '-', 'P', 'R', 'E', 'S'], [⟨['h', 'a', 's', 'i', 'r'], ['r', 'u', 'n'], none⟩, ⟨['u'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "comparative"), ("series", "-mo")] }

def ja_A285 : Datum :=
  { id := "haspelmath1997_ja_A285"
    source := ⟨"haspelmath-1997", "(A285)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Dare-mo kanojo-o aisi-te i-na-i."
    glossedWords := [⟨['D', 'a', 'r', 'e', '-', 'm', 'o'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['D', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['m', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 'o', 'j', 'o', '-', 'o'], ['s', 'h', 'e', '-', 'A', 'C', 'C'], [⟨['k', 'a', 'n', 'o', 'j', 'o'], ['s', 'h', 'e'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['a', 'i', 's', 'i', '-', 't', 'e'], ['l', 'o', 'v', 'e', '-', 'C', 'O', 'N', 'V'], [⟨['a', 'i', 's', 'i'], ['l', 'o', 'v', 'e'], none⟩, ⟨['t', 'e'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['i', '-', 'n', 'a', '-', 'i'], ['D', 'U', 'R', '-', 'N', 'E', 'G', '-', 'P', 'R', 'E', 'S'], [⟨['i'], ['D', 'U', 'R'], none⟩, ⟨['n', 'a'], ['N', 'E', 'G'], some '-'⟩, ⟨['i'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "directNeg"), ("series", "-mo")] }

def ja_A286 : Datum :=
  { id := "haspelmath1997_ja_A286"
    source := ⟨"mcgloin-1976", "p. 405"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Kyoo-wa dare-mo ku-ru to omow-ana-i."
    glossedWords := [⟨['K', 'y', 'o', 'o', '-', 'w', 'a'], ['t', 'o', 'd', 'a', 'y', '-', 'T', 'O', 'P'], [⟨['K', 'y', 'o', 'o'], ['t', 'o', 'd', 'a', 'y'], none⟩, ⟨['w', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['d', 'a', 'r', 'e', '-', 'm', 'o'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['d', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['m', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'u', '-', 'r', 'u'], ['c', 'o', 'm', 'e', '-', 'P', 'R', 'E', 'S'], [⟨['k', 'u'], ['c', 'o', 'm', 'e'], none⟩, ⟨['r', 'u'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩, ⟨['t', 'o'], ['S', 'B', 'O', 'R'], [⟨['t', 'o'], ['S', 'B', 'O', 'R'], none⟩]⟩, ⟨['o', 'm', 'o', 'w', '-', 'a', 'n', 'a', '-', 'i'], ['t', 'h', 'i', 'n', 'k', '-', 'N', 'E', 'G', '-', 'P', 'R', 'E', 'S'], [⟨['o', 'm', 'o', 'w'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['a', 'n', 'a'], ['N', 'E', 'G'], some '-'⟩, ⟨['i'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "indirectNeg"), ("series", "-mo"), ("method", "description")] }

def ja_A287 : Datum :=
  { id := "haspelmath1997_ja_A287"
    source := ⟨"haspelmath-1997", "(A287)"⟩
    method := some .elicitation
    language := "nucl1643"
    primaryText := "Dare-demo deki-masu."
    glossedWords := [⟨['D', 'a', 'r', 'e', '-', 'd', 'e', 'm', 'o'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['D', 'a', 'r', 'e'], ['w', 'h', 'o'], none⟩, ⟨['d', 'e', 'm', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['d', 'e', 'k', 'i', '-', 'm', 'a', 's', 'u'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'e', '-', 'P', 'O', 'L', '-', 'P', 'R', 'E', 'S'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.38"), ("function", "freeChoice"), ("series", "-demo")] }

def ko_A288a_bare_unknown : Datum :=
  { id := "haspelmath1997_ko_A288a_bare_unknown"
    source := ⟨"haspelmath-1997", "(A288a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwu'-ka kel-ess-ta."
    glossedWords := [⟨['N', 'w', 'u', '\'', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'N', 'O', 'M'], [⟨['N', 'w', 'u', '\''], ['w', 'h', 'o'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'e', 'l', '-', 'e', 's', 's', '-', 't', 'a'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['k', 'e', 'l'], ['c', 'a', 'l', 'l'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "The speaker did not catch the caller's name."
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "specificUnknown"), ("series", "bare interrogative")] }

def ko_A288a_nka_unknown : Datum :=
  { id := "haspelmath1997_ko_A288a_nka_unknown"
    source := ⟨"haspelmath-1997", "(A288a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-inka-ka kel-ess-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 'i', 'n', 'k', 'a', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F', '-', 'N', 'O', 'M'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['i', 'n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'e', 'l', '-', 'e', 's', 's', '-', 't', 'a'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['k', 'e', 'l'], ['c', 'a', 'l', 'l'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "The speaker did not catch the caller's name."
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "specificUnknown"), ("series", "-nka")] }

def ko_A288a_bare_known : Datum :=
  { id := "haspelmath1997_ko_A288a_bare_known"
    source := ⟨"haspelmath-1997", "(A288a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwu'-ka kel-ess-ta."
    glossedWords := [⟨['N', 'w', 'u', '\'', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'N', 'O', 'M'], [⟨['N', 'w', 'u', '\''], ['w', 'h', 'o'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'e', 'l', '-', 'e', 's', 's', '-', 't', 'a'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['k', 'e', 'l'], ['c', 'a', 'l', 'l'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "The speaker goes on: guess who."
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "specificKnown"), ("series", "bare interrogative")] }

def ko_A288a_nka_known : Datum :=
  { id := "haspelmath1997_ko_A288a_nka_known"
    source := ⟨"haspelmath-1997", "(A288a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-inka-ka kel-ess-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 'i', 'n', 'k', 'a', '-', 'k', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F', '-', 'N', 'O', 'M'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['i', 'n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'e', 'l', '-', 'e', 's', 's', '-', 't', 'a'], ['c', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['k', 'e', 'l'], ['c', 'a', 'l', 'l'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "The speaker goes on: guess who."
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "specificKnown"), ("series", "-nka")] }

def ko_A288b_bare : Datum :=
  { id := "haspelmath1997_ko_A288b_bare"
    source := ⟨"haspelmath-1997", "(A288b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonyen-un mues-ul po-ass-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', 'n', '-', 'u', 'n'], ['b', 'o', 'y', '-', 'N', 'O', 'M'], [⟨['s', 'o', 'n', 'y', 'e', 'n'], ['b', 'o', 'y'], none⟩, ⟨['u', 'n'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'u', 'l'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'o', '-', 'a', 's', 's', '-', 't', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['p', 'o'], ['s', 'e', 'e'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "specificUnknown"), ("series", "bare interrogative")] }

def ko_A288b_nka : Datum :=
  { id := "haspelmath1997_ko_A288b_nka"
    source := ⟨"haspelmath-1997", "(A288b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonyen-un mues-inka-lul po-ass-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', 'n', '-', 'u', 'n'], ['b', 'o', 'y', '-', 'N', 'O', 'M'], [⟨['s', 'o', 'n', 'y', 'e', 'n'], ['b', 'o', 'y'], none⟩, ⟨['u', 'n'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'i', 'n', 'k', 'a', '-', 'l', 'u', 'l'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['i', 'n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'o', '-', 'a', 's', 's', '-', 't', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['p', 'o'], ['s', 'e', 'e'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "specificUnknown"), ("series", "-nka")] }

def ko_A289a_bare : Datum :=
  { id := "haspelmath1997_ko_A289a_bare"
    source := ⟨"haspelmath-1997", "(A289a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Molu-myen, nwukwu-eykey mul-ela."
    glossedWords := [⟨['M', 'o', 'l', 'u', '-', 'm', 'y', 'e', 'n'], ['i', 'g', 'n', 'o', 'r', 'a', 'n', 't', '-', 'C', 'O', 'N', 'V'], [⟨['M', 'o', 'l', 'u'], ['i', 'g', 'n', 'o', 'r', 'a', 'n', 't'], none⟩, ⟨['m', 'y', 'e', 'n'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['n', 'w', 'u', 'k', 'w', 'u', '-', 'e', 'y', 'k', 'e', 'y'], ['w', 'h', 'o', '-', 'D', 'A', 'T'], [⟨['n', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['e', 'y', 'k', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['m', 'u', 'l', '-', 'e', 'l', 'a'], ['a', 's', 'k', '-', 'I', 'M', 'P', 'V'], [⟨['m', 'u', 'l'], ['a', 's', 'k'], none⟩, ⟨['e', 'l', 'a'], ['I', 'M', 'P', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "irrealis"), ("series", "bare interrogative")] }

def ko_A289a_nka : Datum :=
  { id := "haspelmath1997_ko_A289a_nka"
    source := ⟨"haspelmath-1997", "(A289a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Molu-myen, nwukwu-nka-eykey mul-ela."
    glossedWords := [⟨['M', 'o', 'l', 'u', '-', 'm', 'y', 'e', 'n'], ['i', 'g', 'n', 'o', 'r', 'a', 'n', 't', '-', 'C', 'O', 'N', 'V'], [⟨['M', 'o', 'l', 'u'], ['i', 'g', 'n', 'o', 'r', 'a', 'n', 't'], none⟩, ⟨['m', 'y', 'e', 'n'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['n', 'w', 'u', 'k', 'w', 'u', '-', 'n', 'k', 'a', '-', 'e', 'y', 'k', 'e', 'y'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F', '-', 'D', 'A', 'T'], [⟨['n', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['e', 'y', 'k', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['m', 'u', 'l', '-', 'e', 'l', 'a'], ['a', 's', 'k', '-', 'I', 'M', 'P', 'V'], [⟨['m', 'u', 'l'], ['a', 's', 'k'], none⟩, ⟨['e', 'l', 'a'], ['I', 'M', 'P', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "irrealis"), ("series", "-nka")] }

def ko_A289b : Datum :=
  { id := "haspelmath1997_ko_A289b"
    source := ⟨"martin-lee-1969", "p. 411"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Eti ka-psita."
    glossedWords := [⟨['E', 't', 'i'], ['w', 'h', 'e', 'r', 'e'], [⟨['E', 't', 'i'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['k', 'a', '-', 'p', 's', 'i', 't', 'a'], ['g', 'o', '-', 'H', 'O', 'R', 'T'], [⟨['k', 'a'], ['g', 'o'], none⟩, ⟨['p', 's', 'i', 't', 'a'], ['H', 'O', 'R', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "irrealis"), ("series", "bare interrogative"), ("method", "description")] }

def ko_A290a_bare : Datum :=
  { id := "haspelmath1997_ko_A290a_bare"
    source := ⟨"haspelmath-1997", "(A290a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonye-ka mues-ul chacu-myen, kunye emeni-eykey malha-lkesi-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', '-', 'k', 'a'], ['g', 'i', 'r', 'l', '-', 'T', 'O', 'P'], [⟨['s', 'o', 'n', 'y', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'u', 'l'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'u', '-', 'm', 'y', 'e', 'n'], ['f', 'i', 'n', 'd', '-', 'C', 'O', 'N', 'V'], [⟨['c', 'h', 'a', 'c', 'u'], ['f', 'i', 'n', 'd'], none⟩, ⟨['m', 'y', 'e', 'n'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], [⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['e', 'm', 'e', 'n', 'i', '-', 'e', 'y', 'k', 'e', 'y'], ['m', 'o', 't', 'h', 'e', 'r', '-', 'D', 'A', 'T'], [⟨['e', 'm', 'e', 'n', 'i'], ['m', 'o', 't', 'h', 'e', 'r'], none⟩, ⟨['e', 'y', 'k', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['m', 'a', 'l', 'h', 'a', '-', 'l', 'k', 'e', 's', 'i', '-', 't', 'a'], ['t', 'e', 'l', 'l', '-', 'F', 'U', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['m', 'a', 'l', 'h', 'a'], ['t', 'e', 'l', 'l'], none⟩, ⟨['l', 'k', 'e', 's', 'i'], ['F', 'U', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "conditional"), ("series", "bare interrogative")] }

def ko_A290a_nka : Datum :=
  { id := "haspelmath1997_ko_A290a_nka"
    source := ⟨"haspelmath-1997", "(A290a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonye-ka mue-nka-lul chacu-myen, kunye emeni-eykey malha-lkesi-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', '-', 'k', 'a'], ['g', 'i', 'r', 'l', '-', 'T', 'O', 'P'], [⟨['s', 'o', 'n', 'y', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['m', 'u', 'e', '-', 'n', 'k', 'a', '-', 'l', 'u', 'l'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'e'], ['w', 'h', 'a', 't'], none⟩, ⟨['n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'u', '-', 'm', 'y', 'e', 'n'], ['f', 'i', 'n', 'd', '-', 'C', 'O', 'N', 'V'], [⟨['c', 'h', 'a', 'c', 'u'], ['f', 'i', 'n', 'd'], none⟩, ⟨['m', 'y', 'e', 'n'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], [⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['e', 'm', 'e', 'n', 'i', '-', 'e', 'y', 'k', 'e', 'y'], ['m', 'o', 't', 'h', 'e', 'r', '-', 'D', 'A', 'T'], [⟨['e', 'm', 'e', 'n', 'i'], ['m', 'o', 't', 'h', 'e', 'r'], none⟩, ⟨['e', 'y', 'k', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['m', 'a', 'l', 'h', 'a', '-', 'l', 'k', 'e', 's', 'i', '-', 't', 'a'], ['t', 'e', 'l', 'l', '-', 'F', 'U', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['m', 'a', 'l', 'h', 'a'], ['t', 'e', 'l', 'l'], none⟩, ⟨['l', 'k', 'e', 's', 'i'], ['F', 'U', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "conditional"), ("series", "-nka")] }

def ko_A290a_na : Datum :=
  { id := "haspelmath1997_ko_A290a_na"
    source := ⟨"haspelmath-1997", "(A290a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonye-ka mues-ina chacu-myen, kunye emeni-eykey malha-lkesi-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', '-', 'k', 'a'], ['g', 'i', 'r', 'l', '-', 'T', 'O', 'P'], [⟨['s', 'o', 'n', 'y', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'i', 'n', 'a'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['i', 'n', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'u', '-', 'm', 'y', 'e', 'n'], ['f', 'i', 'n', 'd', '-', 'C', 'O', 'N', 'V'], [⟨['c', 'h', 'a', 'c', 'u'], ['f', 'i', 'n', 'd'], none⟩, ⟨['m', 'y', 'e', 'n'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], [⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['e', 'm', 'e', 'n', 'i', '-', 'e', 'y', 'k', 'e', 'y'], ['m', 'o', 't', 'h', 'e', 'r', '-', 'D', 'A', 'T'], [⟨['e', 'm', 'e', 'n', 'i'], ['m', 'o', 't', 'h', 'e', 'r'], none⟩, ⟨['e', 'y', 'k', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['m', 'a', 'l', 'h', 'a', '-', 'l', 'k', 'e', 's', 'i', '-', 't', 'a'], ['t', 'e', 'l', 'l', '-', 'F', 'U', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['m', 'a', 'l', 'h', 'a'], ['t', 'e', 'l', 'l'], none⟩, ⟨['l', 'k', 'e', 's', 'i'], ['F', 'U', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.39"), ("function", "conditional"), ("series", "-na")] }

def ko_A290a_tunci : Datum :=
  { id := "haspelmath1997_ko_A290a_tunci"
    source := ⟨"haspelmath-1997", "(A290a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonye-ka mues-itunci chacu-myen, kunye emeni-eykey malha-lkesi-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', '-', 'k', 'a'], ['g', 'i', 'r', 'l', '-', 'T', 'O', 'P'], [⟨['s', 'o', 'n', 'y', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'i', 't', 'u', 'n', 'c', 'i'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['i', 't', 'u', 'n', 'c', 'i'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'u', '-', 'm', 'y', 'e', 'n'], ['f', 'i', 'n', 'd', '-', 'C', 'O', 'N', 'V'], [⟨['c', 'h', 'a', 'c', 'u'], ['f', 'i', 'n', 'd'], none⟩, ⟨['m', 'y', 'e', 'n'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], [⟨['k', 'u', 'n', 'y', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['e', 'm', 'e', 'n', 'i', '-', 'e', 'y', 'k', 'e', 'y'], ['m', 'o', 't', 'h', 'e', 'r', '-', 'D', 'A', 'T'], [⟨['e', 'm', 'e', 'n', 'i'], ['m', 'o', 't', 'h', 'e', 'r'], none⟩, ⟨['e', 'y', 'k', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['m', 'a', 'l', 'h', 'a', '-', 'l', 'k', 'e', 's', 'i', '-', 't', 'a'], ['t', 'e', 'l', 'l', '-', 'F', 'U', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['m', 'a', 'l', 'h', 'a'], ['t', 'e', 'l', 'l'], none⟩, ⟨['l', 'k', 'e', 's', 'i'], ['F', 'U', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.39"), ("function", "conditional"), ("series", "-tunci")] }

def ko_A290b_bare : Datum :=
  { id := "haspelmath1997_ko_A290b_bare"
    source := ⟨"haspelmath-1997", "(A290b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Chelswu mues-ul ilk-ess-ni?"
    glossedWords := [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], none⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'u', 'l'], ['w', 'h', 'a', 't', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['i', 'l', 'k', '-', 'e', 's', 's', '-', 'n', 'i'], ['r', 'e', 'a', 'd', '-', 'P', 'A', 'S', 'T', '-', 'Q'], [⟨['i', 'l', 'k'], ['r', 'e', 'a', 'd'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'i'], ['Q'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "question"), ("series", "bare interrogative")] }

def ko_A290b_nka : Datum :=
  { id := "haspelmath1997_ko_A290b_nka"
    source := ⟨"haspelmath-1997", "(A290b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Chelswu mue-nka-lul ilk-ess-ni?"
    glossedWords := [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], none⟩]⟩, ⟨['m', 'u', 'e', '-', 'n', 'k', 'a', '-', 'l', 'u', 'l'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'e'], ['w', 'h', 'a', 't'], none⟩, ⟨['n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['i', 'l', 'k', '-', 'e', 's', 's', '-', 'n', 'i'], ['r', 'e', 'a', 'd', '-', 'P', 'A', 'S', 'T', '-', 'Q'], [⟨['i', 'l', 'k'], ['r', 'e', 'a', 'd'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'i'], ['Q'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "question"), ("series", "-nka")] }

def ko_A290b_na : Datum :=
  { id := "haspelmath1997_ko_A290b_na"
    source := ⟨"haspelmath-1997", "(A290b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Chelswu mues-ina ilk-ess-ni?"
    glossedWords := [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], none⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'i', 'n', 'a'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['i', 'n', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['i', 'l', 'k', '-', 'e', 's', 's', '-', 'n', 'i'], ['r', 'e', 'a', 'd', '-', 'P', 'A', 'S', 'T', '-', 'Q'], [⟨['i', 'l', 'k'], ['r', 'e', 'a', 'd'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'i'], ['Q'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.39"), ("function", "question"), ("series", "-na")] }

def ko_A290b_tunci : Datum :=
  { id := "haspelmath1997_ko_A290b_tunci"
    source := ⟨"haspelmath-1997", "(A290b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Chelswu mues-itunci ilk-ess-ni?"
    glossedWords := [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], [⟨['C', 'h', 'e', 'l', 's', 'w', 'u'], ['C', 'h', 'e', 'l', 's', 'w', 'u'], none⟩]⟩, ⟨['m', 'u', 'e', 's', '-', 'i', 't', 'u', 'n', 'c', 'i'], ['w', 'h', 'a', 't', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['m', 'u', 'e', 's'], ['w', 'h', 'a', 't'], none⟩, ⟨['i', 't', 'u', 'n', 'c', 'i'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['i', 'l', 'k', '-', 'e', 's', 's', '-', 'n', 'i'], ['r', 'e', 'a', 'd', '-', 'P', 'A', 'S', 'T', '-', 'Q'], [⟨['i', 'l', 'k'], ['r', 'e', 'a', 'd'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'i'], ['Q'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "A.39"), ("function", "question"), ("series", "-tunci")] }

def ko_A291_na : Datum :=
  { id := "haspelmath1997_ko_A291_na"
    source := ⟨"haspelmath-1997", "(A291)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-na i muncey-lul phul swu-iss-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 'n', 'a'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['n', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['i'], ['t', 'h', 'i', 's'], [⟨['i'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['m', 'u', 'n', 'c', 'e', 'y', '-', 'l', 'u', 'l'], ['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'n', 'c', 'e', 'y'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], [⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], none⟩]⟩, ⟨['s', 'w', 'u', '-', 'i', 's', 's', '-', 't', 'a'], ['d', 'o', '-', 'c', 'a', 'n', '-', 'D', 'E', 'C', 'L'], [⟨['s', 'w', 'u'], ['d', 'o'], none⟩, ⟨['i', 's', 's'], ['c', 'a', 'n'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "freeChoice"), ("series", "-na")] }

def ko_A291_tunci : Datum :=
  { id := "haspelmath1997_ko_A291_tunci"
    source := ⟨"haspelmath-1997", "(A291)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-tunci i muncey-lul phul swu-iss-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 't', 'u', 'n', 'c', 'i'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['t', 'u', 'n', 'c', 'i'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['i'], ['t', 'h', 'i', 's'], [⟨['i'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['m', 'u', 'n', 'c', 'e', 'y', '-', 'l', 'u', 'l'], ['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'n', 'c', 'e', 'y'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], [⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], none⟩]⟩, ⟨['s', 'w', 'u', '-', 'i', 's', 's', '-', 't', 'a'], ['d', 'o', '-', 'c', 'a', 'n', '-', 'D', 'E', 'C', 'L'], [⟨['s', 'w', 'u'], ['d', 'o'], none⟩, ⟨['i', 's', 's'], ['c', 'a', 'n'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "freeChoice"), ("series", "-tunci")] }

def ko_A291_amu_na : Datum :=
  { id := "haspelmath1997_ko_A291_amu_na"
    source := ⟨"haspelmath-1997", "(A291)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Amu-na i muncey-lul phul swu-iss-ta."
    glossedWords := [⟨['A', 'm', 'u', '-', 'n', 'a'], ['a', 'n', 'y', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['A', 'm', 'u'], ['a', 'n', 'y'], none⟩, ⟨['n', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['i'], ['t', 'h', 'i', 's'], [⟨['i'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['m', 'u', 'n', 'c', 'e', 'y', '-', 'l', 'u', 'l'], ['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'n', 'c', 'e', 'y'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], [⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], none⟩]⟩, ⟨['s', 'w', 'u', '-', 'i', 's', 's', '-', 't', 'a'], ['d', 'o', '-', 'c', 'a', 'n', '-', 'D', 'E', 'C', 'L'], [⟨['s', 'w', 'u'], ['d', 'o'], none⟩, ⟨['i', 's', 's'], ['c', 'a', 'n'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "freeChoice"), ("series", "-na")] }

def ko_A291_amu_tunci : Datum :=
  { id := "haspelmath1997_ko_A291_amu_tunci"
    source := ⟨"haspelmath-1997", "(A291)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Amu-tunci i muncey-lul phul swu-iss-ta."
    glossedWords := [⟨['A', 'm', 'u', '-', 't', 'u', 'n', 'c', 'i'], ['a', 'n', 'y', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['A', 'm', 'u'], ['a', 'n', 'y'], none⟩, ⟨['t', 'u', 'n', 'c', 'i'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['i'], ['t', 'h', 'i', 's'], [⟨['i'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['m', 'u', 'n', 'c', 'e', 'y', '-', 'l', 'u', 'l'], ['p', 'r', 'o', 'b', 'l', 'e', 'm', '-', 'A', 'C', 'C'], [⟨['m', 'u', 'n', 'c', 'e', 'y'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], [⟨['p', 'h', 'u', 'l'], ['s', 'o', 'l', 'v', 'e'], none⟩]⟩, ⟨['s', 'w', 'u', '-', 'i', 's', 's', '-', 't', 'a'], ['d', 'o', '-', 'c', 'a', 'n', '-', 'D', 'E', 'C', 'L'], [⟨['s', 'w', 'u'], ['d', 'o'], none⟩, ⟨['i', 's', 's'], ['c', 'a', 'n'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "freeChoice"), ("series", "-tunci")] }

def ko_A292_to : Datum :=
  { id := "haspelmath1997_ko_A292_to"
    source := ⟨"haspelmath-1997", "(A292)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-to chacki-ka pulkanung ha-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 't', 'o'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'k', 'i', '-', 'k', 'a'], ['f', 'i', 'n', 'd', '-', 'T', 'O', 'P'], [⟨['c', 'h', 'a', 'c', 'k', 'i'], ['f', 'i', 'n', 'd'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['p', 'u', 'l', 'k', 'a', 'n', 'u', 'n', 'g'], ['i', 'm', 'p', 'o', 's', 's', 'i', 'b', 'l', 'e'], [⟨['p', 'u', 'l', 'k', 'a', 'n', 'u', 'n', 'g'], ['i', 'm', 'p', 'o', 's', 's', 'i', 'b', 'l', 'e'], none⟩]⟩, ⟨['h', 'a', '-', 't', 'a'], ['b', 'e', '-', 'D', 'E', 'C', 'L'], [⟨['h', 'a'], ['b', 'e'], none⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "indirectNeg"), ("series", "-to")] }

def ko_A292_bare : Datum :=
  { id := "haspelmath1997_ko_A292_bare"
    source := ⟨"haspelmath-1997", "(A292)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-lul chacki-ka pulkanung ha-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 'l', 'u', 'l'], ['w', 'h', 'o', '-', 'A', 'C', 'C'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'k', 'i', '-', 'k', 'a'], ['f', 'i', 'n', 'd', '-', 'T', 'O', 'P'], [⟨['c', 'h', 'a', 'c', 'k', 'i'], ['f', 'i', 'n', 'd'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['p', 'u', 'l', 'k', 'a', 'n', 'u', 'n', 'g'], ['i', 'm', 'p', 'o', 's', 's', 'i', 'b', 'l', 'e'], [⟨['p', 'u', 'l', 'k', 'a', 'n', 'u', 'n', 'g'], ['i', 'm', 'p', 'o', 's', 's', 'i', 'b', 'l', 'e'], none⟩]⟩, ⟨['h', 'a', '-', 't', 'a'], ['b', 'e', '-', 'D', 'E', 'C', 'L'], [⟨['h', 'a'], ['b', 'e'], none⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "indirectNeg"), ("series", "bare interrogative")] }

def ko_A292_nka : Datum :=
  { id := "haspelmath1997_ko_A292_nka"
    source := ⟨"haspelmath-1997", "(A292)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Nwukwu-nka-lul chacki-ka pulkanung ha-ta."
    glossedWords := [⟨['N', 'w', 'u', 'k', 'w', 'u', '-', 'n', 'k', 'a', '-', 'l', 'u', 'l'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F', '-', 'A', 'C', 'C'], [⟨['N', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['n', 'k', 'a'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['c', 'h', 'a', 'c', 'k', 'i', '-', 'k', 'a'], ['f', 'i', 'n', 'd', '-', 'T', 'O', 'P'], [⟨['c', 'h', 'a', 'c', 'k', 'i'], ['f', 'i', 'n', 'd'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['p', 'u', 'l', 'k', 'a', 'n', 'u', 'n', 'g'], ['i', 'm', 'p', 'o', 's', 's', 'i', 'b', 'l', 'e'], [⟨['p', 'u', 'l', 'k', 'a', 'n', 'u', 'n', 'g'], ['i', 'm', 'p', 'o', 's', 's', 'i', 'b', 'l', 'e'], none⟩]⟩, ⟨['h', 'a', '-', 't', 'a'], ['b', 'e', '-', 'D', 'E', 'C', 'L'], [⟨['h', 'a'], ['b', 'e'], none⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "indirectNeg"), ("series", "-nka")] }

def ko_A293a_amu : Datum :=
  { id := "haspelmath1997_ko_A293a_amu"
    source := ⟨"haspelmath-1997", "(A293a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonye-nun amu-to an po-ass-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', '-', 'n', 'u', 'n'], ['g', 'i', 'r', 'l', '-', 'T', 'O', 'P'], [⟨['s', 'o', 'n', 'y', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['n', 'u', 'n'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['a', 'm', 'u', '-', 't', 'o'], ['a', 'n', 'y', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['a', 'm', 'u'], ['a', 'n', 'y'], none⟩, ⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'n'], ['N', 'E', 'G'], [⟨['a', 'n'], ['N', 'E', 'G'], none⟩]⟩, ⟨['p', 'o', '-', 'a', 's', 's', '-', 't', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['p', 'o'], ['s', 'e', 'e'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "directNeg"), ("series", "-to")] }

def ko_A293a_nwukwu : Datum :=
  { id := "haspelmath1997_ko_A293a_nwukwu"
    source := ⟨"haspelmath-1997", "(A293a)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Ku sonye-nun nwukwu-to an po-ass-ta."
    glossedWords := [⟨['K', 'u'], ['t', 'h', 'i', 's'], [⟨['K', 'u'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'o', 'n', 'y', 'e', '-', 'n', 'u', 'n'], ['g', 'i', 'r', 'l', '-', 'T', 'O', 'P'], [⟨['s', 'o', 'n', 'y', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['n', 'u', 'n'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['n', 'w', 'u', 'k', 'w', 'u', '-', 't', 'o'], ['w', 'h', 'o', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['n', 'w', 'u', 'k', 'w', 'u'], ['w', 'h', 'o'], none⟩, ⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'n'], ['N', 'E', 'G'], [⟨['a', 'n'], ['N', 'E', 'G'], none⟩]⟩, ⟨['p', 'o', '-', 'a', 's', 's', '-', 't', 'a'], ['s', 'e', 'e', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['p', 'o'], ['s', 'e', 'e'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "directNeg"), ("series", "-to")] }

def ko_A293b : Datum :=
  { id := "haspelmath1997_ko_A293b"
    source := ⟨"haspelmath-1997", "(A293b)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Amu-to amu kes-to malha-ci anha-ss-ta."
    glossedWords := [⟨['A', 'm', 'u', '-', 't', 'o'], ['a', 'n', 'y', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['A', 'm', 'u'], ['a', 'n', 'y'], none⟩, ⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'm', 'u'], ['a', 'n', 'y'], [⟨['a', 'm', 'u'], ['a', 'n', 'y'], none⟩]⟩, ⟨['k', 'e', 's', '-', 't', 'o'], ['t', 'h', 'i', 'n', 'g', '-', 'I', 'N', 'D', 'E', 'F'], [⟨['k', 'e', 's'], ['t', 'h', 'i', 'n', 'g'], none⟩, ⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], some '-'⟩]⟩, ⟨['m', 'a', 'l', 'h', 'a', '-', 'c', 'i'], ['s', 'a', 'y', '-', 'C', 'O', 'N', 'V'], [⟨['m', 'a', 'l', 'h', 'a'], ['s', 'a', 'y'], none⟩, ⟨['c', 'i'], ['C', 'O', 'N', 'V'], some '-'⟩]⟩, ⟨['a', 'n', 'h', 'a', '-', 's', 's', '-', 't', 'a'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['a', 'n', 'h', 'a'], ['N', 'E', 'G'], none⟩, ⟨['s', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "directNeg"), ("series", "-to")] }

def ko_A294 : Datum :=
  { id := "haspelmath1997_ko_A294"
    source := ⟨"haspelmath-1997", "(A294)"⟩
    method := some .elicitation
    language := "kore1280"
    primaryText := "Yeki-ka enu kos pota to te alumtap-ta."
    glossedWords := [⟨['Y', 'e', 'k', 'i', '-', 'k', 'a'], ['h', 'e', 'r', 'e', '-', 'T', 'O', 'P'], [⟨['Y', 'e', 'k', 'i'], ['h', 'e', 'r', 'e'], none⟩, ⟨['k', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['e', 'n', 'u'], ['w', 'h', 'i', 'c', 'h'], [⟨['e', 'n', 'u'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['k', 'o', 's'], ['p', 'l', 'a', 'c', 'e'], [⟨['k', 'o', 's'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], [⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], [⟨['t', 'o'], ['I', 'N', 'D', 'E', 'F'], none⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['a', 'l', 'u', 'm', 't', 'a', 'p', '-', 't', 'a'], ['b', 'e', 'a', 'u', 't', 'i', 'f', 'u', 'l', '-', 'D', 'E', 'C', 'L'], [⟨['a', 'l', 'u', 'm', 't', 'a', 'p'], ['b', 'e', 'a', 'u', 't', 'i', 'f', 'u', 'l'], none⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "A.39"), ("function", "comparative"), ("series", "-to")] }

def all : List Datum := [en_102a, en_102a_known, en_151a, en_151b, en_154a, en_154a_any, en_154b, en_154b_some, en_44b, en_45b, en_49b, en_50b, en_51b, en_52, en_43b, en_103a, en_34b, de_A1a_etwas, de_A1a_irgend, de_A1b_etwas, de_A1b_irgend, de_A2_etwas, de_A2_irgend, de_A3a_etwas, de_A3a_irgend, de_A3b_irgend, de_A3b_je, de_A3c_etwas, de_A3c_irgend, de_A4_je_etwas, de_A4_je_irgend, de_A4_irgend_etwas, de_A4_irgend_irgend, de_A5, de_A6, de_A7, de_A8, de_A9a_jeder, de_A9a_irgend, de_A9b_jeder, de_A9b_irgend, de_A10a, de_A10b_etwas, de_A10b_irgend, fr_A64a, fr_A64b, fr_A65, fr_A66a, fr_A66b, fr_A66c, fr_A67a_rien, fr_A67a_quelque, fr_A67b, fr_A68a, fr_A68b, fr_A68c, fr_A69a, fr_A69b_rien, fr_A69b_que, fr_A70a, fr_A70b, fr_A71, fr_A73a, fr_A73b, it_A74, it_A75, it_A76, it_A77_qualche, it_A77_nessuno, it_A78, it_A78_nessuno, it_A79_nessuno, it_A79_qualche, it_A80, it_A81, it_A82a, it_A82b, it_A82c, ru_A121, ru_A122a_nibud, ru_A122a_libo, ru_A122b_nibud, ru_A122b_libo, ru_A123a_nibud, ru_A123a_libo, ru_A123b_nibud, ru_A123b_libo, ru_A124a, ru_A124b_nibud, ru_A124b_to, ru_A125_libo, ru_A125_byToNiBylo, ru_A126a_libo, ru_A126a_byToNiBylo, ru_A126b_libo, ru_A126b_byToNiBylo, ru_A127a, ru_A127b, ru_A128_ljuboj, ru_A128_ugodno, ru_A128_byToNiBylo, ru_A129, ru_A130, lv_A138, lv_A139, lv_A140a, lv_A140b, lv_A140c_kaut, lv_A140c_jeb, lv_A141, lv_A142, lv_A143a, lv_A143b, lv_A144, hi_A167_known, hi_A167_unknown, hi_A167_bhii, hi_A167_bhii_unknown, hi_A168_koii, hi_A168_bhii, hi_A169a_koii, hi_A169a_bhii, hi_A169b, hi_A170a_koii, hi_A170a_bhii, hi_A170b_koii, hi_A170b_bhii, hi_A171a_koii, hi_A171a_bhii, hi_A171b_koii, hi_A171b_bhii, hi_A172, hi_A173, tr_A174, tr_A175_bir, tr_A175_herhangi, tr_A176_herhangi, tr_A176_bir, tr_A177a_herhangi, tr_A177a_bir, tr_A177a_hic, tr_A177b_herhangi, tr_A177b_bir, tr_A178_kimse, tr_A178_herhangi, tr_A178_hic, tr_A179_hic, tr_A179_herhangi, tr_A179_bir, tr_A180, tr_A181, hu_A196, hu_A197, hu_A198, hu_A199a, hu_A199a_akar, hu_A199a_bar, hu_A199b, hu_A200, hu_A201_akar, hu_A201_bar, hu_A202_vala, hu_A202_bar, hu_A202_akar, hu_A203_bar, hu_A203_akar, hu_A203_vala, hu_A204, hu_A204_akar, hu_A204_bar, fi_A205a, fi_A205b, fi_A206, fi_A207, fi_A208_kin, fi_A208_kaan, fi_A208_hyvansa, fi_A209_kin, fi_A209_hyvansa, fi_A209_kaan, fi_A210, fi_A211, fi_A212, fi_A213, fi_A214, sw_A243a, sw_A243b, sw_A244, sw_A245a, sw_A245b, sw_A246, sw_A247, sw_A248, sw_A249, sw_A250a, sw_A250b, ka_A251a, ka_A251b, ka_A251b_me, ka_A252a, ka_A252b, ka_A253a, ka_A253a_yac, ka_A253b, ka_A254, ka_A255, ka_A256a, ka_A256b, ka_A256c, zh_A264, zh_A265a, zh_A265b_le, zh_A265b_bare, zh_A266a, zh_A266b, zh_A267a, zh_A267b, zh_A267c, zh_A267d_ren, zh_A267d_bare, zh_A268_unknown, zh_A268_known, zh_A269a, zh_A269b, zh_A269c_dou, zh_A269c_ye, zh_A269d, zh_A270, zh_A271, zh_A272, zh_A273, qu_A274a, qu_A274b, qu_A275a, qu_A275b, qu_A276a, qu_A276b, qu_A277, qu_A278, qu_A279a, qu_A279b, qu_A280, ja_A281_unknown, ja_A281_known, ja_A282a, ja_A282b, ja_A283a, ja_A283a_mo, ja_A283b, ja_A283b_mo, ja_A284, ja_A285, ja_A286, ja_A287, ko_A288a_bare_unknown, ko_A288a_nka_unknown, ko_A288a_bare_known, ko_A288a_nka_known, ko_A288b_bare, ko_A288b_nka, ko_A289a_bare, ko_A289a_nka, ko_A289b, ko_A290a_bare, ko_A290a_nka, ko_A290a_na, ko_A290a_tunci, ko_A290b_bare, ko_A290b_nka, ko_A290b_na, ko_A290b_tunci, ko_A291_na, ko_A291_tunci, ko_A291_amu_na, ko_A291_amu_tunci, ko_A292_to, ko_A292_bare, ko_A292_nka, ko_A293a_amu, ko_A293a_nwukwu, ko_A293b, ko_A294]

/-- The function of the indefinite pronoun on the implicational map. -/
inductive Function where
  /-- specificKnown: specific, known to the speaker -/
  | specificKnown
  /-- specificUnknown: specific, unknown to the speaker -/
  | specificUnknown
  /-- irrealis: irrealis non-specific -/
  | irrealis
  /-- question: polar question -/
  | question
  /-- conditional: conditional protasis -/
  | conditional
  /-- indirectNeg: indirect negation -/
  | indirectNeg
  /-- directNeg: direct negation -/
  | directNeg
  /-- comparative: standard of comparison -/
  | comparative
  /-- freeChoice: free choice -/
  | freeChoice
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `function`. -/
def function (e : Datum) : Option Function :=
  e.parse? "function" [("specificKnown", .specificKnown), ("specificUnknown", .specificUnknown),
    ("irrealis", .irrealis), ("question", .question), ("conditional", .conditional),
    ("indirectNeg", .indirectNeg), ("directNeg", .directNeg), ("comparative", .comparative),
    ("freeChoice", .freeChoice)]

end Haspelmath1997.Examples
