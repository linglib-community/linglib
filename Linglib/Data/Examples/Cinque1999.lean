module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Cinque1999` — typed example data

Auto-generated from `Linglib/Data/Examples/Cinque1999.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Cinque1999.Examples`.
-/

@[expose] public section

namespace Cinque1999.Examples

def ch1_1a : Datum :=
  { id := "cinque1999_ch1_1a"
    source := ⟨"cinque-1999", "ch. 1 (1a)"⟩
    language := "ital1282"
    primaryText := "Alle due, Gianni non ha solitamente mica mangiato, ancora."
    judgment := .acceptable
    paperFeatures := [("adverb", "usually"), ("adverb", "negation")] }

def ch1_1b : Datum :=
  { id := "cinque1999_ch1_1b"
    source := ⟨"cinque-1999", "ch. 1 (1b)"⟩
    language := "ital1282"
    primaryText := "Alle due, Gianni non ha mica solitamente mangiato, ancora."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "negation"), ("adverb", "usually")] }

def ch1_2a : Datum :=
  { id := "cinque1999_ch1_2a"
    source := ⟨"cinque-1999", "ch. 1 (2a)"⟩
    language := "stan1290"
    primaryText := "A deux heures, Gianni n'a généralement pas mangé, encore."
    judgment := .acceptable
    paperFeatures := [("adverb", "usually"), ("adverb", "negation")] }

def ch1_2b : Datum :=
  { id := "cinque1999_ch1_2b"
    source := ⟨"cinque-1999", "ch. 1 (2b)"⟩
    language := "stan1290"
    primaryText := "A deux heures, Gianni n'a pas généralement mangé, encore."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "negation"), ("adverb", "usually")] }

def ch1_3a : Datum :=
  { id := "cinque1999_ch1_3a"
    source := ⟨"cinque-1999", "ch. 1 (3a)"⟩
    language := "ital1282"
    primaryText := "Non hanno mica già chiamato, che io sappia."
    judgment := .acceptable
    paperFeatures := [("adverb", "negation"), ("adverb", "already")] }

def ch1_3b : Datum :=
  { id := "cinque1999_ch1_3b"
    source := ⟨"cinque-1999", "ch. 1 (3b)"⟩
    language := "ital1282"
    primaryText := "Non hanno già mica chiamato, che io sappia."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "already"), ("adverb", "negation")] }

def ch1_4a : Datum :=
  { id := "cinque1999_ch1_4a"
    source := ⟨"cinque-1999", "ch. 1 (4a)"⟩
    language := "stan1290"
    primaryText := "Si tu n'as pas déjà mangé, tu peux le prendre."
    judgment := .acceptable
    paperFeatures := [("adverb", "negation"), ("adverb", "already")] }

def ch1_4b : Datum :=
  { id := "cinque1999_ch1_4b"
    source := ⟨"cinque-1999", "ch. 1 (4b)"⟩
    language := "stan1290"
    primaryText := "Si tu n'as déjà pas mangé, tu peux le prendre."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "already"), ("adverb", "negation")] }

def ch1_5a : Datum :=
  { id := "cinque1999_ch1_5a"
    source := ⟨"cinque-1999", "ch. 1 (5a)"⟩
    language := "ital1282"
    primaryText := "All'epoca non possedeva già più nulla."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "no longer")] }

def ch1_5b : Datum :=
  { id := "cinque1999_ch1_5b"
    source := ⟨"cinque-1999", "ch. 1 (5b)"⟩
    language := "ital1282"
    primaryText := "All'epoca non possedeva più già nulla."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "no longer"), ("adverb", "already")] }

def ch1_6a : Datum :=
  { id := "cinque1999_ch1_6a"
    source := ⟨"cinque-1999", "ch. 1 (6a)"⟩
    language := "stan1290"
    primaryText := "A l'époque, il ne possédait déjà plus rien."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "no longer")] }

def ch1_6b : Datum :=
  { id := "cinque1999_ch1_6b"
    source := ⟨"cinque-1999", "ch. 1 (6b)"⟩
    language := "stan1290"
    primaryText := "A l'époque, il ne possédait plus déjà rien."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "no longer"), ("adverb", "already")] }

def ch1_7a : Datum :=
  { id := "cinque1999_ch1_7a"
    source := ⟨"cinque-1999", "ch. 1 (7a)"⟩
    language := "ital1282"
    primaryText := "Non hanno chiamato mica più, da allora."
    judgment := .acceptable
    paperFeatures := [("adverb", "negation"), ("adverb", "no longer")] }

def ch1_7b : Datum :=
  { id := "cinque1999_ch1_7b"
    source := ⟨"cinque-1999", "ch. 1 (7b)"⟩
    language := "ital1282"
    primaryText := "Non hanno chiamato più mica, da allora."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "no longer"), ("adverb", "negation")] }

def ch1_11a : Datum :=
  { id := "cinque1999_ch1_11a"
    source := ⟨"cinque-1999", "ch. 1 (11a)"⟩
    language := "ital1282"
    primaryText := "Da allora, non ha più sempre vinto."
    judgment := .acceptable
    paperFeatures := [("adverb", "no longer"), ("adverb", "always")] }

def ch1_11b : Datum :=
  { id := "cinque1999_ch1_11b"
    source := ⟨"cinque-1999", "ch. 1 (11b)"⟩
    language := "ital1282"
    primaryText := "Da allora, non ha sempre più vinto."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "no longer")] }

def ch1_12a : Datum :=
  { id := "cinque1999_ch1_12a"
    source := ⟨"cinque-1999", "ch. 1 (12a)"⟩
    language := "ital1282"
    primaryText := "Quando si presenta un problema, lui sa già sempre come fare."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "always")] }

def ch1_12b : Datum :=
  { id := "cinque1999_ch1_12b"
    source := ⟨"cinque-1999", "ch. 1 (12b)"⟩
    language := "ital1282"
    primaryText := "Quando si presenta un problema, lui sa sempre già come fare."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "already")] }

def ch1_13a : Datum :=
  { id := "cinque1999_ch1_13a"
    source := ⟨"cinque-1999", "ch. 1 (13a)"⟩
    language := "ital1282"
    primaryText := "Gianni non ha mica sempre vinto."
    judgment := .acceptable
    paperFeatures := [("adverb", "negation"), ("adverb", "always")] }

def ch1_13b : Datum :=
  { id := "cinque1999_ch1_13b"
    source := ⟨"cinque-1999", "ch. 1 (13b)"⟩
    language := "ital1282"
    primaryText := "Gianni non ha sempre mica vinto."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "negation")] }

def ch1_14a : Datum :=
  { id := "cinque1999_ch1_14a"
    source := ⟨"cinque-1999", "ch. 1 (14a)"⟩
    language := "ital1282"
    primaryText := "Ha solitamente sempre ragione lui."
    judgment := .acceptable
    paperFeatures := [("adverb", "usually"), ("adverb", "always")] }

def ch1_14b : Datum :=
  { id := "cinque1999_ch1_14b"
    source := ⟨"cinque-1999", "ch. 1 (14b)"⟩
    language := "ital1282"
    primaryText := "Ha sempre solitamente ragione lui."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "usually")] }

def ch1_15a : Datum :=
  { id := "cinque1999_ch1_15a"
    source := ⟨"cinque-1999", "ch. 1 (15a)"⟩
    language := "ital1282"
    primaryText := "Da allora, non accetta mica più sempre i nostri inviti."
    judgment := .acceptable
    paperFeatures := [("adverb", "negation"), ("adverb", "no longer"), ("adverb", "always")] }

def ch1_15b : Datum :=
  { id := "cinque1999_ch1_15b"
    source := ⟨"cinque-1999", "ch. 1 (15b)"⟩
    language := "ital1282"
    primaryText := "Da allora, non accetta mica sempre più i nostri inviti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "negation"), ("adverb", "always"), ("adverb", "no longer")] }

def ch1_15c : Datum :=
  { id := "cinque1999_ch1_15c"
    source := ⟨"cinque-1999", "ch. 1 (15c)"⟩
    language := "ital1282"
    primaryText := "Da allora, non accetta sempre mica più i nostri inviti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "negation"), ("adverb", "no longer")] }

def ch1_15d : Datum :=
  { id := "cinque1999_ch1_15d"
    source := ⟨"cinque-1999", "ch. 1 (15d)"⟩
    language := "ital1282"
    primaryText := "Da allora, non accetta sempre più mica i nostri inviti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "no longer"), ("adverb", "negation")] }

def ch1_15e : Datum :=
  { id := "cinque1999_ch1_15e"
    source := ⟨"cinque-1999", "ch. 1 (15e)"⟩
    language := "ital1282"
    primaryText := "Da allora, non accetta più mica sempre i nostri inviti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "no longer"), ("adverb", "negation"), ("adverb", "always")] }

def ch1_15f : Datum :=
  { id := "cinque1999_ch1_15f"
    source := ⟨"cinque-1999", "ch. 1 (15f)"⟩
    language := "ital1282"
    primaryText := "Da allora, non accetta più sempre mica i nostri inviti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "no longer"), ("adverb", "always"), ("adverb", "negation")] }

def ch1_16a : Datum :=
  { id := "cinque1999_ch1_16a"
    source := ⟨"cinque-1999", "ch. 1 (16a)"⟩
    language := "stan1290"
    primaryText := "A partir de ce moment là, il n'a plus toujours vaincu."
    judgment := .acceptable
    paperFeatures := [("adverb", "no longer"), ("adverb", "always")] }

def ch1_16b : Datum :=
  { id := "cinque1999_ch1_16b"
    source := ⟨"cinque-1999", "ch. 1 (16b)"⟩
    language := "stan1290"
    primaryText := "A partir de ce moment là, il n'a toujours plus vaincu."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "no longer")] }

def ch1_17a : Datum :=
  { id := "cinque1999_ch1_17a"
    source := ⟨"cinque-1999", "ch. 1 (17a)"⟩
    language := "stan1290"
    primaryText := "Quand il y a un problème, il sait déjà toujours comment faire."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "always")] }

def ch1_17b : Datum :=
  { id := "cinque1999_ch1_17b"
    source := ⟨"cinque-1999", "ch. 1 (17b)"⟩
    language := "stan1290"
    primaryText := "Quand il y a un problème, il sait toujours déjà comment faire."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "already")] }

def ch1_18a : Datum :=
  { id := "cinque1999_ch1_18a"
    source := ⟨"cinque-1999", "ch. 1 (18a)"⟩
    language := "stan1290"
    primaryText := "Elle ne chantera pas toujours."
    judgment := .acceptable
    paperFeatures := [("adverb", "negation"), ("adverb", "always")] }

def ch1_18b : Datum :=
  { id := "cinque1999_ch1_18b"
    source := ⟨"cinque-1999", "ch. 1 (18b)"⟩
    language := "stan1290"
    primaryText := "Elle ne chantera toujours pas."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "negation")] }

def ch1_19a : Datum :=
  { id := "cinque1999_ch1_19a"
    source := ⟨"cinque-1999", "ch. 1 (19a)"⟩
    language := "stan1290"
    primaryText := "C'est lui qui a généralement toujours raison."
    judgment := .acceptable
    paperFeatures := [("adverb", "usually"), ("adverb", "always")] }

def ch1_19b : Datum :=
  { id := "cinque1999_ch1_19b"
    source := ⟨"cinque-1999", "ch. 1 (19b)"⟩
    language := "stan1290"
    primaryText := "C'est lui qui a toujours généralement raison."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "usually")] }

def ch1_20a : Datum :=
  { id := "cinque1999_ch1_20a"
    source := ⟨"cinque-1999", "ch. 1 (20a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha sempre completamente perso la testa per lei."
    judgment := .acceptable
    paperFeatures := [("adverb", "always"), ("adverb", "completely (high)")] }

def ch1_20b : Datum :=
  { id := "cinque1999_ch1_20b"
    source := ⟨"cinque-1999", "ch. 1 (20b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha completamente sempre perso la testa per lei."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "always")] }

def ch1_21a : Datum :=
  { id := "cinque1999_ch1_21a"
    source := ⟨"cinque-1999", "ch. 1 (21a)"⟩
    language := "stan1290"
    primaryText := "Jean a toujours complètement perdu la tête pour elle."
    judgment := .acceptable
    paperFeatures := [("adverb", "always"), ("adverb", "completely (high)")] }

def ch1_21b : Datum :=
  { id := "cinque1999_ch1_21b"
    source := ⟨"cinque-1999", "ch. 1 (21b)"⟩
    language := "stan1290"
    primaryText := "Jean a complètement toujours perdu la tête pour elle."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "always")] }

def ch1_23a : Datum :=
  { id := "cinque1999_ch1_23a"
    source := ⟨"cinque-1999", "ch. 1 (23a)"⟩
    language := "ital1282"
    primaryText := "Ha già detto tutto bene Gianni."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "everything"), ("adverb", "well")] }

def ch1_23b : Datum :=
  { id := "cinque1999_ch1_23b"
    source := ⟨"cinque-1999", "ch. 1 (23b)"⟩
    language := "ital1282"
    primaryText := "Ha già detto bene tutto Gianni."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "already"), ("adverb", "well"), ("adverb", "everything")] }

def ch1_24a : Datum :=
  { id := "cinque1999_ch1_24a"
    source := ⟨"cinque-1999", "ch. 1 (24a)"⟩
    language := "stan1290"
    primaryText := "Elle a tout très mal compris."
    judgment := .acceptable
    paperFeatures := [("adverb", "everything"), ("adverb", "well")] }

def ch1_24b : Datum :=
  { id := "cinque1999_ch1_24b"
    source := ⟨"cinque-1999", "ch. 1 (24b)"⟩
    language := "stan1290"
    primaryText := "Elle a très mal tout compris."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "well"), ("adverb", "everything")] }

def ch1_29a : Datum :=
  { id := "cinque1999_ch1_29a"
    source := ⟨"cinque-1999", "ch. 1 (29a)"⟩
    language := "ital1282"
    primaryText := "Ha rifatto parzialmente tutto bene Gianni."
    judgment := .acceptable
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "everything"), ("adverb", "well")] }

def ch1_29b : Datum :=
  { id := "cinque1999_ch1_29b"
    source := ⟨"cinque-1999", "ch. 1 (29b)"⟩
    language := "ital1282"
    primaryText := "Ha rifatto tutto parzialmente bene Gianni."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "everything"), ("adverb", "completely (high)"), ("adverb", "well")] }

def ch1_30a : Datum :=
  { id := "cinque1999_ch1_30a"
    source := ⟨"cinque-1999", "ch. 1 (30a)"⟩
    language := "stan1290"
    primaryText := "Il a complètement tout perdu."
    judgment := .acceptable
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "everything")] }

def ch1_30b : Datum :=
  { id := "cinque1999_ch1_30b"
    source := ⟨"cinque-1999", "ch. 1 (30b)"⟩
    language := "stan1290"
    primaryText := "Il a tout complètement perdu."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "everything"), ("adverb", "completely (high)")] }

def ch1_46a : Datum :=
  { id := "cinque1999_ch1_46a"
    source := ⟨"cinque-1999", "ch. 1 (46a)"⟩
    language := "ital1282"
    primaryText := "Gianni accetterà forse saggiamente il vostro aiuto."
    judgment := .acceptable
    paperFeatures := [("adverb", "perhaps"), ("adverb", "wisely")] }

def ch1_46b : Datum :=
  { id := "cinque1999_ch1_46b"
    source := ⟨"cinque-1999", "ch. 1 (46b)"⟩
    language := "ital1282"
    primaryText := "Gianni accetterà saggiamente forse il vostro aiuto."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "wisely"), ("adverb", "perhaps")] }

def ch1_47a : Datum :=
  { id := "cinque1999_ch1_47a"
    source := ⟨"cinque-1999", "ch. 1 (47a)"⟩
    language := "ital1282"
    primaryText := "Gianni sarà probabilmente forse ancora in grado di aiutarci."
    judgment := .acceptable
    paperFeatures := [("adverb", "probably"), ("adverb", "perhaps")] }

def ch1_47b : Datum :=
  { id := "cinque1999_ch1_47b"
    source := ⟨"cinque-1999", "ch. 1 (47b)"⟩
    language := "ital1282"
    primaryText := "Gianni sarà forse probabilmente ancora in grado di aiutarci."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "perhaps"), ("adverb", "probably")] }

def ch1_48a : Datum :=
  { id := "cinque1999_ch1_48a"
    source := ⟨"cinque-1999", "ch. 1 (48a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha per fortuna probabilmente accettato."
    judgment := .acceptable
    paperFeatures := [("adverb", "fortunately"), ("adverb", "probably")] }

def ch1_48b : Datum :=
  { id := "cinque1999_ch1_48b"
    source := ⟨"cinque-1999", "ch. 1 (48b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha probabilmente per fortuna accettato."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "probably"), ("adverb", "fortunately")] }

def ch1_49a : Datum :=
  { id := "cinque1999_ch1_49a"
    source := ⟨"cinque-1999", "ch. 1 (49a)"⟩
    language := "stan1290"
    primaryText := "Heureusement, sans doute que Pierre viendra."
    judgment := .acceptable
    paperFeatures := [("adverb", "fortunately"), ("adverb", "probably")] }

def ch1_49b : Datum :=
  { id := "cinque1999_ch1_49b"
    source := ⟨"cinque-1999", "ch. 1 (49b)"⟩
    language := "stan1290"
    primaryText := "Sans doute, heureusement que Pierre viendra."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "probably"), ("adverb", "fortunately")] }

def ch1_50a : Datum :=
  { id := "cinque1999_ch1_50a"
    source := ⟨"cinque-1999", "ch. 1 (50a)"⟩
    language := "dutc1256"
    primaryText := "Het is zo dat hij helaas waarschijnlijk ziek is."
    judgment := .acceptable
    paperFeatures := [("adverb", "fortunately"), ("adverb", "probably")] }

def ch1_50b : Datum :=
  { id := "cinque1999_ch1_50b"
    source := ⟨"cinque-1999", "ch. 1 (50b)"⟩
    language := "dutc1256"
    primaryText := "Het is zo dat hij waarschijnlijk helaas ziek is."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "probably"), ("adverb", "fortunately")] }

def ch1_51a : Datum :=
  { id := "cinque1999_ch1_51a"
    source := ⟨"cinque-1999", "ch. 1 (51a)"⟩
    language := "stan1295"
    primaryText := "Konrad ist leider vermutlich verreist."
    judgment := .acceptable
    paperFeatures := [("adverb", "fortunately"), ("adverb", "probably")] }

def ch1_51b : Datum :=
  { id := "cinque1999_ch1_51b"
    source := ⟨"cinque-1999", "ch. 1 (51b)"⟩
    language := "stan1295"
    primaryText := "Konrad ist vermutlich leider verreist."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "probably"), ("adverb", "fortunately")] }

def ch1_52a : Datum :=
  { id := "cinque1999_ch1_52a"
    source := ⟨"cinque-1999", "ch. 1 (52a)"⟩
    language := "ital1282"
    primaryText := "Francamente ho purtroppo una pessima opinione di voi."
    judgment := .acceptable
    paperFeatures := [("adverb", "frankly"), ("adverb", "fortunately")] }

def ch1_52b : Datum :=
  { id := "cinque1999_ch1_52b"
    source := ⟨"cinque-1999", "ch. 1 (52b)"⟩
    language := "ital1282"
    primaryText := "Purtroppo ho francamente una pessima opinione di voi."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "fortunately"), ("adverb", "frankly")] }

def ch1_53a : Datum :=
  { id := "cinque1999_ch1_53a"
    source := ⟨"cinque-1999", "ch. 1 (53a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha ora saggiamente ceduto."
    judgment := .acceptable
    paperFeatures := [("adverb", "now"), ("adverb", "wisely")] }

def ch1_53b : Datum :=
  { id := "cinque1999_ch1_53b"
    source := ⟨"cinque-1999", "ch. 1 (53b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha saggiamente ora ceduto."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "wisely"), ("adverb", "now")] }

def ch1_54a : Datum :=
  { id := "cinque1999_ch1_54a"
    source := ⟨"cinque-1999", "ch. 1 (54a)"⟩
    language := "ital1282"
    primaryText := "Gianni è ora forse partito."
    judgment := .acceptable
    paperFeatures := [("adverb", "now"), ("adverb", "perhaps")] }

def ch1_54b : Datum :=
  { id := "cinque1999_ch1_54b"
    source := ⟨"cinque-1999", "ch. 1 (54b)"⟩
    language := "ital1282"
    primaryText := "Gianni è forse ora partito."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "perhaps"), ("adverb", "now")] }

def ch1_107a : Datum :=
  { id := "cinque1999_ch1_107a"
    source := ⟨"cinque-1999", "ch. 1 (107a)"⟩
    language := "stan1293"
    primaryText := "John twice intentionally knocked on the door."
    judgment := .marginal
    paperFeatures := [("adverb", "often (high)"), ("adverb", "intentionally")] }

def ch1_107b : Datum :=
  { id := "cinque1999_ch1_107b"
    source := ⟨"cinque-1999", "ch. 1 (107b)"⟩
    language := "stan1293"
    primaryText := "John intentionally twice knocked on the door."
    judgment := .questionable
    paperFeatures := [("adverb", "intentionally"), ("adverb", "often (high)")] }

def ch2_15a : Datum :=
  { id := "cinque1999_ch2_15a"
    source := ⟨"cinque-1999", "ch. 2 (15a)"⟩
    language := "ital1282"
    primaryText := "Mi ero francamente purtroppo evidentemente formato una pessima opinione di voi."
    judgment := .acceptable
    paperFeatures := [("adverb", "frankly"), ("adverb", "fortunately"), ("adverb", "evidently")] }

def ch2_16a : Datum :=
  { id := "cinque1999_ch2_16a"
    source := ⟨"cinque-1999", "ch. 2 (16a)"⟩
    language := "ital1282"
    primaryText := "Evidentemente mi ero probabilmente allora formato una pessima opinione di voi."
    judgment := .acceptable
    paperFeatures := [("adverb", "evidently"), ("adverb", "probably"), ("adverb", "then (past)")] }

def ch4_25a : Datum :=
  { id := "cinque1999_ch4_25a"
    source := ⟨"cinque-1999", "ch. 4 (25a)"⟩
    language := "ital1282"
    primaryText := "Lei c'era probabilmente anche allora stata."
    judgment := .acceptable
    paperFeatures := [("adverb", "probably"), ("adverb", "then (past)")] }

def ch4_25b : Datum :=
  { id := "cinque1999_ch4_25b"
    source := ⟨"cinque-1999", "ch. 4 (25b)"⟩
    language := "ital1282"
    primaryText := "Lei c'era anche allora probabilmente stata."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "then (past)"), ("adverb", "probably")] }

def ch4_26a : Datum :=
  { id := "cinque1999_ch4_26a"
    source := ⟨"cinque-1999", "ch. 4 (26a)"⟩
    language := "ital1282"
    primaryText := "Era allora forse stata fortunata."
    judgment := .acceptable
    paperFeatures := [("adverb", "then (past)"), ("adverb", "perhaps")] }

def ch4_26b : Datum :=
  { id := "cinque1999_ch4_26b"
    source := ⟨"cinque-1999", "ch. 4 (26b)"⟩
    language := "ital1282"
    primaryText := "Era forse allora stata fortunata."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "perhaps"), ("adverb", "then (past)")] }

def ch4_27a : Datum :=
  { id := "cinque1999_ch4_27a"
    source := ⟨"cinque-1999", "ch. 4 (27a)"⟩
    language := "ital1282"
    primaryText := "Ci sarà probabilmente anche allora stato."
    judgment := .acceptable
    paperFeatures := [("adverb", "probably"), ("adverb", "then (future)")] }

def ch4_27b : Datum :=
  { id := "cinque1999_ch4_27b"
    source := ⟨"cinque-1999", "ch. 4 (27b)"⟩
    language := "ital1282"
    primaryText := "Ci sarà anche allora probabilmente stato."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "then (future)"), ("adverb", "probably")] }

def ch4_28a : Datum :=
  { id := "cinque1999_ch4_28a"
    source := ⟨"cinque-1999", "ch. 4 (28a)"⟩
    language := "ital1282"
    primaryText := "Sarà allora forse finalmente rifatta."
    judgment := .acceptable
    paperFeatures := [("adverb", "then (future)"), ("adverb", "perhaps")] }

def ch4_28b : Datum :=
  { id := "cinque1999_ch4_28b"
    source := ⟨"cinque-1999", "ch. 4 (28b)"⟩
    language := "ital1282"
    primaryText := "Sarà forse allora finalmente rifatta."
    judgment := .questionable
    paperFeatures := [("adverb", "perhaps"), ("adverb", "then (future)")] }

def ch4_30a : Datum :=
  { id := "cinque1999_ch4_30a"
    source := ⟨"cinque-1999", "ch. 4 (30a)"⟩
    language := "ital1282"
    primaryText := "Saranno forse necessariamente riammessi."
    judgment := .acceptable
    paperFeatures := [("adverb", "perhaps"), ("adverb", "necessarily")] }

def ch4_30b : Datum :=
  { id := "cinque1999_ch4_30b"
    source := ⟨"cinque-1999", "ch. 4 (30b)"⟩
    language := "ital1282"
    primaryText := "Saranno necessariamente forse riammessi."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "necessarily"), ("adverb", "perhaps")] }

def ch4_31a : Datum :=
  { id := "cinque1999_ch4_31a"
    source := ⟨"cinque-1999", "ch. 4 (31a)"⟩
    language := "ital1282"
    primaryText := "I ricchi non sono forse necessariamente felici."
    judgment := .acceptable
    paperFeatures := [("adverb", "perhaps"), ("adverb", "necessarily")] }

def ch4_31b : Datum :=
  { id := "cinque1999_ch4_31b"
    source := ⟨"cinque-1999", "ch. 4 (31b)"⟩
    language := "ital1282"
    primaryText := "I ricchi non sono necessariamente forse felici."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "necessarily"), ("adverb", "perhaps")] }

def ch4_32a : Datum :=
  { id := "cinque1999_ch4_32a"
    source := ⟨"cinque-1999", "ch. 4 (32a)"⟩
    language := "ital1282"
    primaryText := "Neanche loro saranno allora necessariamente dalla vostra parte."
    judgment := .acceptable
    paperFeatures := [("adverb", "then (future)"), ("adverb", "necessarily")] }

def ch4_32b : Datum :=
  { id := "cinque1999_ch4_32b"
    source := ⟨"cinque-1999", "ch. 4 (32b)"⟩
    language := "ital1282"
    primaryText := "Neanche loro saranno necessariamente allora dalla vostra parte."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "necessarily"), ("adverb", "then (future)")] }

def ch4_32c : Datum :=
  { id := "cinque1999_ch4_32c"
    source := ⟨"cinque-1999", "ch. 4 (32c)"⟩
    language := "ital1282"
    primaryText := "I russi non erano allora necessariamente comunisti convinti."
    judgment := .acceptable
    paperFeatures := [("adverb", "then (past)"), ("adverb", "necessarily")] }

def ch4_32d : Datum :=
  { id := "cinque1999_ch4_32d"
    source := ⟨"cinque-1999", "ch. 4 (32d)"⟩
    language := "ital1282"
    primaryText := "I russi non erano necessariamente allora comunisti convinti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "necessarily"), ("adverb", "then (past)")] }

def p90_usually_a : Datum :=
  { id := "cinque1999_p90_usually_a"
    source := ⟨"cinque-1999", "p. 90"⟩
    language := "ital1282"
    primaryText := "Gianni lasciava di solito intenzionalmente cadere tutte le loro offerte."
    judgment := .acceptable
    paperFeatures := [("adverb", "usually"), ("adverb", "intentionally")] }

def p90_usually_b : Datum :=
  { id := "cinque1999_p90_usually_b"
    source := ⟨"cinque-1999", "p. 90"⟩
    language := "ital1282"
    primaryText := "Gianni lasciava intenzionalmente di solito cadere tutte le loro offerte."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "intentionally"), ("adverb", "usually")] }

def p90_again_a : Datum :=
  { id := "cinque1999_p90_again_a"
    source := ⟨"cinque-1999", "p. 90"⟩
    language := "ital1282"
    primaryText := "Gianni lasciava di nuovo intenzionalmente cadere tutte le loro offerte."
    judgment := .acceptable
    paperFeatures := [("adverb", "again (high)"), ("adverb", "intentionally")] }

def p90_again_b : Datum :=
  { id := "cinque1999_p90_again_b"
    source := ⟨"cinque-1999", "p. 90"⟩
    language := "ital1282"
    primaryText := "Gianni lasciava intenzionalmente di nuovo cadere tutte le loro offerte."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "intentionally"), ("adverb", "again (high)")] }

def ch4_40a : Datum :=
  { id := "cinque1999_ch4_40a"
    source := ⟨"cinque-1999", "ch. 4 (40a)"⟩
    language := "ital1282"
    primaryText := "Mario è di solito spesso costretto a rimanere a casa."
    judgment := .acceptable
    paperFeatures := [("adverb", "usually"), ("adverb", "often (high)")] }

def ch4_40b : Datum :=
  { id := "cinque1999_ch4_40b"
    source := ⟨"cinque-1999", "ch. 4 (40b)"⟩
    language := "ital1282"
    primaryText := "Mario è spesso di solito costretto a rimanere a casa."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "often (high)"), ("adverb", "usually")] }

def ch4_42a : Datum :=
  { id := "cinque1999_ch4_42a"
    source := ⟨"cinque-1999", "ch. 4 (42a)"⟩
    language := "ital1282"
    primaryText := "(Quando troviamo qualcosa) questa è spesso già stata scoperta da qualcuno."
    judgment := .acceptable
    paperFeatures := [("adverb", "often (high)"), ("adverb", "already")] }

def ch4_42b : Datum :=
  { id := "cinque1999_ch4_42b"
    source := ⟨"cinque-1999", "ch. 4 (42b)"⟩
    language := "ital1282"
    primaryText := "Questa proprietà è già stata scoperta spesso, negli ultimi cinquant'anni."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "often (low)")] }

def ch4_45 : Datum :=
  { id := "cinque1999_ch4_45"
    source := ⟨"cinque-1999", "ch. 4 (45)"⟩
    language := "ital1282"
    primaryText := "Gianni di nuovo raramente vede la stessa persona ancora spesso."
    judgment := .marginal
    paperFeatures := [("adverb", "again (high)"), ("adverb", "often (high)"), ("adverb", "again (low)"), ("adverb", "often (low)")] }

def ch4_46a : Datum :=
  { id := "cinque1999_ch4_46a"
    source := ⟨"cinque-1999", "ch. 4 (46a)"⟩
    language := "ital1282"
    primaryText := "Gianni raramente di nuovo vede la stessa persona."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "often (high)"), ("adverb", "again (high)")] }

def ch4_46b : Datum :=
  { id := "cinque1999_ch4_46b"
    source := ⟨"cinque-1999", "ch. 4 (46b)"⟩
    language := "ital1282"
    primaryText := "Gianni raramente parla spesso di nuovo con la stessa persona."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "often (high)"), ("adverb", "often (low)"), ("adverb", "again (low)")] }

def ch4_48a : Datum :=
  { id := "cinque1999_ch4_48a"
    source := ⟨"cinque-1999", "ch. 4 (48a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha di nuovo rapidamente cambiato opinione."
    judgment := .acceptable
    paperFeatures := [("adverb", "again (high)"), ("adverb", "quickly (high)")] }

def ch4_48b : Datum :=
  { id := "cinque1999_ch4_48b"
    source := ⟨"cinque-1999", "ch. 4 (48b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha rapidamente di nuovo cambiato opinione."
    judgment := .questionable
    paperFeatures := [("adverb", "quickly (high)"), ("adverb", "again (high)")] }

def ch4_49a : Datum :=
  { id := "cinque1999_ch4_49a"
    source := ⟨"cinque-1999", "ch. 4 (49a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha spesso rapidamente cambiato opinione."
    judgment := .acceptable
    paperFeatures := [("adverb", "often (high)"), ("adverb", "quickly (high)")] }

def ch4_49b : Datum :=
  { id := "cinque1999_ch4_49b"
    source := ⟨"cinque-1999", "ch. 4 (49b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha rapidamente spesso cambiato opinione."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "quickly (high)"), ("adverb", "often (high)")] }

def ch4_50a : Datum :=
  { id := "cinque1999_ch4_50a"
    source := ⟨"cinque-1999", "ch. 4 (50a)"⟩
    language := "ital1282"
    primaryText := "Se Mario mi avrà rapidamente già avvisato per le due . . ."
    judgment := .acceptable
    paperFeatures := [("adverb", "quickly (high)"), ("adverb", "already")] }

def ch4_50b : Datum :=
  { id := "cinque1999_ch4_50b"
    source := ⟨"cinque-1999", "ch. 4 (50b)"⟩
    language := "ital1282"
    primaryText := "Se Mario mi avrà già rapidamente avvisato per le due . . ."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "already"), ("adverb", "quickly (high)")] }

def ch4_56a : Datum :=
  { id := "cinque1999_ch4_56a"
    source := ⟨"cinque-1999", "ch. 4 (56a)"⟩
    language := "ital1282"
    primaryText := "Spero che tu non sia più ancora arrabbiato con me!"
    judgment := .marginal
    paperFeatures := [("adverb", "no longer"), ("adverb", "still")] }

def ch4_56b : Datum :=
  { id := "cinque1999_ch4_56b"
    source := ⟨"cinque-1999", "ch. 4 (56b)"⟩
    language := "ital1282"
    primaryText := "Spero che tu non sia ancora più arrabbiato con me!"
    judgment := .ungrammatical
    paperFeatures := [("adverb", "still"), ("adverb", "no longer")] }

def ch4_57a : Datum :=
  { id := "cinque1999_ch4_57a"
    source := ⟨"cinque-1999", "ch. 4 (57a)"⟩
    language := "ital1282"
    primaryText := "Gianni vince ancora sempre tutte le partite."
    judgment := .acceptable
    paperFeatures := [("adverb", "still"), ("adverb", "always")] }

def ch4_57b : Datum :=
  { id := "cinque1999_ch4_57b"
    source := ⟨"cinque-1999", "ch. 4 (57b)"⟩
    language := "ital1282"
    primaryText := "Gianni vince sempre ancora tutte le partite."
    judgment := .nearlyUngrammatical
    paperFeatures := [("adverb", "always"), ("adverb", "still")] }

def ch4_n56_ia : Datum :=
  { id := "cinque1999_ch4_n56_ia"
    source := ⟨"cinque-1999", "ch. 4 n. 56 (ia)"⟩
    language := "ital1282"
    primaryText := "Gianni ha sempre appena ricevuto qualche regalo."
    judgment := .acceptable
    paperFeatures := [("adverb", "always"), ("adverb", "just")] }

def ch4_n56_ib : Datum :=
  { id := "cinque1999_ch4_n56_ib"
    source := ⟨"cinque-1999", "ch. 4 n. 56 (ib)"⟩
    language := "ital1282"
    primaryText := "Gianni ha appena sempre ricevuto qualche regalo."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "just"), ("adverb", "always")] }

def ch4_61a : Datum :=
  { id := "cinque1999_ch4_61a"
    source := ⟨"cinque-1999", "ch. 4 (61a)"⟩
    language := "ital1282"
    primaryText := "Disse che ci avrebbe sempre subito inviato sue notizie."
    judgment := .acceptable
    paperFeatures := [("adverb", "always"), ("adverb", "soon")] }

def ch4_61b : Datum :=
  { id := "cinque1999_ch4_61b"
    source := ⟨"cinque-1999", "ch. 4 (61b)"⟩
    language := "ital1282"
    primaryText := "Disse che ci avrebbe subito sempre inviato sue notizie."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "soon"), ("adverb", "always")] }

def ch4_63a : Datum :=
  { id := "cinque1999_ch4_63a"
    source := ⟨"cinque-1999", "ch. 4 (63a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha poco fa immediatamente accettato."
    judgment := .acceptable
    paperFeatures := [("adverb", "just"), ("adverb", "soon")] }

def ch4_63b : Datum :=
  { id := "cinque1999_ch4_63b"
    source := ⟨"cinque-1999", "ch. 4 (63b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha immediatamente poco fa accettato."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "soon"), ("adverb", "just")] }

def ch4_64a : Datum :=
  { id := "cinque1999_ch4_64a"
    source := ⟨"cinque-1999", "ch. 4 (64a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha recentemente subito interpellato il suo avvocato."
    judgment := .acceptable
    paperFeatures := [("adverb", "just"), ("adverb", "soon")] }

def ch4_64b : Datum :=
  { id := "cinque1999_ch4_64b"
    source := ⟨"cinque-1999", "ch. 4 (64b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha subito recentemente interpellato il suo avvocato."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "soon"), ("adverb", "just")] }

def ch4_66a : Datum :=
  { id := "cinque1999_ch4_66a"
    source := ⟨"cinque-1999", "ch. 4 (66a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha appena brevemente parlato con il suo capo."
    judgment := .acceptable
    paperFeatures := [("adverb", "just"), ("adverb", "briefly")] }

def ch4_66b : Datum :=
  { id := "cinque1999_ch4_66b"
    source := ⟨"cinque-1999", "ch. 4 (66b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha brevemente appena parlato con il suo capo."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "briefly"), ("adverb", "just")] }

def ch4_67a : Datum :=
  { id := "cinque1999_ch4_67a"
    source := ⟨"cinque-1999", "ch. 4 (67a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha sempre lungamente parlato dei suoi problemi."
    judgment := .acceptable
    paperFeatures := [("adverb", "always"), ("adverb", "briefly")] }

def ch4_67b : Datum :=
  { id := "cinque1999_ch4_67b"
    source := ⟨"cinque-1999", "ch. 4 (67b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha lungamente sempre parlato dei suoi problemi."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "briefly"), ("adverb", "always")] }

def ch4_70a : Datum :=
  { id := "cinque1999_ch4_70a"
    source := ⟨"cinque-1999", "ch. 4 (70a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha appena completamente rovinato l'arrosto."
    judgment := .acceptable
    paperFeatures := [("adverb", "just"), ("adverb", "completely (high)")] }

def ch4_70b : Datum :=
  { id := "cinque1999_ch4_70b"
    source := ⟨"cinque-1999", "ch. 4 (70b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha completamente appena rovinato l'arrosto."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "just")] }

def ch4_71a : Datum :=
  { id := "cinque1999_ch4_71a"
    source := ⟨"cinque-1999", "ch. 4 (71a)"⟩
    language := "ital1282"
    primaryText := "Lo avrà subito completamente rovinato."
    judgment := .acceptable
    paperFeatures := [("adverb", "soon"), ("adverb", "completely (high)")] }

def ch4_71b : Datum :=
  { id := "cinque1999_ch4_71b"
    source := ⟨"cinque-1999", "ch. 4 (71b)"⟩
    language := "ital1282"
    primaryText := "Lo avrà completamente subito rovinato."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "soon")] }

def ch4_72a : Datum :=
  { id := "cinque1999_ch4_72a"
    source := ⟨"cinque-1999", "ch. 4 (72a)"⟩
    language := "ital1282"
    primaryText := "Lo ha brevemente completamente ridiscusso con Gianni."
    judgment := .acceptable
    paperFeatures := [("adverb", "briefly"), ("adverb", "completely (high)")] }

def ch4_72b : Datum :=
  { id := "cinque1999_ch4_72b"
    source := ⟨"cinque-1999", "ch. 4 (72b)"⟩
    language := "ital1282"
    primaryText := "Lo ha completamente brevemente ridiscusso con Gianni."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "briefly")] }

def ch4_73a : Datum :=
  { id := "cinque1999_ch4_73a"
    source := ⟨"cinque-1999", "ch. 4 (73a)"⟩
    language := "ital1282"
    primaryText := "Gianni ha quasi completamente rinunciato alle sue pretese."
    judgment := .acceptable
    paperFeatures := [("adverb", "almost"), ("adverb", "completely (high)")] }

def ch4_73b : Datum :=
  { id := "cinque1999_ch4_73b"
    source := ⟨"cinque-1999", "ch. 4 (73b)"⟩
    language := "ital1282"
    primaryText := "Gianni ha completamente quasi rinunciato alle sue pretese."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "completely (high)"), ("adverb", "almost")] }

def ch4_83a : Datum :=
  { id := "cinque1999_ch4_83a"
    source := ⟨"cinque-1999", "ch. 4 (83a)"⟩
    language := "ital1282"
    primaryText := "I candidati lo tradussero bene presto tutti."
    judgment := .acceptable
    paperFeatures := [("adverb", "well"), ("adverb", "quickly (low)")] }

def ch4_83b : Datum :=
  { id := "cinque1999_ch4_83b"
    source := ⟨"cinque-1999", "ch. 4 (83b)"⟩
    language := "ital1282"
    primaryText := "I candidati lo tradussero presto bene tutti."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "quickly (low)"), ("adverb", "well")] }

def ch4_84a : Datum :=
  { id := "cinque1999_ch4_84a"
    source := ⟨"cinque-1999", "ch. 4 (84a)"⟩
    language := "ital1282"
    primaryText := "Dimenticherai tutto presto completamente anche tu."
    judgment := .acceptable
    paperFeatures := [("adverb", "everything"), ("adverb", "quickly (low)"), ("adverb", "completely (low)")] }

def ch4_84b : Datum :=
  { id := "cinque1999_ch4_84b"
    source := ⟨"cinque-1999", "ch. 4 (84b)"⟩
    language := "ital1282"
    primaryText := "Dimenticherai tutto completamente presto anche tu."
    judgment := .ungrammatical
    paperFeatures := [("adverb", "everything"), ("adverb", "completely (low)"), ("adverb", "quickly (low)")] }

def ch4_89a : Datum :=
  { id := "cinque1999_ch4_89a"
    source := ⟨"cinque-1999", "ch. 4 (89a)"⟩
    language := "ital1282"
    primaryText := "Ha già dimenticato di nuovo più volte completamente i nostri compleanni."
    judgment := .acceptable
    paperFeatures := [("adverb", "already"), ("adverb", "again (low)"), ("adverb", "often (low)"), ("adverb", "completely (low)")] }

def ch3_71 : Datum :=
  { id := "cinque1999_ch3_71"
    source := ⟨"cinque-1999", "ch. 3 (71)"⟩
    language := "kore1280"
    primaryText := "Ku say-ka cwuk-ess-keyss-kwun-a"
    glossedWords := [⟨['K', 'u'], ['T', 'h', 'a', 't'], [⟨['K', 'u'], ['T', 'h', 'a', 't'], none⟩]⟩, ⟨['s', 'a', 'y', '-', 'k', 'a'], ['b', 'i', 'r', 'd', '-', 'N', 'O', 'M'], [⟨['s', 'a', 'y'], ['b', 'i', 'r', 'd'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['c', 'w', 'u', 'k', '-', 'e', 's', 's', '-', 'k', 'e', 'y', 's', 's', '-', 'k', 'w', 'u', 'n', '-', 'a'], ['d', 'i', 'e', '-', 'A', 'N', 'T', '-', 'E', 'V', 'A', 'L', 'U', 'A', 'T', '-', 'D', 'E', 'C', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "evaluative"), ("marker", "speech act"), ("direction", "ascending")] }

def ch3_72 : Datum :=
  { id := "cinque1999_ch3_72"
    source := ⟨"cinque-1999", "ch. 3 (72)"⟩
    language := "kore1280"
    primaryText := "Minca-nun ttena-ss-te-kwun-yo."
    glossedWords := [⟨['M', 'i', 'n', 'c', 'a', '-', 'n', 'u', 'n'], ['M', '.', '-', 'T', 'O', 'P'], [⟨['M', 'i', 'n', 'c', 'a'], ['M', '.'], none⟩, ⟨['n', 'u', 'n'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['t', 't', 'e', 'n', 'a', '-', 's', 's', '-', 't', 'e', '-', 'k', 'w', 'u', 'n', '-', 'y', 'o'], ['l', 'e', 'a', 'v', 'e', '-', 'P', 'A', 'S', 'T', '-', 'E', 'V', 'I', 'D', '-', 'E', 'V', 'A', 'L', 'U', 'A', 'T', '-', 'P', 'O', 'L', 'I', 'T', 'E'], [⟨['t', 't', 'e', 'n', 'a'], ['l', 'e', 'a', 'v', 'e'], none⟩, ⟨['s', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'e'], ['E', 'V', 'I', 'D'], some '-'⟩, ⟨['k', 'w', 'u', 'n'], ['E', 'V', 'A', 'L', 'U', 'A', 'T'], some '-'⟩, ⟨['y', 'o'], ['P', 'O', 'L', 'I', 'T', 'E'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "evidential"), ("marker", "evaluative"), ("direction", "ascending")] }

def ch3_73 : Datum :=
  { id := "cinque1999_ch3_73"
    source := ⟨"cinque-1999", "ch. 3 (73)"⟩
    language := "kore1280"
    primaryText := "Ku pwun-i cap-hi-si-ess-ess-keyss-sup-ti-kka?"
    glossedWords := [⟨['K', 'u'], ['T', 'h', 'e'], [⟨['K', 'u'], ['T', 'h', 'e'], none⟩]⟩, ⟨['p', 'w', 'u', 'n', '-', 'i'], ['p', 'e', 'r', 's', 'o', 'n', '-', 'N', 'O', 'M'], [⟨['p', 'w', 'u', 'n'], ['p', 'e', 'r', 's', 'o', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['c', 'a', 'p', '-', 'h', 'i', '-', 's', 'i', '-', 'e', 's', 's', '-', 'e', 's', 's', '-', 'k', 'e', 'y', 's', 's', '-', 's', 'u', 'p', '-', 't', 'i', '-', 'k', 'k', 'a'], ['c', 'a', 't', 'c', 'h', '-', 'P', 'A', 'S', 'S', '-', 'A', 'G', 'R', '-', 'A', 'N', 'T', '-', 'P', 'A', 'S', 'T', '-', 'E', 'P', 'I', 'S', 'T', 'E', 'M', '-', 'A', 'G', 'R', '-', 'E', 'V', 'I', 'D', '-', 'Q'], [⟨['c', 'a', 'p'], ['c', 'a', 't', 'c', 'h'], none⟩, ⟨['h', 'i'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['s', 'i'], ['A', 'G', 'R'], some '-'⟩, ⟨['e', 's', 's'], ['A', 'N', 'T'], some '-'⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['k', 'e', 'y', 's', 's'], ['E', 'P', 'I', 'S', 'T', 'E', 'M'], some '-'⟩, ⟨['s', 'u', 'p'], ['A', 'G', 'R'], some '-'⟩, ⟨['t', 'i'], ['E', 'V', 'I', 'D'], some '-'⟩, ⟨['k', 'k', 'a'], ['Q'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "anterior"), ("marker", "past"), ("marker", "epistemic"), ("marker", "evidential"), ("direction", "ascending")] }

def ch3_74a : Datum :=
  { id := "cinque1999_ch3_74a"
    source := ⟨"cinque-1999", "ch. 3 (74a)"⟩
    language := "nucl1301"
    primaryText := "Mary şimdi ev-de ol-malı-ymış ama ben san-mı-yor-um."
    glossedWords := [⟨['M', 'a', 'r', 'y'], ['M', '.'], [⟨['M', 'a', 'r', 'y'], ['M', '.'], none⟩]⟩, ⟨['ş', 'i', 'm', 'd', 'i'], ['n', 'o', 'w'], [⟨['ş', 'i', 'm', 'd', 'i'], ['n', 'o', 'w'], none⟩]⟩, ⟨['e', 'v', '-', 'd', 'e'], ['h', 'o', 'm', 'e', '-', 'l', 'o', 'c'], [⟨['e', 'v'], ['h', 'o', 'm', 'e'], none⟩, ⟨['d', 'e'], ['l', 'o', 'c'], some '-'⟩]⟩, ⟨['o', 'l', '-', 'm', 'a', 'l', 'ı', '-', 'y', 'm', 'ı', 'ş'], ['b', 'e', '-', 'm', 'u', 's', 't', '-', 'E', 'V', 'I', 'D'], [⟨['o', 'l'], ['b', 'e'], none⟩, ⟨['m', 'a', 'l', 'ı'], ['m', 'u', 's', 't'], some '-'⟩, ⟨['y', 'm', 'ı', 'ş'], ['E', 'V', 'I', 'D'], some '-'⟩]⟩, ⟨['a', 'm', 'a'], ['b', 'u', 't'], [⟨['a', 'm', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['b', 'e', 'n'], ['I'], [⟨['b', 'e', 'n'], ['I'], none⟩]⟩, ⟨['s', 'a', 'n', '-', 'm', 'ı', '-', 'y', 'o', 'r', '-', 'u', 'm'], ['t', 'h', 'i', 'n', 'k', '-', 'N', 'E', 'G', '-', 'P', 'R', 'O', 'G', '-', 'I'], [⟨['s', 'a', 'n'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['m', 'ı'], ['N', 'E', 'G'], some '-'⟩, ⟨['y', 'o', 'r'], ['P', 'R', 'O', 'G'], some '-'⟩, ⟨['u', 'm'], ['I'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "epistemic"), ("marker", "evidential"), ("direction", "ascending")] }

def ch3_74b : Datum :=
  { id := "cinque1999_ch3_74b"
    source := ⟨"cinque-1999", "ch. 3 (74b)"⟩
    language := "hixk1239"
    primaryText := "Nomokyan ha-t."
    glossedWords := [⟨['N', 'o', 'm', 'o', 'k', 'y', 'a', 'n'], ['h', 'e', '.', 'c', 'o', 'm', 'e', '.', 'n', 'o', 'n', 'p', 'a', 's', 't', '.', 'u', 'n', 'c', 'e', 'r', 't', 'a', 'i', 'n'], [⟨['N', 'o', 'm', 'o', 'k', 'y', 'a', 'n'], ['h', 'e', '.', 'c', 'o', 'm', 'e', '.', 'n', 'o', 'n', 'p', 'a', 's', 't', '.', 'u', 'n', 'c', 'e', 'r', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['h', 'a', '-', 't'], ['i', 'n', 't', 'e', 'n', 's', 'i', 'f', 'i', 'e', 'r', '-', 'E', 'V', 'I', 'D'], [⟨['h', 'a'], ['i', 'n', 't', 'e', 'n', 's', 'i', 'f', 'i', 'e', 'r'], none⟩, ⟨['t'], ['E', 'V', 'I', 'D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "epistemic"), ("marker", "evidential"), ("direction", "ascending")] }

def ch3_75a : Datum :=
  { id := "cinque1999_ch3_75a"
    source := ⟨"cinque-1999", "ch. 3 (75a)"⟩
    language := "creo1235"
    primaryText := "Jaan shuda bin kyaan get fu gu."
    glossedWords := [⟨['J', 'a', 'a', 'n'], ['J', '.'], [⟨['J', 'a', 'a', 'n'], ['J', '.'], none⟩]⟩, ⟨['s', 'h', 'u', 'd', 'a'], ['M', 'O', 'D', '.', 'e', 'p', 'i', 's', 't', 'e', 'm'], [⟨['s', 'h', 'u', 'd', 'a'], ['M', 'O', 'D', '.', 'e', 'p', 'i', 's', 't', 'e', 'm'], none⟩]⟩, ⟨['b', 'i', 'n'], ['P', 'A', 'S', 'T'], [⟨['b', 'i', 'n'], ['P', 'A', 'S', 'T'], none⟩]⟩, ⟨['k', 'y', 'a', 'a', 'n'], ['M', 'O', 'D', '.', 'r', 'o', 'o', 't'], [⟨['k', 'y', 'a', 'a', 'n'], ['M', 'O', 'D', '.', 'r', 'o', 'o', 't'], none⟩]⟩, ⟨['g', 'e', 't'], ['M', 'O', 'D', '.', 'r', 'o', 'o', 't'], [⟨['g', 'e', 't'], ['M', 'O', 'D', '.', 'r', 'o', 'o', 't'], none⟩]⟩, ⟨['f', 'u'], ['C', 'O', 'M', 'P'], [⟨['f', 'u'], ['C', 'O', 'M', 'P'], none⟩]⟩, ⟨['g', 'u'], ['g', 'o'], [⟨['g', 'u'], ['g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "epistemic"), ("marker", "past"), ("direction", "descending")] }

def ch3_75b : Datum :=
  { id := "cinque1999_ch3_75b"
    source := ⟨"cinque-1999", "ch. 3 (75b)"⟩
    language := "garo1247"
    primaryText := "Anti-ci re'an-aha-kon."
    glossedWords := [⟨['A', 'n', 't', 'i', '-', 'c', 'i'], ['m', 'a', 'r', 'k', 'e', 't', '-', 't', 'o'], [⟨['A', 'n', 't', 'i'], ['m', 'a', 'r', 'k', 'e', 't'], none⟩, ⟨['c', 'i'], ['t', 'o'], some '-'⟩]⟩, ⟨['r', 'e', '\'', 'a', 'n', '-', 'a', 'h', 'a', '-', 'k', 'o', 'n'], ['g', 'o', '-', 'P', 'A', 'S', 'T', '-', 'P', 'R', 'O', 'B', 'A', 'B', 'L', 'E'], [⟨['r', 'e', '\'', 'a', 'n'], ['g', 'o'], none⟩, ⟨['a', 'h', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['k', 'o', 'n'], ['P', 'R', 'O', 'B', 'A', 'B', 'L', 'E'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "epistemic"), ("direction", "ascending")] }

def ch3_75c : Datum :=
  { id := "cinque1999_ch3_75c"
    source := ⟨"cinque-1999", "ch. 3 (75c)"⟩
    language := "oksa1245"
    primaryText := "Go haanip di-kin-o poripti."
    glossedWords := [⟨['G', 'o'], ['y', 'o', 'u'], [⟨['G', 'o'], ['y', 'o', 'u'], none⟩]⟩, ⟨['h', 'a', 'a', 'n', 'i', 'p'], ['p', 'e', 'r', 's', 'o', 'n'], [⟨['h', 'a', 'a', 'n', 'i', 'p'], ['p', 'e', 'r', 's', 'o', 'n'], none⟩]⟩, ⟨['d', 'i', '-', 'k', 'i', 'n', '-', 'o'], ['e', 'a', 't', '.', 'P', 'A', 'S', 'T', '-', 'P', 'R', 'O', 'B', 'A', 'B', 'L', 'E', '-', 'q', 'u', 'o', 't', 'a', 't', 'i', 'o', 'n', '.', 'm', 'a', 'r', 'k', 'e', 'r'], [⟨['d', 'i'], ['e', 'a', 't', '.', 'P', 'A', 'S', 'T'], none⟩, ⟨['k', 'i', 'n'], ['P', 'R', 'O', 'B', 'A', 'B', 'L', 'E'], some '-'⟩, ⟨['o'], ['q', 'u', 'o', 't', 'a', 't', 'i', 'o', 'n', '.', 'm', 'a', 'r', 'k', 'e', 'r'], some '-'⟩]⟩, ⟨['p', 'o', 'r', 'i', 'p', 't', 'i'], ['s', 'a', 'y', '.', 't', 'h', 'e', 'n'], [⟨['p', 'o', 'r', 'i', 'p', 't', 'i'], ['s', 'a', 'y', '.', 't', 'h', 'e', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "epistemic"), ("direction", "ascending")] }

def ch3_76 : Datum :=
  { id := "cinque1999_ch3_76"
    source := ⟨"cinque-1999", "ch. 3 (76)"⟩
    language := "creo1235"
    primaryText := "Jaan bin gu riid."
    glossedWords := [⟨['J', 'a', 'a', 'n'], ['J', '.'], [⟨['J', 'a', 'a', 'n'], ['J', '.'], none⟩]⟩, ⟨['b', 'i', 'n'], ['P', 'A', 'S', 'T'], [⟨['b', 'i', 'n'], ['P', 'A', 'S', 'T'], none⟩]⟩, ⟨['g', 'u'], ['F', 'U', 'T'], [⟨['g', 'u'], ['F', 'U', 'T'], none⟩]⟩, ⟨['r', 'i', 'i', 'd'], ['r', 'e', 'a', 'd'], [⟨['r', 'i', 'i', 'd'], ['r', 'e', 'a', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "future"), ("direction", "descending")] }

def ch3_77 : Datum :=
  { id := "cinque1999_ch3_77"
    source := ⟨"cinque-1999", "ch. 3 (77)"⟩
    language := "anei1239"
    primaryText := "Is ika aen is pu apam imran."
    glossedWords := [⟨['I', 's'], ['P', 'A', 'S', 'T'], [⟨['I', 's'], ['P', 'A', 'S', 'T'], none⟩]⟩, ⟨['i', 'k', 'a'], ['s', 'a', 'y'], [⟨['i', 'k', 'a'], ['s', 'a', 'y'], none⟩]⟩, ⟨['a', 'e', 'n'], ['h', 'e'], [⟨['a', 'e', 'n'], ['h', 'e'], none⟩]⟩, ⟨['i', 's'], ['P', 'A', 'S', 'T'], [⟨['i', 's'], ['P', 'A', 'S', 'T'], none⟩]⟩, ⟨['p', 'u'], ['F', 'U', 'T'], [⟨['p', 'u'], ['F', 'U', 'T'], none⟩]⟩, ⟨['a', 'p', 'a', 'm'], ['c', 'o', 'm', 'e'], [⟨['a', 'p', 'a', 'm'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['i', 'm', 'r', 'a', 'n'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['i', 'm', 'r', 'a', 'n'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "future"), ("direction", "descending")] }

def ch3_78a : Datum :=
  { id := "cinque1999_ch3_78a"
    source := ⟨"cinque-1999", "ch. 3 (78a)"⟩
    language := "nucl1301"
    primaryText := "Oku-yabil-ecek-ti-m."
    glossedWords := [⟨['O', 'k', 'u', '-', 'y', 'a', 'b', 'i', 'l', '-', 'e', 'c', 'e', 'k', '-', 't', 'i', '-', 'm'], ['r', 'e', 'a', 'd', '-', 'c', 'a', 'n', '-', 'F', 'U', 'T', '-', 'P', 'A', 'S', 'T', '-', '1', 's', 'g'], [⟨['O', 'k', 'u'], ['r', 'e', 'a', 'd'], none⟩, ⟨['y', 'a', 'b', 'i', 'l'], ['c', 'a', 'n'], some '-'⟩, ⟨['e', 'c', 'e', 'k'], ['F', 'U', 'T'], some '-'⟩, ⟨['t', 'i'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['m'], ['1', 's', 'g'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "past"), ("direction", "ascending")] }

def ch3_78b : Datum :=
  { id := "cinque1999_ch3_78b"
    source := ⟨"cinque-1999", "ch. 3 (78b)"⟩
    language := "lezg1247"
    primaryText := "Im xizan.di-z jeke kümek že-da-j."
    glossedWords := [⟨['I', 'm'], ['t', 'h', 'i', 's', '-', 'A', 'B', 'S'], []⟩, ⟨['x', 'i', 'z', 'a', 'n', '.', 'd', 'i', '-', 'z'], ['f', 'a', 'm', 'i', 'l', 'y', '-', 'D', 'A', 'T'], [⟨['x', 'i', 'z', 'a', 'n', 'd', 'i'], ['f', 'a', 'm', 'i', 'l', 'y'], none⟩, ⟨['z'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['j', 'e', 'k', 'e'], ['b', 'i', 'g'], [⟨['j', 'e', 'k', 'e'], ['b', 'i', 'g'], none⟩]⟩, ⟨['k', 'ü', 'm', 'e', 'k'], ['h', 'e', 'l', 'p'], [⟨['k', 'ü', 'm', 'e', 'k'], ['h', 'e', 'l', 'p'], none⟩]⟩, ⟨['ž', 'e', '-', 'd', 'a', '-', 'j'], ['b', 'e', '-', 'F', 'U', 'T', '-', 'P', 'A', 'S', 'T'], [⟨['ž', 'e'], ['b', 'e'], none⟩, ⟨['d', 'a'], ['F', 'U', 'T'], some '-'⟩, ⟨['j'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "past"), ("direction", "ascending")] }

def ch3_78c : Datum :=
  { id := "cinque1999_ch3_78c"
    source := ⟨"cinque-1999", "ch. 3 (78c)"⟩
    language := "halh1238"
    primaryText := "ɔx’ɪn-d beləg aw-əx bai-sən."
    glossedWords := [⟨['ɔ', 'x', '’', 'ɪ', 'n', '-', 'd'], ['g', 'i', 'r', 'l', '-', 'D', 'A', 'T'], [⟨['ɔ', 'x', '’', 'ɪ', 'n'], ['g', 'i', 'r', 'l'], none⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['b', 'e', 'l', 'ə', 'g'], ['p', 'r', 'e', 's', 'e', 'n', 't'], [⟨['b', 'e', 'l', 'ə', 'g'], ['p', 'r', 'e', 's', 'e', 'n', 't'], none⟩]⟩, ⟨['a', 'w', '-', 'ə', 'x'], ['b', 'u', 'y', '-', 'F', 'U', 'T', '(', 'i', 'r', 'r', '.', ')'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['ə', 'x'], ['F', 'U', 'T', '(', 'i', 'r', 'r', '.', ')'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 's', 'ə', 'n'], ['b', 'e', '-', 'P', 'A', 'S', 'T'], [⟨['b', 'a', 'i'], ['b', 'e'], none⟩, ⟨['s', 'ə', 'n'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "past"), ("direction", "ascending")] }

def ch3_79 : Datum :=
  { id := "cinque1999_ch3_79"
    source := ⟨"cinque-1999", "ch. 3 (79)"⟩
    language := "mala1464"
    primaryText := "naan innale aviDe pook-um-aayir-unnu."
    glossedWords := [⟨['n', 'a', 'a', 'n'], ['I', '-', 'N', 'O', 'M'], []⟩, ⟨['i', 'n', 'n', 'a', 'l', 'e'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'n', 'n', 'a', 'l', 'e'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['a', 'v', 'i', 'D', 'e'], ['t', 'h', 'e', 'r', 'e'], [⟨['a', 'v', 'i', 'D', 'e'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['p', 'o', 'o', 'k', '-', 'u', 'm', '-', 'a', 'a', 'y', 'i', 'r', '-', 'u', 'n', 'n', 'u'], ['g', 'o', '-', 'F', 'U', 'T', '-', 'b', 'e', '.', 'P', 'A', 'S', 'T', '-', 'P', 'R', 'E', 'S'], [⟨['p', 'o', 'o', 'k'], ['g', 'o'], none⟩, ⟨['u', 'm'], ['F', 'U', 'T'], some '-'⟩, ⟨['a', 'a', 'y', 'i', 'r'], ['b', 'e', '.', 'P', 'A', 'S', 'T'], some '-'⟩, ⟨['u', 'n', 'n', 'u'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "past"), ("direction", "ascending")] }

def ch3_82 : Datum :=
  { id := "cinque1999_ch3_82"
    source := ⟨"cinque-1999", "ch. 3 (82)"⟩
    language := "ndyu1242"
    primaryText := "I ben o sa poi(fu) nyan ete?"
    glossedWords := [⟨['I'], ['2', 's', 'g'], [⟨['I'], ['2', 's', 'g'], none⟩]⟩, ⟨['b', 'e', 'n'], ['P', 'A', 'S', 'T'], [⟨['b', 'e', 'n'], ['P', 'A', 'S', 'T'], none⟩]⟩, ⟨['o'], ['F', 'U', 'T'], [⟨['o'], ['F', 'U', 'T'], none⟩]⟩, ⟨['s', 'a'], ['I', 'R', 'R'], [⟨['s', 'a'], ['I', 'R', 'R'], none⟩]⟩, ⟨['p', 'o', 'i', '(', 'f', 'u', ')'], ['c', 'a', 'n', '(', 'f', 'o', 'r', ')'], [⟨['p', 'o', 'i', 'f', 'u'], ['c', 'a', 'n', '(', 'f', 'o', 'r', ')'], none⟩]⟩, ⟨['n', 'y', 'a', 'n'], ['e', 'a', 't'], [⟨['n', 'y', 'a', 'n'], ['e', 'a', 't'], none⟩]⟩, ⟨['e', 't', 'e'], ['y', 'e', 't'], [⟨['e', 't', 'e'], ['y', 'e', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "future"), ("marker", "irrealis"), ("direction", "descending")] }

def ch3_83 : Datum :=
  { id := "cinque1999_ch3_83"
    source := ⟨"cinque-1999", "ch. 3 (83)"⟩
    language := "samo1305"
    primaryText := "Ae a lava pe a sei e alu atu e ai lelei . . ."
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "irrealis"), ("direction", "descending")] }

def ch3_85 : Datum :=
  { id := "cinque1999_ch3_85"
    source := ⟨"cinque-1999", "ch. 3 (85)"⟩
    language := "basq1248"
    primaryText := "Eda-n ohi du."
    glossedWords := [⟨['E', 'd', 'a', '-', 'n'], ['d', 'r', 'i', 'n', 'k', '-', 'P', 'E', 'R', 'F'], [⟨['E', 'd', 'a'], ['d', 'r', 'i', 'n', 'k'], none⟩, ⟨['n'], ['P', 'E', 'R', 'F'], some '-'⟩]⟩, ⟨['o', 'h', 'i'], ['H', 'A', 'B'], [⟨['o', 'h', 'i'], ['H', 'A', 'B'], none⟩]⟩, ⟨['d', 'u'], ['A', 'u', 'x', '.', 'a', 'g', 'r'], [⟨['d', 'u'], ['A', 'u', 'x', '.', 'a', 'g', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "perfect"), ("marker", "habitual"), ("direction", "ascending")] }

def ch3_86 : Datum :=
  { id := "cinque1999_ch3_86"
    source := ⟨"cinque-1999", "ch. 3 (86)"⟩
    language := "khmu1256"
    primaryText := "Ò kù pə̀ màh hóoc yem kmrà rɔ̀ɔt tàa kaaŋ."
    glossedWords := [⟨['Ò'], ['1', 's', 'g'], [⟨['Ò'], ['1', 's', 'g'], none⟩]⟩, ⟨['k', 'ù'], ['H', 'A', 'B'], [⟨['k', 'ù'], ['H', 'A', 'B'], none⟩]⟩, ⟨['p', 'ə', '̀'], ['e', 'a', 't'], [⟨['p', 'ə', '̀'], ['e', 'a', 't'], none⟩]⟩, ⟨['m', 'à', 'h'], ['f', 'o', 'o', 'd'], [⟨['m', 'à', 'h'], ['f', 'o', 'o', 'd'], none⟩]⟩, ⟨['h', 'ó', 'o', 'c'], ['P', 'E', 'R', 'F'], [⟨['h', 'ó', 'o', 'c'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['y', 'e', 'm'], ['w', 'h', 'e', 'n'], [⟨['y', 'e', 'm'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['k', 'm', 'r', 'à'], ['w', 'i', 'f', 'e'], [⟨['k', 'm', 'r', 'à'], ['w', 'i', 'f', 'e'], none⟩]⟩, ⟨['r', 'ɔ', '̀', 'ɔ', 't'], ['c', 'o', 'm', 'e'], [⟨['r', 'ɔ', '̀', 'ɔ', 't'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['t', 'à', 'a'], ['t', 'o'], [⟨['t', 'à', 'a'], ['t', 'o'], none⟩]⟩, ⟨['k', 'a', 'a', 'ŋ'], ['h', 'o', 'm', 'e'], [⟨['k', 'a', 'a', 'ŋ'], ['h', 'o', 'm', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "habitual"), ("marker", "perfect"), ("direction", "descending")] }

def ch3_87 : Datum :=
  { id := "cinque1999_ch3_87"
    source := ⟨"cinque-1999", "ch. 3 (87)"⟩
    language := "isek1239"
    primaryText := "O waá ká rè rèn."
    glossedWords := [⟨['O'], ['h', 'e'], [⟨['O'], ['h', 'e'], none⟩]⟩, ⟨['w', 'a', 'á'], ['F', 'U', 'T'], [⟨['w', 'a', 'á'], ['F', 'U', 'T'], none⟩]⟩, ⟨['k', 'á'], ['H', 'A', 'B'], [⟨['k', 'á'], ['H', 'A', 'B'], none⟩]⟩, ⟨['r', 'è'], ['g', 'o'], [⟨['r', 'è'], ['g', 'o'], none⟩]⟩, ⟨['r', 'è', 'n'], ['P', 'E', 'R', 'F'], [⟨['r', 'è', 'n'], ['P', 'E', 'R', 'F'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "habitual"), ("marker", "perfect"), ("direction", "descending")] }

def ch3_88a : Datum :=
  { id := "cinque1999_ch3_88a"
    source := ⟨"cinque-1999", "ch. 3 (88a)"⟩
    language := "mala1533"
    primaryText := "Kora yo ja chegá eli ja kaba bai."
    glossedWords := [⟨['K', 'o', 'r', 'a'], ['w', 'h', 'e', 'n'], [⟨['K', 'o', 'r', 'a'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['y', 'o'], ['1', 's', 'g'], [⟨['y', 'o'], ['1', 's', 'g'], none⟩]⟩, ⟨['j', 'a'], ['A', 'N', 'T'], [⟨['j', 'a'], ['A', 'N', 'T'], none⟩]⟩, ⟨['c', 'h', 'e', 'g', 'á'], ['a', 'r', 'r', 'i', 'v', 'e'], [⟨['c', 'h', 'e', 'g', 'á'], ['a', 'r', 'r', 'i', 'v', 'e'], none⟩]⟩, ⟨['e', 'l', 'i'], ['3', 's', 'g'], [⟨['e', 'l', 'i'], ['3', 's', 'g'], none⟩]⟩, ⟨['j', 'a'], ['A', 'N', 'T'], [⟨['j', 'a'], ['A', 'N', 'T'], none⟩]⟩, ⟨['k', 'a', 'b', 'a'], ['P', 'E', 'R', 'F'], [⟨['k', 'a', 'b', 'a'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['b', 'a', 'i'], ['g', 'o'], [⟨['b', 'a', 'i'], ['g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "anterior"), ("marker", "perfect"), ("direction", "descending")] }

def ch3_88b : Datum :=
  { id := "cinque1999_ch3_88b"
    source := ⟨"cinque-1999", "ch. 3 (88b)"⟩
    language := "bong1289"
    primaryText := "Sia bas na ng-korikng."
    glossedWords := [⟨['S', 'i', 'a'], ['i', 't'], [⟨['S', 'i', 'a'], ['i', 't'], none⟩]⟩, ⟨['b', 'a', 's'], ['A', 'L', 'R', 'E', 'A', 'D', 'Y'], [⟨['b', 'a', 's'], ['A', 'L', 'R', 'E', 'A', 'D', 'Y'], none⟩]⟩, ⟨['n', 'a'], ['P', 'E', 'R', 'F'], [⟨['n', 'a'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['n', 'g', '-', 'k', 'o', 'r', 'i', 'k', 'n', 'g'], ['S', 'T', '-', 'd', 'r', 'y'], [⟨['n', 'g'], ['S', 'T'], none⟩, ⟨['k', 'o', 'r', 'i', 'k', 'n', 'g'], ['d', 'r', 'y'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "anterior"), ("marker", "perfect"), ("direction", "descending")] }

def ch3_89 : Datum :=
  { id := "cinque1999_ch3_89"
    source := ⟨"cinque-1999", "ch. 3 (89)"⟩
    language := "stan1306"
    primaryText := "Bila gua sampai dia (sudah) habis pergi."
    glossedWords := [⟨['B', 'i', 'l', 'a'], ['w', 'h', 'e', 'n'], [⟨['B', 'i', 'l', 'a'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['g', 'u', 'a'], ['1', 's', 'g'], [⟨['g', 'u', 'a'], ['1', 's', 'g'], none⟩]⟩, ⟨['s', 'a', 'm', 'p', 'a', 'i'], ['a', 'r', 'r', 'i', 'v', 'e'], [⟨['s', 'a', 'm', 'p', 'a', 'i'], ['a', 'r', 'r', 'i', 'v', 'e'], none⟩]⟩, ⟨['d', 'i', 'a'], ['3', 's', 'g'], [⟨['d', 'i', 'a'], ['3', 's', 'g'], none⟩]⟩, ⟨['(', 's', 'u', 'd', 'a', 'h', ')'], ['A', 'N', 'T'], [⟨['s', 'u', 'd', 'a', 'h'], ['A', 'N', 'T'], none⟩]⟩, ⟨['h', 'a', 'b', 'i', 's'], ['P', 'E', 'R', 'F'], [⟨['h', 'a', 'b', 'i', 's'], ['P', 'E', 'R', 'F'], none⟩]⟩, ⟨['p', 'e', 'r', 'g', 'i'], ['g', 'o'], [⟨['p', 'e', 'r', 'g', 'i'], ['g', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "anterior"), ("marker", "perfect"), ("direction", "descending")] }

def ch3_90 : Datum :=
  { id := "cinque1999_ch3_90"
    source := ⟨"cinque-1999", "ch. 3 (90)"⟩
    language := "sese1246"
    primaryText := "Žã ti a n fek pe mãže."
    glossedWords := [⟨['Ž', 'ã'], ['J', '.'], [⟨['Ž', 'ã'], ['J', '.'], none⟩]⟩, ⟨['t', 'i'], ['P', 'A', 'S', 'T'], [⟨['t', 'i'], ['P', 'A', 'S', 'T'], none⟩]⟩, ⟨['a'], ['F', 'U', 'T'], [⟨['a'], ['F', 'U', 'T'], none⟩]⟩, ⟨['n'], ['A', 'N', 'T'], [⟨['n'], ['A', 'N', 'T'], none⟩]⟩, ⟨['f', 'e', 'k'], ['R', 'E', 'T', 'R', 'O'], [⟨['f', 'e', 'k'], ['R', 'E', 'T', 'R', 'O'], none⟩]⟩, ⟨['p', 'e'], ['P', 'R', 'O', 'G'], [⟨['p', 'e'], ['P', 'R', 'O', 'G'], none⟩]⟩, ⟨['m', 'ã', 'ž', 'e'], ['e', 'a', 't'], [⟨['m', 'ã', 'ž', 'e'], ['e', 'a', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "past"), ("marker", "future"), ("marker", "anterior"), ("marker", "retrospective"), ("marker", "progressive"), ("direction", "descending")] }

def ch3_91 : Datum :=
  { id := "cinque1999_ch3_91"
    source := ⟨"cinque-1999", "ch. 3 (91)"⟩
    language := "hait1244"
    primaryText := "Jan fèk ap kuri."
    glossedWords := [⟨['J', 'a', 'n'], ['J', '.'], [⟨['J', 'a', 'n'], ['J', '.'], none⟩]⟩, ⟨['f', 'è', 'k'], ['R', 'E', 'T', 'R', 'O'], [⟨['f', 'è', 'k'], ['R', 'E', 'T', 'R', 'O'], none⟩]⟩, ⟨['a', 'p'], ['P', 'R', 'O', 'G'], [⟨['a', 'p'], ['P', 'R', 'O', 'G'], none⟩]⟩, ⟨['k', 'u', 'r', 'i'], ['r', 'u', 'n'], [⟨['k', 'u', 'r', 'i'], ['r', 'u', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "retrospective"), ("marker", "progressive"), ("direction", "descending")] }

def ch3_92 : Datum :=
  { id := "cinque1999_ch3_92"
    source := ⟨"cinque-1999", "ch. 3 (92)"⟩
    language := "gunn1250"
    primaryText := "Àsíbá ná tò nà xɔ̀ kèkè lɔ́."
    glossedWords := [⟨['À', 's', 'í', 'b', 'á'], ['A', '.'], [⟨['À', 's', 'í', 'b', 'á'], ['A', '.'], none⟩]⟩, ⟨['n', 'á'], ['F', 'U', 'T'], [⟨['n', 'á'], ['F', 'U', 'T'], none⟩]⟩, ⟨['t', 'ò'], ['P', 'R', 'O', 'G'], [⟨['t', 'ò'], ['P', 'R', 'O', 'G'], none⟩]⟩, ⟨['n', 'à'], ['P', 'R', 'O', 'S', 'P'], [⟨['n', 'à'], ['P', 'R', 'O', 'S', 'P'], none⟩]⟩, ⟨['x', 'ɔ', '̀'], ['b', 'u', 'y'], [⟨['x', 'ɔ', '̀'], ['b', 'u', 'y'], none⟩]⟩, ⟨['k', 'è', 'k', 'è'], ['v', 'é', 'l', 'o'], [⟨['k', 'è', 'k', 'è'], ['v', 'é', 'l', 'o'], none⟩]⟩, ⟨['l', 'ɔ', '́'], ['t', 'h', 'e'], [⟨['l', 'ɔ', '́'], ['t', 'h', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "progressive"), ("marker", "prospective"), ("direction", "descending")] }

def ch3_93 : Datum :=
  { id := "cinque1999_ch3_93"
    source := ⟨"cinque-1999", "ch. 3 (93)"⟩
    language := "thai1261"
    primaryText := "Kháw kamlang càʔ thuuk wícaan."
    glossedWords := [⟨['K', 'h', 'á', 'w'], ['h', 'e'], [⟨['K', 'h', 'á', 'w'], ['h', 'e'], none⟩]⟩, ⟨['k', 'a', 'm', 'l', 'a', 'n', 'g'], ['P', 'R', 'O', 'G'], [⟨['k', 'a', 'm', 'l', 'a', 'n', 'g'], ['P', 'R', 'O', 'G'], none⟩]⟩, ⟨['c', 'à', 'ʔ'], ['P', 'R', 'O', 'S', 'P'], [⟨['c', 'à', 'ʔ'], ['P', 'R', 'O', 'S', 'P'], none⟩]⟩, ⟨['t', 'h', 'u', 'u', 'k'], ['P', 'A', 'S', 'S'], [⟨['t', 'h', 'u', 'u', 'k'], ['P', 'A', 'S', 'S'], none⟩]⟩, ⟨['w', 'í', 'c', 'a', 'a', 'n'], ['c', 'r', 'i', 't', 'i', 'c', 'i', 'z', 'e'], [⟨['w', 'í', 'c', 'a', 'a', 'n'], ['c', 'r', 'i', 't', 'i', 'c', 'i', 'z', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "progressive"), ("marker", "prospective"), ("marker", "passive"), ("direction", "descending")] }

def ch3_94 : Datum :=
  { id := "cinque1999_ch3_94"
    source := ⟨"cinque-1999", "ch. 3 (94)"⟩
    language := "mofu1248"
    primaryText := "Ngaa kwama ya sawa ná, ndaw mayal fá da lá dolá daw."
    glossedWords := [⟨['N', 'g', 'a', 'a'], ['o', 'f'], [⟨['N', 'g', 'a', 'a'], ['o', 'f'], none⟩]⟩, ⟨['k', 'w', 'a', 'm', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['k', 'w', 'a', 'm', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['y', 'a'], ['I'], [⟨['y', 'a'], ['I'], none⟩]⟩, ⟨['s', 'a', 'w', 'a'], ['c', 'o', 'm', 'e'], [⟨['s', 'a', 'w', 'a'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['n', 'á', ','], ['T', 'O', 'P', ','], [⟨['n', 'á'], ['T', 'O', 'P', ','], none⟩]⟩, ⟨['n', 'd', 'a', 'w'], ['m', 'a', 'n'], [⟨['n', 'd', 'a', 'w'], ['m', 'a', 'n'], none⟩]⟩, ⟨['m', 'a', 'y', 'a', 'l'], ['t', 'h', 'i', 'e', 'f'], [⟨['m', 'a', 'y', 'a', 'l'], ['t', 'h', 'i', 'e', 'f'], none⟩]⟩, ⟨['f', 'á'], ['P', 'R', 'O', 'G'], [⟨['f', 'á'], ['P', 'R', 'O', 'G'], none⟩]⟩, ⟨['d', 'a'], ['P', 'R', 'O', 'S', 'P'], [⟨['d', 'a'], ['P', 'R', 'O', 'S', 'P'], none⟩]⟩, ⟨['l', 'á'], ['t', 'a', 'k', 'e'], [⟨['l', 'á'], ['t', 'a', 'k', 'e'], none⟩]⟩, ⟨['d', 'o', 'l', 'á'], ['m', 'o', 'n', 'e', 'y'], [⟨['d', 'o', 'l', 'á'], ['m', 'o', 'n', 'e', 'y'], none⟩]⟩, ⟨['d', 'a', 'w'], ['m', 'y'], [⟨['d', 'a', 'w'], ['m', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "progressive"), ("marker", "prospective"), ("direction", "descending")] }

def ch4_2 : Datum :=
  { id := "cinque1999_ch4_2"
    source := ⟨"cinque-1999", "ch. 4 (2)"⟩
    language := "scot1243"
    primaryText := "He'll might could do it for you."
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "possibility"), ("direction", "descending")] }

def ch4_3a : Datum :=
  { id := "cinque1999_ch4_3a"
    source := ⟨"cinque-1999", "ch. 4 (3a)"⟩
    language := "dani1285"
    primaryText := "Der vil let kunne gå noget galt."
    judgment := .acceptable
    paperFeatures := [("marker", "future"), ("marker", "possibility"), ("direction", "descending")] }

def ch4_4a : Datum :=
  { id := "cinque1999_ch4_4a"
    source := ⟨"cinque-1999", "ch. 4 (4a)"⟩
    language := "ital1282"
    primaryText := "Perché le cose andassero a posto, questo si dovrebbe poter verificare presto."
    judgment := .acceptable
    paperFeatures := [("marker", "necessity"), ("marker", "possibility"), ("direction", "descending")] }

def ch4_4b : Datum :=
  { id := "cinque1999_ch4_4b"
    source := ⟨"cinque-1999", "ch. 4 (4b)"⟩
    language := "ital1282"
    primaryText := "Questo si potrebbe dover verificare presto."
    judgment := .ungrammatical
    paperFeatures := [("marker", "possibility"), ("marker", "necessity"), ("direction", "descending")] }

def ch4_5a : Datum :=
  { id := "cinque1999_ch4_5a"
    source := ⟨"cinque-1999", "ch. 4 (5a)"⟩
    language := "ital1282"
    primaryText := "Gianni potrebbe voler uscire."
    judgment := .acceptable
    paperFeatures := [("marker", "possibility"), ("marker", "volition"), ("direction", "descending")] }

def ch4_39a : Datum :=
  { id := "cinque1999_ch4_39a"
    source := ⟨"cinque-1999", "ch. 4 (39a)"⟩
    language := "yare1248"
    primaryText := "yau-r-edib-eb-a-su."
    glossedWords := [⟨['y', 'a', 'u', '-', 'r', '-', 'e', 'd', 'i', 'b', '-', 'e', 'b', '-', 'a', '-', 's', 'u'], ['s', 'i', 't', '-', 'C', 'M', '-', 'F', 'R', 'E', 'Q', '-', 'H', 'A', 'B', '-', 'P', 'R', 'E', 'S', '-', '3', 's', 'g', 'M', 'a', 's', 'c'], [⟨['y', 'a', 'u'], ['s', 'i', 't'], none⟩, ⟨['r'], ['C', 'M'], some '-'⟩, ⟨['e', 'd', 'i', 'b'], ['F', 'R', 'E', 'Q'], some '-'⟩, ⟨['e', 'b'], ['H', 'A', 'B'], some '-'⟩, ⟨['a'], ['P', 'R', 'E', 'S'], some '-'⟩, ⟨['s', 'u'], ['3', 's', 'g', 'M', 'a', 's', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "frequentative"), ("marker", "habitual"), ("direction", "ascending")] }

def ch4_39b : Datum :=
  { id := "cinque1999_ch4_39b"
    source := ⟨"cinque-1999", "ch. 4 (39b)"⟩
    language := "rapa1244"
    primaryText := "Pura vara tu'u mai a Nau."
    glossedWords := [⟨['P', 'u', 'r', 'a'], ['H', 'A', 'B'], [⟨['P', 'u', 'r', 'a'], ['H', 'A', 'B'], none⟩]⟩, ⟨['v', 'a', 'r', 'a'], ['F', 'R', 'E', 'Q'], [⟨['v', 'a', 'r', 'a'], ['F', 'R', 'E', 'Q'], none⟩]⟩, ⟨['t', 'u', '\'', 'u'], ['c', 'o', 'm', 'e'], [⟨['t', 'u', '\'', 'u'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['m', 'a', 'i'], ['t', 'o', 'w', 'a', 'r', 'd'], [⟨['m', 'a', 'i'], ['t', 'o', 'w', 'a', 'r', 'd'], none⟩]⟩, ⟨['a'], ['P', 'e', 'r', 's', '.', 's', 'i', 'n', 'g', '.'], [⟨['a'], ['P', 'e', 'r', 's', '.', 's', 'i', 'n', 'g', '.'], none⟩]⟩, ⟨['N', 'a', 'u'], ['N', '.'], [⟨['N', 'a', 'u'], ['N', '.'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("marker", "habitual"), ("marker", "frequentative"), ("direction", "descending")] }

def all : List Datum := [ch1_1a, ch1_1b, ch1_2a, ch1_2b, ch1_3a, ch1_3b, ch1_4a, ch1_4b, ch1_5a, ch1_5b, ch1_6a, ch1_6b, ch1_7a, ch1_7b, ch1_11a, ch1_11b, ch1_12a, ch1_12b, ch1_13a, ch1_13b, ch1_14a, ch1_14b, ch1_15a, ch1_15b, ch1_15c, ch1_15d, ch1_15e, ch1_15f, ch1_16a, ch1_16b, ch1_17a, ch1_17b, ch1_18a, ch1_18b, ch1_19a, ch1_19b, ch1_20a, ch1_20b, ch1_21a, ch1_21b, ch1_23a, ch1_23b, ch1_24a, ch1_24b, ch1_29a, ch1_29b, ch1_30a, ch1_30b, ch1_46a, ch1_46b, ch1_47a, ch1_47b, ch1_48a, ch1_48b, ch1_49a, ch1_49b, ch1_50a, ch1_50b, ch1_51a, ch1_51b, ch1_52a, ch1_52b, ch1_53a, ch1_53b, ch1_54a, ch1_54b, ch1_107a, ch1_107b, ch2_15a, ch2_16a, ch4_25a, ch4_25b, ch4_26a, ch4_26b, ch4_27a, ch4_27b, ch4_28a, ch4_28b, ch4_30a, ch4_30b, ch4_31a, ch4_31b, ch4_32a, ch4_32b, ch4_32c, ch4_32d, p90_usually_a, p90_usually_b, p90_again_a, p90_again_b, ch4_40a, ch4_40b, ch4_42a, ch4_42b, ch4_45, ch4_46a, ch4_46b, ch4_48a, ch4_48b, ch4_49a, ch4_49b, ch4_50a, ch4_50b, ch4_56a, ch4_56b, ch4_57a, ch4_57b, ch4_n56_ia, ch4_n56_ib, ch4_61a, ch4_61b, ch4_63a, ch4_63b, ch4_64a, ch4_64b, ch4_66a, ch4_66b, ch4_67a, ch4_67b, ch4_70a, ch4_70b, ch4_71a, ch4_71b, ch4_72a, ch4_72b, ch4_73a, ch4_73b, ch4_83a, ch4_83b, ch4_84a, ch4_84b, ch4_89a, ch3_71, ch3_72, ch3_73, ch3_74a, ch3_74b, ch3_75a, ch3_75b, ch3_75c, ch3_76, ch3_77, ch3_78a, ch3_78b, ch3_78c, ch3_79, ch3_82, ch3_83, ch3_85, ch3_86, ch3_87, ch3_88a, ch3_88b, ch3_89, ch3_90, ch3_91, ch3_92, ch3_93, ch3_94, ch4_2, ch4_3a, ch4_4a, ch4_4b, ch4_5a, ch4_39a, ch4_39b]

/-- The classes of the adverbs of the example whose order is at issue, from left to right. -/
inductive AdverbClass where
  /-- frankly: *francamente* and the other speech-act adverbs -/
  | frankly
  /-- fortunately: *fortunatamente*, *purtroppo*, *per fortuna*, and the other evaluative adverbs -/
  | fortunately
  /-- evidently: *evidentemente* and the other evidential adverbs -/
  | evidently
  /-- probably: *probabilmente* and the other epistemic adverbs -/
  | probably
  /-- now: *ora* ‘now’ -/
  | now
  /-- then (past): *allora* ‘then’ in a clause about the past -/
  | thenPast
  /-- then (future): *allora* ‘then’ in a clause about the future -/
  | thenFuture
  /-- perhaps: *forse* ‘perhaps’ -/
  | perhaps
  /-- wisely: *saggiamente* and the other subject-oriented adverbs -/
  | wisely
  /-- necessarily: *necessariamente* ‘necessarily’ -/
  | necessarily
  /-- usually: *solitamente*, *di solito*, *généralement*, and the other habitual adverbs -/
  | usually
  /-- again (high): *di nuovo* ‘again’, quantifying over the event -/
  | againHigh
  /-- often (high): *spesso* ‘often’ and *raramente* ‘rarely’, quantifying over the event -/
  | oftenHigh
  /-- intentionally: *intenzionalmente* ‘intentionally’ -/
  | intentionally
  /-- quickly (high): *rapidamente* ‘quickly’, quantifying over the event -/
  | quicklyHigh
  /-- negation: *mica* and *pas* ‘not’ -/
  | negation
  /-- already: *già* and *déjà* ‘already’ -/
  | already
  /-- no longer: *più* and *plus* ‘no longer’ -/
  | noLonger
  /-- still: *ancora* ‘still’ -/
  | still
  /-- always: *sempre* and *toujours* ‘always’ -/
  | always
  /-- just: *appena* ‘just’, *poco fa* ‘a little ago’, and *recentemente* ‘recently’ -/
  | just
  /-- soon: *subito* and *immediatamente* ‘immediately’ -/
  | soon
  /-- briefly: *brevemente* ‘briefly’ and *lungamente* ‘long’ -/
  | briefly
  /-- almost: *quasi* ‘almost’ -/
  | almost
  /-- completely (high): *completamente* ‘completely’ and *parzialmente* ‘partially’, in the higher of their two positions -/
  | completelyHigh
  /-- everything: *tutto* and *tout* ‘everything’ -/
  | everything
  /-- well: *bene* ‘well’ and *mal* ‘poorly’ -/
  | well
  /-- quickly (low): *presto* ‘quickly, early’, quantifying over the process -/
  | quicklyLow
  /-- again (low): *di nuovo* and *ancora* ‘again’, quantifying over the process -/
  | againLow
  /-- often (low): *spesso* ‘often’ and *più volte* ‘several times’, quantifying over the process -/
  | oftenLow
  /-- completely (low): *completamente* ‘completely’, in the lower of its two positions -/
  | completelyLow
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `adverb`. -/
def adverbs (e : Datum) : List AdverbClass :=
  (e.features "adverb").filterMap (List.lookup · [("frankly", .frankly), ("fortunately", .fortunately), ("evidently", .evidently),
    ("probably", .probably), ("now", .now), ("then (past)", .thenPast),
    ("then (future)", .thenFuture), ("perhaps", .perhaps), ("wisely", .wisely),
    ("necessarily", .necessarily), ("usually", .usually), ("again (high)", .againHigh),
    ("often (high)", .oftenHigh), ("intentionally", .intentionally),
    ("quickly (high)", .quicklyHigh), ("negation", .negation), ("already", .already),
    ("no longer", .noLonger), ("still", .still), ("always", .always), ("just", .just),
    ("soon", .soon), ("briefly", .briefly), ("almost", .almost),
    ("completely (high)", .completelyHigh), ("everything", .everything), ("well", .well),
    ("quickly (low)", .quicklyLow), ("again (low)", .againLow), ("often (low)", .oftenLow),
    ("completely (low)", .completelyLow)])

/-- The categories of the affixes, particles, and verbs of the example whose order is at issue, from left to right. -/
inductive Marker where
  /-- speech act: a speech act marker -/
  | speechAct
  /-- evaluative: an evaluative marker -/
  | evaluative
  /-- evidential: an evidential marker -/
  | evidential
  /-- epistemic: an epistemic marker -/
  | epistemic
  /-- past: a past marker -/
  | past
  /-- future: a future marker -/
  | future
  /-- irrealis: an irrealis marker -/
  | irrealis
  /-- necessity: a necessity marker -/
  | necessity
  /-- possibility: a possibility marker -/
  | possibility
  /-- volition: a volition marker -/
  | volition
  /-- habitual: a habitual marker -/
  | habitual
  /-- frequentative: a frequentative marker -/
  | frequentative
  /-- anterior: an anterior marker -/
  | anterior
  /-- perfect: a perfect marker -/
  | perfect
  /-- retrospective: a retrospective marker -/
  | retrospective
  /-- progressive: a progressive marker -/
  | progressive
  /-- prospective: a prospective marker -/
  | prospective
  /-- passive: a passive marker -/
  | passive
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `marker`. -/
def markers (e : Datum) : List Marker :=
  (e.features "marker").filterMap (List.lookup · [("speech act", .speechAct), ("evaluative", .evaluative), ("evidential", .evidential),
    ("epistemic", .epistemic), ("past", .past), ("future", .future), ("irrealis", .irrealis),
    ("necessity", .necessity), ("possibility", .possibility), ("volition", .volition),
    ("habitual", .habitual), ("frequentative", .frequentative), ("anterior", .anterior),
    ("perfect", .perfect), ("retrospective", .retrospective), ("progressive", .progressive),
    ("prospective", .prospective), ("passive", .passive)])

/-- The direction in which the source reads the markers. -/
inductive Direction where
  /-- descending: from the highest head down, as with particles and auxiliaries before the verb -/
  | descending
  /-- ascending: from the lowest head up, as with suffixes -/
  | ascending
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `direction`. -/
def direction (e : Datum) : Option Direction :=
  e.parse? "direction" [("descending", .descending), ("ascending", .ascending)]

set_option maxRecDepth 4000 in
/-- The examples of the book that order adverbs or functional heads. -/
inductive Example where
  | ch1_1a
  | ch1_1b
  | ch1_2a
  | ch1_2b
  | ch1_3a
  | ch1_3b
  | ch1_4a
  | ch1_4b
  | ch1_5a
  | ch1_5b
  | ch1_6a
  | ch1_6b
  | ch1_7a
  | ch1_7b
  | ch1_11a
  | ch1_11b
  | ch1_12a
  | ch1_12b
  | ch1_13a
  | ch1_13b
  | ch1_14a
  | ch1_14b
  | ch1_15a
  | ch1_15b
  | ch1_15c
  | ch1_15d
  | ch1_15e
  | ch1_15f
  | ch1_16a
  | ch1_16b
  | ch1_17a
  | ch1_17b
  | ch1_18a
  | ch1_18b
  | ch1_19a
  | ch1_19b
  | ch1_20a
  | ch1_20b
  | ch1_21a
  | ch1_21b
  | ch1_23a
  | ch1_23b
  | ch1_24a
  | ch1_24b
  | ch1_29a
  | ch1_29b
  | ch1_30a
  | ch1_30b
  | ch1_46a
  | ch1_46b
  | ch1_47a
  | ch1_47b
  | ch1_48a
  | ch1_48b
  | ch1_49a
  | ch1_49b
  | ch1_50a
  | ch1_50b
  | ch1_51a
  | ch1_51b
  | ch1_52a
  | ch1_52b
  | ch1_53a
  | ch1_53b
  | ch1_54a
  | ch1_54b
  | ch1_107a
  | ch1_107b
  | ch2_15a
  | ch2_16a
  | ch4_25a
  | ch4_25b
  | ch4_26a
  | ch4_26b
  | ch4_27a
  | ch4_27b
  | ch4_28a
  | ch4_28b
  | ch4_30a
  | ch4_30b
  | ch4_31a
  | ch4_31b
  | ch4_32a
  | ch4_32b
  | ch4_32c
  | ch4_32d
  | p90_usually_a
  | p90_usually_b
  | p90_again_a
  | p90_again_b
  | ch4_40a
  | ch4_40b
  | ch4_42a
  | ch4_42b
  | ch4_45
  | ch4_46a
  | ch4_46b
  | ch4_48a
  | ch4_48b
  | ch4_49a
  | ch4_49b
  | ch4_50a
  | ch4_50b
  | ch4_56a
  | ch4_56b
  | ch4_57a
  | ch4_57b
  | ch4_n56_ia
  | ch4_n56_ib
  | ch4_61a
  | ch4_61b
  | ch4_63a
  | ch4_63b
  | ch4_64a
  | ch4_64b
  | ch4_66a
  | ch4_66b
  | ch4_67a
  | ch4_67b
  | ch4_70a
  | ch4_70b
  | ch4_71a
  | ch4_71b
  | ch4_72a
  | ch4_72b
  | ch4_73a
  | ch4_73b
  | ch4_83a
  | ch4_83b
  | ch4_84a
  | ch4_84b
  | ch4_89a
  | ch3_71
  | ch3_72
  | ch3_73
  | ch3_74a
  | ch3_74b
  | ch3_75a
  | ch3_75b
  | ch3_75c
  | ch3_76
  | ch3_77
  | ch3_78a
  | ch3_78b
  | ch3_78c
  | ch3_79
  | ch3_82
  | ch3_83
  | ch3_85
  | ch3_86
  | ch3_87
  | ch3_88a
  | ch3_88b
  | ch3_89
  | ch3_90
  | ch3_91
  | ch3_92
  | ch3_93
  | ch3_94
  | ch4_2
  | ch4_3a
  | ch4_4a
  | ch4_4b
  | ch4_5a
  | ch4_39a
  | ch4_39b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ch1_1a, .ch1_1b, .ch1_2a, .ch1_2b, .ch1_3a, .ch1_3b, .ch1_4a, .ch1_4b, .ch1_5a, .ch1_5b,
    .ch1_6a, .ch1_6b, .ch1_7a, .ch1_7b, .ch1_11a, .ch1_11b, .ch1_12a, .ch1_12b, .ch1_13a,
    .ch1_13b, .ch1_14a, .ch1_14b, .ch1_15a, .ch1_15b, .ch1_15c, .ch1_15d, .ch1_15e, .ch1_15f,
    .ch1_16a, .ch1_16b, .ch1_17a, .ch1_17b, .ch1_18a, .ch1_18b, .ch1_19a, .ch1_19b, .ch1_20a,
    .ch1_20b, .ch1_21a, .ch1_21b, .ch1_23a, .ch1_23b, .ch1_24a, .ch1_24b, .ch1_29a, .ch1_29b,
    .ch1_30a, .ch1_30b, .ch1_46a, .ch1_46b, .ch1_47a, .ch1_47b, .ch1_48a, .ch1_48b, .ch1_49a,
    .ch1_49b, .ch1_50a, .ch1_50b, .ch1_51a, .ch1_51b, .ch1_52a, .ch1_52b, .ch1_53a, .ch1_53b,
    .ch1_54a, .ch1_54b, .ch1_107a, .ch1_107b, .ch2_15a, .ch2_16a, .ch4_25a, .ch4_25b, .ch4_26a,
    .ch4_26b, .ch4_27a, .ch4_27b, .ch4_28a, .ch4_28b, .ch4_30a, .ch4_30b, .ch4_31a, .ch4_31b,
    .ch4_32a, .ch4_32b, .ch4_32c, .ch4_32d, .p90_usually_a, .p90_usually_b, .p90_again_a,
    .p90_again_b, .ch4_40a, .ch4_40b, .ch4_42a, .ch4_42b, .ch4_45, .ch4_46a, .ch4_46b, .ch4_48a,
    .ch4_48b, .ch4_49a, .ch4_49b, .ch4_50a, .ch4_50b, .ch4_56a, .ch4_56b, .ch4_57a, .ch4_57b,
    .ch4_n56_ia, .ch4_n56_ib, .ch4_61a, .ch4_61b, .ch4_63a, .ch4_63b, .ch4_64a, .ch4_64b,
    .ch4_66a, .ch4_66b, .ch4_67a, .ch4_67b, .ch4_70a, .ch4_70b, .ch4_71a, .ch4_71b, .ch4_72a,
    .ch4_72b, .ch4_73a, .ch4_73b, .ch4_83a, .ch4_83b, .ch4_84a, .ch4_84b, .ch4_89a, .ch3_71,
    .ch3_72, .ch3_73, .ch3_74a, .ch3_74b, .ch3_75a, .ch3_75b, .ch3_75c, .ch3_76, .ch3_77,
    .ch3_78a, .ch3_78b, .ch3_78c, .ch3_79, .ch3_82, .ch3_83, .ch3_85, .ch3_86, .ch3_87, .ch3_88a,
    .ch3_88b, .ch3_89, .ch3_90, .ch3_91, .ch3_92, .ch3_93, .ch3_94, .ch4_2, .ch4_3a, .ch4_4a,
    .ch4_4b, .ch4_5a, .ch4_39a, .ch4_39b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ch1_1a => _root_.Cinque1999.Examples.ch1_1a
  | .ch1_1b => _root_.Cinque1999.Examples.ch1_1b
  | .ch1_2a => _root_.Cinque1999.Examples.ch1_2a
  | .ch1_2b => _root_.Cinque1999.Examples.ch1_2b
  | .ch1_3a => _root_.Cinque1999.Examples.ch1_3a
  | .ch1_3b => _root_.Cinque1999.Examples.ch1_3b
  | .ch1_4a => _root_.Cinque1999.Examples.ch1_4a
  | .ch1_4b => _root_.Cinque1999.Examples.ch1_4b
  | .ch1_5a => _root_.Cinque1999.Examples.ch1_5a
  | .ch1_5b => _root_.Cinque1999.Examples.ch1_5b
  | .ch1_6a => _root_.Cinque1999.Examples.ch1_6a
  | .ch1_6b => _root_.Cinque1999.Examples.ch1_6b
  | .ch1_7a => _root_.Cinque1999.Examples.ch1_7a
  | .ch1_7b => _root_.Cinque1999.Examples.ch1_7b
  | .ch1_11a => _root_.Cinque1999.Examples.ch1_11a
  | .ch1_11b => _root_.Cinque1999.Examples.ch1_11b
  | .ch1_12a => _root_.Cinque1999.Examples.ch1_12a
  | .ch1_12b => _root_.Cinque1999.Examples.ch1_12b
  | .ch1_13a => _root_.Cinque1999.Examples.ch1_13a
  | .ch1_13b => _root_.Cinque1999.Examples.ch1_13b
  | .ch1_14a => _root_.Cinque1999.Examples.ch1_14a
  | .ch1_14b => _root_.Cinque1999.Examples.ch1_14b
  | .ch1_15a => _root_.Cinque1999.Examples.ch1_15a
  | .ch1_15b => _root_.Cinque1999.Examples.ch1_15b
  | .ch1_15c => _root_.Cinque1999.Examples.ch1_15c
  | .ch1_15d => _root_.Cinque1999.Examples.ch1_15d
  | .ch1_15e => _root_.Cinque1999.Examples.ch1_15e
  | .ch1_15f => _root_.Cinque1999.Examples.ch1_15f
  | .ch1_16a => _root_.Cinque1999.Examples.ch1_16a
  | .ch1_16b => _root_.Cinque1999.Examples.ch1_16b
  | .ch1_17a => _root_.Cinque1999.Examples.ch1_17a
  | .ch1_17b => _root_.Cinque1999.Examples.ch1_17b
  | .ch1_18a => _root_.Cinque1999.Examples.ch1_18a
  | .ch1_18b => _root_.Cinque1999.Examples.ch1_18b
  | .ch1_19a => _root_.Cinque1999.Examples.ch1_19a
  | .ch1_19b => _root_.Cinque1999.Examples.ch1_19b
  | .ch1_20a => _root_.Cinque1999.Examples.ch1_20a
  | .ch1_20b => _root_.Cinque1999.Examples.ch1_20b
  | .ch1_21a => _root_.Cinque1999.Examples.ch1_21a
  | .ch1_21b => _root_.Cinque1999.Examples.ch1_21b
  | .ch1_23a => _root_.Cinque1999.Examples.ch1_23a
  | .ch1_23b => _root_.Cinque1999.Examples.ch1_23b
  | .ch1_24a => _root_.Cinque1999.Examples.ch1_24a
  | .ch1_24b => _root_.Cinque1999.Examples.ch1_24b
  | .ch1_29a => _root_.Cinque1999.Examples.ch1_29a
  | .ch1_29b => _root_.Cinque1999.Examples.ch1_29b
  | .ch1_30a => _root_.Cinque1999.Examples.ch1_30a
  | .ch1_30b => _root_.Cinque1999.Examples.ch1_30b
  | .ch1_46a => _root_.Cinque1999.Examples.ch1_46a
  | .ch1_46b => _root_.Cinque1999.Examples.ch1_46b
  | .ch1_47a => _root_.Cinque1999.Examples.ch1_47a
  | .ch1_47b => _root_.Cinque1999.Examples.ch1_47b
  | .ch1_48a => _root_.Cinque1999.Examples.ch1_48a
  | .ch1_48b => _root_.Cinque1999.Examples.ch1_48b
  | .ch1_49a => _root_.Cinque1999.Examples.ch1_49a
  | .ch1_49b => _root_.Cinque1999.Examples.ch1_49b
  | .ch1_50a => _root_.Cinque1999.Examples.ch1_50a
  | .ch1_50b => _root_.Cinque1999.Examples.ch1_50b
  | .ch1_51a => _root_.Cinque1999.Examples.ch1_51a
  | .ch1_51b => _root_.Cinque1999.Examples.ch1_51b
  | .ch1_52a => _root_.Cinque1999.Examples.ch1_52a
  | .ch1_52b => _root_.Cinque1999.Examples.ch1_52b
  | .ch1_53a => _root_.Cinque1999.Examples.ch1_53a
  | .ch1_53b => _root_.Cinque1999.Examples.ch1_53b
  | .ch1_54a => _root_.Cinque1999.Examples.ch1_54a
  | .ch1_54b => _root_.Cinque1999.Examples.ch1_54b
  | .ch1_107a => _root_.Cinque1999.Examples.ch1_107a
  | .ch1_107b => _root_.Cinque1999.Examples.ch1_107b
  | .ch2_15a => _root_.Cinque1999.Examples.ch2_15a
  | .ch2_16a => _root_.Cinque1999.Examples.ch2_16a
  | .ch4_25a => _root_.Cinque1999.Examples.ch4_25a
  | .ch4_25b => _root_.Cinque1999.Examples.ch4_25b
  | .ch4_26a => _root_.Cinque1999.Examples.ch4_26a
  | .ch4_26b => _root_.Cinque1999.Examples.ch4_26b
  | .ch4_27a => _root_.Cinque1999.Examples.ch4_27a
  | .ch4_27b => _root_.Cinque1999.Examples.ch4_27b
  | .ch4_28a => _root_.Cinque1999.Examples.ch4_28a
  | .ch4_28b => _root_.Cinque1999.Examples.ch4_28b
  | .ch4_30a => _root_.Cinque1999.Examples.ch4_30a
  | .ch4_30b => _root_.Cinque1999.Examples.ch4_30b
  | .ch4_31a => _root_.Cinque1999.Examples.ch4_31a
  | .ch4_31b => _root_.Cinque1999.Examples.ch4_31b
  | .ch4_32a => _root_.Cinque1999.Examples.ch4_32a
  | .ch4_32b => _root_.Cinque1999.Examples.ch4_32b
  | .ch4_32c => _root_.Cinque1999.Examples.ch4_32c
  | .ch4_32d => _root_.Cinque1999.Examples.ch4_32d
  | .p90_usually_a => _root_.Cinque1999.Examples.p90_usually_a
  | .p90_usually_b => _root_.Cinque1999.Examples.p90_usually_b
  | .p90_again_a => _root_.Cinque1999.Examples.p90_again_a
  | .p90_again_b => _root_.Cinque1999.Examples.p90_again_b
  | .ch4_40a => _root_.Cinque1999.Examples.ch4_40a
  | .ch4_40b => _root_.Cinque1999.Examples.ch4_40b
  | .ch4_42a => _root_.Cinque1999.Examples.ch4_42a
  | .ch4_42b => _root_.Cinque1999.Examples.ch4_42b
  | .ch4_45 => _root_.Cinque1999.Examples.ch4_45
  | .ch4_46a => _root_.Cinque1999.Examples.ch4_46a
  | .ch4_46b => _root_.Cinque1999.Examples.ch4_46b
  | .ch4_48a => _root_.Cinque1999.Examples.ch4_48a
  | .ch4_48b => _root_.Cinque1999.Examples.ch4_48b
  | .ch4_49a => _root_.Cinque1999.Examples.ch4_49a
  | .ch4_49b => _root_.Cinque1999.Examples.ch4_49b
  | .ch4_50a => _root_.Cinque1999.Examples.ch4_50a
  | .ch4_50b => _root_.Cinque1999.Examples.ch4_50b
  | .ch4_56a => _root_.Cinque1999.Examples.ch4_56a
  | .ch4_56b => _root_.Cinque1999.Examples.ch4_56b
  | .ch4_57a => _root_.Cinque1999.Examples.ch4_57a
  | .ch4_57b => _root_.Cinque1999.Examples.ch4_57b
  | .ch4_n56_ia => _root_.Cinque1999.Examples.ch4_n56_ia
  | .ch4_n56_ib => _root_.Cinque1999.Examples.ch4_n56_ib
  | .ch4_61a => _root_.Cinque1999.Examples.ch4_61a
  | .ch4_61b => _root_.Cinque1999.Examples.ch4_61b
  | .ch4_63a => _root_.Cinque1999.Examples.ch4_63a
  | .ch4_63b => _root_.Cinque1999.Examples.ch4_63b
  | .ch4_64a => _root_.Cinque1999.Examples.ch4_64a
  | .ch4_64b => _root_.Cinque1999.Examples.ch4_64b
  | .ch4_66a => _root_.Cinque1999.Examples.ch4_66a
  | .ch4_66b => _root_.Cinque1999.Examples.ch4_66b
  | .ch4_67a => _root_.Cinque1999.Examples.ch4_67a
  | .ch4_67b => _root_.Cinque1999.Examples.ch4_67b
  | .ch4_70a => _root_.Cinque1999.Examples.ch4_70a
  | .ch4_70b => _root_.Cinque1999.Examples.ch4_70b
  | .ch4_71a => _root_.Cinque1999.Examples.ch4_71a
  | .ch4_71b => _root_.Cinque1999.Examples.ch4_71b
  | .ch4_72a => _root_.Cinque1999.Examples.ch4_72a
  | .ch4_72b => _root_.Cinque1999.Examples.ch4_72b
  | .ch4_73a => _root_.Cinque1999.Examples.ch4_73a
  | .ch4_73b => _root_.Cinque1999.Examples.ch4_73b
  | .ch4_83a => _root_.Cinque1999.Examples.ch4_83a
  | .ch4_83b => _root_.Cinque1999.Examples.ch4_83b
  | .ch4_84a => _root_.Cinque1999.Examples.ch4_84a
  | .ch4_84b => _root_.Cinque1999.Examples.ch4_84b
  | .ch4_89a => _root_.Cinque1999.Examples.ch4_89a
  | .ch3_71 => _root_.Cinque1999.Examples.ch3_71
  | .ch3_72 => _root_.Cinque1999.Examples.ch3_72
  | .ch3_73 => _root_.Cinque1999.Examples.ch3_73
  | .ch3_74a => _root_.Cinque1999.Examples.ch3_74a
  | .ch3_74b => _root_.Cinque1999.Examples.ch3_74b
  | .ch3_75a => _root_.Cinque1999.Examples.ch3_75a
  | .ch3_75b => _root_.Cinque1999.Examples.ch3_75b
  | .ch3_75c => _root_.Cinque1999.Examples.ch3_75c
  | .ch3_76 => _root_.Cinque1999.Examples.ch3_76
  | .ch3_77 => _root_.Cinque1999.Examples.ch3_77
  | .ch3_78a => _root_.Cinque1999.Examples.ch3_78a
  | .ch3_78b => _root_.Cinque1999.Examples.ch3_78b
  | .ch3_78c => _root_.Cinque1999.Examples.ch3_78c
  | .ch3_79 => _root_.Cinque1999.Examples.ch3_79
  | .ch3_82 => _root_.Cinque1999.Examples.ch3_82
  | .ch3_83 => _root_.Cinque1999.Examples.ch3_83
  | .ch3_85 => _root_.Cinque1999.Examples.ch3_85
  | .ch3_86 => _root_.Cinque1999.Examples.ch3_86
  | .ch3_87 => _root_.Cinque1999.Examples.ch3_87
  | .ch3_88a => _root_.Cinque1999.Examples.ch3_88a
  | .ch3_88b => _root_.Cinque1999.Examples.ch3_88b
  | .ch3_89 => _root_.Cinque1999.Examples.ch3_89
  | .ch3_90 => _root_.Cinque1999.Examples.ch3_90
  | .ch3_91 => _root_.Cinque1999.Examples.ch3_91
  | .ch3_92 => _root_.Cinque1999.Examples.ch3_92
  | .ch3_93 => _root_.Cinque1999.Examples.ch3_93
  | .ch3_94 => _root_.Cinque1999.Examples.ch3_94
  | .ch4_2 => _root_.Cinque1999.Examples.ch4_2
  | .ch4_3a => _root_.Cinque1999.Examples.ch4_3a
  | .ch4_4a => _root_.Cinque1999.Examples.ch4_4a
  | .ch4_4b => _root_.Cinque1999.Examples.ch4_4b
  | .ch4_5a => _root_.Cinque1999.Examples.ch4_5a
  | .ch4_39a => _root_.Cinque1999.Examples.ch4_39a
  | .ch4_39b => _root_.Cinque1999.Examples.ch4_39b

set_option maxRecDepth 4000 in
theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Cinque1999.Examples.all := rfl

/-- The values the example records under `adverb`. -/
def Example.adverbs : Example → List AdverbClass
  | .ch1_1a => [.usually, .negation]
  | .ch1_1b => [.negation, .usually]
  | .ch1_2a => [.usually, .negation]
  | .ch1_2b => [.negation, .usually]
  | .ch1_3a => [.negation, .already]
  | .ch1_3b => [.already, .negation]
  | .ch1_4a => [.negation, .already]
  | .ch1_4b => [.already, .negation]
  | .ch1_5a => [.already, .noLonger]
  | .ch1_5b => [.noLonger, .already]
  | .ch1_6a => [.already, .noLonger]
  | .ch1_6b => [.noLonger, .already]
  | .ch1_7a => [.negation, .noLonger]
  | .ch1_7b => [.noLonger, .negation]
  | .ch1_11a => [.noLonger, .always]
  | .ch1_11b => [.always, .noLonger]
  | .ch1_12a => [.already, .always]
  | .ch1_12b => [.always, .already]
  | .ch1_13a => [.negation, .always]
  | .ch1_13b => [.always, .negation]
  | .ch1_14a => [.usually, .always]
  | .ch1_14b => [.always, .usually]
  | .ch1_15a => [.negation, .noLonger, .always]
  | .ch1_15b => [.negation, .always, .noLonger]
  | .ch1_15c => [.always, .negation, .noLonger]
  | .ch1_15d => [.always, .noLonger, .negation]
  | .ch1_15e => [.noLonger, .negation, .always]
  | .ch1_15f => [.noLonger, .always, .negation]
  | .ch1_16a => [.noLonger, .always]
  | .ch1_16b => [.always, .noLonger]
  | .ch1_17a => [.already, .always]
  | .ch1_17b => [.always, .already]
  | .ch1_18a => [.negation, .always]
  | .ch1_18b => [.always, .negation]
  | .ch1_19a => [.usually, .always]
  | .ch1_19b => [.always, .usually]
  | .ch1_20a => [.always, .completelyHigh]
  | .ch1_20b => [.completelyHigh, .always]
  | .ch1_21a => [.always, .completelyHigh]
  | .ch1_21b => [.completelyHigh, .always]
  | .ch1_23a => [.already, .everything, .well]
  | .ch1_23b => [.already, .well, .everything]
  | .ch1_24a => [.everything, .well]
  | .ch1_24b => [.well, .everything]
  | .ch1_29a => [.completelyHigh, .everything, .well]
  | .ch1_29b => [.everything, .completelyHigh, .well]
  | .ch1_30a => [.completelyHigh, .everything]
  | .ch1_30b => [.everything, .completelyHigh]
  | .ch1_46a => [.perhaps, .wisely]
  | .ch1_46b => [.wisely, .perhaps]
  | .ch1_47a => [.probably, .perhaps]
  | .ch1_47b => [.perhaps, .probably]
  | .ch1_48a => [.fortunately, .probably]
  | .ch1_48b => [.probably, .fortunately]
  | .ch1_49a => [.fortunately, .probably]
  | .ch1_49b => [.probably, .fortunately]
  | .ch1_50a => [.fortunately, .probably]
  | .ch1_50b => [.probably, .fortunately]
  | .ch1_51a => [.fortunately, .probably]
  | .ch1_51b => [.probably, .fortunately]
  | .ch1_52a => [.frankly, .fortunately]
  | .ch1_52b => [.fortunately, .frankly]
  | .ch1_53a => [.now, .wisely]
  | .ch1_53b => [.wisely, .now]
  | .ch1_54a => [.now, .perhaps]
  | .ch1_54b => [.perhaps, .now]
  | .ch1_107a => [.oftenHigh, .intentionally]
  | .ch1_107b => [.intentionally, .oftenHigh]
  | .ch2_15a => [.frankly, .fortunately, .evidently]
  | .ch2_16a => [.evidently, .probably, .thenPast]
  | .ch4_25a => [.probably, .thenPast]
  | .ch4_25b => [.thenPast, .probably]
  | .ch4_26a => [.thenPast, .perhaps]
  | .ch4_26b => [.perhaps, .thenPast]
  | .ch4_27a => [.probably, .thenFuture]
  | .ch4_27b => [.thenFuture, .probably]
  | .ch4_28a => [.thenFuture, .perhaps]
  | .ch4_28b => [.perhaps, .thenFuture]
  | .ch4_30a => [.perhaps, .necessarily]
  | .ch4_30b => [.necessarily, .perhaps]
  | .ch4_31a => [.perhaps, .necessarily]
  | .ch4_31b => [.necessarily, .perhaps]
  | .ch4_32a => [.thenFuture, .necessarily]
  | .ch4_32b => [.necessarily, .thenFuture]
  | .ch4_32c => [.thenPast, .necessarily]
  | .ch4_32d => [.necessarily, .thenPast]
  | .p90_usually_a => [.usually, .intentionally]
  | .p90_usually_b => [.intentionally, .usually]
  | .p90_again_a => [.againHigh, .intentionally]
  | .p90_again_b => [.intentionally, .againHigh]
  | .ch4_40a => [.usually, .oftenHigh]
  | .ch4_40b => [.oftenHigh, .usually]
  | .ch4_42a => [.oftenHigh, .already]
  | .ch4_42b => [.already, .oftenLow]
  | .ch4_45 => [.againHigh, .oftenHigh, .againLow, .oftenLow]
  | .ch4_46a => [.oftenHigh, .againHigh]
  | .ch4_46b => [.oftenHigh, .oftenLow, .againLow]
  | .ch4_48a => [.againHigh, .quicklyHigh]
  | .ch4_48b => [.quicklyHigh, .againHigh]
  | .ch4_49a => [.oftenHigh, .quicklyHigh]
  | .ch4_49b => [.quicklyHigh, .oftenHigh]
  | .ch4_50a => [.quicklyHigh, .already]
  | .ch4_50b => [.already, .quicklyHigh]
  | .ch4_56a => [.noLonger, .still]
  | .ch4_56b => [.still, .noLonger]
  | .ch4_57a => [.still, .always]
  | .ch4_57b => [.always, .still]
  | .ch4_n56_ia => [.always, .just]
  | .ch4_n56_ib => [.just, .always]
  | .ch4_61a => [.always, .soon]
  | .ch4_61b => [.soon, .always]
  | .ch4_63a => [.just, .soon]
  | .ch4_63b => [.soon, .just]
  | .ch4_64a => [.just, .soon]
  | .ch4_64b => [.soon, .just]
  | .ch4_66a => [.just, .briefly]
  | .ch4_66b => [.briefly, .just]
  | .ch4_67a => [.always, .briefly]
  | .ch4_67b => [.briefly, .always]
  | .ch4_70a => [.just, .completelyHigh]
  | .ch4_70b => [.completelyHigh, .just]
  | .ch4_71a => [.soon, .completelyHigh]
  | .ch4_71b => [.completelyHigh, .soon]
  | .ch4_72a => [.briefly, .completelyHigh]
  | .ch4_72b => [.completelyHigh, .briefly]
  | .ch4_73a => [.almost, .completelyHigh]
  | .ch4_73b => [.completelyHigh, .almost]
  | .ch4_83a => [.well, .quicklyLow]
  | .ch4_83b => [.quicklyLow, .well]
  | .ch4_84a => [.everything, .quicklyLow, .completelyLow]
  | .ch4_84b => [.everything, .completelyLow, .quicklyLow]
  | .ch4_89a => [.already, .againLow, .oftenLow, .completelyLow]
  | .ch3_71 => []
  | .ch3_72 => []
  | .ch3_73 => []
  | .ch3_74a => []
  | .ch3_74b => []
  | .ch3_75a => []
  | .ch3_75b => []
  | .ch3_75c => []
  | .ch3_76 => []
  | .ch3_77 => []
  | .ch3_78a => []
  | .ch3_78b => []
  | .ch3_78c => []
  | .ch3_79 => []
  | .ch3_82 => []
  | .ch3_83 => []
  | .ch3_85 => []
  | .ch3_86 => []
  | .ch3_87 => []
  | .ch3_88a => []
  | .ch3_88b => []
  | .ch3_89 => []
  | .ch3_90 => []
  | .ch3_91 => []
  | .ch3_92 => []
  | .ch3_93 => []
  | .ch3_94 => []
  | .ch4_2 => []
  | .ch4_3a => []
  | .ch4_4a => []
  | .ch4_4b => []
  | .ch4_5a => []
  | .ch4_39a => []
  | .ch4_39b => []

theorem Example.adverbs_datum :
    ∀ x : Example, _root_.Cinque1999.Examples.adverbs x.datum = x.adverbs := by
  decide +kernel

/-- The values the example records under `marker`. -/
def Example.markers : Example → List Marker
  | .ch1_1a => []
  | .ch1_1b => []
  | .ch1_2a => []
  | .ch1_2b => []
  | .ch1_3a => []
  | .ch1_3b => []
  | .ch1_4a => []
  | .ch1_4b => []
  | .ch1_5a => []
  | .ch1_5b => []
  | .ch1_6a => []
  | .ch1_6b => []
  | .ch1_7a => []
  | .ch1_7b => []
  | .ch1_11a => []
  | .ch1_11b => []
  | .ch1_12a => []
  | .ch1_12b => []
  | .ch1_13a => []
  | .ch1_13b => []
  | .ch1_14a => []
  | .ch1_14b => []
  | .ch1_15a => []
  | .ch1_15b => []
  | .ch1_15c => []
  | .ch1_15d => []
  | .ch1_15e => []
  | .ch1_15f => []
  | .ch1_16a => []
  | .ch1_16b => []
  | .ch1_17a => []
  | .ch1_17b => []
  | .ch1_18a => []
  | .ch1_18b => []
  | .ch1_19a => []
  | .ch1_19b => []
  | .ch1_20a => []
  | .ch1_20b => []
  | .ch1_21a => []
  | .ch1_21b => []
  | .ch1_23a => []
  | .ch1_23b => []
  | .ch1_24a => []
  | .ch1_24b => []
  | .ch1_29a => []
  | .ch1_29b => []
  | .ch1_30a => []
  | .ch1_30b => []
  | .ch1_46a => []
  | .ch1_46b => []
  | .ch1_47a => []
  | .ch1_47b => []
  | .ch1_48a => []
  | .ch1_48b => []
  | .ch1_49a => []
  | .ch1_49b => []
  | .ch1_50a => []
  | .ch1_50b => []
  | .ch1_51a => []
  | .ch1_51b => []
  | .ch1_52a => []
  | .ch1_52b => []
  | .ch1_53a => []
  | .ch1_53b => []
  | .ch1_54a => []
  | .ch1_54b => []
  | .ch1_107a => []
  | .ch1_107b => []
  | .ch2_15a => []
  | .ch2_16a => []
  | .ch4_25a => []
  | .ch4_25b => []
  | .ch4_26a => []
  | .ch4_26b => []
  | .ch4_27a => []
  | .ch4_27b => []
  | .ch4_28a => []
  | .ch4_28b => []
  | .ch4_30a => []
  | .ch4_30b => []
  | .ch4_31a => []
  | .ch4_31b => []
  | .ch4_32a => []
  | .ch4_32b => []
  | .ch4_32c => []
  | .ch4_32d => []
  | .p90_usually_a => []
  | .p90_usually_b => []
  | .p90_again_a => []
  | .p90_again_b => []
  | .ch4_40a => []
  | .ch4_40b => []
  | .ch4_42a => []
  | .ch4_42b => []
  | .ch4_45 => []
  | .ch4_46a => []
  | .ch4_46b => []
  | .ch4_48a => []
  | .ch4_48b => []
  | .ch4_49a => []
  | .ch4_49b => []
  | .ch4_50a => []
  | .ch4_50b => []
  | .ch4_56a => []
  | .ch4_56b => []
  | .ch4_57a => []
  | .ch4_57b => []
  | .ch4_n56_ia => []
  | .ch4_n56_ib => []
  | .ch4_61a => []
  | .ch4_61b => []
  | .ch4_63a => []
  | .ch4_63b => []
  | .ch4_64a => []
  | .ch4_64b => []
  | .ch4_66a => []
  | .ch4_66b => []
  | .ch4_67a => []
  | .ch4_67b => []
  | .ch4_70a => []
  | .ch4_70b => []
  | .ch4_71a => []
  | .ch4_71b => []
  | .ch4_72a => []
  | .ch4_72b => []
  | .ch4_73a => []
  | .ch4_73b => []
  | .ch4_83a => []
  | .ch4_83b => []
  | .ch4_84a => []
  | .ch4_84b => []
  | .ch4_89a => []
  | .ch3_71 => [.evaluative, .speechAct]
  | .ch3_72 => [.past, .evidential, .evaluative]
  | .ch3_73 => [.anterior, .past, .epistemic, .evidential]
  | .ch3_74a => [.epistemic, .evidential]
  | .ch3_74b => [.epistemic, .evidential]
  | .ch3_75a => [.epistemic, .past]
  | .ch3_75b => [.past, .epistemic]
  | .ch3_75c => [.past, .epistemic]
  | .ch3_76 => [.past, .future]
  | .ch3_77 => [.past, .future]
  | .ch3_78a => [.future, .past]
  | .ch3_78b => [.future, .past]
  | .ch3_78c => [.future, .past]
  | .ch3_79 => [.future, .past]
  | .ch3_82 => [.past, .future, .irrealis]
  | .ch3_83 => [.future, .irrealis]
  | .ch3_85 => [.perfect, .habitual]
  | .ch3_86 => [.habitual, .perfect]
  | .ch3_87 => [.future, .habitual, .perfect]
  | .ch3_88a => [.anterior, .perfect]
  | .ch3_88b => [.anterior, .perfect]
  | .ch3_89 => [.anterior, .perfect]
  | .ch3_90 => [.past, .future, .anterior, .retrospective, .progressive]
  | .ch3_91 => [.retrospective, .progressive]
  | .ch3_92 => [.future, .progressive, .prospective]
  | .ch3_93 => [.progressive, .prospective, .passive]
  | .ch3_94 => [.progressive, .prospective]
  | .ch4_2 => [.future, .possibility]
  | .ch4_3a => [.future, .possibility]
  | .ch4_4a => [.necessity, .possibility]
  | .ch4_4b => [.possibility, .necessity]
  | .ch4_5a => [.possibility, .volition]
  | .ch4_39a => [.frequentative, .habitual]
  | .ch4_39b => [.habitual, .frequentative]

theorem Example.markers_datum :
    ∀ x : Example, _root_.Cinque1999.Examples.markers x.datum = x.markers := by
  decide +kernel

/-- The value the example records under `direction`. -/
def Example.direction : Example → Option Direction
  | .ch1_1a => none
  | .ch1_1b => none
  | .ch1_2a => none
  | .ch1_2b => none
  | .ch1_3a => none
  | .ch1_3b => none
  | .ch1_4a => none
  | .ch1_4b => none
  | .ch1_5a => none
  | .ch1_5b => none
  | .ch1_6a => none
  | .ch1_6b => none
  | .ch1_7a => none
  | .ch1_7b => none
  | .ch1_11a => none
  | .ch1_11b => none
  | .ch1_12a => none
  | .ch1_12b => none
  | .ch1_13a => none
  | .ch1_13b => none
  | .ch1_14a => none
  | .ch1_14b => none
  | .ch1_15a => none
  | .ch1_15b => none
  | .ch1_15c => none
  | .ch1_15d => none
  | .ch1_15e => none
  | .ch1_15f => none
  | .ch1_16a => none
  | .ch1_16b => none
  | .ch1_17a => none
  | .ch1_17b => none
  | .ch1_18a => none
  | .ch1_18b => none
  | .ch1_19a => none
  | .ch1_19b => none
  | .ch1_20a => none
  | .ch1_20b => none
  | .ch1_21a => none
  | .ch1_21b => none
  | .ch1_23a => none
  | .ch1_23b => none
  | .ch1_24a => none
  | .ch1_24b => none
  | .ch1_29a => none
  | .ch1_29b => none
  | .ch1_30a => none
  | .ch1_30b => none
  | .ch1_46a => none
  | .ch1_46b => none
  | .ch1_47a => none
  | .ch1_47b => none
  | .ch1_48a => none
  | .ch1_48b => none
  | .ch1_49a => none
  | .ch1_49b => none
  | .ch1_50a => none
  | .ch1_50b => none
  | .ch1_51a => none
  | .ch1_51b => none
  | .ch1_52a => none
  | .ch1_52b => none
  | .ch1_53a => none
  | .ch1_53b => none
  | .ch1_54a => none
  | .ch1_54b => none
  | .ch1_107a => none
  | .ch1_107b => none
  | .ch2_15a => none
  | .ch2_16a => none
  | .ch4_25a => none
  | .ch4_25b => none
  | .ch4_26a => none
  | .ch4_26b => none
  | .ch4_27a => none
  | .ch4_27b => none
  | .ch4_28a => none
  | .ch4_28b => none
  | .ch4_30a => none
  | .ch4_30b => none
  | .ch4_31a => none
  | .ch4_31b => none
  | .ch4_32a => none
  | .ch4_32b => none
  | .ch4_32c => none
  | .ch4_32d => none
  | .p90_usually_a => none
  | .p90_usually_b => none
  | .p90_again_a => none
  | .p90_again_b => none
  | .ch4_40a => none
  | .ch4_40b => none
  | .ch4_42a => none
  | .ch4_42b => none
  | .ch4_45 => none
  | .ch4_46a => none
  | .ch4_46b => none
  | .ch4_48a => none
  | .ch4_48b => none
  | .ch4_49a => none
  | .ch4_49b => none
  | .ch4_50a => none
  | .ch4_50b => none
  | .ch4_56a => none
  | .ch4_56b => none
  | .ch4_57a => none
  | .ch4_57b => none
  | .ch4_n56_ia => none
  | .ch4_n56_ib => none
  | .ch4_61a => none
  | .ch4_61b => none
  | .ch4_63a => none
  | .ch4_63b => none
  | .ch4_64a => none
  | .ch4_64b => none
  | .ch4_66a => none
  | .ch4_66b => none
  | .ch4_67a => none
  | .ch4_67b => none
  | .ch4_70a => none
  | .ch4_70b => none
  | .ch4_71a => none
  | .ch4_71b => none
  | .ch4_72a => none
  | .ch4_72b => none
  | .ch4_73a => none
  | .ch4_73b => none
  | .ch4_83a => none
  | .ch4_83b => none
  | .ch4_84a => none
  | .ch4_84b => none
  | .ch4_89a => none
  | .ch3_71 => some .ascending
  | .ch3_72 => some .ascending
  | .ch3_73 => some .ascending
  | .ch3_74a => some .ascending
  | .ch3_74b => some .ascending
  | .ch3_75a => some .descending
  | .ch3_75b => some .ascending
  | .ch3_75c => some .ascending
  | .ch3_76 => some .descending
  | .ch3_77 => some .descending
  | .ch3_78a => some .ascending
  | .ch3_78b => some .ascending
  | .ch3_78c => some .ascending
  | .ch3_79 => some .ascending
  | .ch3_82 => some .descending
  | .ch3_83 => some .descending
  | .ch3_85 => some .ascending
  | .ch3_86 => some .descending
  | .ch3_87 => some .descending
  | .ch3_88a => some .descending
  | .ch3_88b => some .descending
  | .ch3_89 => some .descending
  | .ch3_90 => some .descending
  | .ch3_91 => some .descending
  | .ch3_92 => some .descending
  | .ch3_93 => some .descending
  | .ch3_94 => some .descending
  | .ch4_2 => some .descending
  | .ch4_3a => some .descending
  | .ch4_4a => some .descending
  | .ch4_4b => some .descending
  | .ch4_5a => some .descending
  | .ch4_39a => some .ascending
  | .ch4_39b => some .descending

theorem Example.direction_datum :
    ∀ x : Example, _root_.Cinque1999.Examples.direction x.datum = x.direction := by
  decide +kernel

end Cinque1999.Examples
