module

public import Linglib.Syntax.Category.Verb.Basic
public import Linglib.Syntax.Category.Complementizer.Basic

/-!
# Buryat complementizers and clause-embedding verbs

The embedded clauses of Barguzin Buryat (Mongolic) have three surface shapes (Bondarenko 2022 §4.3.1
ex. 30–32), and matrix verbs select among them. The shapes are bare `[… V-TENSE gɘ-žɘ]`, nominalized
`[… V-PART-CASE]`, and nominalized with the say-root `[… V-TENSE g-ɘːš-CASE]`.

## Main definitions

- `Buryat.ge`, `Buryat.aasha`, `Buryat.zha` — the say-root *gɘ*, the
  agentive participle *-Aːša*, and the imperfective converb *-žA*
  ([skribnik-2003]), as root `Complementizer` entries; the closed
  inventory is `Buryat.complementizers`
- `Buryat.hanaxa`, `Buryat.medexe`, `Buryat.xelexe`, `Buryat.duulaxa` —
  clause-embedding verbs; all four alternate between the finite-CP and
  nominalized frames (ex. 35–36, 50–51). *hanaxa*'s frame-conditioned
  think~remember readings ride on `Clause.Embedding.Reading` rows keyed to
  `Buryat.nominalizedFrame`

## Implementation notes

Bondarenko's head assignment (*gɘ* expones Cont, the suffixes are Comp allomorphs) is paper-specific
and lives in `Studies/Bondarenko2022.lean`; rival carvings of Mongolic say-complementizers:
[knyazev-2016], [matic-pakendorf-2013]. Bare `§`-references are to [bondarenko-2022], bare
`ex.`/`fn.` references to [bondarenko-2020]. Identifiers are ASCII romanizations (ɘ → e, ː →
doubling, ž → zh, š → sh); `form` fields carry the faithful transliterations, with capitals marking
vowel-harmony archiphonemes.

## References

* [bondarenko-2019]
* [bondarenko-2020]
* [bondarenko-2022]
-/

@[expose] public section

namespace Buryat

/-- *gɘ* is a grammaticalized root of *gɘxɘ* 'say', which entails no speech act under 'hear' or
'see' (fn. 21). It is a bound root and never surfaces without a suffix (*gɘ-žɘ*, *g-ɘːšɘ*). -/
def ge : Complementizer where
  morphs := [.root "gɘ"]

/-- *-Aːša* is a past-oriented participle ([bondarenko-2020] ex. 36; [skribnik-2003]) that appears
next to nominal projections. The complement it types is nominalized in Noonan's sense, with case
marking and a genitive subject. -/
def aasha : Complementizer where
  morphs := [.suff "Aːša"]
  coding := {.nominalized}
  verbForm := some .participle
  licenser := some .nominal

/-- *-žA* is an imperfective converb ([skribnik-2003]) that appears next to verbs, in analytical
verb forms and in sentential adjuncts (ex. 30). -/
def zha : Complementizer where
  morphs := [.suff "žA"]
  coding := {.indicative}
  verbForm := some .converb
  licenser := some .verbal

/-- The inventory of clause-typing morphemes, which is closed (§4.3.1 ex. 30–32). -/
def complementizers : List Complementizer := [ge, aasha, zha]

/-! ### Clause-embedding verbs -/

/-- The nominalized complement frame of the ex. 35–36 alternation:
[noonan-2007]-nominalized coding with an overt genitive embedded subject
(§4.3.1). Richer than the bare `ArgumentFrame.gerund` cell: it records the
embedded-subject case. -/
def nominalizedFrame : ArgumentFrame :=
  { complements := [.clausal { coding := {.nominalized}, subject := {.overt .gen} }] }

/-- *hanaxa* 'think', translated 'remember' with a nominalized complement (§4.4.3): one verb,
whose nominalized complement carries a presupposition that the event it describes started
before the thinking ([bondarenko-2020] (2), (21)). It quantifies over doxastic alternatives
on every frame: a bare CP gives the content of the thought and a nominalized clause what the
thought is about. The nominalized frame is factive: the head θTh that introduces its
argument, not the verb, contributes the presupposition. Its class `.full` is our mapping of
[bondarenko-2020]'s projection data: the inference survives a question (14) and negation (15),
and a speaker ignorant of it cannot use the sentence (3). -/
def hanaxa : Verb where
  morphs := [.root "hanaxa"]
  valency := .ofFrames [ArgumentFrame.finiteClause, nominalizedFrame]
  attitude := some (.doxastic .doxastic)
  readings := [{ frame := nominalizedFrame, factivity := some .full }]

/-- *mɘdɘxɘ* 'know' is factive in both frames (ex. 36) and embeds polar questions (ex. 3). -/
def medexe : Verb where
  morphs := [.root "mɘdɘxɘ"]
  valency := .ofFrames [ArgumentFrame.finiteClause, ArgumentFrame.gerund, ArgumentFrame.question]
  attitude := some (.doxastic .epistemic)
  factivity := some .semi

/-- *xɘlɘxɘ* 'say' is non-factive with bare CPs, and entails existence with nominalized complements
(ex. 51), with variation among speakers (fn. 30). -/
def xelexe : Verb where
  morphs := [.root "xɘlɘxɘ"]
  valency := .ofFrames [ArgumentFrame.finiteClause, ArgumentFrame.gerund]
  speechActVerb := true

/-- *duːlaxa* 'hear' is non-factive with bare CPs, and entails existence with nominalized
complements (ex. 50). -/
def duulaxa : Verb where
  morphs := [.root "duːlaxa"]
  valency := .ofFrames [ArgumentFrame.finiteClause, ArgumentFrame.gerund]

end Buryat
