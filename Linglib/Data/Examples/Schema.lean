/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Nat.Notation
public import Linglib.Data.Examples.Judgment
public import Linglib.Data.Glottocode

/-!
# Data from examples

An **example** is what a paper prints under a number. A **datum** is one piece of data the paper
reports with it, in the sense of Tonhauser and Matthewson: an expression, which is the example or
one alternant of it, the context it is judged in, and the judgment, less the information about the
speakers, which papers seldom give. A datum is a row of the Examples component of the
Cross-Linguistic Data Formats of Forkel et al., in version 1.3, and the sentence-level counterpart
of `Data/Wordlist/`.

## Main definitions

* `Datum`: a piece of data about an example, with its responses (`judgment`, `alsoJudged`,
  `verdict`, `contrasts`, `readings`) and the paper's own columns (`paperFeatures`).
* `SourceRef`: a reference to a paper, a bibkey with a locator.
* `GlossedWord`, `GlossedMorpheme`: a word of the gloss line with its morphemes and their glosses,
  as `pyigt` models them.
* `Datum.Span`: a run of the glossed words, with the lexeme it is a form of.

## Implementation notes

* Per-paper data lives in `Linglib/Data/Examples/{AuthorYear}.json` and is compiled by
  `scripts/gen_examples.py` into `Linglib/Data/Examples/{AuthorYear}.lean`, declaring
  `namespace {AuthorYear}.Examples`. The JSON keys are the field names, and `id` uses only the
  characters of a CLDF identifier. `scripts/export_examples_cldf.py` writes the data as a CLDF
  dataset, which CI validates.
* Five JSON keys are the source's record and not fields, since no theorem reads them and a
  statement that compares two rows compares every field: `translation` (`Translated_Text`, empty
  for an English example), `discourseSegments` (the utterances of a discourse), `reportedIn` (the
  paper whose data file holds the row, when it only reports an example from `source`), `comment`,
  and `verified` (how the row was last checked against its source). The generator validates them
  and the CLDF export carries them.
* `language` is a Glottocode, which the generator checks against `Linglib/Data/languages.csv`, the
  language table of the data drawn from Glottolog; it is empty for a constructed string that
  belongs to no language, such as a pattern of a formal language.
* The gloss line is stored once. The JSON key `glossedTokens` pairs each analysed word with its
  gloss, so the word-by-word alignment of Rule 1 of the Leipzig Glossing Rules holds by
  construction, and the generator segments each pair into a `GlossedWord`. The line as strings is
  read off these, as `Datum.surfaceTokens` and `Datum.glossLine`. CLDF's `LGR_Conformance` column
  is not a field: whether a gloss also aligns morpheme by morpheme (Rule 2) is a property of the
  glossed words, which the export computes.
* Translations are into English, so a row does not record a language of translation, and the
  export writes English in CLDF's `Meta_Language_ID`.
* A discourse is one datum: `primaryText` joins its utterances with single spaces, and the judgment
  is of the last utterance in the context of the others.
* `paperFeatures` are the paper's own columns: what the paper states about the datum, such as the
  cell of its design or the class it assigns. The results a paper prints for an experiment
  belong in `Data/Statistics/`, and an analysis the formaliser derives belongs in the study. A key
  repeats when the expression bears the property twice (two indefinite series in one clause), so the
  list is not a map: `feature?` reads the first value, `features` every value.
* The file imports no tactic library: every module with example data imports it, and names such a
  library brings into scope (mathlib's root `Tree`) would reach every study that reads rows.
* The lookups and fits on rows are in `Data/Examples/Readers.lean`, which only the studies that read
  rows import, so a new reader rebuilds those studies and not every module of example
  data.

## TODO

* 103 rows in 25 papers with `discourseSegments` do not have their concatenation as `primaryText`.
  Most of those of `BadeEtAl2022`, `DenicEtAl2021` and `SableMeyerMascarenhas2022` are inferences
  from premises to a conclusion, the shape of an `InferenceJudgment` of
  `Data/Examples/Inference.lean`.

## References

* [forkel-etal-2018]
* [forkel-etal-2024]
* [tonhauser-matthewson-2016]
* [comrie-haspelmath-bickel-2008]
-/

@[expose] public section

/-- A **source reference** names a paper and a place in it, such as an example number. It keeps
apart the two parts of what CLDF writes as `bibkey[locator]`. -/
structure SourceRef where
  /-- The key of the paper's entry in `references.bib`. -/
  bibkey : String
  /-- The locator in the paper: its example number, table or page. -/
  paperLabel : String
  deriving DecidableEq, Repr

/-- The **method** of a datum says how the example and its judgment were obtained, whether by
elicitation, from a corpus, in an experiment, or from a grammar or dictionary that does not say. -/
inductive Datum.Method where
  /-- Elicited from, or judged by, native-speaker consultants. -/
  | elicitation
  /-- Attested in a text, a corpus or on the web. -/
  | corpus
  /-- A stimulus whose judgment an experiment measured. -/
  | experiment
  /-- Cited from a grammar or dictionary that does not say how it was obtained. -/
  | description
  deriving DecidableEq, Repr

/-- A **glossed morpheme** is a morpheme of a word together with its gloss, as in `pyigt`'s
`GlossedMorpheme`. -/
structure GlossedMorpheme where
  /-- The form of the morpheme, without the punctuation written around it. -/
  morpheme : List Char
  /-- The gloss of the morpheme. -/
  gloss : List Char
  /-- The separator before the morpheme, as the source prints it: in the Leipzig rules `-` for
  an affix, `=` for a clitic and `~` for a reduplicant; `none` for the first morpheme of the
  word. A source with its own notation may use these differently, as a grammar that writes `=`
  between the parts of a compound, and its study reads them by that notation. -/
  sep : Option Char := none
  deriving DecidableEq, Repr

/-- A **glossed word** is a word of the gloss line with its gloss, both as the source prints them,
as in `pyigt`'s `GlossedWord`. It also has the pairs of a morpheme and its gloss when the word and
its gloss are segmented alike, by the same separators in the same order (Rule 2). -/
structure GlossedWord where
  /-- The word, as printed. -/
  word : List Char
  /-- Its gloss, as printed. -/
  gloss : List Char
  /-- Its morphemes with their glosses; empty when the word and the gloss are segmented
  differently. -/
  glossedMorphemes : List GlossedMorpheme := []
  deriving DecidableEq, Repr

/-- A **span** of an example is a run of its glossed words under a label the data file declares,
with the lexeme it is a form of where the row names one. A span of length zero is an element the
source's analysis posits without a word, before the word at its start. -/
structure Datum.Span where
  /-- The position of the span's first word in the gloss line, counted from zero. -/
  start : ℕ
  /-- The number of words the span covers. -/
  length : ℕ := 1
  /-- The label of the span, as the data file names it. -/
  label : String
  /-- The lexeme the span is a form of, as the data file names it. -/
  lexeme : Option String := none
  deriving DecidableEq, Repr

/-- A **datum** is a piece of data a paper reports with one of its examples, in the sense of
[tonhauser-matthewson-2016]. It has an expression of a language with its gloss, the context it is
judged in, the judgment, the forms and readings the paper judges with it, and the paper's own
classifications of it. -/
structure Datum where
  /-- The `ID` column holds a stable identifier keyed to the paper, `{authoryear}_{label}`. -/
  id : String
  /-- The paper that introduced the example. -/
  source : SourceRef
  /-- How the example and its judgment were obtained; `none` where that is not yet classified. -/
  method : Option Datum.Method := none
  /-- The `Language_ID` column holds the Glottocode of the language of the expression; empty for
  a constructed string of no language. -/
  language : Glottocode
  /-- The `Primary_Text` column holds the expression without judgment marks. -/
  primaryText : String
  /-- The `Analyzed_Word` and `Gloss` columns, each word with its gloss and its morphemes, the
  gloss empty for a word the source segments without glossing it; empty when the source gives no
  word line. -/
  glossedWords : List GlossedWord := []
  /-- The scenario the source gives for the judgment; empty when it gives none. -/
  context : String := ""
  /-- The judgment the source reports for the expression in the context. -/
  judgment : Judgment
  /-- The further marks of a split mark such as `??/*`, in printed order. -/
  alsoJudged : List Judgment := []
  /-- The truth-value judgment the source reports, where the task is truth in the context rather
  than the acceptability that `judgment` records; `none` where the source reports none. -/
  verdict : Option Bool := none
  /-- The other forms the source judges in the same frame, each a whole sentence, with their
  judgments. -/
  contrasts : List (String × Judgment) := []
  /-- The readings the source distinguishes for the expression, each with its judgment. -/
  readings : List (String × Judgment) := []
  /-- The spans of the gloss line the row marks, each with its label and its lexeme. -/
  spans : List Datum.Span := []
  /-- The paper's own columns, as key-value pairs. -/
  paperFeatures : List (String × String) := []
  deriving DecidableEq, Repr
