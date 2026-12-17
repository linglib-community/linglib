module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `AdamsonZompi2025` — typed example data

Auto-generated from `Linglib/Data/Examples/AdamsonZompi2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace AdamsonZompi2025.Examples`.
-/

@[expose] public section

namespace AdamsonZompi2025.Examples

def ex_2a : Datum :=
  { id := "adamsonzompi2025_2a"
    source := ⟨"adamson-zompi-2025", "(2a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Te la hanno affidata."
    glossedTokens := [("Te", "2SG.DAT"), ("la", "3SG.F.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG")]
    glossedWords := [⟨['T', 'e'], ['2', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['T', 'e'], ['2', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "tu"⟩, ⟨1, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_2b : Datum :=
  { id := "adamsonzompi2025_2b"
    source := ⟨"adamson-zompi-2025", "(2b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Glie la hanno affidata."
    glossedTokens := [("Glie", "3SG.DAT"), ("la", "3SG.F.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG")]
    glossedWords := [⟨['G', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "lui"⟩, ⟨1, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_3a : Datum :=
  { id := "adamsonzompi2025_3a"
    source := ⟨"adamson-zompi-2025", "(3a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Gli ti hanno affidato."
    glossedTokens := [("Gli", "3SG.DAT"), ("ti", "2SG.ACC"), ("hanno", "have.3PL"), ("affidato", "entrusted.M.SG")]
    glossedWords := [⟨['G', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "lui"⟩, ⟨1, 1, "accusative", some "tu"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_4a : Datum :=
  { id := "adamsonzompi2025_4a"
    source := ⟨"adamson-zompi-2025", "(4a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Intendo affidar glie la."
    glossedTokens := [("Intendo", "intend.1SG"), ("affidar", "entrust.INF"), ("glie", "3SG.DAT"), ("la", "3SG.ACC")]
    glossedWords := [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "dative", some "lui"⟩, ⟨3, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_4b : Datum :=
  { id := "adamsonzompi2025_4b"
    source := ⟨"adamson-zompi-2025", "(4b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Intendo affidar gli ti."
    glossedTokens := [("Intendo", "intend.1SG"), ("affidar", "entrust.INF"), ("gli", "3SG.DAT"), ("ti", "2SG.ACC")]
    glossedWords := [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['g', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨2, 1, "dative", some "lui"⟩, ⟨3, 1, "accusative", some "tu"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_5a : Datum :=
  { id := "adamsonzompi2025_5a"
    source := ⟨"adamson-zompi-2025", "(5a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Gli hanno affidato te."
    glossedTokens := [("Gli", "3SG.DAT"), ("hanno", "have.3PL"), ("affidato", "entrusted.M.SG"), ("te", "2SG.STRESS")]
    glossedWords := [⟨['G', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩, ⟨['t', 'e'], ['2', 'S', 'G', '.', 'S', 'T', 'R', 'E', 'S', 'S'], [⟨['t', 'e'], ['2', 'S', 'G', '.', 'S', 'T', 'R', 'E', 'S', 'S'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "lui"⟩, ⟨3, 1, "accusative", some "tu"⟩]
    paperFeatures := [("environment", "separated objects")] }

def ex_5b : Datum :=
  { id := "adamsonzompi2025_5b"
    source := ⟨"adamson-zompi-2025", "(5b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ti hanno affidato a lui."
    glossedTokens := [("Ti", "2SG.ACC"), ("hanno", "have.3PL"), ("affidato", "entrusted.M.SG"), ("a", "to"), ("lui", "3SG.M.STRESS")]
    glossedWords := [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['l', 'u', 'i'], ['3', 'S', 'G', '.', 'M', '.', 'S', 'T', 'R', 'E', 'S', 'S'], [⟨['l', 'u', 'i'], ['3', 'S', 'G', '.', 'M', '.', 'S', 'T', 'R', 'E', 'S', 'S'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "tu"⟩, ⟨4, 1, "dative", some "lui"⟩]
    paperFeatures := [("environment", "separated objects")] }

def ex_6 : Datum :=
  { id := "adamsonzompi2025_6"
    source := ⟨"adamson-zompi-2025", "(6)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Mi ti hanno affidato."
    glossedTokens := [("Mi", "1SG"), ("ti", "2SG"), ("hanno", "have.3PL"), ("affidato", "entrusted.M.SG")]
    glossedWords := [⟨['M', 'i'], ['1', 'S', 'G'], [⟨['M', 'i'], ['1', 'S', 'G'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G'], [⟨['t', 'i'], ['2', 'S', 'G'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .marginal
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "io"⟩, ⟨1, 1, "accusative", some "tu"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_7a : Datum :=
  { id := "adamsonzompi2025_7a"
    source := ⟨"adamson-zompi-2025", "(7a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Tu sei qui."
    glossedTokens := [("Tu", "2SG.NOM"), ("sei", "be.2SG"), ("qui", "here")]
    glossedWords := [⟨['T', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['T', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e', 'i'], ['b', 'e', '.', '2', 'S', 'G'], [⟨['s', 'e', 'i'], ['b', 'e', '.', '2', 'S', 'G'], none⟩]⟩, ⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], [⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "tu"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_7a_3sg : Datum :=
  { id := "adamsonzompi2025_7a_3sg"
    source := ⟨"adamson-zompi-2025", "(7a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Tu è qui."
    glossedTokens := [("Tu", "2SG.NOM"), ("è", "be.3SG"), ("qui", "here")]
    glossedWords := [⟨['T', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['T', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], [⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "tu"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_7b : Datum :=
  { id := "adamsonzompi2025_7b"
    source := ⟨"adamson-zompi-2025", "(7b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lei è qui."
    glossedTokens := [("Lei", "3SG.F.NOM"), ("è", "be.3SG"), ("qui", "here")]
    glossedWords := [⟨['L', 'e', 'i'], ['3', 'S', 'G', '.', 'F', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['3', 'S', 'G', '.', 'F', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], [⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "lei"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_7b_2sg : Datum :=
  { id := "adamsonzompi2025_7b_2sg"
    source := ⟨"adamson-zompi-2025", "(7b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lei sei qui."
    glossedTokens := [("Lei", "3SG.F.NOM"), ("sei", "be.2SG"), ("qui", "here")]
    glossedWords := [⟨['L', 'e', 'i'], ['3', 'S', 'G', '.', 'F', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['3', 'S', 'G', '.', 'F', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e', 'i'], ['b', 'e', '.', '2', 'S', 'G'], [⟨['s', 'e', 'i'], ['b', 'e', '.', '2', 'S', 'G'], none⟩]⟩, ⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], [⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "lei"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_8a : Datum :=
  { id := "adamsonzompi2025_8a"
    source := ⟨"adamson-zompi-2025", "(8a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lei è qui."
    glossedTokens := [("Lei", "LEI.NOM"), ("è", "be.3SG"), ("qui", "here")]
    glossedWords := [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], [⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "LEI"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_8a_2sg : Datum :=
  { id := "adamsonzompi2025_8a_2sg"
    source := ⟨"adamson-zompi-2025", "(8a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lei sei qui."
    glossedTokens := [("Lei", "LEI.NOM"), ("sei", "be.2SG"), ("qui", "here")]
    glossedWords := [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e', 'i'], ['b', 'e', '.', '2', 'S', 'G'], [⟨['s', 'e', 'i'], ['b', 'e', '.', '2', 'S', 'G'], none⟩]⟩, ⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], [⟨['q', 'u', 'i'], ['h', 'e', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "LEI"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_9a : Datum :=
  { id := "adamsonzompi2025_9a"
    source := ⟨"adamson-zompi-2025", "(9a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ti vedi."
    glossedTokens := [("Ti", "2SG.ACC"), ("vedi", "see.2SG")]
    glossedWords := [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['v', 'e', 'd', 'i'], ['s', 'e', 'e', '.', '2', 'S', 'G'], [⟨['v', 'e', 'd', 'i'], ['s', 'e', 'e', '.', '2', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 0, "subject", some "tu"⟩, ⟨0, 1, "reflexive", some "tiRefl"⟩]
    paperFeatures := [("environment", "reflexive binding")] }

def ex_9a_si : Datum :=
  { id := "adamsonzompi2025_9a_si"
    source := ⟨"adamson-zompi-2025", "(9a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Si vedi."
    glossedTokens := [("Si", "3SG.REFL"), ("vedi", "see.2SG")]
    glossedWords := [⟨['S', 'i'], ['3', 'S', 'G', '.', 'R', 'E', 'F', 'L'], [⟨['S', 'i'], ['3', 'S', 'G', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['v', 'e', 'd', 'i'], ['s', 'e', 'e', '.', '2', 'S', 'G'], [⟨['v', 'e', 'd', 'i'], ['s', 'e', 'e', '.', '2', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 0, "subject", some "tu"⟩, ⟨0, 1, "reflexive", some "si"⟩]
    paperFeatures := [("environment", "reflexive binding")] }

def ex_9b : Datum :=
  { id := "adamsonzompi2025_9b"
    source := ⟨"adamson-zompi-2025", "(9b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Si vede."
    glossedTokens := [("Si", "3SG.REFL"), ("vede", "see.3SG")]
    glossedWords := [⟨['S', 'i'], ['3', 'S', 'G', '.', 'R', 'E', 'F', 'L'], [⟨['S', 'i'], ['3', 'S', 'G', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], [⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 0, "subject", some "lui"⟩, ⟨0, 1, "reflexive", some "si"⟩]
    paperFeatures := [("environment", "reflexive binding")] }

def ex_9b_ti : Datum :=
  { id := "adamsonzompi2025_9b_ti"
    source := ⟨"adamson-zompi-2025", "(9b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ti vede."
    glossedTokens := [("Ti", "2SG.ACC"), ("vede", "see.3SG")]
    glossedWords := [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], [⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨0, 0, "subject", some "lui"⟩, ⟨0, 1, "reflexive", some "tiRefl"⟩]
    paperFeatures := [("environment", "reflexive binding")] }

def ex_10 : Datum :=
  { id := "adamsonzompi2025_10"
    source := ⟨"adamson-zompi-2025", "(10)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "(Lei) si vede."
    glossedTokens := [("Lei", "LEI.NOM"), ("si", "LEI.REFL"), ("vede", "see.3SG")]
    glossedWords := [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'i'], ['L', 'E', 'I', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'i'], ['L', 'E', 'I', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], [⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "LEI"⟩, ⟨1, 1, "reflexive", some "si"⟩]
    paperFeatures := [("environment", "reflexive binding")] }

def ex_10_ti : Datum :=
  { id := "adamsonzompi2025_10_ti"
    source := ⟨"adamson-zompi-2025", "(10)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "(Lei) ti vede."
    glossedTokens := [("Lei", "LEI.NOM"), ("ti", "2SG.ACC"), ("vede", "see.3SG")]
    glossedWords := [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], [⟨['v', 'e', 'd', 'e'], ['s', 'e', 'e', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "LEI"⟩, ⟨1, 1, "reflexive", some "tiRefl"⟩]
    paperFeatures := [("environment", "reflexive binding")] }

def ex_11a : Datum :=
  { id := "adamsonzompi2025_11a"
    source := ⟨"adamson-zompi-2025", "(11a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ti ci hanno portato."
    glossedTokens := [("Ti", "2SG.ACC"), ("ci", "LOC"), ("hanno", "have.3PL"), ("portato", "brought.M.SG")]
    glossedWords := [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['T', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['c', 'i'], ['L', 'O', 'C'], [⟨['c', 'i'], ['L', 'O', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['p', 'o', 'r', 't', 'a', 't', 'o'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'M', '.', 'S', 'G'], [⟨['p', 'o', 'r', 't', 'a', 't', 'o'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'M', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "tu"⟩, ⟨1, 1, "locative", none⟩]
    paperFeatures := [("environment", "clitic order")] }

def ex_11a_loc : Datum :=
  { id := "adamsonzompi2025_11a_loc"
    source := ⟨"adamson-zompi-2025", "(11a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ci ti hanno portato."
    glossedTokens := [("Ci", "LOC"), ("ti", "2SG.ACC"), ("hanno", "have.3PL"), ("portato", "brought.M.SG")]
    glossedWords := [⟨['C', 'i'], ['L', 'O', 'C'], [⟨['C', 'i'], ['L', 'O', 'C'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['p', 'o', 'r', 't', 'a', 't', 'o'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'M', '.', 'S', 'G'], [⟨['p', 'o', 'r', 't', 'a', 't', 'o'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'M', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "locative", none⟩, ⟨1, 1, "accusative", some "tu"⟩]
    paperFeatures := [("environment", "clitic order")] }

def ex_11b : Datum :=
  { id := "adamsonzompi2025_11b"
    source := ⟨"adamson-zompi-2025", "(11b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ce la hanno portata."
    glossedTokens := [("Ce", "LOC"), ("la", "3SG.F.ACC"), ("hanno", "have.3PL"), ("portata", "brought.F.SG")]
    glossedWords := [⟨['C', 'e'], ['L', 'O', 'C'], [⟨['C', 'e'], ['L', 'O', 'C'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], [⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "locative", none⟩, ⟨1, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic order")] }

def ex_11b_acc : Datum :=
  { id := "adamsonzompi2025_11b_acc"
    source := ⟨"adamson-zompi-2025", "(11b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La ci hanno portata."
    glossedTokens := [("La", "3SG.F.ACC"), ("ci", "LOC"), ("hanno", "have.3PL"), ("portata", "brought.F.SG")]
    glossedWords := [⟨['L', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['c', 'i'], ['L', 'O', 'C'], [⟨['c', 'i'], ['L', 'O', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], [⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "lei"⟩, ⟨1, 1, "locative", none⟩]
    paperFeatures := [("environment", "clitic order")] }

def ex_11c : Datum :=
  { id := "adamsonzompi2025_11c"
    source := ⟨"adamson-zompi-2025", "(11c)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Ce La hanno portata."
    glossedTokens := [("Ce", "LOC"), ("La", "LEI.ACC"), ("hanno", "have.3PL"), ("portata", "brought.F.SG")]
    glossedWords := [⟨['C', 'e'], ['L', 'O', 'C'], [⟨['C', 'e'], ['L', 'O', 'C'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], [⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "locative", none⟩, ⟨1, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "clitic order")] }

def ex_11c_acc : Datum :=
  { id := "adamsonzompi2025_11c_acc"
    source := ⟨"adamson-zompi-2025", "(11c)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La ci hanno portata."
    glossedTokens := [("La", "LEI.ACC"), ("ci", "LOC"), ("hanno", "have.3PL"), ("portata", "brought.F.SG")]
    glossedWords := [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['c', 'i'], ['L', 'O', 'C'], [⟨['c', 'i'], ['L', 'O', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], [⟨['p', 'o', 'r', 't', 'a', 't', 'a'], ['b', 'r', 'o', 'u', 'g', 'h', 't', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "LEI"⟩, ⟨1, 1, "locative", none⟩]
    paperFeatures := [("environment", "clitic order")] }

def ex_12a : Datum :=
  { id := "adamsonzompi2025_12a"
    source := ⟨"adamson-zompi-2025", "(12a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Maria, ti ho vist-a ieri in TV."
    glossedTokens := [("Maria", "Maria"), ("ti", "2SG.ACC"), ("ho", "have.1SG"), ("vist-a", "seen-F.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'a'], ['s', 'e', 'e', 'n', '-', 'F', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['a'], ['F', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "tu"⟩, ⟨3, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "female")] }

def ex_12a_m : Datum :=
  { id := "adamsonzompi2025_12a_m"
    source := ⟨"adamson-zompi-2025", "(12a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Maria, ti ho vist-o ieri in TV."
    glossedTokens := [("Maria", "Maria"), ("ti", "2SG.ACC"), ("ho", "have.1SG"), ("vist-o", "seen-M.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'o'], ['s', 'e', 'e', 'n', '-', 'M', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['o'], ['M', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "tu"⟩, ⟨3, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "female")] }

def ex_12b : Datum :=
  { id := "adamsonzompi2025_12b"
    source := ⟨"adamson-zompi-2025", "(12b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Pietro, ti ho vist-a ieri in TV."
    glossedTokens := [("Pietro", "Pietro"), ("ti", "2SG.ACC"), ("ho", "have.1SG"), ("vist-a", "seen-F.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['P', 'i', 'e', 't', 'r', 'o'], ['P', 'i', 'e', 't', 'r', 'o'], [⟨['P', 'i', 'e', 't', 'r', 'o'], ['P', 'i', 'e', 't', 'r', 'o'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'a'], ['s', 'e', 'e', 'n', '-', 'F', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['a'], ['F', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "tu"⟩, ⟨3, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "male")] }

def ex_12b_m : Datum :=
  { id := "adamsonzompi2025_12b_m"
    source := ⟨"adamson-zompi-2025", "(12b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Pietro, ti ho vist-o ieri in TV."
    glossedTokens := [("Pietro", "Pietro"), ("ti", "2SG.ACC"), ("ho", "have.1SG"), ("vist-o", "seen-M.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['P', 'i', 'e', 't', 'r', 'o'], ['P', 'i', 'e', 't', 'r', 'o'], [⟨['P', 'i', 'e', 't', 'r', 'o'], ['P', 'i', 'e', 't', 'r', 'o'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'o'], ['s', 'e', 'e', 'n', '-', 'M', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['o'], ['M', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "tu"⟩, ⟨3, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "male")] }

def ex_13a : Datum :=
  { id := "adamsonzompi2025_13a"
    source := ⟨"adamson-zompi-2025", "(13a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La ho vist-a ieri in TV."
    glossedTokens := [("La", "3SG.F.ACC"), ("ho", "have.1SG"), ("vist-a", "seen-F.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['L', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'a'], ['s', 'e', 'e', 'n', '-', 'F', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['a'], ['F', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "lei"⟩, ⟨2, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "female")] }

def ex_13a_m : Datum :=
  { id := "adamsonzompi2025_13a_m"
    source := ⟨"adamson-zompi-2025", "(13a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La ho vist-o ieri in TV."
    glossedTokens := [("La", "3SG.F.ACC"), ("ho", "have.1SG"), ("vist-o", "seen-M.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['L', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'o'], ['s', 'e', 'e', 'n', '-', 'M', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['o'], ['M', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "lei"⟩, ⟨2, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "female")] }

def ex_13b : Datum :=
  { id := "adamsonzompi2025_13b"
    source := ⟨"adamson-zompi-2025", "(13b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lo ho vist-a ieri in TV."
    glossedTokens := [("Lo", "3SG.M.ACC"), ("ho", "have.1SG"), ("vist-a", "seen-F.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['L', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['L', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'a'], ['s', 'e', 'e', 'n', '-', 'F', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['a'], ['F', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "lui"⟩, ⟨2, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "male")] }

def ex_13b_m : Datum :=
  { id := "adamsonzompi2025_13b_m"
    source := ⟨"adamson-zompi-2025", "(13b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lo ho vist-o ieri in TV."
    glossedTokens := [("Lo", "3SG.M.ACC"), ("ho", "have.1SG"), ("vist-o", "seen-M.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['L', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['L', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'o'], ['s', 'e', 'e', 'n', '-', 'M', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['o'], ['M', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "lui"⟩, ⟨2, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "male")] }

def ex_14 : Datum :=
  { id := "adamsonzompi2025_14"
    source := ⟨"adamson-zompi-2025", "(14)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La ho vist-a ieri in TV."
    glossedTokens := [("La", "LEI.ACC"), ("ho", "have.1SG"), ("vist-a", "seen-F.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'a'], ['s', 'e', 'e', 'n', '-', 'F', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['a'], ['F', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := "Addressed to Dottor Biagi."
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "LEI"⟩, ⟨2, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "male")] }

def ex_14_m : Datum :=
  { id := "adamsonzompi2025_14_m"
    source := ⟨"adamson-zompi-2025", "(14)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La ho vist-o ieri in TV."
    glossedTokens := [("La", "LEI.ACC"), ("ho", "have.1SG"), ("vist-o", "seen-M.SG"), ("ieri", "yesterday"), ("in", "in"), ("TV", "TV")]
    glossedWords := [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['h', 'o'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', '-', 'o'], ['s', 'e', 'e', 'n', '-', 'M', '.', 'S', 'G'], [⟨['v', 'i', 's', 't'], ['s', 'e', 'e', 'n'], none⟩, ⟨['o'], ['M', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['i', 'e', 'r', 'i'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['T', 'V'], ['T', 'V'], [⟨['T', 'V'], ['T', 'V'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := "Addressed to Dottor Biagi."
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "LEI"⟩, ⟨2, 1, "target", none⟩]
    paperFeatures := [("environment", "participle agreement"), ("referent", "male")] }

def n14ia : Datum :=
  { id := "adamsonzompi2025_n14ia"
    source := ⟨"adamson-zompi-2025", "n. 14 (ia)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Dottor Biagi, Lei è così buono."
    glossedTokens := [("Dottor", "Doctor"), ("Biagi", "Biagi"), ("Lei", "LEI.NOM"), ("è", "be.3SG"), ("così", "so"), ("buono", "good.M.SG")]
    glossedWords := [⟨['D', 'o', 't', 't', 'o', 'r'], ['D', 'o', 'c', 't', 'o', 'r'], [⟨['D', 'o', 't', 't', 'o', 'r'], ['D', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], [⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], none⟩]⟩, ⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 's', 'ì'], ['s', 'o'], [⟨['c', 'o', 's', 'ì'], ['s', 'o'], none⟩]⟩, ⟨['b', 'u', 'o', 'n', 'o'], ['g', 'o', 'o', 'd', '.', 'M', '.', 'S', 'G'], [⟨['b', 'u', 'o', 'n', 'o'], ['g', 'o', 'o', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "subject", some "LEI"⟩, ⟨5, 1, "target", none⟩]
    paperFeatures := [("environment", "predicative adjective"), ("referent", "male")] }

def n14ia_f : Datum :=
  { id := "adamsonzompi2025_n14ia_f"
    source := ⟨"adamson-zompi-2025", "n. 14 (ia)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Dottor Biagi, Lei è così buona."
    glossedTokens := [("Dottor", "Doctor"), ("Biagi", "Biagi"), ("Lei", "LEI.NOM"), ("è", "be.3SG"), ("così", "so"), ("buona", "good.F.SG")]
    glossedWords := [⟨['D', 'o', 't', 't', 'o', 'r'], ['D', 'o', 'c', 't', 'o', 'r'], [⟨['D', 'o', 't', 't', 'o', 'r'], ['D', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], [⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], none⟩]⟩, ⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 's', 'ì'], ['s', 'o'], [⟨['c', 'o', 's', 'ì'], ['s', 'o'], none⟩]⟩, ⟨['b', 'u', 'o', 'n', 'a'], ['g', 'o', 'o', 'd', '.', 'F', '.', 'S', 'G'], [⟨['b', 'u', 'o', 'n', 'a'], ['g', 'o', 'o', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "subject", some "LEI"⟩, ⟨5, 1, "target", none⟩]
    paperFeatures := [("environment", "predicative adjective"), ("referent", "male")] }

def n14ib : Datum :=
  { id := "adamsonzompi2025_n14ib"
    source := ⟨"adamson-zompi-2025", "n. 14 (ib)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Dottoressa Biagi, Lei è così buono."
    glossedTokens := [("Dottoressa", "Doctor"), ("Biagi", "Biagi"), ("Lei", "LEI.NOM"), ("è", "be.3SG"), ("così", "so"), ("buono", "good.M.SG")]
    glossedWords := [⟨['D', 'o', 't', 't', 'o', 'r', 'e', 's', 's', 'a'], ['D', 'o', 'c', 't', 'o', 'r'], [⟨['D', 'o', 't', 't', 'o', 'r', 'e', 's', 's', 'a'], ['D', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], [⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], none⟩]⟩, ⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 's', 'ì'], ['s', 'o'], [⟨['c', 'o', 's', 'ì'], ['s', 'o'], none⟩]⟩, ⟨['b', 'u', 'o', 'n', 'o'], ['g', 'o', 'o', 'd', '.', 'M', '.', 'S', 'G'], [⟨['b', 'u', 'o', 'n', 'o'], ['g', 'o', 'o', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "subject", some "LEI"⟩, ⟨5, 1, "target", none⟩]
    paperFeatures := [("environment", "predicative adjective"), ("referent", "female")] }

def n14ib_f : Datum :=
  { id := "adamsonzompi2025_n14ib_f"
    source := ⟨"adamson-zompi-2025", "n. 14 (ib)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Dottoressa Biagi, Lei è così buona."
    glossedTokens := [("Dottoressa", "Doctor"), ("Biagi", "Biagi"), ("Lei", "LEI.NOM"), ("è", "be.3SG"), ("così", "so"), ("buona", "good.F.SG")]
    glossedWords := [⟨['D', 'o', 't', 't', 'o', 'r', 'e', 's', 's', 'a'], ['D', 'o', 'c', 't', 'o', 'r'], [⟨['D', 'o', 't', 't', 'o', 'r', 'e', 's', 's', 'a'], ['D', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], [⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], none⟩]⟩, ⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['è'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 's', 'ì'], ['s', 'o'], [⟨['c', 'o', 's', 'ì'], ['s', 'o'], none⟩]⟩, ⟨['b', 'u', 'o', 'n', 'a'], ['g', 'o', 'o', 'd', '.', 'F', '.', 'S', 'G'], [⟨['b', 'u', 'o', 'n', 'a'], ['g', 'o', 'o', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "subject", some "LEI"⟩, ⟨5, 1, "target", none⟩]
    paperFeatures := [("environment", "predicative adjective"), ("referent", "female")] }

def ex_16 : Datum :=
  { id := "adamsonzompi2025_16"
    source := ⟨"adamson-zompi-2025", "(16)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Glie la hanno affidata."
    glossedTokens := [("Glie", "LEI.DAT"), ("la", "3SG.F.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG")]
    glossedWords := [⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "LEI"⟩, ⟨1, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_17 : Datum :=
  { id := "adamsonzompi2025_17"
    source := ⟨"adamson-zompi-2025", "(17)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Glie La hanno affidata."
    glossedTokens := [("Glie", "3SG.DAT"), ("La", "LEI.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG")]
    glossedWords := [⟨['G', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "lui"⟩, ⟨1, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_18 : Datum :=
  { id := "adamsonzompi2025_18"
    source := ⟨"adamson-zompi-2025", "(18)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Io glie La avevo affidata sperando che La curasse perbene (e invece ...)"
    glossedTokens := [("Io", "1SG.NOM"), ("glie", "3SG.DAT"), ("La", "LEI.ACC"), ("avevo", "had.1SG"), ("affidata", "entrusted.F.SG"), ("sperando", "hoping"), ("che", "that"), ("La", "LEI.ACC"), ("curasse", "cure.SBJV.IMPF.3SG"), ("perbene", "properly"), ("e", "and"), ("invece", "instead")]
    glossedWords := [⟨['I', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['I', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'v', 'e', 'v', 'o'], ['h', 'a', 'd', '.', '1', 'S', 'G'], [⟨['a', 'v', 'e', 'v', 'o'], ['h', 'a', 'd', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩, ⟨['s', 'p', 'e', 'r', 'a', 'n', 'd', 'o'], ['h', 'o', 'p', 'i', 'n', 'g'], [⟨['s', 'p', 'e', 'r', 'a', 'n', 'd', 'o'], ['h', 'o', 'p', 'i', 'n', 'g'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['c', 'u', 'r', 'a', 's', 's', 'e'], ['c', 'u', 'r', 'e', '.', 'S', 'B', 'J', 'V', '.', 'I', 'M', 'P', 'F', '.', '3', 'S', 'G'], [⟨['c', 'u', 'r', 'a', 's', 's', 'e'], ['c', 'u', 'r', 'e', '.', 'S', 'B', 'J', 'V', '.', 'I', 'M', 'P', 'F', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 'r', 'b', 'e', 'n', 'e'], ['p', 'r', 'o', 'p', 'e', 'r', 'l', 'y'], [⟨['p', 'e', 'r', 'b', 'e', 'n', 'e'], ['p', 'r', 'o', 'p', 'e', 'r', 'l', 'y'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['i', 'n', 'v', 'e', 'c', 'e'], ['i', 'n', 's', 't', 'e', 'a', 'd'], [⟨['i', 'n', 'v', 'e', 'c', 'e'], ['i', 'n', 's', 't', 'e', 'a', 'd'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := "Oh avvocato, come sta? Non sa quanto mi è dispiaciuto che il mio medico L'abbia trattata male. Quello lì è proprio un cretino, sa?"
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "dative", some "lui"⟩, ⟨2, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_19a : Datum :=
  { id := "adamsonzompi2025_19a"
    source := ⟨"adamson-zompi-2025", "(19a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Glie la hanno raccomandata."
    glossedTokens := [("Glie", "LEI.DAT"), ("la", "3SG.F.ACC"), ("hanno", "have.3PL"), ("raccomandata", "recommended.F.SG")]
    glossedWords := [⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['r', 'a', 'c', 'c', 'o', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['r', 'a', 'c', 'c', 'o', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "LEI"⟩, ⟨1, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_19b : Datum :=
  { id := "adamsonzompi2025_19b"
    source := ⟨"adamson-zompi-2025", "(19b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Glie La hanno raccomandata."
    glossedTokens := [("Glie", "3SG.DAT"), ("La", "LEI.ACC"), ("hanno", "have.3PL"), ("raccomandata", "recommended.F.SG")]
    glossedWords := [⟨['G', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['r', 'a', 'c', 'c', 'o', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['r', 'a', 'c', 'c', 'o', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "lui"⟩, ⟨1, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_20a : Datum :=
  { id := "adamsonzompi2025_20a"
    source := ⟨"adamson-zompi-2025", "(20a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Intendo affidar Glie la."
    glossedTokens := [("Intendo", "intend.1SG"), ("affidar", "entrust.INF"), ("Glie", "LEI.DAT"), ("la", "3SG.ACC")]
    glossedWords := [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "dative", some "LEI"⟩, ⟨3, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_20b : Datum :=
  { id := "adamsonzompi2025_20b"
    source := ⟨"adamson-zompi-2025", "(20b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Intendo affidar glie La."
    glossedTokens := [("Intendo", "intend.1SG"), ("affidar", "entrust.INF"), ("glie", "3SG.DAT"), ("La", "LEI.ACC")]
    glossedWords := [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], [⟨['I', 'n', 't', 'e', 'n', 'd', 'o'], ['i', 'n', 't', 'e', 'n', 'd', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 'r'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨2, 1, "dative", some "lui"⟩, ⟨3, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_21a : Datum :=
  { id := "adamsonzompi2025_21a"
    source := ⟨"adamson-zompi-2025", "(21a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Gli hanno affidato Lei."
    glossedTokens := [("Gli", "3SG.DAT"), ("hanno", "have.3PL"), ("affidato", "entrusted.M.SG"), ("Lei", "LEI.STRESS")]
    glossedWords := [⟨['G', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'o'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩, ⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'S', 'T', 'R', 'E', 'S', 'S'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'S', 'T', 'R', 'E', 'S', 'S'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "lui"⟩, ⟨3, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "separated objects")] }

def ex_21b : Datum :=
  { id := "adamsonzompi2025_21b"
    source := ⟨"adamson-zompi-2025", "(21b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "La hanno affidata a lui."
    glossedTokens := [("La", "LEI.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG"), ("a", "to"), ("lui", "3SG.M")]
    glossedWords := [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['l', 'u', 'i'], ['3', 'S', 'G', '.', 'M'], [⟨['l', 'u', 'i'], ['3', 'S', 'G', '.', 'M'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "accusative", some "LEI"⟩, ⟨4, 1, "dative", some "lui"⟩]
    paperFeatures := [("environment", "separated objects")] }

def ex_24 : Datum :=
  { id := "adamsonzompi2025_24"
    source := ⟨"adamson-zompi-2025", "(24)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Micol la fa pettinare a Carlo."
    glossedTokens := [("Micol", "Micol"), ("la", "3SG.F.ACC"), ("fa", "make.3SG"), ("pettinare", "comb.INF"), ("a", "to"), ("Carlo", "Carlo")]
    glossedWords := [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], [⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], [⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], [⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "lei"⟩, ⟨5, 1, "dative", none⟩]
    paperFeatures := [("environment", "faire infinitif")] }

def ex_24_2sg : Datum :=
  { id := "adamsonzompi2025_24_2sg"
    source := ⟨"adamson-zompi-2025", "(24)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Micol ti fa pettinare a Carlo."
    glossedTokens := [("Micol", "Micol"), ("ti", "2SG.ACC"), ("fa", "make.3SG"), ("pettinare", "comb.INF"), ("a", "to"), ("Carlo", "Carlo")]
    glossedWords := [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], none⟩]⟩, ⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['t', 'i'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], [⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], [⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], [⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "tu"⟩, ⟨5, 1, "dative", none⟩]
    paperFeatures := [("environment", "faire infinitif")] }

def ex_25 : Datum :=
  { id := "adamsonzompi2025_25"
    source := ⟨"adamson-zompi-2025", "(25)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Signor Biagi, Micol La fa pettinare a Carlo."
    glossedTokens := [("Signor", "Signor"), ("Biagi", "Biagi"), ("Micol", "Micol"), ("La", "LEI.ACC"), ("fa", "make.3SG"), ("pettinare", "comb.INF"), ("a", "to"), ("Carlo", "Carlo")]
    glossedWords := [⟨['S', 'i', 'g', 'n', 'o', 'r'], ['S', 'i', 'g', 'n', 'o', 'r'], [⟨['S', 'i', 'g', 'n', 'o', 'r'], ['S', 'i', 'g', 'n', 'o', 'r'], none⟩]⟩, ⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], [⟨['B', 'i', 'a', 'g', 'i'], ['B', 'i', 'a', 'g', 'i'], none⟩]⟩, ⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], [⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], [⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], [⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨3, 1, "accusative", some "LEI"⟩, ⟨7, 1, "dative", none⟩]
    paperFeatures := [("environment", "faire infinitif")] }

def ex_26 : Datum :=
  { id := "adamsonzompi2025_26"
    source := ⟨"adamson-zompi-2025", "(26)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Micol fa pettinare Lei a Carlo."
    glossedTokens := [("Micol", "Micol"), ("fa", "make.3SG"), ("pettinare", "comb.INF"), ("Lei", "LEI.STRESS"), ("a", "to"), ("Carlo", "Carlo")]
    glossedWords := [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], [⟨['M', 'i', 'c', 'o', 'l'], ['M', 'i', 'c', 'o', 'l'], none⟩]⟩, ⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], [⟨['f', 'a'], ['m', 'a', 'k', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], [⟨['p', 'e', 't', 't', 'i', 'n', 'a', 'r', 'e'], ['c', 'o', 'm', 'b', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'S', 'T', 'R', 'E', 'S', 'S'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'S', 'T', 'R', 'E', 'S', 'S'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], [⟨['C', 'a', 'r', 'l', 'o'], ['C', 'a', 'r', 'l', 'o'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "accusative", some "LEI"⟩, ⟨5, 1, "dative", none⟩]
    paperFeatures := [("environment", "separated objects")] }

def ex_27 : Datum :=
  { id := "adamsonzompi2025_27"
    source := ⟨"adamson-zompi-2025", "(27)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Vostro Onore, glie lo hanno già presentato, all'ambasciatrice?"
    glossedTokens := [("Vostro", "2PL.POSS"), ("Onore", "honor"), ("glie", "3SG.DAT"), ("lo", "3SG.M.ACC"), ("hanno", "have.3PL"), ("già", "already"), ("presentato", "introduced.M.SG"), ("all'", "to.the"), ("ambasciatrice", "ambassador.F")]
    glossedWords := [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], none⟩]⟩, ⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], [⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], none⟩]⟩, ⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['g', 'i', 'à'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], [⟨['g', 'i', 'à'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], none⟩]⟩, ⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 't', 'o'], ['i', 'n', 't', 'r', 'o', 'd', 'u', 'c', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 't', 'o'], ['i', 'n', 't', 'r', 'o', 'd', 'u', 'c', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩, ⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], [⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'r', 'i', 'c', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'F'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'r', 'i', 'c', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'F'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "dative", some "lei"⟩, ⟨3, 1, "accusative", some "lui"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_28 : Datum :=
  { id := "adamsonzompi2025_28"
    source := ⟨"adamson-zompi-2025", "(28)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Vostro Onore, il professore lo farà esaminare all'assistente."
    glossedTokens := [("Vostro", "2PL.POSS"), ("Onore", "honor"), ("il", "the"), ("professore", "professor"), ("lo", "3SG.M.ACC"), ("farà", "make.FUT.3SG"), ("esaminare", "examine.INF"), ("all'", "to.the"), ("assistente", "assistant")]
    glossedWords := [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], none⟩]⟩, ⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], [⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], none⟩]⟩, ⟨['i', 'l'], ['t', 'h', 'e'], [⟨['i', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'r', 'o', 'f', 'e', 's', 's', 'o', 'r', 'e'], ['p', 'r', 'o', 'f', 'e', 's', 's', 'o', 'r'], [⟨['p', 'r', 'o', 'f', 'e', 's', 's', 'o', 'r', 'e'], ['p', 'r', 'o', 'f', 'e', 's', 's', 'o', 'r'], none⟩]⟩, ⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['f', 'a', 'r', 'à'], ['m', 'a', 'k', 'e', '.', 'F', 'U', 'T', '.', '3', 'S', 'G'], [⟨['f', 'a', 'r', 'à'], ['m', 'a', 'k', 'e', '.', 'F', 'U', 'T', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['e', 's', 'a', 'm', 'i', 'n', 'a', 'r', 'e'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', '.', 'I', 'N', 'F'], [⟨['e', 's', 'a', 'm', 'i', 'n', 'a', 'r', 'e'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], [⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['a', 's', 's', 'i', 's', 't', 'e', 'n', 't', 'e'], ['a', 's', 's', 'i', 's', 't', 'a', 'n', 't'], [⟨['a', 's', 's', 'i', 's', 't', 'e', 'n', 't', 'e'], ['a', 's', 's', 'i', 's', 't', 'a', 'n', 't'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨4, 1, "accusative", some "lui"⟩, ⟨7, 2, "dative", none⟩]
    paperFeatures := [("environment", "faire infinitif")] }

def ex_29a : Datum :=
  { id := "adamsonzompi2025_29a"
    source := ⟨"adamson-zompi-2025", "(29a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Il signor Duca, glie lo hanno già presentato, all'ambasciatrice?"
    glossedTokens := [("Il", "the"), ("signor", "mister"), ("Duca", "duke"), ("glie", "3SG.DAT"), ("lo", "3SG.M.ACC"), ("hanno", "have.3PL"), ("già", "already"), ("presentato", "introduced.M.SG"), ("all'", "to.the"), ("ambasciatrice", "ambassador.F")]
    glossedWords := [⟨['I', 'l'], ['t', 'h', 'e'], [⟨['I', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], [⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], none⟩]⟩, ⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], [⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], none⟩]⟩, ⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['g', 'i', 'à'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], [⟨['g', 'i', 'à'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], none⟩]⟩, ⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 't', 'o'], ['i', 'n', 't', 'r', 'o', 'd', 'u', 'c', 'e', 'd', '.', 'M', '.', 'S', 'G'], [⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 't', 'o'], ['i', 'n', 't', 'r', 'o', 'd', 'u', 'c', 'e', 'd', '.', 'M', '.', 'S', 'G'], none⟩]⟩, ⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], [⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'r', 'i', 'c', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'F'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'r', 'i', 'c', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'F'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "dative", some "lei"⟩, ⟨4, 1, "accusative", some "lui"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_29b : Datum :=
  { id := "adamsonzompi2025_29b"
    source := ⟨"adamson-zompi-2025", "(29b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Il signor Duca, lo faranno esaminare all'assistente."
    glossedTokens := [("Il", "the"), ("signor", "mister"), ("Duca", "duke"), ("lo", "3SG.M.ACC"), ("faranno", "make.FUT.3PL"), ("esaminare", "examine.INF"), ("all'", "to.the"), ("assistente", "assistant")]
    glossedWords := [⟨['I', 'l'], ['t', 'h', 'e'], [⟨['I', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], [⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], none⟩]⟩, ⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], [⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], none⟩]⟩, ⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['f', 'a', 'r', 'a', 'n', 'n', 'o'], ['m', 'a', 'k', 'e', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], [⟨['f', 'a', 'r', 'a', 'n', 'n', 'o'], ['m', 'a', 'k', 'e', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['e', 's', 'a', 'm', 'i', 'n', 'a', 'r', 'e'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', '.', 'I', 'N', 'F'], [⟨['e', 's', 'a', 'm', 'i', 'n', 'a', 'r', 'e'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], [⟨['a', 'l', 'l', '\''], ['t', 'o', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['a', 's', 's', 'i', 's', 't', 'e', 'n', 't', 'e'], ['a', 's', 's', 'i', 's', 't', 'a', 'n', 't'], [⟨['a', 's', 's', 'i', 's', 't', 'e', 'n', 't', 'e'], ['a', 's', 's', 'i', 's', 't', 'a', 'n', 't'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "accusative", some "lui"⟩, ⟨6, 2, "dative", none⟩]
    paperFeatures := [("environment", "faire infinitif")] }

def ex_30 : Datum :=
  { id := "adamsonzompi2025_30"
    source := ⟨"adamson-zompi-2025", "(30)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lei e l'ambasciatore di Svezia vi incontrerete domani."
    glossedTokens := [("Lei", "LEI.NOM"), ("e", "and"), ("l'", "the"), ("ambasciatore", "ambassador.M"), ("di", "of"), ("Svezia", "Sweden"), ("vi", "2PL.ACC"), ("incontrerete", "meet.FUT.2PL"), ("domani", "tomorrow")]
    glossedWords := [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', '\''], ['t', 'h', 'e'], [⟨['l', '\''], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], none⟩]⟩, ⟨['d', 'i'], ['o', 'f'], [⟨['d', 'i'], ['o', 'f'], none⟩]⟩, ⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], [⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], none⟩]⟩, ⟨['v', 'i'], ['2', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['v', 'i'], ['2', 'P', 'L', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'e', 't', 'e'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '2', 'P', 'L'], [⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'e', 't', 'e'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '2', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "conjunct", some "LEI"⟩, ⟨2, 4, "conjunct", none⟩, ⟨7, 1, "target", none⟩]
    paperFeatures := [("environment", "resolved agreement")] }

def ex_30_3pl : Datum :=
  { id := "adamsonzompi2025_30_3pl"
    source := ⟨"adamson-zompi-2025", "(30)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Lei e l'ambasciatore di Svezia si incontreranno domani."
    glossedTokens := [("Lei", "LEI.NOM"), ("e", "and"), ("l'", "the"), ("ambasciatore", "ambassador.M"), ("di", "of"), ("Svezia", "Sweden"), ("si", "3.REFL"), ("incontreranno", "meet.FUT.3PL"), ("domani", "tomorrow")]
    glossedWords := [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], [⟨['L', 'e', 'i'], ['L', 'E', 'I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', '\''], ['t', 'h', 'e'], [⟨['l', '\''], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], none⟩]⟩, ⟨['d', 'i'], ['o', 'f'], [⟨['d', 'i'], ['o', 'f'], none⟩]⟩, ⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], [⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], none⟩]⟩, ⟨['s', 'i'], ['3', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'i'], ['3', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'a', 'n', 'n', 'o'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], [⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'a', 'n', 'n', 'o'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "conjunct", some "LEI"⟩, ⟨2, 4, "conjunct", none⟩, ⟨7, 1, "target", none⟩]
    paperFeatures := [("environment", "resolved agreement")] }

def ex_31 : Datum :=
  { id := "adamsonzompi2025_31"
    source := ⟨"adamson-zompi-2025", "(31)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Vostro Onore e l'ambasciatore di Svezia si incontreranno domani."
    glossedTokens := [("Vostro", "2PL.POSS"), ("Onore", "honor"), ("e", "and"), ("l'", "the"), ("ambasciatore", "ambassador.M"), ("di", "of"), ("Svezia", "Sweden"), ("si", "3.REFL"), ("incontreranno", "meet.FUT.3PL"), ("domani", "tomorrow")]
    glossedWords := [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], none⟩]⟩, ⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], [⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', '\''], ['t', 'h', 'e'], [⟨['l', '\''], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], none⟩]⟩, ⟨['d', 'i'], ['o', 'f'], [⟨['d', 'i'], ['o', 'f'], none⟩]⟩, ⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], [⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], none⟩]⟩, ⟨['s', 'i'], ['3', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'i'], ['3', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'a', 'n', 'n', 'o'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], [⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'a', 'n', 'n', 'o'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 2, "conjunct", none⟩, ⟨3, 4, "conjunct", none⟩, ⟨8, 1, "target", none⟩]
    paperFeatures := [("environment", "resolved agreement")] }

def ex_31_2pl : Datum :=
  { id := "adamsonzompi2025_31_2pl"
    source := ⟨"adamson-zompi-2025", "(31)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Vostro Onore e l'ambasciatore di Svezia vi incontrerete domani."
    glossedTokens := [("Vostro", "2PL.POSS"), ("Onore", "honor"), ("e", "and"), ("l'", "the"), ("ambasciatore", "ambassador.M"), ("di", "of"), ("Svezia", "Sweden"), ("vi", "2PL.ACC"), ("incontrerete", "meet.FUT.2PL"), ("domani", "tomorrow")]
    glossedWords := [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], [⟨['V', 'o', 's', 't', 'r', 'o'], ['2', 'P', 'L', '.', 'P', 'O', 'S', 'S'], none⟩]⟩, ⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], [⟨['O', 'n', 'o', 'r', 'e'], ['h', 'o', 'n', 'o', 'r'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', '\''], ['t', 'h', 'e'], [⟨['l', '\''], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], none⟩]⟩, ⟨['d', 'i'], ['o', 'f'], [⟨['d', 'i'], ['o', 'f'], none⟩]⟩, ⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], [⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], none⟩]⟩, ⟨['v', 'i'], ['2', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['v', 'i'], ['2', 'P', 'L', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'e', 't', 'e'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '2', 'P', 'L'], [⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'e', 't', 'e'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '2', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 2, "conjunct", none⟩, ⟨3, 4, "conjunct", none⟩, ⟨8, 1, "target", none⟩]
    paperFeatures := [("environment", "resolved agreement")] }

def ex_32 : Datum :=
  { id := "adamsonzompi2025_32"
    source := ⟨"adamson-zompi-2025", "(32)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Il signor Duca e l'ambasciatore di Svezia si incontreranno domani."
    glossedTokens := [("Il", "the"), ("signor", "mister"), ("Duca", "duke"), ("e", "and"), ("l'", "the"), ("ambasciatore", "ambassador.M"), ("di", "of"), ("Svezia", "Sweden"), ("si", "3.REFL"), ("incontreranno", "meet.FUT.3PL"), ("domani", "tomorrow")]
    glossedWords := [⟨['I', 'l'], ['t', 'h', 'e'], [⟨['I', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], [⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], none⟩]⟩, ⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], [⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', '\''], ['t', 'h', 'e'], [⟨['l', '\''], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], none⟩]⟩, ⟨['d', 'i'], ['o', 'f'], [⟨['d', 'i'], ['o', 'f'], none⟩]⟩, ⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], [⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], none⟩]⟩, ⟨['s', 'i'], ['3', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'i'], ['3', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'a', 'n', 'n', 'o'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], [⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'a', 'n', 'n', 'o'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 3, "conjunct", none⟩, ⟨4, 4, "conjunct", none⟩, ⟨9, 1, "target", none⟩]
    paperFeatures := [("environment", "resolved agreement")] }

def ex_32_2pl : Datum :=
  { id := "adamsonzompi2025_32_2pl"
    source := ⟨"adamson-zompi-2025", "(32)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Il signor Duca e l'ambasciatore di Svezia vi incontrerete domani."
    glossedTokens := [("Il", "the"), ("signor", "mister"), ("Duca", "duke"), ("e", "and"), ("l'", "the"), ("ambasciatore", "ambassador.M"), ("di", "of"), ("Svezia", "Sweden"), ("vi", "2PL.ACC"), ("incontrerete", "meet.FUT.2PL"), ("domani", "tomorrow")]
    glossedWords := [⟨['I', 'l'], ['t', 'h', 'e'], [⟨['I', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], [⟨['s', 'i', 'g', 'n', 'o', 'r'], ['m', 'i', 's', 't', 'e', 'r'], none⟩]⟩, ⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], [⟨['D', 'u', 'c', 'a'], ['d', 'u', 'k', 'e'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', '\''], ['t', 'h', 'e'], [⟨['l', '\''], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], [⟨['a', 'm', 'b', 'a', 's', 'c', 'i', 'a', 't', 'o', 'r', 'e'], ['a', 'm', 'b', 'a', 's', 's', 'a', 'd', 'o', 'r', '.', 'M'], none⟩]⟩, ⟨['d', 'i'], ['o', 'f'], [⟨['d', 'i'], ['o', 'f'], none⟩]⟩, ⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], [⟨['S', 'v', 'e', 'z', 'i', 'a'], ['S', 'w', 'e', 'd', 'e', 'n'], none⟩]⟩, ⟨['v', 'i'], ['2', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['v', 'i'], ['2', 'P', 'L', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'e', 't', 'e'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '2', 'P', 'L'], [⟨['i', 'n', 'c', 'o', 'n', 't', 'r', 'e', 'r', 'e', 't', 'e'], ['m', 'e', 'e', 't', '.', 'F', 'U', 'T', '.', '2', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['d', 'o', 'm', 'a', 'n', 'i'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 3, "conjunct", none⟩, ⟨4, 4, "conjunct", none⟩, ⟨9, 1, "target", none⟩]
    paperFeatures := [("environment", "resolved agreement")] }

def ex_37 : Datum :=
  { id := "adamsonzompi2025_37"
    source := ⟨"adamson-zompi-2025", "(37)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Maria credeva che qualcuno glie la avrebbe raccommandata (al capo) per la promozione."
    glossedTokens := [("Maria", "Maria"), ("credeva", "believed.3SG"), ("che", "that"), ("qualcuno", "someone"), ("glie", "3SG.DAT"), ("la", "3SG.F.ACC"), ("avrebbe", "have.CDL.3SG"), ("raccommandata", "recommended.F.SG"), ("al", "to.the"), ("capo", "boss"), ("per", "for"), ("la", "the"), ("promozione", "promotion")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['c', 'r', 'e', 'd', 'e', 'v', 'a'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd', '.', '3', 'S', 'G'], [⟨['c', 'r', 'e', 'd', 'e', 'v', 'a'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['q', 'u', 'a', 'l', 'c', 'u', 'n', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['q', 'u', 'a', 'l', 'c', 'u', 'n', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['g', 'l', 'i', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'v', 'r', 'e', 'b', 'b', 'e'], ['h', 'a', 'v', 'e', '.', 'C', 'D', 'L', '.', '3', 'S', 'G'], [⟨['a', 'v', 'r', 'e', 'b', 'b', 'e'], ['h', 'a', 'v', 'e', '.', 'C', 'D', 'L', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['r', 'a', 'c', 'c', 'o', 'm', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['r', 'a', 'c', 'c', 'o', 'm', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩, ⟨['a', 'l'], ['t', 'o', '.', 't', 'h', 'e'], [⟨['a', 'l'], ['t', 'o', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['c', 'a', 'p', 'o'], ['b', 'o', 's', 's'], [⟨['c', 'a', 'p', 'o'], ['b', 'o', 's', 's'], none⟩]⟩, ⟨['p', 'e', 'r'], ['f', 'o', 'r'], [⟨['p', 'e', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'r', 'o', 'm', 'o', 'z', 'i', 'o', 'n', 'e'], ['p', 'r', 'o', 'm', 'o', 't', 'i', 'o', 'n'], [⟨['p', 'r', 'o', 'm', 'o', 'z', 'i', 'o', 'n', 'e'], ['p', 'r', 'o', 'm', 'o', 't', 'i', 'o', 'n'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨4, 1, "dative", some "lui"⟩, ⟨5, 1, "accusative", some "lei"⟩]
    paperFeatures := [] }

def ex_38 : Datum :=
  { id := "adamsonzompi2025_38"
    source := ⟨"adamson-zompi-2025", "(38)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Maria credeva che qualcuno te la avrebbe raccommandata per la promozione."
    glossedTokens := [("Maria", "Maria"), ("credeva", "believed.3SG"), ("che", "that"), ("qualcuno", "someone"), ("te", "2SG.DAT"), ("la", "3SG.F.ACC"), ("avrebbe", "have.CDL.3SG"), ("raccommandata", "recommended.F.SG"), ("per", "for"), ("la", "the"), ("promozione", "promotion")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['c', 'r', 'e', 'd', 'e', 'v', 'a'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd', '.', '3', 'S', 'G'], [⟨['c', 'r', 'e', 'd', 'e', 'v', 'a'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['q', 'u', 'a', 'l', 'c', 'u', 'n', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['q', 'u', 'a', 'l', 'c', 'u', 'n', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['t', 'e'], ['2', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['t', 'e'], ['2', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'v', 'r', 'e', 'b', 'b', 'e'], ['h', 'a', 'v', 'e', '.', 'C', 'D', 'L', '.', '3', 'S', 'G'], [⟨['a', 'v', 'r', 'e', 'b', 'b', 'e'], ['h', 'a', 'v', 'e', '.', 'C', 'D', 'L', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['r', 'a', 'c', 'c', 'o', 'm', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['r', 'a', 'c', 'c', 'o', 'm', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 'r'], ['f', 'o', 'r'], [⟨['p', 'e', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'r', 'o', 'm', 'o', 'z', 'i', 'o', 'n', 'e'], ['p', 'r', 'o', 'm', 'o', 't', 'i', 'o', 'n'], [⟨['p', 'r', 'o', 'm', 'o', 'z', 'i', 'o', 'n', 'e'], ['p', 'r', 'o', 'm', 'o', 't', 'i', 'o', 'n'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .marginal
    contrasts := []
    readings := []
    spans := [⟨4, 1, "dative", some "tu"⟩, ⟨5, 1, "accusative", some "lei"⟩]
    paperFeatures := [] }

def ex_39 : Datum :=
  { id := "adamsonzompi2025_39"
    source := ⟨"adamson-zompi-2025", "(39)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Maria credeva che qualcuno Glie la avrebbe raccommandata per la promozione."
    glossedTokens := [("Maria", "Maria"), ("credeva", "believed.3SG"), ("che", "that"), ("qualcuno", "someone"), ("Glie", "LEI.DAT"), ("la", "3SG.F.ACC"), ("avrebbe", "have.CDL.3SG"), ("raccommandata", "recommended.F.SG"), ("per", "for"), ("la", "the"), ("promozione", "promotion")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['c', 'r', 'e', 'd', 'e', 'v', 'a'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd', '.', '3', 'S', 'G'], [⟨['c', 'r', 'e', 'd', 'e', 'v', 'a'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['q', 'u', 'a', 'l', 'c', 'u', 'n', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['q', 'u', 'a', 'l', 'c', 'u', 'n', 'o'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], [⟨['G', 'l', 'i', 'e'], ['L', 'E', 'I', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'v', 'r', 'e', 'b', 'b', 'e'], ['h', 'a', 'v', 'e', '.', 'C', 'D', 'L', '.', '3', 'S', 'G'], [⟨['a', 'v', 'r', 'e', 'b', 'b', 'e'], ['h', 'a', 'v', 'e', '.', 'C', 'D', 'L', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['r', 'a', 'c', 'c', 'o', 'm', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['r', 'a', 'c', 'c', 'o', 'm', 'm', 'a', 'n', 'd', 'a', 't', 'a'], ['r', 'e', 'c', 'o', 'm', 'm', 'e', 'n', 'd', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 'r'], ['f', 'o', 'r'], [⟨['p', 'e', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'r', 'o', 'm', 'o', 'z', 'i', 'o', 'n', 'e'], ['p', 'r', 'o', 'm', 'o', 't', 'i', 'o', 'n'], [⟨['p', 'r', 'o', 'm', 'o', 'z', 'i', 'o', 'n', 'e'], ['p', 'r', 'o', 'm', 'o', 't', 'i', 'o', 'n'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨4, 1, "dative", some "LEI"⟩, ⟨5, 1, "accusative", some "lei"⟩]
    paperFeatures := [] }

def ex_42 : Datum :=
  { id := "adamsonzompi2025_42"
    source := ⟨"adamson-zompi-2025", "(42)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1288"
    primaryText := "Yo la respeto (a usted)."
    glossedTokens := [("Yo", "1SG.NOM"), ("la", "USTED.ACC"), ("respeto", "respect.1SG"), ("a", "DOM"), ("usted", "USTED")]
    glossedWords := [⟨['Y', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['Y', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['l', 'a'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['r', 'e', 's', 'p', 'e', 't', 'o'], ['r', 'e', 's', 'p', 'e', 'c', 't', '.', '1', 'S', 'G'], [⟨['r', 'e', 's', 'p', 'e', 't', 'o'], ['r', 'e', 's', 'p', 'e', 'c', 't', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a'], ['D', 'O', 'M'], [⟨['a'], ['D', 'O', 'M'], none⟩]⟩, ⟨['u', 's', 't', 'e', 'd'], ['U', 'S', 'T', 'E', 'D'], [⟨['u', 's', 't', 'e', 'd'], ['U', 'S', 'T', 'E', 'D'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "USTED"⟩]
    paperFeatures := [] }

def ex_43 : Datum :=
  { id := "adamsonzompi2025_43"
    source := ⟨"adamson-zompi-2025", "(43)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1288"
    primaryText := "Se la presentaré (a los estudiantes)."
    glossedTokens := [("Se", "SE(=3PL.DAT)"), ("la", "3SG.F.ACC"), ("presentaré", "present.FUT.1SG"), ("a", "to"), ("los", "the"), ("estudiantes", "students")]
    glossedWords := [⟨['S', 'e'], ['S', 'E', '(', '=', '3', 'P', 'L', '.', 'D', 'A', 'T', ')'], []⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 'r', 'é'], ['p', 'r', 'e', 's', 'e', 'n', 't', '.', 'F', 'U', 'T', '.', '1', 'S', 'G'], [⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 'r', 'é'], ['p', 'r', 'e', 's', 'e', 'n', 't', '.', 'F', 'U', 'T', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['l', 'o', 's'], ['t', 'h', 'e'], [⟨['l', 'o', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e', 's'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e', 's'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "ellos"⟩, ⟨1, 1, "accusative", some "ella"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_43_usted : Datum :=
  { id := "adamsonzompi2025_43_usted"
    source := ⟨"adamson-zompi-2025", "(43)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1288"
    primaryText := "Se la presentaré (a los estudiantes)."
    glossedTokens := [("Se", "SE(=3PL.DAT)"), ("la", "USTED.ACC"), ("presentaré", "present.FUT.1SG"), ("a", "to"), ("los", "the"), ("estudiantes", "students")]
    glossedWords := [⟨['S', 'e'], ['S', 'E', '(', '=', '3', 'P', 'L', '.', 'D', 'A', 'T', ')'], []⟩, ⟨['l', 'a'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 'r', 'é'], ['p', 'r', 'e', 's', 'e', 'n', 't', '.', 'F', 'U', 'T', '.', '1', 'S', 'G'], [⟨['p', 'r', 'e', 's', 'e', 'n', 't', 'a', 'r', 'é'], ['p', 'r', 'e', 's', 'e', 'n', 't', '.', 'F', 'U', 'T', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['l', 'o', 's'], ['t', 'h', 'e'], [⟨['l', 'o', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e', 's'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e', 's'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "ellos"⟩, ⟨1, 1, "accusative", some "USTED"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_44a : Datum :=
  { id := "adamsonzompi2025_44a"
    source := ⟨"adamson-zompi-2025", "(44a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1288"
    primaryText := "Yo se lo encomendé (con la esperanza de que lo cuidara bien)."
    glossedTokens := [("Yo", "1SG.NOM"), ("se", "USTED.DAT"), ("lo", "3SG.M.ACC"), ("encomendé", "entrust.PST.1SG"), ("con", "with"), ("la", "the"), ("esperanza", "hope"), ("de", "of"), ("que", "that"), ("lo", "3SG.M.ACC"), ("cuidara", "take.care.SBJV.IMPF.3SG"), ("bien", "well")]
    glossedWords := [⟨['Y', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['Y', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e'], ['U', 'S', 'T', 'E', 'D', '.', 'D', 'A', 'T'], [⟨['s', 'e'], ['U', 'S', 'T', 'E', 'D', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['e', 'n', 'c', 'o', 'm', 'e', 'n', 'd', 'é'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'P', 'S', 'T', '.', '1', 'S', 'G'], [⟨['e', 'n', 'c', 'o', 'm', 'e', 'n', 'd', 'é'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'P', 'S', 'T', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 'n'], ['w', 'i', 't', 'h'], [⟨['c', 'o', 'n'], ['w', 'i', 't', 'h'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['e', 's', 'p', 'e', 'r', 'a', 'n', 'z', 'a'], ['h', 'o', 'p', 'e'], [⟨['e', 's', 'p', 'e', 'r', 'a', 'n', 'z', 'a'], ['h', 'o', 'p', 'e'], none⟩]⟩, ⟨['d', 'e'], ['o', 'f'], [⟨['d', 'e'], ['o', 'f'], none⟩]⟩, ⟨['q', 'u', 'e'], ['t', 'h', 'a', 't'], [⟨['q', 'u', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['3', 'S', 'G', '.', 'M', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['c', 'u', 'i', 'd', 'a', 'r', 'a'], ['t', 'a', 'k', 'e', '.', 'c', 'a', 'r', 'e', '.', 'S', 'B', 'J', 'V', '.', 'I', 'M', 'P', 'F', '.', '3', 'S', 'G'], [⟨['c', 'u', 'i', 'd', 'a', 'r', 'a'], ['t', 'a', 'k', 'e', '.', 'c', 'a', 'r', 'e', '.', 'S', 'B', 'J', 'V', '.', 'I', 'M', 'P', 'F', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['b', 'i', 'e', 'n'], ['w', 'e', 'l', 'l'], [⟨['b', 'i', 'e', 'n'], ['w', 'e', 'l', 'l'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "dative", some "USTED"⟩, ⟨2, 1, "accusative", some "el"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_44b : Datum :=
  { id := "adamsonzompi2025_44b"
    source := ⟨"adamson-zompi-2025", "(44b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1288"
    primaryText := "Yo se lo encomendé (con la esperanza de que lo cuidara bien)."
    glossedTokens := [("Yo", "1SG.NOM"), ("se", "3SG.DAT"), ("lo", "USTED.ACC"), ("encomendé", "entrust.PST.1SG"), ("con", "with"), ("la", "the"), ("esperanza", "hope"), ("de", "of"), ("que", "that"), ("lo", "USTED.ACC"), ("cuidara", "take.care.SBJV.IMPF.3SG"), ("bien", "well")]
    glossedWords := [⟨['Y', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['Y', 'o'], ['1', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['s', 'e'], ['3', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'o'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['e', 'n', 'c', 'o', 'm', 'e', 'n', 'd', 'é'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'P', 'S', 'T', '.', '1', 'S', 'G'], [⟨['e', 'n', 'c', 'o', 'm', 'e', 'n', 'd', 'é'], ['e', 'n', 't', 'r', 'u', 's', 't', '.', 'P', 'S', 'T', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 'n'], ['w', 'i', 't', 'h'], [⟨['c', 'o', 'n'], ['w', 'i', 't', 'h'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['e', 's', 'p', 'e', 'r', 'a', 'n', 'z', 'a'], ['h', 'o', 'p', 'e'], [⟨['e', 's', 'p', 'e', 'r', 'a', 'n', 'z', 'a'], ['h', 'o', 'p', 'e'], none⟩]⟩, ⟨['d', 'e'], ['o', 'f'], [⟨['d', 'e'], ['o', 'f'], none⟩]⟩, ⟨['q', 'u', 'e'], ['t', 'h', 'a', 't'], [⟨['q', 'u', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['l', 'o'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], [⟨['l', 'o'], ['U', 'S', 'T', 'E', 'D', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['c', 'u', 'i', 'd', 'a', 'r', 'a'], ['t', 'a', 'k', 'e', '.', 'c', 'a', 'r', 'e', '.', 'S', 'B', 'J', 'V', '.', 'I', 'M', 'P', 'F', '.', '3', 'S', 'G'], [⟨['c', 'u', 'i', 'd', 'a', 'r', 'a'], ['t', 'a', 'k', 'e', '.', 'c', 'a', 'r', 'e', '.', 'S', 'B', 'J', 'V', '.', 'I', 'M', 'P', 'F', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['b', 'i', 'e', 'n'], ['w', 'e', 'l', 'l'], [⟨['b', 'i', 'e', 'n'], ['w', 'e', 'l', 'l'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "dative", some "el"⟩, ⟨2, 1, "accusative", some "USTED"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_45a : Datum :=
  { id := "adamsonzompi2025_45a"
    source := ⟨"adamson-zompi-2025", "(45a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Sie sind nett."
    glossedTokens := [("Sie", "3PL.NOM"), ("sind", "be.3PL"), ("nett", "nice")]
    glossedWords := [⟨['S', 'i', 'e'], ['3', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['S', 'i', 'e'], ['3', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], [⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], [⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "sie"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_45a_2sg : Datum :=
  { id := "adamsonzompi2025_45a_2sg"
    source := ⟨"adamson-zompi-2025", "(45a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Sie bist nett."
    glossedTokens := [("Sie", "3PL.NOM"), ("bist", "be.2SG"), ("nett", "nice")]
    glossedWords := [⟨['S', 'i', 'e'], ['3', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['S', 'i', 'e'], ['3', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['b', 'i', 's', 't'], ['b', 'e', '.', '2', 'S', 'G'], [⟨['b', 'i', 's', 't'], ['b', 'e', '.', '2', 'S', 'G'], none⟩]⟩, ⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], [⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "sie"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_45b : Datum :=
  { id := "adamsonzompi2025_45b"
    source := ⟨"adamson-zompi-2025", "(45b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Sie sind nett."
    glossedTokens := [("Sie", "SIE.NOM"), ("sind", "be.3PL"), ("nett", "nice")]
    glossedWords := [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], [⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], [⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "SIE"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_45b_2sg : Datum :=
  { id := "adamsonzompi2025_45b_2sg"
    source := ⟨"adamson-zompi-2025", "(45b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Sie bist nett."
    glossedTokens := [("Sie", "SIE.NOM"), ("bist", "be.2SG"), ("nett", "nice")]
    glossedWords := [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['b', 'i', 's', 't'], ['b', 'e', '.', '2', 'S', 'G'], [⟨['b', 'i', 's', 't'], ['b', 'e', '.', '2', 'S', 'G'], none⟩]⟩, ⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], [⟨['n', 'e', 't', 't'], ['n', 'i', 'c', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "SIE"⟩, ⟨1, 1, "target", none⟩]
    paperFeatures := [("environment", "subject-verb agreement")] }

def ex_46a : Datum :=
  { id := "adamsonzompi2025_46a"
    source := ⟨"adamson-zompi-2025", "(46a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "dass es ihm der Fritz gegeben hat"
    glossedTokens := [("dass", "that"), ("es", "3SG.N.NOM"), ("ihm", "3SG.M.DAT"), ("der", "the.NOM"), ("Fritz", "Fritz"), ("gegeben", "given"), ("hat", "have.3SG")]
    glossedWords := [⟨['d', 'a', 's', 's'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 's', 's'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['e', 's'], ['3', 'S', 'G', '.', 'N', '.', 'N', 'O', 'M'], [⟨['e', 's'], ['3', 'S', 'G', '.', 'N', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], [⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['d', 'e', 'r'], ['t', 'h', 'e', '.', 'N', 'O', 'M'], [⟨['d', 'e', 'r'], ['t', 'h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z'], [⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z'], none⟩]⟩, ⟨['g', 'e', 'g', 'e', 'b', 'e', 'n'], ['g', 'i', 'v', 'e', 'n'], [⟨['g', 'e', 'g', 'e', 'b', 'e', 'n'], ['g', 'i', 'v', 'e', 'n'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], [⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "es"⟩, ⟨2, 1, "dative", some "er"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_46b : Datum :=
  { id := "adamsonzompi2025_46b"
    source := ⟨"adamson-zompi-2025", "(46b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "weil dich ihm irgendwer vorgestellt hat"
    glossedTokens := [("weil", "because"), ("dich", "2SG.ACC"), ("ihm", "3SG.M.DAT"), ("irgendwer", "someone.NOM"), ("vorgestellt", "introduced"), ("hat", "have.3SG")]
    glossedWords := [⟨['w', 'e', 'i', 'l'], ['b', 'e', 'c', 'a', 'u', 's', 'e'], [⟨['w', 'e', 'i', 'l'], ['b', 'e', 'c', 'a', 'u', 's', 'e'], none⟩]⟩, ⟨['d', 'i', 'c', 'h'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['d', 'i', 'c', 'h'], ['2', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], [⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['i', 'r', 'g', 'e', 'n', 'd', 'w', 'e', 'r'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'N', 'O', 'M'], [⟨['i', 'r', 'g', 'e', 'n', 'd', 'w', 'e', 'r'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['v', 'o', 'r', 'g', 'e', 's', 't', 'e', 'l', 'l', 't'], ['i', 'n', 't', 'r', 'o', 'd', 'u', 'c', 'e', 'd'], [⟨['v', 'o', 'r', 'g', 'e', 's', 't', 'e', 'l', 'l', 't'], ['i', 'n', 't', 'r', 'o', 'd', 'u', 'c', 'e', 'd'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], [⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "accusative", some "du"⟩, ⟨2, 1, "dative", some "er"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_47 : Datum :=
  { id := "adamsonzompi2025_47"
    source := ⟨"adamson-zompi-2025", "(47)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Wer Maria und Johanna liebt, hat auch Angst, dass sie ihm jemand wegnehmen könnte."
    glossedTokens := [("Wer", "who.NOM"), ("Maria", "Maria"), ("und", "and"), ("Johanna", "Johanna"), ("liebt", "love.3SG"), ("hat", "have.3SG"), ("auch", "also"), ("Angst", "fear"), ("dass", "that"), ("sie", "3PL.ACC"), ("ihm", "3SG.M.DAT"), ("jemand", "someone.NOM"), ("wegnehmen", "take.away"), ("könnte", "could.3SG")]
    glossedWords := [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['J', 'o', 'h', 'a', 'n', 'n', 'a'], ['J', 'o', 'h', 'a', 'n', 'n', 'a'], [⟨['J', 'o', 'h', 'a', 'n', 'n', 'a'], ['J', 'o', 'h', 'a', 'n', 'n', 'a'], none⟩]⟩, ⟨['l', 'i', 'e', 'b', 't'], ['l', 'o', 'v', 'e', '.', '3', 'S', 'G'], [⟨['l', 'i', 'e', 'b', 't'], ['l', 'o', 'v', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], [⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['a', 'u', 'c', 'h'], ['a', 'l', 's', 'o'], [⟨['a', 'u', 'c', 'h'], ['a', 'l', 's', 'o'], none⟩]⟩, ⟨['A', 'n', 'g', 's', 't'], ['f', 'e', 'a', 'r'], [⟨['A', 'n', 'g', 's', 't'], ['f', 'e', 'a', 'r'], none⟩]⟩, ⟨['d', 'a', 's', 's'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 's', 's'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['3', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['s', 'i', 'e'], ['3', 'P', 'L', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], [⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['j', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'N', 'O', 'M'], [⟨['j', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['w', 'e', 'g', 'n', 'e', 'h', 'm', 'e', 'n'], ['t', 'a', 'k', 'e', '.', 'a', 'w', 'a', 'y'], [⟨['w', 'e', 'g', 'n', 'e', 'h', 'm', 'e', 'n'], ['t', 'a', 'k', 'e', '.', 'a', 'w', 'a', 'y'], none⟩]⟩, ⟨['k', 'ö', 'n', 'n', 't', 'e'], ['c', 'o', 'u', 'l', 'd', '.', '3', 'S', 'G'], [⟨['k', 'ö', 'n', 'n', 't', 'e'], ['c', 'o', 'u', 'l', 'd', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨9, 1, "accusative", some "sie"⟩, ⟨10, 1, "dative", some "er"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_48 : Datum :=
  { id := "adamsonzompi2025_48"
    source := ⟨"adamson-zompi-2025", "(48)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Wer Sie liebt, hat auch Angst, dass Sie ihm jemand wegnehmen könnte."
    glossedTokens := [("Wer", "who.NOM"), ("Sie", "SIE.ACC"), ("liebt", "love.3SG"), ("hat", "have.3SG"), ("auch", "also"), ("Angst", "fear"), ("dass", "that"), ("Sie", "SIE.ACC"), ("ihm", "3SG.M.DAT"), ("jemand", "someone.NOM"), ("wegnehmen", "take.away"), ("könnte", "could.3SG")]
    glossedWords := [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'A', 'C', 'C'], [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['l', 'i', 'e', 'b', 't'], ['l', 'o', 'v', 'e', '.', '3', 'S', 'G'], [⟨['l', 'i', 'e', 'b', 't'], ['l', 'o', 'v', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], [⟨['h', 'a', 't'], ['h', 'a', 'v', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['a', 'u', 'c', 'h'], ['a', 'l', 's', 'o'], [⟨['a', 'u', 'c', 'h'], ['a', 'l', 's', 'o'], none⟩]⟩, ⟨['A', 'n', 'g', 's', 't'], ['f', 'e', 'a', 'r'], [⟨['A', 'n', 'g', 's', 't'], ['f', 'e', 'a', 'r'], none⟩]⟩, ⟨['d', 'a', 's', 's'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 's', 's'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'A', 'C', 'C'], [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], [⟨['i', 'h', 'm'], ['3', 'S', 'G', '.', 'M', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['j', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'N', 'O', 'M'], [⟨['j', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['w', 'e', 'g', 'n', 'e', 'h', 'm', 'e', 'n'], ['t', 'a', 'k', 'e', '.', 'a', 'w', 'a', 'y'], [⟨['w', 'e', 'g', 'n', 'e', 'h', 'm', 'e', 'n'], ['t', 'a', 'k', 'e', '.', 'a', 'w', 'a', 'y'], none⟩]⟩, ⟨['k', 'ö', 'n', 'n', 't', 'e'], ['c', 'o', 'u', 'l', 'd', '.', '3', 'S', 'G'], [⟨['k', 'ö', 'n', 'n', 't', 'e'], ['c', 'o', 'u', 'l', 'd', '.', '3', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .questionable
    alsoJudged := [.ungrammatical]
    contrasts := []
    readings := []
    spans := [⟨7, 1, "accusative", some "SIE"⟩, ⟨8, 1, "dative", some "er"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_49a : Datum :=
  { id := "adamsonzompi2025_49a"
    source := ⟨"adamson-zompi-2025", "(49a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Du bist Martin."
    glossedTokens := [("Du", "2SG.NOM"), ("bist", "be.2SG"), ("Martin", "Martin")]
    glossedWords := [⟨['D', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['D', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['b', 'i', 's', 't'], ['b', 'e', '.', '2', 'S', 'G'], [⟨['b', 'i', 's', 't'], ['b', 'e', '.', '2', 'S', 'G'], none⟩]⟩, ⟨['M', 'a', 'r', 't', 'i', 'n'], ['M', 'a', 'r', 't', 'i', 'n'], [⟨['M', 'a', 'r', 't', 'i', 'n'], ['M', 'a', 'r', 't', 'i', 'n'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", some "du"⟩, ⟨1, 1, "target", none⟩, ⟨2, 1, "predicate", none⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_49b : Datum :=
  { id := "adamsonzompi2025_49b"
    source := ⟨"adamson-zompi-2025", "(49b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Martin ist du."
    glossedTokens := [("Martin", "Martin"), ("ist", "be.3SG"), ("du", "2SG.NOM")]
    glossedWords := [⟨['M', 'a', 'r', 't', 'i', 'n'], ['M', 'a', 'r', 't', 'i', 'n'], [⟨['M', 'a', 'r', 't', 'i', 'n'], ['M', 'a', 'r', 't', 'i', 'n'], none⟩]⟩, ⟨['i', 's', 't'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['i', 's', 't'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['d', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['d', 'u'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", none⟩, ⟨1, 1, "target", none⟩, ⟨2, 1, "predicate", some "du"⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_50a : Datum :=
  { id := "adamsonzompi2025_50a"
    source := ⟨"adamson-zompi-2025", "(50a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Die Kinder sind der Baum."
    glossedTokens := [("Die", "the.PL"), ("Kinder", "child.PL"), ("sind", "be.3PL"), ("der", "the.SG"), ("Baum", "tree")]
    glossedWords := [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['K', 'i', 'n', 'd', 'e', 'r'], ['c', 'h', 'i', 'l', 'd', '.', 'P', 'L'], [⟨['K', 'i', 'n', 'd', 'e', 'r'], ['c', 'h', 'i', 'l', 'd', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], [⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['d', 'e', 'r'], ['t', 'h', 'e', '.', 'S', 'G'], [⟨['d', 'e', 'r'], ['t', 'h', 'e', '.', 'S', 'G'], none⟩]⟩, ⟨['B', 'a', 'u', 'm'], ['t', 'r', 'e', 'e'], [⟨['B', 'a', 'u', 'm'], ['t', 'r', 'e', 'e'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 2, "subject", none⟩, ⟨2, 1, "target", none⟩, ⟨3, 2, "predicate", none⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_50b : Datum :=
  { id := "adamsonzompi2025_50b"
    source := ⟨"adamson-zompi-2025", "(50b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Maria ist die Bäume."
    glossedTokens := [("Maria", "Maria"), ("ist", "be.3SG"), ("die", "the.PL"), ("Bäume", "tree.PL")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['i', 's', 't'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['i', 's', 't'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['d', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], [⟨['d', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['B', 'ä', 'u', 'm', 'e'], ['t', 'r', 'e', 'e', '.', 'P', 'L'], [⟨['B', 'ä', 'u', 'm', 'e'], ['t', 'r', 'e', 'e', '.', 'P', 'L'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", none⟩, ⟨1, 1, "target", none⟩, ⟨2, 2, "predicate", none⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_52 : Datum :=
  { id := "adamsonzompi2025_52"
    source := ⟨"adamson-zompi-2025", "(52)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Die Zwillinge sind sie."
    glossedTokens := [("Die", "the.PL"), ("Zwillinge", "twin.PL"), ("sind", "be.3PL"), ("sie", "3PL.NOM")]
    glossedWords := [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['Z', 'w', 'i', 'l', 'l', 'i', 'n', 'g', 'e'], ['t', 'w', 'i', 'n', '.', 'P', 'L'], [⟨['Z', 'w', 'i', 'l', 'l', 'i', 'n', 'g', 'e'], ['t', 'w', 'i', 'n', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], [⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['s', 'i', 'e'], ['3', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['s', 'i', 'e'], ['3', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 2, "subject", none⟩, ⟨2, 1, "target", none⟩, ⟨3, 1, "predicate", some "sie"⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_52_2pl : Datum :=
  { id := "adamsonzompi2025_52_2pl"
    source := ⟨"adamson-zompi-2025", "(52)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Die Zwillinge sind ihr."
    glossedTokens := [("Die", "the.PL"), ("Zwillinge", "twin.PL"), ("sind", "be.3PL"), ("ihr", "2PL.NOM")]
    glossedWords := [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['Z', 'w', 'i', 'l', 'l', 'i', 'n', 'g', 'e'], ['t', 'w', 'i', 'n', '.', 'P', 'L'], [⟨['Z', 'w', 'i', 'l', 'l', 'i', 'n', 'g', 'e'], ['t', 'w', 'i', 'n', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], [⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['i', 'h', 'r'], ['2', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['i', 'h', 'r'], ['2', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 2, "subject", none⟩, ⟨2, 1, "target", none⟩, ⟨3, 1, "predicate", some "ihr"⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_53 : Datum :=
  { id := "adamsonzompi2025_53"
    source := ⟨"adamson-zompi-2025", "(53)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Die Zwillinge sind Sie."
    glossedTokens := [("Die", "the.PL"), ("Zwillinge", "twin.PL"), ("sind", "be.3PL"), ("Sie", "SIE.NOM")]
    glossedWords := [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], [⟨['D', 'i', 'e'], ['t', 'h', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['Z', 'w', 'i', 'l', 'l', 'i', 'n', 'g', 'e'], ['t', 'w', 'i', 'n', '.', 'P', 'L'], [⟨['Z', 'w', 'i', 'l', 'l', 'i', 'n', 'g', 'e'], ['t', 'w', 'i', 'n', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], [⟨['s', 'i', 'n', 'd'], ['b', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 2, "subject", none⟩, ⟨2, 1, "target", none⟩, ⟨3, 1, "predicate", some "SIE"⟩]
    paperFeatures := [("environment", "assumed identity")] }

def fn27i : Datum :=
  { id := "adamsonzompi2025_fn27i"
    source := ⟨"adamson-zompi-2025", "fn. 27 (i)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1295"
    primaryText := "Maria ist Sie."
    glossedTokens := [("Maria", "Maria"), ("ist", "be.3SG"), ("Sie", "SIE.NOM")]
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['i', 's', 't'], ['b', 'e', '.', '3', 'S', 'G'], [⟨['i', 's', 't'], ['b', 'e', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], [⟨['S', 'i', 'e'], ['S', 'I', 'E', '.', 'N', 'O', 'M'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "subject", none⟩, ⟨1, 1, "target", none⟩, ⟨2, 1, "predicate", some "SIE"⟩]
    paperFeatures := [("environment", "assumed identity")] }

def ex_55b : Datum :=
  { id := "adamsonzompi2025_55b"
    source := ⟨"adamson-zompi-2025", "(55b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Me la hanno affidata."
    glossedTokens := [("Me", "1SG"), ("la", "3SG.F.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG")]
    glossedWords := [⟨['M', 'e'], ['1', 'S', 'G'], [⟨['M', 'e'], ['1', 'S', 'G'], none⟩]⟩, ⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], [⟨['l', 'a'], ['3', 'S', 'G', '.', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "io"⟩, ⟨1, 1, "accusative", some "lei"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def ex_56 : Datum :=
  { id := "adamsonzompi2025_56"
    source := ⟨"adamson-zompi-2025", "(56)"⟩
    reportedIn := none
    method := some .elicitation
    language := "ital1282"
    primaryText := "Me La hanno affidata."
    glossedTokens := [("Me", "1SG.DAT"), ("La", "LEI.ACC"), ("hanno", "have.3PL"), ("affidata", "entrusted.F.SG")]
    glossedWords := [⟨['M', 'e'], ['1', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['M', 'e'], ['1', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], [⟨['L', 'a'], ['L', 'E', 'I', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], [⟨['h', 'a', 'n', 'n', 'o'], ['h', 'a', 'v', 'e', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], [⟨['a', 'f', 'f', 'i', 'd', 'a', 't', 'a'], ['e', 'n', 't', 'r', 'u', 's', 't', 'e', 'd', '.', 'F', '.', 'S', 'G'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := "Addressed to Dottor Biagi."
    judgment := .marginal
    contrasts := []
    readings := []
    spans := [⟨0, 1, "dative", some "io"⟩, ⟨1, 1, "accusative", some "LEI"⟩]
    paperFeatures := [("environment", "clitic cluster")] }

def all : List Datum := [ex_2a, ex_2b, ex_3a, ex_4a, ex_4b, ex_5a, ex_5b, ex_6, ex_7a, ex_7a_3sg, ex_7b, ex_7b_2sg, ex_8a, ex_8a_2sg, ex_9a, ex_9a_si, ex_9b, ex_9b_ti, ex_10, ex_10_ti, ex_11a, ex_11a_loc, ex_11b, ex_11b_acc, ex_11c, ex_11c_acc, ex_12a, ex_12a_m, ex_12b, ex_12b_m, ex_13a, ex_13a_m, ex_13b, ex_13b_m, ex_14, ex_14_m, n14ia, n14ia_f, n14ib, n14ib_f, ex_16, ex_17, ex_18, ex_19a, ex_19b, ex_20a, ex_20b, ex_21a, ex_21b, ex_24, ex_24_2sg, ex_25, ex_26, ex_27, ex_28, ex_29a, ex_29b, ex_30, ex_30_3pl, ex_31, ex_31_2pl, ex_32, ex_32_2pl, ex_37, ex_38, ex_39, ex_42, ex_43, ex_43_usted, ex_44a, ex_44b, ex_45a, ex_45a_2sg, ex_45b, ex_45b_2sg, ex_46a, ex_46b, ex_47, ex_48, ex_49a, ex_49b, ex_50a, ex_50b, ex_52, ex_52_2pl, ex_53, fn27i, ex_55b, ex_56]

/-- The configurations in which the paper tests what a polite pronoun patterns with. -/
inductive Environment where
  /-- subject-verb agreement: a finite verb with a pronominal subject -/
  | verb
  /-- reflexive binding: a reflexive clitic with a pronominal antecedent -/
  | reflexive
  /-- clitic order: an accusative clitic beside the locative clitic -/
  | order
  /-- participle agreement: a past participle after an accusative clitic -/
  | participle
  /-- predicative adjective: a predicative adjective with a pronominal subject -/
  | adjective
  /-- clitic cluster: a dative and an accusative weak pronoun in one cluster -/
  | cluster
  /-- faire infinitif: a causative with a dative causee and an accusative clitic -/
  | causative
  /-- resolved agreement: a finite verb with a coordinate subject -/
  | coordination
  /-- assumed identity: a copular sentence in which the subject takes on the role of the predicate -/
  | identity
  /-- separated objects: two objects of which one is stressed or the dative is in a prepositional phrase -/
  | separated
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `environment`. -/
def environment (e : Datum) : Option Environment :=
  e.parse? "environment" [("subject-verb agreement", .verb), ("reflexive binding", .reflexive),
    ("clitic order", .order), ("participle agreement", .participle),
    ("predicative adjective", .adjective), ("clitic cluster", .cluster),
    ("faire infinitif", .causative), ("resolved agreement", .coordination),
    ("assumed identity", .identity), ("separated objects", .separated)]

/-- The gender with which the person the pronoun refers to identifies. -/
inductive Referent where
  /-- male: a male-identifying person -/
  | male
  /-- female: a female-identifying person -/
  | female
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `referent`. -/
def referent (e : Datum) : Option Referent :=
  e.parse? "referent" [("male", .male), ("female", .female)]

/-- The labels of the spans the rows mark. -/
inductive SpanLabel where
  /-- subject: the subject, an unpronounced one as a span of no words -/
  | subject
  /-- target: the verb, participle or adjective whose agreement is under test -/
  | target
  /-- reflexive: the reflexive clitic -/
  | reflexive
  /-- accusative: the direct object -/
  | accusative
  /-- dative: the indirect object, or the causee of a causative -/
  | dative
  /-- locative: the locative clitic -/
  | locative
  /-- conjunct: a conjunct of the subject -/
  | conjunct
  /-- predicate: the predicate nominal of a copular sentence -/
  | predicate
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option SpanLabel :=
  List.lookup p.label [("subject", .subject), ("target", .target), ("reflexive", .reflexive), ("accusative", .accusative), ("dative", .dative), ("locative", .locative), ("conjunct", .conjunct), ("predicate", .predicate)]

/-- The pronouns under test, each the name of its series of forms. -/
inductive Lexeme where
  /-- io: Italian *io* 'I' -/
  | io
  /-- tu: Italian *tu* 'you' -/
  | tu
  /-- lui: Italian *lui* 'he' -/
  | lui
  /-- lei: Italian *lei* 'she' -/
  | lei
  /-- LEI: Italian polite *Lei* 'you' -/
  | leiPolite
  /-- tiRefl: the Italian second person singular reflexive *ti* -/
  | tiRefl
  /-- si: the Italian third person reflexive *si* -/
  | si
  /-- el: Spanish *él* 'he' -/
  | el
  /-- ella: Spanish *ella* 'she' -/
  | ella
  /-- ellos: Spanish *ellos* 'they' -/
  | ellos
  /-- USTED: Spanish polite *usted* 'you' -/
  | usted
  /-- du: German *du* 'you' -/
  | du
  /-- er: German *er* 'he' -/
  | er
  /-- es: German *es* 'it' -/
  | es
  /-- ihr: German *ihr* 'you', plural -/
  | ihr
  /-- sie: German *sie* 'they' -/
  | sie
  /-- SIE: German polite *Sie* 'you' -/
  | siePolite
  deriving DecidableEq, Repr, Fintype

/-- The lexeme a span is a form of, where it names a declared one. -/
def lexeme? (p : Datum.Span) : Option Lexeme :=
  p.lexeme.bind (List.lookup · [("io", .io), ("tu", .tu), ("lui", .lui), ("lei", .lei), ("LEI", .leiPolite), ("tiRefl", .tiRefl), ("si", .si), ("el", .el), ("ella", .ella), ("ellos", .ellos), ("USTED", .usted), ("du", .du), ("er", .er), ("es", .es), ("ihr", .ihr), ("sie", .sie), ("SIE", .siePolite)])

/-- The examples of the paper on polite pronouns. -/
inductive Example where
  | ex_2a
  | ex_2b
  | ex_3a
  | ex_4a
  | ex_4b
  | ex_5a
  | ex_5b
  | ex_6
  | ex_7a
  | ex_7a_3sg
  | ex_7b
  | ex_7b_2sg
  | ex_8a
  | ex_8a_2sg
  | ex_9a
  | ex_9a_si
  | ex_9b
  | ex_9b_ti
  | ex_10
  | ex_10_ti
  | ex_11a
  | ex_11a_loc
  | ex_11b
  | ex_11b_acc
  | ex_11c
  | ex_11c_acc
  | ex_12a
  | ex_12a_m
  | ex_12b
  | ex_12b_m
  | ex_13a
  | ex_13a_m
  | ex_13b
  | ex_13b_m
  | ex_14
  | ex_14_m
  | n14ia
  | n14ia_f
  | n14ib
  | n14ib_f
  | ex_16
  | ex_17
  | ex_18
  | ex_19a
  | ex_19b
  | ex_20a
  | ex_20b
  | ex_21a
  | ex_21b
  | ex_24
  | ex_24_2sg
  | ex_25
  | ex_26
  | ex_27
  | ex_28
  | ex_29a
  | ex_29b
  | ex_30
  | ex_30_3pl
  | ex_31
  | ex_31_2pl
  | ex_32
  | ex_32_2pl
  | ex_37
  | ex_38
  | ex_39
  | ex_42
  | ex_43
  | ex_43_usted
  | ex_44a
  | ex_44b
  | ex_45a
  | ex_45a_2sg
  | ex_45b
  | ex_45b_2sg
  | ex_46a
  | ex_46b
  | ex_47
  | ex_48
  | ex_49a
  | ex_49b
  | ex_50a
  | ex_50b
  | ex_52
  | ex_52_2pl
  | ex_53
  | fn27i
  | ex_55b
  | ex_56
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_2a, .ex_2b, .ex_3a, .ex_4a, .ex_4b, .ex_5a, .ex_5b, .ex_6, .ex_7a, .ex_7a_3sg, .ex_7b,
    .ex_7b_2sg, .ex_8a, .ex_8a_2sg, .ex_9a, .ex_9a_si, .ex_9b, .ex_9b_ti, .ex_10, .ex_10_ti,
    .ex_11a, .ex_11a_loc, .ex_11b, .ex_11b_acc, .ex_11c, .ex_11c_acc, .ex_12a, .ex_12a_m, .ex_12b,
    .ex_12b_m, .ex_13a, .ex_13a_m, .ex_13b, .ex_13b_m, .ex_14, .ex_14_m, .n14ia, .n14ia_f, .n14ib,
    .n14ib_f, .ex_16, .ex_17, .ex_18, .ex_19a, .ex_19b, .ex_20a, .ex_20b, .ex_21a, .ex_21b,
    .ex_24, .ex_24_2sg, .ex_25, .ex_26, .ex_27, .ex_28, .ex_29a, .ex_29b, .ex_30, .ex_30_3pl,
    .ex_31, .ex_31_2pl, .ex_32, .ex_32_2pl, .ex_37, .ex_38, .ex_39, .ex_42, .ex_43, .ex_43_usted,
    .ex_44a, .ex_44b, .ex_45a, .ex_45a_2sg, .ex_45b, .ex_45b_2sg, .ex_46a, .ex_46b, .ex_47,
    .ex_48, .ex_49a, .ex_49b, .ex_50a, .ex_50b, .ex_52, .ex_52_2pl, .ex_53, .fn27i, .ex_55b,
    .ex_56]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_2a => _root_.AdamsonZompi2025.Examples.ex_2a
  | .ex_2b => _root_.AdamsonZompi2025.Examples.ex_2b
  | .ex_3a => _root_.AdamsonZompi2025.Examples.ex_3a
  | .ex_4a => _root_.AdamsonZompi2025.Examples.ex_4a
  | .ex_4b => _root_.AdamsonZompi2025.Examples.ex_4b
  | .ex_5a => _root_.AdamsonZompi2025.Examples.ex_5a
  | .ex_5b => _root_.AdamsonZompi2025.Examples.ex_5b
  | .ex_6 => _root_.AdamsonZompi2025.Examples.ex_6
  | .ex_7a => _root_.AdamsonZompi2025.Examples.ex_7a
  | .ex_7a_3sg => _root_.AdamsonZompi2025.Examples.ex_7a_3sg
  | .ex_7b => _root_.AdamsonZompi2025.Examples.ex_7b
  | .ex_7b_2sg => _root_.AdamsonZompi2025.Examples.ex_7b_2sg
  | .ex_8a => _root_.AdamsonZompi2025.Examples.ex_8a
  | .ex_8a_2sg => _root_.AdamsonZompi2025.Examples.ex_8a_2sg
  | .ex_9a => _root_.AdamsonZompi2025.Examples.ex_9a
  | .ex_9a_si => _root_.AdamsonZompi2025.Examples.ex_9a_si
  | .ex_9b => _root_.AdamsonZompi2025.Examples.ex_9b
  | .ex_9b_ti => _root_.AdamsonZompi2025.Examples.ex_9b_ti
  | .ex_10 => _root_.AdamsonZompi2025.Examples.ex_10
  | .ex_10_ti => _root_.AdamsonZompi2025.Examples.ex_10_ti
  | .ex_11a => _root_.AdamsonZompi2025.Examples.ex_11a
  | .ex_11a_loc => _root_.AdamsonZompi2025.Examples.ex_11a_loc
  | .ex_11b => _root_.AdamsonZompi2025.Examples.ex_11b
  | .ex_11b_acc => _root_.AdamsonZompi2025.Examples.ex_11b_acc
  | .ex_11c => _root_.AdamsonZompi2025.Examples.ex_11c
  | .ex_11c_acc => _root_.AdamsonZompi2025.Examples.ex_11c_acc
  | .ex_12a => _root_.AdamsonZompi2025.Examples.ex_12a
  | .ex_12a_m => _root_.AdamsonZompi2025.Examples.ex_12a_m
  | .ex_12b => _root_.AdamsonZompi2025.Examples.ex_12b
  | .ex_12b_m => _root_.AdamsonZompi2025.Examples.ex_12b_m
  | .ex_13a => _root_.AdamsonZompi2025.Examples.ex_13a
  | .ex_13a_m => _root_.AdamsonZompi2025.Examples.ex_13a_m
  | .ex_13b => _root_.AdamsonZompi2025.Examples.ex_13b
  | .ex_13b_m => _root_.AdamsonZompi2025.Examples.ex_13b_m
  | .ex_14 => _root_.AdamsonZompi2025.Examples.ex_14
  | .ex_14_m => _root_.AdamsonZompi2025.Examples.ex_14_m
  | .n14ia => _root_.AdamsonZompi2025.Examples.n14ia
  | .n14ia_f => _root_.AdamsonZompi2025.Examples.n14ia_f
  | .n14ib => _root_.AdamsonZompi2025.Examples.n14ib
  | .n14ib_f => _root_.AdamsonZompi2025.Examples.n14ib_f
  | .ex_16 => _root_.AdamsonZompi2025.Examples.ex_16
  | .ex_17 => _root_.AdamsonZompi2025.Examples.ex_17
  | .ex_18 => _root_.AdamsonZompi2025.Examples.ex_18
  | .ex_19a => _root_.AdamsonZompi2025.Examples.ex_19a
  | .ex_19b => _root_.AdamsonZompi2025.Examples.ex_19b
  | .ex_20a => _root_.AdamsonZompi2025.Examples.ex_20a
  | .ex_20b => _root_.AdamsonZompi2025.Examples.ex_20b
  | .ex_21a => _root_.AdamsonZompi2025.Examples.ex_21a
  | .ex_21b => _root_.AdamsonZompi2025.Examples.ex_21b
  | .ex_24 => _root_.AdamsonZompi2025.Examples.ex_24
  | .ex_24_2sg => _root_.AdamsonZompi2025.Examples.ex_24_2sg
  | .ex_25 => _root_.AdamsonZompi2025.Examples.ex_25
  | .ex_26 => _root_.AdamsonZompi2025.Examples.ex_26
  | .ex_27 => _root_.AdamsonZompi2025.Examples.ex_27
  | .ex_28 => _root_.AdamsonZompi2025.Examples.ex_28
  | .ex_29a => _root_.AdamsonZompi2025.Examples.ex_29a
  | .ex_29b => _root_.AdamsonZompi2025.Examples.ex_29b
  | .ex_30 => _root_.AdamsonZompi2025.Examples.ex_30
  | .ex_30_3pl => _root_.AdamsonZompi2025.Examples.ex_30_3pl
  | .ex_31 => _root_.AdamsonZompi2025.Examples.ex_31
  | .ex_31_2pl => _root_.AdamsonZompi2025.Examples.ex_31_2pl
  | .ex_32 => _root_.AdamsonZompi2025.Examples.ex_32
  | .ex_32_2pl => _root_.AdamsonZompi2025.Examples.ex_32_2pl
  | .ex_37 => _root_.AdamsonZompi2025.Examples.ex_37
  | .ex_38 => _root_.AdamsonZompi2025.Examples.ex_38
  | .ex_39 => _root_.AdamsonZompi2025.Examples.ex_39
  | .ex_42 => _root_.AdamsonZompi2025.Examples.ex_42
  | .ex_43 => _root_.AdamsonZompi2025.Examples.ex_43
  | .ex_43_usted => _root_.AdamsonZompi2025.Examples.ex_43_usted
  | .ex_44a => _root_.AdamsonZompi2025.Examples.ex_44a
  | .ex_44b => _root_.AdamsonZompi2025.Examples.ex_44b
  | .ex_45a => _root_.AdamsonZompi2025.Examples.ex_45a
  | .ex_45a_2sg => _root_.AdamsonZompi2025.Examples.ex_45a_2sg
  | .ex_45b => _root_.AdamsonZompi2025.Examples.ex_45b
  | .ex_45b_2sg => _root_.AdamsonZompi2025.Examples.ex_45b_2sg
  | .ex_46a => _root_.AdamsonZompi2025.Examples.ex_46a
  | .ex_46b => _root_.AdamsonZompi2025.Examples.ex_46b
  | .ex_47 => _root_.AdamsonZompi2025.Examples.ex_47
  | .ex_48 => _root_.AdamsonZompi2025.Examples.ex_48
  | .ex_49a => _root_.AdamsonZompi2025.Examples.ex_49a
  | .ex_49b => _root_.AdamsonZompi2025.Examples.ex_49b
  | .ex_50a => _root_.AdamsonZompi2025.Examples.ex_50a
  | .ex_50b => _root_.AdamsonZompi2025.Examples.ex_50b
  | .ex_52 => _root_.AdamsonZompi2025.Examples.ex_52
  | .ex_52_2pl => _root_.AdamsonZompi2025.Examples.ex_52_2pl
  | .ex_53 => _root_.AdamsonZompi2025.Examples.ex_53
  | .fn27i => _root_.AdamsonZompi2025.Examples.fn27i
  | .ex_55b => _root_.AdamsonZompi2025.Examples.ex_55b
  | .ex_56 => _root_.AdamsonZompi2025.Examples.ex_56

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.AdamsonZompi2025.Examples.all := rfl

/-- The value the example records under `environment`. -/
def Example.environment : Example → Option Environment
  | .ex_2a => some .cluster
  | .ex_2b => some .cluster
  | .ex_3a => some .cluster
  | .ex_4a => some .cluster
  | .ex_4b => some .cluster
  | .ex_5a => some .separated
  | .ex_5b => some .separated
  | .ex_6 => some .cluster
  | .ex_7a => some .verb
  | .ex_7a_3sg => some .verb
  | .ex_7b => some .verb
  | .ex_7b_2sg => some .verb
  | .ex_8a => some .verb
  | .ex_8a_2sg => some .verb
  | .ex_9a => some .reflexive
  | .ex_9a_si => some .reflexive
  | .ex_9b => some .reflexive
  | .ex_9b_ti => some .reflexive
  | .ex_10 => some .reflexive
  | .ex_10_ti => some .reflexive
  | .ex_11a => some .order
  | .ex_11a_loc => some .order
  | .ex_11b => some .order
  | .ex_11b_acc => some .order
  | .ex_11c => some .order
  | .ex_11c_acc => some .order
  | .ex_12a => some .participle
  | .ex_12a_m => some .participle
  | .ex_12b => some .participle
  | .ex_12b_m => some .participle
  | .ex_13a => some .participle
  | .ex_13a_m => some .participle
  | .ex_13b => some .participle
  | .ex_13b_m => some .participle
  | .ex_14 => some .participle
  | .ex_14_m => some .participle
  | .n14ia => some .adjective
  | .n14ia_f => some .adjective
  | .n14ib => some .adjective
  | .n14ib_f => some .adjective
  | .ex_16 => some .cluster
  | .ex_17 => some .cluster
  | .ex_18 => some .cluster
  | .ex_19a => some .cluster
  | .ex_19b => some .cluster
  | .ex_20a => some .cluster
  | .ex_20b => some .cluster
  | .ex_21a => some .separated
  | .ex_21b => some .separated
  | .ex_24 => some .causative
  | .ex_24_2sg => some .causative
  | .ex_25 => some .causative
  | .ex_26 => some .separated
  | .ex_27 => some .cluster
  | .ex_28 => some .causative
  | .ex_29a => some .cluster
  | .ex_29b => some .causative
  | .ex_30 => some .coordination
  | .ex_30_3pl => some .coordination
  | .ex_31 => some .coordination
  | .ex_31_2pl => some .coordination
  | .ex_32 => some .coordination
  | .ex_32_2pl => some .coordination
  | .ex_37 => none
  | .ex_38 => none
  | .ex_39 => none
  | .ex_42 => none
  | .ex_43 => some .cluster
  | .ex_43_usted => some .cluster
  | .ex_44a => some .cluster
  | .ex_44b => some .cluster
  | .ex_45a => some .verb
  | .ex_45a_2sg => some .verb
  | .ex_45b => some .verb
  | .ex_45b_2sg => some .verb
  | .ex_46a => some .cluster
  | .ex_46b => some .cluster
  | .ex_47 => some .cluster
  | .ex_48 => some .cluster
  | .ex_49a => some .identity
  | .ex_49b => some .identity
  | .ex_50a => some .identity
  | .ex_50b => some .identity
  | .ex_52 => some .identity
  | .ex_52_2pl => some .identity
  | .ex_53 => some .identity
  | .fn27i => some .identity
  | .ex_55b => some .cluster
  | .ex_56 => some .cluster

theorem Example.environment_datum :
    ∀ x : Example, _root_.AdamsonZompi2025.Examples.environment x.datum = x.environment := by
  decide +kernel

/-- The value the example records under `referent`. -/
def Example.referent : Example → Option Referent
  | .ex_2a => none
  | .ex_2b => none
  | .ex_3a => none
  | .ex_4a => none
  | .ex_4b => none
  | .ex_5a => none
  | .ex_5b => none
  | .ex_6 => none
  | .ex_7a => none
  | .ex_7a_3sg => none
  | .ex_7b => none
  | .ex_7b_2sg => none
  | .ex_8a => none
  | .ex_8a_2sg => none
  | .ex_9a => none
  | .ex_9a_si => none
  | .ex_9b => none
  | .ex_9b_ti => none
  | .ex_10 => none
  | .ex_10_ti => none
  | .ex_11a => none
  | .ex_11a_loc => none
  | .ex_11b => none
  | .ex_11b_acc => none
  | .ex_11c => none
  | .ex_11c_acc => none
  | .ex_12a => some .female
  | .ex_12a_m => some .female
  | .ex_12b => some .male
  | .ex_12b_m => some .male
  | .ex_13a => some .female
  | .ex_13a_m => some .female
  | .ex_13b => some .male
  | .ex_13b_m => some .male
  | .ex_14 => some .male
  | .ex_14_m => some .male
  | .n14ia => some .male
  | .n14ia_f => some .male
  | .n14ib => some .female
  | .n14ib_f => some .female
  | .ex_16 => none
  | .ex_17 => none
  | .ex_18 => none
  | .ex_19a => none
  | .ex_19b => none
  | .ex_20a => none
  | .ex_20b => none
  | .ex_21a => none
  | .ex_21b => none
  | .ex_24 => none
  | .ex_24_2sg => none
  | .ex_25 => none
  | .ex_26 => none
  | .ex_27 => none
  | .ex_28 => none
  | .ex_29a => none
  | .ex_29b => none
  | .ex_30 => none
  | .ex_30_3pl => none
  | .ex_31 => none
  | .ex_31_2pl => none
  | .ex_32 => none
  | .ex_32_2pl => none
  | .ex_37 => none
  | .ex_38 => none
  | .ex_39 => none
  | .ex_42 => none
  | .ex_43 => none
  | .ex_43_usted => none
  | .ex_44a => none
  | .ex_44b => none
  | .ex_45a => none
  | .ex_45a_2sg => none
  | .ex_45b => none
  | .ex_45b_2sg => none
  | .ex_46a => none
  | .ex_46b => none
  | .ex_47 => none
  | .ex_48 => none
  | .ex_49a => none
  | .ex_49b => none
  | .ex_50a => none
  | .ex_50b => none
  | .ex_52 => none
  | .ex_52_2pl => none
  | .ex_53 => none
  | .fn27i => none
  | .ex_55b => none
  | .ex_56 => none

theorem Example.referent_datum :
    ∀ x : Example, _root_.AdamsonZompi2025.Examples.referent x.datum = x.referent := by
  decide +kernel

/-- The lexemes the spans of the example name, each with the span's label, in order. -/
def Example.labelledLexemes : Example → List (SpanLabel × Lexeme)
  | .ex_2a => [(.dative, .tu), (.accusative, .lei)]
  | .ex_2b => [(.dative, .lui), (.accusative, .lei)]
  | .ex_3a => [(.dative, .lui), (.accusative, .tu)]
  | .ex_4a => [(.dative, .lui), (.accusative, .lei)]
  | .ex_4b => [(.dative, .lui), (.accusative, .tu)]
  | .ex_5a => [(.dative, .lui), (.accusative, .tu)]
  | .ex_5b => [(.accusative, .tu), (.dative, .lui)]
  | .ex_6 => [(.dative, .io), (.accusative, .tu)]
  | .ex_7a => [(.subject, .tu)]
  | .ex_7a_3sg => [(.subject, .tu)]
  | .ex_7b => [(.subject, .lei)]
  | .ex_7b_2sg => [(.subject, .lei)]
  | .ex_8a => [(.subject, .leiPolite)]
  | .ex_8a_2sg => [(.subject, .leiPolite)]
  | .ex_9a => [(.subject, .tu), (.reflexive, .tiRefl)]
  | .ex_9a_si => [(.subject, .tu), (.reflexive, .si)]
  | .ex_9b => [(.subject, .lui), (.reflexive, .si)]
  | .ex_9b_ti => [(.subject, .lui), (.reflexive, .tiRefl)]
  | .ex_10 => [(.subject, .leiPolite), (.reflexive, .si)]
  | .ex_10_ti => [(.subject, .leiPolite), (.reflexive, .tiRefl)]
  | .ex_11a => [(.accusative, .tu)]
  | .ex_11a_loc => [(.accusative, .tu)]
  | .ex_11b => [(.accusative, .lei)]
  | .ex_11b_acc => [(.accusative, .lei)]
  | .ex_11c => [(.accusative, .leiPolite)]
  | .ex_11c_acc => [(.accusative, .leiPolite)]
  | .ex_12a => [(.accusative, .tu)]
  | .ex_12a_m => [(.accusative, .tu)]
  | .ex_12b => [(.accusative, .tu)]
  | .ex_12b_m => [(.accusative, .tu)]
  | .ex_13a => [(.accusative, .lei)]
  | .ex_13a_m => [(.accusative, .lei)]
  | .ex_13b => [(.accusative, .lui)]
  | .ex_13b_m => [(.accusative, .lui)]
  | .ex_14 => [(.accusative, .leiPolite)]
  | .ex_14_m => [(.accusative, .leiPolite)]
  | .n14ia => [(.subject, .leiPolite)]
  | .n14ia_f => [(.subject, .leiPolite)]
  | .n14ib => [(.subject, .leiPolite)]
  | .n14ib_f => [(.subject, .leiPolite)]
  | .ex_16 => [(.dative, .leiPolite), (.accusative, .lei)]
  | .ex_17 => [(.dative, .lui), (.accusative, .leiPolite)]
  | .ex_18 => [(.dative, .lui), (.accusative, .leiPolite)]
  | .ex_19a => [(.dative, .leiPolite), (.accusative, .lei)]
  | .ex_19b => [(.dative, .lui), (.accusative, .leiPolite)]
  | .ex_20a => [(.dative, .leiPolite), (.accusative, .lei)]
  | .ex_20b => [(.dative, .lui), (.accusative, .leiPolite)]
  | .ex_21a => [(.dative, .lui), (.accusative, .leiPolite)]
  | .ex_21b => [(.accusative, .leiPolite), (.dative, .lui)]
  | .ex_24 => [(.accusative, .lei)]
  | .ex_24_2sg => [(.accusative, .tu)]
  | .ex_25 => [(.accusative, .leiPolite)]
  | .ex_26 => [(.accusative, .leiPolite)]
  | .ex_27 => [(.dative, .lei), (.accusative, .lui)]
  | .ex_28 => [(.accusative, .lui)]
  | .ex_29a => [(.dative, .lei), (.accusative, .lui)]
  | .ex_29b => [(.accusative, .lui)]
  | .ex_30 => [(.conjunct, .leiPolite)]
  | .ex_30_3pl => [(.conjunct, .leiPolite)]
  | .ex_31 => []
  | .ex_31_2pl => []
  | .ex_32 => []
  | .ex_32_2pl => []
  | .ex_37 => [(.dative, .lui), (.accusative, .lei)]
  | .ex_38 => [(.dative, .tu), (.accusative, .lei)]
  | .ex_39 => [(.dative, .leiPolite), (.accusative, .lei)]
  | .ex_42 => [(.accusative, .usted)]
  | .ex_43 => [(.dative, .ellos), (.accusative, .ella)]
  | .ex_43_usted => [(.dative, .ellos), (.accusative, .usted)]
  | .ex_44a => [(.dative, .usted), (.accusative, .el)]
  | .ex_44b => [(.dative, .el), (.accusative, .usted)]
  | .ex_45a => [(.subject, .sie)]
  | .ex_45a_2sg => [(.subject, .sie)]
  | .ex_45b => [(.subject, .siePolite)]
  | .ex_45b_2sg => [(.subject, .siePolite)]
  | .ex_46a => [(.accusative, .es), (.dative, .er)]
  | .ex_46b => [(.accusative, .du), (.dative, .er)]
  | .ex_47 => [(.accusative, .sie), (.dative, .er)]
  | .ex_48 => [(.accusative, .siePolite), (.dative, .er)]
  | .ex_49a => [(.subject, .du)]
  | .ex_49b => [(.predicate, .du)]
  | .ex_50a => []
  | .ex_50b => []
  | .ex_52 => [(.predicate, .sie)]
  | .ex_52_2pl => [(.predicate, .ihr)]
  | .ex_53 => [(.predicate, .siePolite)]
  | .fn27i => [(.predicate, .siePolite)]
  | .ex_55b => [(.dative, .io), (.accusative, .lei)]
  | .ex_56 => [(.dative, .io), (.accusative, .leiPolite)]

/-- The lexemes the spans of the example labelled `l` name, in order. -/
def Example.lexemes (x : Example) (l : SpanLabel) : List Lexeme :=
  (x.labelledLexemes.filter (·.1 = l)).map (·.2)

theorem Example.lexemes_datum : ∀ (x : Example) (l : SpanLabel),
    (x.datum.spans.filter (_root_.AdamsonZompi2025.Examples.label? · = some l)).filterMap _root_.AdamsonZompi2025.Examples.lexeme? =
      x.lexemes l := by
  decide +kernel

end AdamsonZompi2025.Examples
