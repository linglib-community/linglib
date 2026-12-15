module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Jardine2019` — typed example data

Auto-generated from `Linglib/Data/Examples/Jardine2019.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Jardine2019.Examples`.
-/

@[expose] public section

namespace Jardine2019.Examples

def spreading_empty : Datum :=
  { id := "spreading_empty"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "λ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading")] }

def spreading_L : Datum :=
  { id := "spreading_L"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "L"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L")] }

def spreading_H : Datum :=
  { id := "spreading_H"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "H"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H")] }

def spreading_F : Datum :=
  { id := "spreading_F"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "F"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "F")] }

def spreading_LL : Datum :=
  { id := "spreading_LL"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "L")] }

def spreading_LH : Datum :=
  { id := "spreading_LH"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "H")] }

def spreading_LF : Datum :=
  { id := "spreading_LF"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "F")] }

def spreading_HL : Datum :=
  { id := "spreading_HL"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "HL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "L")] }

def spreading_FH : Datum :=
  { id := "spreading_FH"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "FH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "F"), ("symbol", "H")] }

def spreading_FF : Datum :=
  { id := "spreading_FF"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "FF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "F"), ("symbol", "F")] }

def spreading_LLL : Datum :=
  { id := "spreading_LLL"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def spreading_LLH : Datum :=
  { id := "spreading_LLH"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def spreading_LLF : Datum :=
  { id := "spreading_LLF"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "L"), ("symbol", "F")] }

def spreading_LHL : Datum :=
  { id := "spreading_LHL"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def spreading_LFL : Datum :=
  { id := "spreading_LFL"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LFL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "F"), ("symbol", "L")] }

def spreading_LFF : Datum :=
  { id := "spreading_LFF"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "LFF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "F"), ("symbol", "F")] }

def spreading_HLL : Datum :=
  { id := "spreading_HLL"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def spreading_HLH : Datum :=
  { id := "spreading_HLH"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "L"), ("symbol", "H")] }

def spreading_HLF : Datum :=
  { id := "spreading_HLF"
    source := ⟨"jardine-2019", "(27)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "L"), ("symbol", "F")] }

def spreading_HH : Datum :=
  { id := "spreading_HH"
    source := ⟨"jardine-2019", "(26)"⟩
    reportedIn := none
    language := ""
    primaryText := "HH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "H")] }

def spreading_HF : Datum :=
  { id := "spreading_HF"
    source := ⟨"jardine-2019", "(26)"⟩
    reportedIn := none
    language := ""
    primaryText := "HF"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "F")] }

def spreading_LHH : Datum :=
  { id := "spreading_LHH"
    source := ⟨"jardine-2019", "Fig. 13"⟩
    reportedIn := none
    language := ""
    primaryText := "LHH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H")] }

def spreading_HHH : Datum :=
  { id := "spreading_HHH"
    source := ⟨"jardine-2019", "Fig. 13"⟩
    reportedIn := none
    language := ""
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def spreading_LHF : Datum :=
  { id := "spreading_LHF"
    source := ⟨"jardine-2019", "Fig. 13"⟩
    reportedIn := none
    language := ""
    primaryText := "LHF"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "spreading"), ("symbol", "L"), ("symbol", "H"), ("symbol", "F")] }

def kagoshima_empty : Datum :=
  { id := "kagoshima_empty"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "λ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima")] }

def kagoshima_H : Datum :=
  { id := "kagoshima_H"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "H"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "H")] }

def kagoshima_HL : Datum :=
  { id := "kagoshima_HL"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "HL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "H"), ("symbol", "L")] }

def kagoshima_LHL : Datum :=
  { id := "kagoshima_LHL"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def kagoshima_LLHL : Datum :=
  { id := "kagoshima_LLHL"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def kagoshima_LLLHL : Datum :=
  { id := "kagoshima_LLLHL"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def kagoshima_LH : Datum :=
  { id := "kagoshima_LH"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "H")] }

def kagoshima_LLH : Datum :=
  { id := "kagoshima_LLH"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def kagoshima_LLLH : Datum :=
  { id := "kagoshima_LLLH"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def kagoshima_LLLLH : Datum :=
  { id := "kagoshima_LLLLH"
    source := ⟨"jardine-2019", "(28)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def kagoshima_HLL : Datum :=
  { id := "kagoshima_HLL"
    source := ⟨"jardine-2019", "Fig. 14a"⟩
    reportedIn := none
    language := ""
    primaryText := "HLL"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def kagoshima_HHH : Datum :=
  { id := "kagoshima_HHH"
    source := ⟨"jardine-2019", "Fig. 14b"⟩
    reportedIn := none
    language := ""
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def kagoshima_HLLLH : Datum :=
  { id := "kagoshima_HLLLH"
    source := ⟨"jardine-2019", "Fig. 14c"⟩
    reportedIn := none
    language := ""
    primaryText := "HLLLH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def kagoshima_LLLL : Datum :=
  { id := "kagoshima_LLLL"
    source := ⟨"jardine-2019", "Fig. 14d"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLL"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def kagoshima_LF : Datum :=
  { id := "kagoshima_LF"
    source := ⟨"jardine-2019", "Fig. 14e"⟩
    reportedIn := none
    language := ""
    primaryText := "LF"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L"), ("symbol", "F")] }

def kagoshima_L : Datum :=
  { id := "kagoshima_L"
    source := ⟨"jardine-2019", "(29d)"⟩
    reportedIn := none
    language := ""
    primaryText := "L"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kagoshima"), ("symbol", "L")] }

def chuave_empty : Datum :=
  { id := "chuave_empty"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "λ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave")] }

def chuave_H : Datum :=
  { id := "chuave_H"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "H"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "H")] }

def chuave_HL : Datum :=
  { id := "chuave_HL"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "HL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "H"), ("symbol", "L")] }

def chuave_LH : Datum :=
  { id := "chuave_LH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "LH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "H")] }

def chuave_HH : Datum :=
  { id := "chuave_HH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "HH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "H"), ("symbol", "H")] }

def chuave_LLH : Datum :=
  { id := "chuave_LLH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def chuave_LHL : Datum :=
  { id := "chuave_LHL"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def chuave_LHH : Datum :=
  { id := "chuave_LHH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H")] }

def chuave_HLL : Datum :=
  { id := "chuave_HLL"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def chuave_HLH : Datum :=
  { id := "chuave_HLH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "H"), ("symbol", "L"), ("symbol", "H")] }

def chuave_HHH : Datum :=
  { id := "chuave_HHH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def chuave_LLLH : Datum :=
  { id := "chuave_LLLH"
    source := ⟨"jardine-2019", "(30)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def chuave_LLLL : Datum :=
  { id := "chuave_LLLL"
    source := ⟨"jardine-2019", "(31)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLL"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def chuave_LF : Datum :=
  { id := "chuave_LF"
    source := ⟨"jardine-2019", "(31)"⟩
    reportedIn := none
    language := ""
    primaryText := "LF"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "chuave"), ("symbol", "L"), ("symbol", "F")] }

def plateauing_empty : Datum :=
  { id := "plateauing_empty"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "λ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing")] }

def plateauing_L : Datum :=
  { id := "plateauing_L"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "L"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L")] }

def plateauing_H : Datum :=
  { id := "plateauing_H"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "H"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H")] }

def plateauing_LL : Datum :=
  { id := "plateauing_LL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_LH : Datum :=
  { id := "plateauing_LH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "H")] }

def plateauing_HL : Datum :=
  { id := "plateauing_HL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "L")] }

def plateauing_HH : Datum :=
  { id := "plateauing_HH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "H")] }

def plateauing_LLL : Datum :=
  { id := "plateauing_LLL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_LLH : Datum :=
  { id := "plateauing_LLH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def plateauing_LHL : Datum :=
  { id := "plateauing_LHL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def plateauing_LHH : Datum :=
  { id := "plateauing_LHH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H")] }

def plateauing_HLL : Datum :=
  { id := "plateauing_HLL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_HHL : Datum :=
  { id := "plateauing_HHL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L")] }

def plateauing_HHH : Datum :=
  { id := "plateauing_HHH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def plateauing_LLLL : Datum :=
  { id := "plateauing_LLLL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_LLLH : Datum :=
  { id := "plateauing_LLLH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def plateauing_LLHL : Datum :=
  { id := "plateauing_LLHL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def plateauing_LLHH : Datum :=
  { id := "plateauing_LLHH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H")] }

def plateauing_LHLL : Datum :=
  { id := "plateauing_LHLL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_LHHL : Datum :=
  { id := "plateauing_LHHL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L")] }

def plateauing_LHHH : Datum :=
  { id := "plateauing_LHHH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def plateauing_HLLL : Datum :=
  { id := "plateauing_HLLL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_HHLL : Datum :=
  { id := "plateauing_HHLL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def plateauing_HHHL : Datum :=
  { id := "plateauing_HHHL"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L")] }

def plateauing_HHHH : Datum :=
  { id := "plateauing_HHHH"
    source := ⟨"jardine-2019", "(32)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def plateauing_HLLLH : Datum :=
  { id := "plateauing_HLLLH"
    source := ⟨"jardine-2019", "(33)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLLLH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def plateauing_LF : Datum :=
  { id := "plateauing_LF"
    source := ⟨"jardine-2019", "(33)"⟩
    reportedIn := none
    language := ""
    primaryText := "LF"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "plateauing"), ("symbol", "L"), ("symbol", "F")] }

def kameyama_empty : Datum :=
  { id := "kameyama_empty"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "λ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama")] }

def kameyama_H : Datum :=
  { id := "kameyama_H"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "H"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H")] }

def kameyama_F : Datum :=
  { id := "kameyama_F"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "F"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "F")] }

def kameyama_HH : Datum :=
  { id := "kameyama_HH"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H")] }

def kameyama_HF : Datum :=
  { id := "kameyama_HF"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "F")] }

def kameyama_HL : Datum :=
  { id := "kameyama_HL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "L")] }

def kameyama_HHH : Datum :=
  { id := "kameyama_HHH"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def kameyama_HHF : Datum :=
  { id := "kameyama_HHF"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "F")] }

def kameyama_HHL : Datum :=
  { id := "kameyama_HHL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L")] }

def kameyama_HLL : Datum :=
  { id := "kameyama_HLL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def kameyama_HHHH : Datum :=
  { id := "kameyama_HHHH"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHHH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def kameyama_HHHF : Datum :=
  { id := "kameyama_HHHF"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHHF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H"), ("symbol", "F")] }

def kameyama_HHHL : Datum :=
  { id := "kameyama_HHHL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L")] }

def kameyama_HHLL : Datum :=
  { id := "kameyama_HHLL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HHLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L")] }

def kameyama_HLLL : Datum :=
  { id := "kameyama_HLLL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "HLLL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def kameyama_LH : Datum :=
  { id := "kameyama_LH"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "H")] }

def kameyama_LF : Datum :=
  { id := "kameyama_LF"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "F")] }

def kameyama_LLH : Datum :=
  { id := "kameyama_LLH"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def kameyama_LLF : Datum :=
  { id := "kameyama_LLF"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "L"), ("symbol", "F")] }

def kameyama_LHL : Datum :=
  { id := "kameyama_LHL"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LHL"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "H"), ("symbol", "L")] }

def kameyama_LLLH : Datum :=
  { id := "kameyama_LLLH"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLH"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H")] }

def kameyama_LLLF : Datum :=
  { id := "kameyama_LLLF"
    source := ⟨"jardine-2019", "(34)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLF"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "F")] }

def kameyama_HLLLF : Datum :=
  { id := "kameyama_HLLLF"
    source := ⟨"jardine-2019", "Fig. 16a"⟩
    reportedIn := none
    language := ""
    primaryText := "HLLLF"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "H"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "F")] }

def kameyama_LLHHH : Datum :=
  { id := "kameyama_LLHHH"
    source := ⟨"jardine-2019", "Fig. 16b"⟩
    reportedIn := none
    language := ""
    primaryText := "LLHHH"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "L"), ("symbol", "H"), ("symbol", "H"), ("symbol", "H")] }

def kameyama_FLLL : Datum :=
  { id := "kameyama_FLLL"
    source := ⟨"jardine-2019", "Fig. 16c"⟩
    reportedIn := none
    language := ""
    primaryText := "FLLL"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "F"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def kameyama_LLLL : Datum :=
  { id := "kameyama_LLLL"
    source := ⟨"jardine-2019", "(35c)"⟩
    reportedIn := none
    language := ""
    primaryText := "LLLL"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("stringset", "kameyama"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L"), ("symbol", "L")] }

def all : List Datum := [spreading_empty, spreading_L, spreading_H, spreading_F, spreading_LL, spreading_LH, spreading_LF, spreading_HL, spreading_FH, spreading_FF, spreading_LLL, spreading_LLH, spreading_LLF, spreading_LHL, spreading_LFL, spreading_LFF, spreading_HLL, spreading_HLH, spreading_HLF, spreading_HH, spreading_HF, spreading_LHH, spreading_HHH, spreading_LHF, kagoshima_empty, kagoshima_H, kagoshima_HL, kagoshima_LHL, kagoshima_LLHL, kagoshima_LLLHL, kagoshima_LH, kagoshima_LLH, kagoshima_LLLH, kagoshima_LLLLH, kagoshima_HLL, kagoshima_HHH, kagoshima_HLLLH, kagoshima_LLLL, kagoshima_LF, kagoshima_L, chuave_empty, chuave_H, chuave_HL, chuave_LH, chuave_HH, chuave_LLH, chuave_LHL, chuave_LHH, chuave_HLL, chuave_HLH, chuave_HHH, chuave_LLLH, chuave_LLLL, chuave_LF, plateauing_empty, plateauing_L, plateauing_H, plateauing_LL, plateauing_LH, plateauing_HL, plateauing_HH, plateauing_LLL, plateauing_LLH, plateauing_LHL, plateauing_LHH, plateauing_HLL, plateauing_HHL, plateauing_HHH, plateauing_LLLL, plateauing_LLLH, plateauing_LLHL, plateauing_LLHH, plateauing_LHLL, plateauing_LHHL, plateauing_LHHH, plateauing_HLLL, plateauing_HHLL, plateauing_HHHL, plateauing_HHHH, plateauing_HLLLH, plateauing_LF, kameyama_empty, kameyama_H, kameyama_F, kameyama_HH, kameyama_HF, kameyama_HL, kameyama_HHH, kameyama_HHF, kameyama_HHL, kameyama_HLL, kameyama_HHHH, kameyama_HHHF, kameyama_HHHL, kameyama_HHLL, kameyama_HLLL, kameyama_LH, kameyama_LF, kameyama_LLH, kameyama_LLF, kameyama_LHL, kameyama_LLLH, kameyama_LLLF, kameyama_HLLLF, kameyama_LLHHH, kameyama_FLLL, kameyama_LLLL]

/-- The sets of strings the paper gives grammars for. -/
inductive Stringset where
  /-- spreading: strings without HH or HF -/
  | spreading
  /-- kagoshima: Kagoshima Japanese, one high tone, final or penultimate -/
  | kagoshima
  /-- chuave: Chuave, at least one high tone -/
  | chuave
  /-- plateauing: unbounded tonal plateauing, at most one plateau of high tones -/
  | plateauing
  /-- kameyama: Kameyama Japanese, an initial plateau or a single high or falling tone -/
  | kameyama
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `stringset`. -/
def stringset (e : Datum) : Option Stringset :=
  e.parse? "stringset" [("spreading", .spreading), ("kagoshima", .kagoshima), ("chuave", .chuave),
    ("plateauing", .plateauing), ("kameyama", .kameyama)]

/-- The symbols of a string, in order. -/
inductive Symbol where
  /-- H: a high-toned mora -/
  | high
  /-- L: a low-toned mora -/
  | low
  /-- F: a falling-toned mora -/
  | falling
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `symbol`. -/
def symbols (e : Datum) : List Symbol :=
  (e.features "symbol").filterMap (List.lookup · [("H", .high), ("L", .low), ("F", .falling)])

/-- The strings the paper lists for each set. -/
inductive Word where
  | spreading_empty
  | spreading_L
  | spreading_H
  | spreading_F
  | spreading_LL
  | spreading_LH
  | spreading_LF
  | spreading_HL
  | spreading_FH
  | spreading_FF
  | spreading_LLL
  | spreading_LLH
  | spreading_LLF
  | spreading_LHL
  | spreading_LFL
  | spreading_LFF
  | spreading_HLL
  | spreading_HLH
  | spreading_HLF
  | spreading_HH
  | spreading_HF
  | spreading_LHH
  | spreading_HHH
  | spreading_LHF
  | kagoshima_empty
  | kagoshima_H
  | kagoshima_HL
  | kagoshima_LHL
  | kagoshima_LLHL
  | kagoshima_LLLHL
  | kagoshima_LH
  | kagoshima_LLH
  | kagoshima_LLLH
  | kagoshima_LLLLH
  | kagoshima_HLL
  | kagoshima_HHH
  | kagoshima_HLLLH
  | kagoshima_LLLL
  | kagoshima_LF
  | kagoshima_L
  | chuave_empty
  | chuave_H
  | chuave_HL
  | chuave_LH
  | chuave_HH
  | chuave_LLH
  | chuave_LHL
  | chuave_LHH
  | chuave_HLL
  | chuave_HLH
  | chuave_HHH
  | chuave_LLLH
  | chuave_LLLL
  | chuave_LF
  | plateauing_empty
  | plateauing_L
  | plateauing_H
  | plateauing_LL
  | plateauing_LH
  | plateauing_HL
  | plateauing_HH
  | plateauing_LLL
  | plateauing_LLH
  | plateauing_LHL
  | plateauing_LHH
  | plateauing_HLL
  | plateauing_HHL
  | plateauing_HHH
  | plateauing_LLLL
  | plateauing_LLLH
  | plateauing_LLHL
  | plateauing_LLHH
  | plateauing_LHLL
  | plateauing_LHHL
  | plateauing_LHHH
  | plateauing_HLLL
  | plateauing_HHLL
  | plateauing_HHHL
  | plateauing_HHHH
  | plateauing_HLLLH
  | plateauing_LF
  | kameyama_empty
  | kameyama_H
  | kameyama_F
  | kameyama_HH
  | kameyama_HF
  | kameyama_HL
  | kameyama_HHH
  | kameyama_HHF
  | kameyama_HHL
  | kameyama_HLL
  | kameyama_HHHH
  | kameyama_HHHF
  | kameyama_HHHL
  | kameyama_HHLL
  | kameyama_HLLL
  | kameyama_LH
  | kameyama_LF
  | kameyama_LLH
  | kameyama_LLF
  | kameyama_LHL
  | kameyama_LLLH
  | kameyama_LLLF
  | kameyama_HLLLF
  | kameyama_LLHHH
  | kameyama_FLLL
  | kameyama_LLLL
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Word.all : List Word :=
  [.spreading_empty, .spreading_L, .spreading_H, .spreading_F, .spreading_LL, .spreading_LH,
    .spreading_LF, .spreading_HL, .spreading_FH, .spreading_FF, .spreading_LLL, .spreading_LLH,
    .spreading_LLF, .spreading_LHL, .spreading_LFL, .spreading_LFF, .spreading_HLL,
    .spreading_HLH, .spreading_HLF, .spreading_HH, .spreading_HF, .spreading_LHH, .spreading_HHH,
    .spreading_LHF, .kagoshima_empty, .kagoshima_H, .kagoshima_HL, .kagoshima_LHL,
    .kagoshima_LLHL, .kagoshima_LLLHL, .kagoshima_LH, .kagoshima_LLH, .kagoshima_LLLH,
    .kagoshima_LLLLH, .kagoshima_HLL, .kagoshima_HHH, .kagoshima_HLLLH, .kagoshima_LLLL,
    .kagoshima_LF, .kagoshima_L, .chuave_empty, .chuave_H, .chuave_HL, .chuave_LH, .chuave_HH,
    .chuave_LLH, .chuave_LHL, .chuave_LHH, .chuave_HLL, .chuave_HLH, .chuave_HHH, .chuave_LLLH,
    .chuave_LLLL, .chuave_LF, .plateauing_empty, .plateauing_L, .plateauing_H, .plateauing_LL,
    .plateauing_LH, .plateauing_HL, .plateauing_HH, .plateauing_LLL, .plateauing_LLH,
    .plateauing_LHL, .plateauing_LHH, .plateauing_HLL, .plateauing_HHL, .plateauing_HHH,
    .plateauing_LLLL, .plateauing_LLLH, .plateauing_LLHL, .plateauing_LLHH, .plateauing_LHLL,
    .plateauing_LHHL, .plateauing_LHHH, .plateauing_HLLL, .plateauing_HHLL, .plateauing_HHHL,
    .plateauing_HHHH, .plateauing_HLLLH, .plateauing_LF, .kameyama_empty, .kameyama_H,
    .kameyama_F, .kameyama_HH, .kameyama_HF, .kameyama_HL, .kameyama_HHH, .kameyama_HHF,
    .kameyama_HHL, .kameyama_HLL, .kameyama_HHHH, .kameyama_HHHF, .kameyama_HHHL, .kameyama_HHLL,
    .kameyama_HLLL, .kameyama_LH, .kameyama_LF, .kameyama_LLH, .kameyama_LLF, .kameyama_LHL,
    .kameyama_LLLH, .kameyama_LLLF, .kameyama_HLLLF, .kameyama_LLHHH, .kameyama_FLLL,
    .kameyama_LLLL]

/-- The row of an example. -/
def Word.datum : Word → Datum
  | .spreading_empty => _root_.Jardine2019.Examples.spreading_empty
  | .spreading_L => _root_.Jardine2019.Examples.spreading_L
  | .spreading_H => _root_.Jardine2019.Examples.spreading_H
  | .spreading_F => _root_.Jardine2019.Examples.spreading_F
  | .spreading_LL => _root_.Jardine2019.Examples.spreading_LL
  | .spreading_LH => _root_.Jardine2019.Examples.spreading_LH
  | .spreading_LF => _root_.Jardine2019.Examples.spreading_LF
  | .spreading_HL => _root_.Jardine2019.Examples.spreading_HL
  | .spreading_FH => _root_.Jardine2019.Examples.spreading_FH
  | .spreading_FF => _root_.Jardine2019.Examples.spreading_FF
  | .spreading_LLL => _root_.Jardine2019.Examples.spreading_LLL
  | .spreading_LLH => _root_.Jardine2019.Examples.spreading_LLH
  | .spreading_LLF => _root_.Jardine2019.Examples.spreading_LLF
  | .spreading_LHL => _root_.Jardine2019.Examples.spreading_LHL
  | .spreading_LFL => _root_.Jardine2019.Examples.spreading_LFL
  | .spreading_LFF => _root_.Jardine2019.Examples.spreading_LFF
  | .spreading_HLL => _root_.Jardine2019.Examples.spreading_HLL
  | .spreading_HLH => _root_.Jardine2019.Examples.spreading_HLH
  | .spreading_HLF => _root_.Jardine2019.Examples.spreading_HLF
  | .spreading_HH => _root_.Jardine2019.Examples.spreading_HH
  | .spreading_HF => _root_.Jardine2019.Examples.spreading_HF
  | .spreading_LHH => _root_.Jardine2019.Examples.spreading_LHH
  | .spreading_HHH => _root_.Jardine2019.Examples.spreading_HHH
  | .spreading_LHF => _root_.Jardine2019.Examples.spreading_LHF
  | .kagoshima_empty => _root_.Jardine2019.Examples.kagoshima_empty
  | .kagoshima_H => _root_.Jardine2019.Examples.kagoshima_H
  | .kagoshima_HL => _root_.Jardine2019.Examples.kagoshima_HL
  | .kagoshima_LHL => _root_.Jardine2019.Examples.kagoshima_LHL
  | .kagoshima_LLHL => _root_.Jardine2019.Examples.kagoshima_LLHL
  | .kagoshima_LLLHL => _root_.Jardine2019.Examples.kagoshima_LLLHL
  | .kagoshima_LH => _root_.Jardine2019.Examples.kagoshima_LH
  | .kagoshima_LLH => _root_.Jardine2019.Examples.kagoshima_LLH
  | .kagoshima_LLLH => _root_.Jardine2019.Examples.kagoshima_LLLH
  | .kagoshima_LLLLH => _root_.Jardine2019.Examples.kagoshima_LLLLH
  | .kagoshima_HLL => _root_.Jardine2019.Examples.kagoshima_HLL
  | .kagoshima_HHH => _root_.Jardine2019.Examples.kagoshima_HHH
  | .kagoshima_HLLLH => _root_.Jardine2019.Examples.kagoshima_HLLLH
  | .kagoshima_LLLL => _root_.Jardine2019.Examples.kagoshima_LLLL
  | .kagoshima_LF => _root_.Jardine2019.Examples.kagoshima_LF
  | .kagoshima_L => _root_.Jardine2019.Examples.kagoshima_L
  | .chuave_empty => _root_.Jardine2019.Examples.chuave_empty
  | .chuave_H => _root_.Jardine2019.Examples.chuave_H
  | .chuave_HL => _root_.Jardine2019.Examples.chuave_HL
  | .chuave_LH => _root_.Jardine2019.Examples.chuave_LH
  | .chuave_HH => _root_.Jardine2019.Examples.chuave_HH
  | .chuave_LLH => _root_.Jardine2019.Examples.chuave_LLH
  | .chuave_LHL => _root_.Jardine2019.Examples.chuave_LHL
  | .chuave_LHH => _root_.Jardine2019.Examples.chuave_LHH
  | .chuave_HLL => _root_.Jardine2019.Examples.chuave_HLL
  | .chuave_HLH => _root_.Jardine2019.Examples.chuave_HLH
  | .chuave_HHH => _root_.Jardine2019.Examples.chuave_HHH
  | .chuave_LLLH => _root_.Jardine2019.Examples.chuave_LLLH
  | .chuave_LLLL => _root_.Jardine2019.Examples.chuave_LLLL
  | .chuave_LF => _root_.Jardine2019.Examples.chuave_LF
  | .plateauing_empty => _root_.Jardine2019.Examples.plateauing_empty
  | .plateauing_L => _root_.Jardine2019.Examples.plateauing_L
  | .plateauing_H => _root_.Jardine2019.Examples.plateauing_H
  | .plateauing_LL => _root_.Jardine2019.Examples.plateauing_LL
  | .plateauing_LH => _root_.Jardine2019.Examples.plateauing_LH
  | .plateauing_HL => _root_.Jardine2019.Examples.plateauing_HL
  | .plateauing_HH => _root_.Jardine2019.Examples.plateauing_HH
  | .plateauing_LLL => _root_.Jardine2019.Examples.plateauing_LLL
  | .plateauing_LLH => _root_.Jardine2019.Examples.plateauing_LLH
  | .plateauing_LHL => _root_.Jardine2019.Examples.plateauing_LHL
  | .plateauing_LHH => _root_.Jardine2019.Examples.plateauing_LHH
  | .plateauing_HLL => _root_.Jardine2019.Examples.plateauing_HLL
  | .plateauing_HHL => _root_.Jardine2019.Examples.plateauing_HHL
  | .plateauing_HHH => _root_.Jardine2019.Examples.plateauing_HHH
  | .plateauing_LLLL => _root_.Jardine2019.Examples.plateauing_LLLL
  | .plateauing_LLLH => _root_.Jardine2019.Examples.plateauing_LLLH
  | .plateauing_LLHL => _root_.Jardine2019.Examples.plateauing_LLHL
  | .plateauing_LLHH => _root_.Jardine2019.Examples.plateauing_LLHH
  | .plateauing_LHLL => _root_.Jardine2019.Examples.plateauing_LHLL
  | .plateauing_LHHL => _root_.Jardine2019.Examples.plateauing_LHHL
  | .plateauing_LHHH => _root_.Jardine2019.Examples.plateauing_LHHH
  | .plateauing_HLLL => _root_.Jardine2019.Examples.plateauing_HLLL
  | .plateauing_HHLL => _root_.Jardine2019.Examples.plateauing_HHLL
  | .plateauing_HHHL => _root_.Jardine2019.Examples.plateauing_HHHL
  | .plateauing_HHHH => _root_.Jardine2019.Examples.plateauing_HHHH
  | .plateauing_HLLLH => _root_.Jardine2019.Examples.plateauing_HLLLH
  | .plateauing_LF => _root_.Jardine2019.Examples.plateauing_LF
  | .kameyama_empty => _root_.Jardine2019.Examples.kameyama_empty
  | .kameyama_H => _root_.Jardine2019.Examples.kameyama_H
  | .kameyama_F => _root_.Jardine2019.Examples.kameyama_F
  | .kameyama_HH => _root_.Jardine2019.Examples.kameyama_HH
  | .kameyama_HF => _root_.Jardine2019.Examples.kameyama_HF
  | .kameyama_HL => _root_.Jardine2019.Examples.kameyama_HL
  | .kameyama_HHH => _root_.Jardine2019.Examples.kameyama_HHH
  | .kameyama_HHF => _root_.Jardine2019.Examples.kameyama_HHF
  | .kameyama_HHL => _root_.Jardine2019.Examples.kameyama_HHL
  | .kameyama_HLL => _root_.Jardine2019.Examples.kameyama_HLL
  | .kameyama_HHHH => _root_.Jardine2019.Examples.kameyama_HHHH
  | .kameyama_HHHF => _root_.Jardine2019.Examples.kameyama_HHHF
  | .kameyama_HHHL => _root_.Jardine2019.Examples.kameyama_HHHL
  | .kameyama_HHLL => _root_.Jardine2019.Examples.kameyama_HHLL
  | .kameyama_HLLL => _root_.Jardine2019.Examples.kameyama_HLLL
  | .kameyama_LH => _root_.Jardine2019.Examples.kameyama_LH
  | .kameyama_LF => _root_.Jardine2019.Examples.kameyama_LF
  | .kameyama_LLH => _root_.Jardine2019.Examples.kameyama_LLH
  | .kameyama_LLF => _root_.Jardine2019.Examples.kameyama_LLF
  | .kameyama_LHL => _root_.Jardine2019.Examples.kameyama_LHL
  | .kameyama_LLLH => _root_.Jardine2019.Examples.kameyama_LLLH
  | .kameyama_LLLF => _root_.Jardine2019.Examples.kameyama_LLLF
  | .kameyama_HLLLF => _root_.Jardine2019.Examples.kameyama_HLLLF
  | .kameyama_LLHHH => _root_.Jardine2019.Examples.kameyama_LLHHH
  | .kameyama_FLLL => _root_.Jardine2019.Examples.kameyama_FLLL
  | .kameyama_LLLL => _root_.Jardine2019.Examples.kameyama_LLLL

theorem Word.map_datum_all :
    Word.all.map Word.datum = _root_.Jardine2019.Examples.all := rfl

/-- The value the example records under `stringset`. -/
def Word.stringset : Word → Option Stringset
  | .spreading_empty => some .spreading
  | .spreading_L => some .spreading
  | .spreading_H => some .spreading
  | .spreading_F => some .spreading
  | .spreading_LL => some .spreading
  | .spreading_LH => some .spreading
  | .spreading_LF => some .spreading
  | .spreading_HL => some .spreading
  | .spreading_FH => some .spreading
  | .spreading_FF => some .spreading
  | .spreading_LLL => some .spreading
  | .spreading_LLH => some .spreading
  | .spreading_LLF => some .spreading
  | .spreading_LHL => some .spreading
  | .spreading_LFL => some .spreading
  | .spreading_LFF => some .spreading
  | .spreading_HLL => some .spreading
  | .spreading_HLH => some .spreading
  | .spreading_HLF => some .spreading
  | .spreading_HH => some .spreading
  | .spreading_HF => some .spreading
  | .spreading_LHH => some .spreading
  | .spreading_HHH => some .spreading
  | .spreading_LHF => some .spreading
  | .kagoshima_empty => some .kagoshima
  | .kagoshima_H => some .kagoshima
  | .kagoshima_HL => some .kagoshima
  | .kagoshima_LHL => some .kagoshima
  | .kagoshima_LLHL => some .kagoshima
  | .kagoshima_LLLHL => some .kagoshima
  | .kagoshima_LH => some .kagoshima
  | .kagoshima_LLH => some .kagoshima
  | .kagoshima_LLLH => some .kagoshima
  | .kagoshima_LLLLH => some .kagoshima
  | .kagoshima_HLL => some .kagoshima
  | .kagoshima_HHH => some .kagoshima
  | .kagoshima_HLLLH => some .kagoshima
  | .kagoshima_LLLL => some .kagoshima
  | .kagoshima_LF => some .kagoshima
  | .kagoshima_L => some .kagoshima
  | .chuave_empty => some .chuave
  | .chuave_H => some .chuave
  | .chuave_HL => some .chuave
  | .chuave_LH => some .chuave
  | .chuave_HH => some .chuave
  | .chuave_LLH => some .chuave
  | .chuave_LHL => some .chuave
  | .chuave_LHH => some .chuave
  | .chuave_HLL => some .chuave
  | .chuave_HLH => some .chuave
  | .chuave_HHH => some .chuave
  | .chuave_LLLH => some .chuave
  | .chuave_LLLL => some .chuave
  | .chuave_LF => some .chuave
  | .plateauing_empty => some .plateauing
  | .plateauing_L => some .plateauing
  | .plateauing_H => some .plateauing
  | .plateauing_LL => some .plateauing
  | .plateauing_LH => some .plateauing
  | .plateauing_HL => some .plateauing
  | .plateauing_HH => some .plateauing
  | .plateauing_LLL => some .plateauing
  | .plateauing_LLH => some .plateauing
  | .plateauing_LHL => some .plateauing
  | .plateauing_LHH => some .plateauing
  | .plateauing_HLL => some .plateauing
  | .plateauing_HHL => some .plateauing
  | .plateauing_HHH => some .plateauing
  | .plateauing_LLLL => some .plateauing
  | .plateauing_LLLH => some .plateauing
  | .plateauing_LLHL => some .plateauing
  | .plateauing_LLHH => some .plateauing
  | .plateauing_LHLL => some .plateauing
  | .plateauing_LHHL => some .plateauing
  | .plateauing_LHHH => some .plateauing
  | .plateauing_HLLL => some .plateauing
  | .plateauing_HHLL => some .plateauing
  | .plateauing_HHHL => some .plateauing
  | .plateauing_HHHH => some .plateauing
  | .plateauing_HLLLH => some .plateauing
  | .plateauing_LF => some .plateauing
  | .kameyama_empty => some .kameyama
  | .kameyama_H => some .kameyama
  | .kameyama_F => some .kameyama
  | .kameyama_HH => some .kameyama
  | .kameyama_HF => some .kameyama
  | .kameyama_HL => some .kameyama
  | .kameyama_HHH => some .kameyama
  | .kameyama_HHF => some .kameyama
  | .kameyama_HHL => some .kameyama
  | .kameyama_HLL => some .kameyama
  | .kameyama_HHHH => some .kameyama
  | .kameyama_HHHF => some .kameyama
  | .kameyama_HHHL => some .kameyama
  | .kameyama_HHLL => some .kameyama
  | .kameyama_HLLL => some .kameyama
  | .kameyama_LH => some .kameyama
  | .kameyama_LF => some .kameyama
  | .kameyama_LLH => some .kameyama
  | .kameyama_LLF => some .kameyama
  | .kameyama_LHL => some .kameyama
  | .kameyama_LLLH => some .kameyama
  | .kameyama_LLLF => some .kameyama
  | .kameyama_HLLLF => some .kameyama
  | .kameyama_LLHHH => some .kameyama
  | .kameyama_FLLL => some .kameyama
  | .kameyama_LLLL => some .kameyama

theorem Word.stringset_datum :
    ∀ x : Word, _root_.Jardine2019.Examples.stringset x.datum = x.stringset := by
  decide +kernel

/-- The values the example records under `symbol`. -/
def Word.symbols : Word → List Symbol
  | .spreading_empty => []
  | .spreading_L => [.low]
  | .spreading_H => [.high]
  | .spreading_F => [.falling]
  | .spreading_LL => [.low, .low]
  | .spreading_LH => [.low, .high]
  | .spreading_LF => [.low, .falling]
  | .spreading_HL => [.high, .low]
  | .spreading_FH => [.falling, .high]
  | .spreading_FF => [.falling, .falling]
  | .spreading_LLL => [.low, .low, .low]
  | .spreading_LLH => [.low, .low, .high]
  | .spreading_LLF => [.low, .low, .falling]
  | .spreading_LHL => [.low, .high, .low]
  | .spreading_LFL => [.low, .falling, .low]
  | .spreading_LFF => [.low, .falling, .falling]
  | .spreading_HLL => [.high, .low, .low]
  | .spreading_HLH => [.high, .low, .high]
  | .spreading_HLF => [.high, .low, .falling]
  | .spreading_HH => [.high, .high]
  | .spreading_HF => [.high, .falling]
  | .spreading_LHH => [.low, .high, .high]
  | .spreading_HHH => [.high, .high, .high]
  | .spreading_LHF => [.low, .high, .falling]
  | .kagoshima_empty => []
  | .kagoshima_H => [.high]
  | .kagoshima_HL => [.high, .low]
  | .kagoshima_LHL => [.low, .high, .low]
  | .kagoshima_LLHL => [.low, .low, .high, .low]
  | .kagoshima_LLLHL => [.low, .low, .low, .high, .low]
  | .kagoshima_LH => [.low, .high]
  | .kagoshima_LLH => [.low, .low, .high]
  | .kagoshima_LLLH => [.low, .low, .low, .high]
  | .kagoshima_LLLLH => [.low, .low, .low, .low, .high]
  | .kagoshima_HLL => [.high, .low, .low]
  | .kagoshima_HHH => [.high, .high, .high]
  | .kagoshima_HLLLH => [.high, .low, .low, .low, .high]
  | .kagoshima_LLLL => [.low, .low, .low, .low]
  | .kagoshima_LF => [.low, .falling]
  | .kagoshima_L => [.low]
  | .chuave_empty => []
  | .chuave_H => [.high]
  | .chuave_HL => [.high, .low]
  | .chuave_LH => [.low, .high]
  | .chuave_HH => [.high, .high]
  | .chuave_LLH => [.low, .low, .high]
  | .chuave_LHL => [.low, .high, .low]
  | .chuave_LHH => [.low, .high, .high]
  | .chuave_HLL => [.high, .low, .low]
  | .chuave_HLH => [.high, .low, .high]
  | .chuave_HHH => [.high, .high, .high]
  | .chuave_LLLH => [.low, .low, .low, .high]
  | .chuave_LLLL => [.low, .low, .low, .low]
  | .chuave_LF => [.low, .falling]
  | .plateauing_empty => []
  | .plateauing_L => [.low]
  | .plateauing_H => [.high]
  | .plateauing_LL => [.low, .low]
  | .plateauing_LH => [.low, .high]
  | .plateauing_HL => [.high, .low]
  | .plateauing_HH => [.high, .high]
  | .plateauing_LLL => [.low, .low, .low]
  | .plateauing_LLH => [.low, .low, .high]
  | .plateauing_LHL => [.low, .high, .low]
  | .plateauing_LHH => [.low, .high, .high]
  | .plateauing_HLL => [.high, .low, .low]
  | .plateauing_HHL => [.high, .high, .low]
  | .plateauing_HHH => [.high, .high, .high]
  | .plateauing_LLLL => [.low, .low, .low, .low]
  | .plateauing_LLLH => [.low, .low, .low, .high]
  | .plateauing_LLHL => [.low, .low, .high, .low]
  | .plateauing_LLHH => [.low, .low, .high, .high]
  | .plateauing_LHLL => [.low, .high, .low, .low]
  | .plateauing_LHHL => [.low, .high, .high, .low]
  | .plateauing_LHHH => [.low, .high, .high, .high]
  | .plateauing_HLLL => [.high, .low, .low, .low]
  | .plateauing_HHLL => [.high, .high, .low, .low]
  | .plateauing_HHHL => [.high, .high, .high, .low]
  | .plateauing_HHHH => [.high, .high, .high, .high]
  | .plateauing_HLLLH => [.high, .low, .low, .low, .high]
  | .plateauing_LF => [.low, .falling]
  | .kameyama_empty => []
  | .kameyama_H => [.high]
  | .kameyama_F => [.falling]
  | .kameyama_HH => [.high, .high]
  | .kameyama_HF => [.high, .falling]
  | .kameyama_HL => [.high, .low]
  | .kameyama_HHH => [.high, .high, .high]
  | .kameyama_HHF => [.high, .high, .falling]
  | .kameyama_HHL => [.high, .high, .low]
  | .kameyama_HLL => [.high, .low, .low]
  | .kameyama_HHHH => [.high, .high, .high, .high]
  | .kameyama_HHHF => [.high, .high, .high, .falling]
  | .kameyama_HHHL => [.high, .high, .high, .low]
  | .kameyama_HHLL => [.high, .high, .low, .low]
  | .kameyama_HLLL => [.high, .low, .low, .low]
  | .kameyama_LH => [.low, .high]
  | .kameyama_LF => [.low, .falling]
  | .kameyama_LLH => [.low, .low, .high]
  | .kameyama_LLF => [.low, .low, .falling]
  | .kameyama_LHL => [.low, .high, .low]
  | .kameyama_LLLH => [.low, .low, .low, .high]
  | .kameyama_LLLF => [.low, .low, .low, .falling]
  | .kameyama_HLLLF => [.high, .low, .low, .low, .falling]
  | .kameyama_LLHHH => [.low, .low, .high, .high, .high]
  | .kameyama_FLLL => [.falling, .low, .low, .low]
  | .kameyama_LLLL => [.low, .low, .low, .low]

theorem Word.symbols_datum :
    ∀ x : Word, _root_.Jardine2019.Examples.symbols x.datum = x.symbols := by
  decide +kernel

end Jardine2019.Examples
