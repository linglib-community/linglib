module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Jardine2017` — typed example data

Auto-generated from `Linglib/Data/Examples/Jardine2017.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Jardine2017.Examples`.
-/

@[expose] public section

namespace Jardine2017.Examples

def mende_mbu : Datum :=
  { id := "mende_mbu"
    source := ⟨"jardine-2017", "(4)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "mbû"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "F")] }

def mende_ngila : Datum :=
  { id := "mende_ngila"
    source := ⟨"jardine-2017", "(4)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "ngílà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L")] }

def mende_felama : Datum :=
  { id := "mende_felama"
    source := ⟨"jardine-2017", "(4)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "félàmà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "L")] }

def mende_mba : Datum :=
  { id := "mende_mba"
    source := ⟨"jardine-2017", "(4)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "mbǎ̂"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "R-F")] }

def mende_nyaha : Datum :=
  { id := "mende_nyaha"
    source := ⟨"jardine-2017", "(4)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "nyàhâ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "F")] }

def mende_nikili : Datum :=
  { id := "mende_nikili"
    source := ⟨"jardine-2017", "(4)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "nìkílì"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "L")] }

def mende_HHHL : Datum :=
  { id := "mende_HHHL"
    source := ⟨"jardine-2017", "(18)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "HHHL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L")] }

def mende_LLH : Datum :=
  { id := "mende_LLH"
    source := ⟨"jardine-2017", "(18)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "LLH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "H")] }

def mende_LHHL : Datum :=
  { id := "mende_LHHL"
    source := ⟨"jardine-2017", "(18)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "LHHL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "H"), ("tone", "L")] }

def mende_FH : Datum :=
  { id := "mende_FH"
    source := ⟨"jardine-2017", "(20)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "FH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "F"), ("tone", "H")] }

def mende_RHH : Datum :=
  { id := "mende_RHH"
    source := ⟨"jardine-2017", "(20)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "RHH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "R"), ("tone", "H"), ("tone", "H")] }

def mende_RFLL : Datum :=
  { id := "mende_RFLL"
    source := ⟨"jardine-2017", "(20)"⟩
    reportedIn := none
    language := "mend1266"
    primaryText := "R-FLL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "R-F"), ("tone", "L"), ("tone", "L")] }

def hausa_faadi : Datum :=
  { id := "hausa_faadi"
    source := ⟨"jardine-2017", "(6)"⟩
    reportedIn := none
    language := "haus1257"
    primaryText := "fáadì"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L")] }

def hausa_hantunaa : Datum :=
  { id := "hausa_hantunaa"
    source := ⟨"jardine-2017", "(6)"⟩
    reportedIn := none
    language := "haus1257"
    primaryText := "hántúnàa"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "L")] }

def hausa_buhunhunaa : Datum :=
  { id := "hausa_buhunhunaa"
    source := ⟨"jardine-2017", "(6)"⟩
    reportedIn := none
    language := "haus1257"
    primaryText := "búhúnhúnàa"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L")] }

def hausa_manta : Datum :=
  { id := "hausa_manta"
    source := ⟨"jardine-2017", "(6)"⟩
    reportedIn := none
    language := "haus1257"
    primaryText := "mântá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "F"), ("tone", "H")] }

def hausa_karanta : Datum :=
  { id := "hausa_karanta"
    source := ⟨"jardine-2017", "(6)"⟩
    reportedIn := none
    language := "haus1257"
    primaryText := "káràntá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "H")] }

def hausa_kakkaranta : Datum :=
  { id := "hausa_kakkaranta"
    source := ⟨"jardine-2017", "(6)"⟩
    reportedIn := none
    language := "haus1257"
    primaryText := "kákkáràntá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "H")] }

def karanga_pa : Datum :=
  { id := "karanga_pa"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "p-á"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H")] }

def karanga_tora : Datum :=
  { id := "karanga_tora"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "tór-à"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L")] }

def karanga_toresa : Datum :=
  { id := "karanga_toresa"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "tór-ès-á"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "H")] }

def karanga_toresera : Datum :=
  { id := "karanga_toresera"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "tór-és-èr-á"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "H")] }

def karanga_toreserana : Datum :=
  { id := "karanga_toreserana"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "tór-és-ér-àn-á"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "H")] }

def karanga_toreseresana : Datum :=
  { id := "karanga_toreseresana"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "tór-és-ér-ès-àn-á"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "L"), ("tone", "H")] }

def karanga_toreseresesana : Datum :=
  { id := "karanga_toreseresesana"
    source := ⟨"jardine-2017", "(8)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "tór-és-ér-ès-ès-àn-á"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "L"), ("tone", "L"), ("tone", "H")] }

def karanga_HHHLHH : Datum :=
  { id := "karanga_HHHLHH"
    source := ⟨"jardine-2017", "(26)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "HHHLHH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "H"), ("tone", "H")] }

def karanga_HH : Datum :=
  { id := "karanga_HH"
    source := ⟨"jardine-2017", "(26)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "HH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H")] }

def karanga_HHH : Datum :=
  { id := "karanga_HHH"
    source := ⟨"jardine-2017", "(26)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H")] }

def karanga_HHHHHLL : Datum :=
  { id := "karanga_HHHHHLL"
    source := ⟨"jardine-2017", "(27)"⟩
    reportedIn := none
    language := "shon1251"
    primaryText := "HHHHHLL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "H"), ("tone", "L"), ("tone", "L")] }

def kukuya_ba : Datum :=
  { id := "kukuya_ba"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "bá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H")] }

def kukuya_baga : Datum :=
  { id := "kukuya_baga"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "bágá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H")] }

def kukuya_balaga : Datum :=
  { id := "kukuya_balaga"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "bálágá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H")] }

def kukuya_ka : Datum :=
  { id := "kukuya_ka"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "kâ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "F")] }

def kukuya_sama : Datum :=
  { id := "kukuya_sama"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "sámà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L")] }

def kukuya_karaga : Datum :=
  { id := "kukuya_karaga"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "káràgà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "L")] }

def kukuya_sa : Datum :=
  { id := "kukuya_sa"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "sǎ"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "R")] }

def kukuya_kara : Datum :=
  { id := "kukuya_kara"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "kàrá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H")] }

def kukuya_mwaregi : Datum :=
  { id := "kukuya_mwaregi"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "mʷàrə̀gí"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "H")] }

def kukuya_LHH : Datum :=
  { id := "kukuya_LHH"
    source := ⟨"jardine-2017", "(9)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "LHH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "H")] }

def kukuya_HHL : Datum :=
  { id := "kukuya_HHL"
    source := ⟨"jardine-2017", "(31)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "HHL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "L")] }

def kukuya_LLR : Datum :=
  { id := "kukuya_LLR"
    source := ⟨"jardine-2017", "(32)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "LLR"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "R")] }

def kukuya_FLL : Datum :=
  { id := "kukuya_FLL"
    source := ⟨"jardine-2017", "(32)"⟩
    reportedIn := none
    language := "teke1280"
    primaryText := "FLL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "F"), ("tone", "L"), ("tone", "L")] }

def hirosaki_handle : Datum :=
  { id := "hirosaki_handle"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "é"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H")] }

def hirosaki_handleNom : Datum :=
  { id := "hirosaki_handleNom"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "è-gá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H")] }

def hirosaki_niwatori : Datum :=
  { id := "hirosaki_niwatori"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "nìwàtòrí"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "L"), ("tone", "H")] }

def hirosaki_picture : Datum :=
  { id := "hirosaki_picture"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "ê"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "F")] }

def hirosaki_pictureNom : Datum :=
  { id := "hirosaki_pictureNom"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "é-gà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L")] }

def hirosaki_kaminari : Datum :=
  { id := "hirosaki_kaminari"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "kàmìnàrî"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "L"), ("tone", "F")] }

def hirosaki_candy : Datum :=
  { id := "hirosaki_candy"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "àmé"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H")] }

def hirosaki_candyNom : Datum :=
  { id := "hirosaki_candyNom"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "àmè-gá"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "H")] }

def hirosaki_kudamono : Datum :=
  { id := "hirosaki_kudamono"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "kùdàmónò"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "H"), ("tone", "L")] }

def hirosaki_rain : Datum :=
  { id := "hirosaki_rain"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "àmê"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "F")] }

def hirosaki_rainNom : Datum :=
  { id := "hirosaki_rainNom"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "àmé-gà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "L")] }

def hirosaki_toranku : Datum :=
  { id := "hirosaki_toranku"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "tòráǹkù"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "L"), ("tone", "L")] }

def hirosaki_aki : Datum :=
  { id := "hirosaki_aki"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "ákì"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L")] }

def hirosaki_akiga : Datum :=
  { id := "hirosaki_akiga"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "ákì-gà"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "L")] }

def hirosaki_koomori : Datum :=
  { id := "hirosaki_koomori"
    source := ⟨"jardine-2017", "(11)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "kóòmòrì"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "L"), ("tone", "L")] }

def hirosaki_LL : Datum :=
  { id := "hirosaki_LL"
    source := ⟨"jardine-2017", "(36)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "LL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L")] }

def hirosaki_LLL : Datum :=
  { id := "hirosaki_LLL"
    source := ⟨"jardine-2017", "(36)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "LLL"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "L"), ("tone", "L")] }

def hirosaki_HLLLH : Datum :=
  { id := "hirosaki_HLLLH"
    source := ⟨"jardine-2017", "(36)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "HLLLH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "L"), ("tone", "L"), ("tone", "H")] }

def hirosaki_HLHLH : Datum :=
  { id := "hirosaki_HLHLH"
    source := ⟨"jardine-2017", "(36)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "HLHLH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "L"), ("tone", "H"), ("tone", "L"), ("tone", "H")] }

def hirosaki_LHLF : Datum :=
  { id := "hirosaki_LHLF"
    source := ⟨"jardine-2017", "(36)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "LHLF"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "L"), ("tone", "F")] }

def hirosaki_HHH : Datum :=
  { id := "hirosaki_HHH"
    source := ⟨"jardine-2017", "(37)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "HHH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "H"), ("tone", "H"), ("tone", "H")] }

def hirosaki_LHH : Datum :=
  { id := "hirosaki_LHH"
    source := ⟨"jardine-2017", "(37)"⟩
    reportedIn := none
    language := "tsug1237"
    primaryText := "LHH"
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("tone", "L"), ("tone", "H"), ("tone", "H")] }

def all : List Datum := [mende_mbu, mende_ngila, mende_felama, mende_mba, mende_nyaha, mende_nikili, mende_HHHL, mende_LLH, mende_LHHL, mende_FH, mende_RHH, mende_RFLL, hausa_faadi, hausa_hantunaa, hausa_buhunhunaa, hausa_manta, hausa_karanta, hausa_kakkaranta, karanga_pa, karanga_tora, karanga_toresa, karanga_toresera, karanga_toreserana, karanga_toreseresana, karanga_toreseresesana, karanga_HHHLHH, karanga_HH, karanga_HHH, karanga_HHHHHLL, kukuya_ba, kukuya_baga, kukuya_balaga, kukuya_ka, kukuya_sama, kukuya_karaga, kukuya_sa, kukuya_kara, kukuya_mwaregi, kukuya_LHH, kukuya_HHL, kukuya_LLR, kukuya_FLL, hirosaki_handle, hirosaki_handleNom, hirosaki_niwatori, hirosaki_picture, hirosaki_pictureNom, hirosaki_kaminari, hirosaki_candy, hirosaki_candyNom, hirosaki_kudamono, hirosaki_rain, hirosaki_rainNom, hirosaki_toranku, hirosaki_aki, hirosaki_akiga, hirosaki_koomori, hirosaki_LL, hirosaki_LLL, hirosaki_HLLLH, hirosaki_HLHLH, hirosaki_LHLF, hirosaki_HHH, hirosaki_LHH]

/-- The tones of a word's tone-bearing units, in order. -/
inductive SyllableTone where
  /-- H: high -/
  | high
  /-- L: low -/
  | low
  /-- F: falling -/
  | falling
  /-- R: rising -/
  | rising
  /-- R-F: rising-falling -/
  | risingFalling
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `tone`. -/
def tones (e : Datum) : List SyllableTone :=
  (e.features "tone").filterMap (List.lookup · [("H", .high), ("L", .low), ("F", .falling), ("R", .rising), ("R-F", .risingFalling)])

/-- The words and tone patterns of the paper. -/
inductive Word where
  | mende_mbu
  | mende_ngila
  | mende_felama
  | mende_mba
  | mende_nyaha
  | mende_nikili
  | mende_HHHL
  | mende_LLH
  | mende_LHHL
  | mende_FH
  | mende_RHH
  | mende_RFLL
  | hausa_faadi
  | hausa_hantunaa
  | hausa_buhunhunaa
  | hausa_manta
  | hausa_karanta
  | hausa_kakkaranta
  | karanga_pa
  | karanga_tora
  | karanga_toresa
  | karanga_toresera
  | karanga_toreserana
  | karanga_toreseresana
  | karanga_toreseresesana
  | karanga_HHHLHH
  | karanga_HH
  | karanga_HHH
  | karanga_HHHHHLL
  | kukuya_ba
  | kukuya_baga
  | kukuya_balaga
  | kukuya_ka
  | kukuya_sama
  | kukuya_karaga
  | kukuya_sa
  | kukuya_kara
  | kukuya_mwaregi
  | kukuya_LHH
  | kukuya_HHL
  | kukuya_LLR
  | kukuya_FLL
  | hirosaki_handle
  | hirosaki_handleNom
  | hirosaki_niwatori
  | hirosaki_picture
  | hirosaki_pictureNom
  | hirosaki_kaminari
  | hirosaki_candy
  | hirosaki_candyNom
  | hirosaki_kudamono
  | hirosaki_rain
  | hirosaki_rainNom
  | hirosaki_toranku
  | hirosaki_aki
  | hirosaki_akiga
  | hirosaki_koomori
  | hirosaki_LL
  | hirosaki_LLL
  | hirosaki_HLLLH
  | hirosaki_HLHLH
  | hirosaki_LHLF
  | hirosaki_HHH
  | hirosaki_LHH
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Word.all : List Word :=
  [.mende_mbu, .mende_ngila, .mende_felama, .mende_mba, .mende_nyaha, .mende_nikili, .mende_HHHL,
    .mende_LLH, .mende_LHHL, .mende_FH, .mende_RHH, .mende_RFLL, .hausa_faadi, .hausa_hantunaa,
    .hausa_buhunhunaa, .hausa_manta, .hausa_karanta, .hausa_kakkaranta, .karanga_pa,
    .karanga_tora, .karanga_toresa, .karanga_toresera, .karanga_toreserana, .karanga_toreseresana,
    .karanga_toreseresesana, .karanga_HHHLHH, .karanga_HH, .karanga_HHH, .karanga_HHHHHLL,
    .kukuya_ba, .kukuya_baga, .kukuya_balaga, .kukuya_ka, .kukuya_sama, .kukuya_karaga,
    .kukuya_sa, .kukuya_kara, .kukuya_mwaregi, .kukuya_LHH, .kukuya_HHL, .kukuya_LLR, .kukuya_FLL,
    .hirosaki_handle, .hirosaki_handleNom, .hirosaki_niwatori, .hirosaki_picture,
    .hirosaki_pictureNom, .hirosaki_kaminari, .hirosaki_candy, .hirosaki_candyNom,
    .hirosaki_kudamono, .hirosaki_rain, .hirosaki_rainNom, .hirosaki_toranku, .hirosaki_aki,
    .hirosaki_akiga, .hirosaki_koomori, .hirosaki_LL, .hirosaki_LLL, .hirosaki_HLLLH,
    .hirosaki_HLHLH, .hirosaki_LHLF, .hirosaki_HHH, .hirosaki_LHH]

/-- The row of an example. -/
def Word.datum : Word → Datum
  | .mende_mbu => _root_.Jardine2017.Examples.mende_mbu
  | .mende_ngila => _root_.Jardine2017.Examples.mende_ngila
  | .mende_felama => _root_.Jardine2017.Examples.mende_felama
  | .mende_mba => _root_.Jardine2017.Examples.mende_mba
  | .mende_nyaha => _root_.Jardine2017.Examples.mende_nyaha
  | .mende_nikili => _root_.Jardine2017.Examples.mende_nikili
  | .mende_HHHL => _root_.Jardine2017.Examples.mende_HHHL
  | .mende_LLH => _root_.Jardine2017.Examples.mende_LLH
  | .mende_LHHL => _root_.Jardine2017.Examples.mende_LHHL
  | .mende_FH => _root_.Jardine2017.Examples.mende_FH
  | .mende_RHH => _root_.Jardine2017.Examples.mende_RHH
  | .mende_RFLL => _root_.Jardine2017.Examples.mende_RFLL
  | .hausa_faadi => _root_.Jardine2017.Examples.hausa_faadi
  | .hausa_hantunaa => _root_.Jardine2017.Examples.hausa_hantunaa
  | .hausa_buhunhunaa => _root_.Jardine2017.Examples.hausa_buhunhunaa
  | .hausa_manta => _root_.Jardine2017.Examples.hausa_manta
  | .hausa_karanta => _root_.Jardine2017.Examples.hausa_karanta
  | .hausa_kakkaranta => _root_.Jardine2017.Examples.hausa_kakkaranta
  | .karanga_pa => _root_.Jardine2017.Examples.karanga_pa
  | .karanga_tora => _root_.Jardine2017.Examples.karanga_tora
  | .karanga_toresa => _root_.Jardine2017.Examples.karanga_toresa
  | .karanga_toresera => _root_.Jardine2017.Examples.karanga_toresera
  | .karanga_toreserana => _root_.Jardine2017.Examples.karanga_toreserana
  | .karanga_toreseresana => _root_.Jardine2017.Examples.karanga_toreseresana
  | .karanga_toreseresesana => _root_.Jardine2017.Examples.karanga_toreseresesana
  | .karanga_HHHLHH => _root_.Jardine2017.Examples.karanga_HHHLHH
  | .karanga_HH => _root_.Jardine2017.Examples.karanga_HH
  | .karanga_HHH => _root_.Jardine2017.Examples.karanga_HHH
  | .karanga_HHHHHLL => _root_.Jardine2017.Examples.karanga_HHHHHLL
  | .kukuya_ba => _root_.Jardine2017.Examples.kukuya_ba
  | .kukuya_baga => _root_.Jardine2017.Examples.kukuya_baga
  | .kukuya_balaga => _root_.Jardine2017.Examples.kukuya_balaga
  | .kukuya_ka => _root_.Jardine2017.Examples.kukuya_ka
  | .kukuya_sama => _root_.Jardine2017.Examples.kukuya_sama
  | .kukuya_karaga => _root_.Jardine2017.Examples.kukuya_karaga
  | .kukuya_sa => _root_.Jardine2017.Examples.kukuya_sa
  | .kukuya_kara => _root_.Jardine2017.Examples.kukuya_kara
  | .kukuya_mwaregi => _root_.Jardine2017.Examples.kukuya_mwaregi
  | .kukuya_LHH => _root_.Jardine2017.Examples.kukuya_LHH
  | .kukuya_HHL => _root_.Jardine2017.Examples.kukuya_HHL
  | .kukuya_LLR => _root_.Jardine2017.Examples.kukuya_LLR
  | .kukuya_FLL => _root_.Jardine2017.Examples.kukuya_FLL
  | .hirosaki_handle => _root_.Jardine2017.Examples.hirosaki_handle
  | .hirosaki_handleNom => _root_.Jardine2017.Examples.hirosaki_handleNom
  | .hirosaki_niwatori => _root_.Jardine2017.Examples.hirosaki_niwatori
  | .hirosaki_picture => _root_.Jardine2017.Examples.hirosaki_picture
  | .hirosaki_pictureNom => _root_.Jardine2017.Examples.hirosaki_pictureNom
  | .hirosaki_kaminari => _root_.Jardine2017.Examples.hirosaki_kaminari
  | .hirosaki_candy => _root_.Jardine2017.Examples.hirosaki_candy
  | .hirosaki_candyNom => _root_.Jardine2017.Examples.hirosaki_candyNom
  | .hirosaki_kudamono => _root_.Jardine2017.Examples.hirosaki_kudamono
  | .hirosaki_rain => _root_.Jardine2017.Examples.hirosaki_rain
  | .hirosaki_rainNom => _root_.Jardine2017.Examples.hirosaki_rainNom
  | .hirosaki_toranku => _root_.Jardine2017.Examples.hirosaki_toranku
  | .hirosaki_aki => _root_.Jardine2017.Examples.hirosaki_aki
  | .hirosaki_akiga => _root_.Jardine2017.Examples.hirosaki_akiga
  | .hirosaki_koomori => _root_.Jardine2017.Examples.hirosaki_koomori
  | .hirosaki_LL => _root_.Jardine2017.Examples.hirosaki_LL
  | .hirosaki_LLL => _root_.Jardine2017.Examples.hirosaki_LLL
  | .hirosaki_HLLLH => _root_.Jardine2017.Examples.hirosaki_HLLLH
  | .hirosaki_HLHLH => _root_.Jardine2017.Examples.hirosaki_HLHLH
  | .hirosaki_LHLF => _root_.Jardine2017.Examples.hirosaki_LHLF
  | .hirosaki_HHH => _root_.Jardine2017.Examples.hirosaki_HHH
  | .hirosaki_LHH => _root_.Jardine2017.Examples.hirosaki_LHH

theorem Word.map_datum_all :
    Word.all.map Word.datum = _root_.Jardine2017.Examples.all := rfl

/-- The values the example records under `tone`. -/
def Word.tones : Word → List SyllableTone
  | .mende_mbu => [.falling]
  | .mende_ngila => [.high, .low]
  | .mende_felama => [.high, .low, .low]
  | .mende_mba => [.risingFalling]
  | .mende_nyaha => [.low, .falling]
  | .mende_nikili => [.low, .high, .low]
  | .mende_HHHL => [.high, .high, .high, .low]
  | .mende_LLH => [.low, .low, .high]
  | .mende_LHHL => [.low, .high, .high, .low]
  | .mende_FH => [.falling, .high]
  | .mende_RHH => [.rising, .high, .high]
  | .mende_RFLL => [.risingFalling, .low, .low]
  | .hausa_faadi => [.high, .low]
  | .hausa_hantunaa => [.high, .high, .low]
  | .hausa_buhunhunaa => [.high, .high, .high, .low]
  | .hausa_manta => [.falling, .high]
  | .hausa_karanta => [.high, .low, .high]
  | .hausa_kakkaranta => [.high, .high, .low, .high]
  | .karanga_pa => [.high]
  | .karanga_tora => [.high, .low]
  | .karanga_toresa => [.high, .low, .high]
  | .karanga_toresera => [.high, .high, .low, .high]
  | .karanga_toreserana => [.high, .high, .high, .low, .high]
  | .karanga_toreseresana => [.high, .high, .high, .low, .low, .high]
  | .karanga_toreseresesana => [.high, .high, .high, .low, .low, .low, .high]
  | .karanga_HHHLHH => [.high, .high, .high, .low, .high, .high]
  | .karanga_HH => [.high, .high]
  | .karanga_HHH => [.high, .high, .high]
  | .karanga_HHHHHLL => [.high, .high, .high, .high, .high, .low, .low]
  | .kukuya_ba => [.high]
  | .kukuya_baga => [.high, .high]
  | .kukuya_balaga => [.high, .high, .high]
  | .kukuya_ka => [.falling]
  | .kukuya_sama => [.high, .low]
  | .kukuya_karaga => [.high, .low, .low]
  | .kukuya_sa => [.rising]
  | .kukuya_kara => [.low, .high]
  | .kukuya_mwaregi => [.low, .low, .high]
  | .kukuya_LHH => [.low, .high, .high]
  | .kukuya_HHL => [.high, .high, .low]
  | .kukuya_LLR => [.low, .low, .rising]
  | .kukuya_FLL => [.falling, .low, .low]
  | .hirosaki_handle => [.high]
  | .hirosaki_handleNom => [.low, .high]
  | .hirosaki_niwatori => [.low, .low, .low, .high]
  | .hirosaki_picture => [.falling]
  | .hirosaki_pictureNom => [.high, .low]
  | .hirosaki_kaminari => [.low, .low, .low, .falling]
  | .hirosaki_candy => [.low, .high]
  | .hirosaki_candyNom => [.low, .low, .high]
  | .hirosaki_kudamono => [.low, .low, .high, .low]
  | .hirosaki_rain => [.low, .falling]
  | .hirosaki_rainNom => [.low, .high, .low]
  | .hirosaki_toranku => [.low, .high, .low, .low]
  | .hirosaki_aki => [.high, .low]
  | .hirosaki_akiga => [.high, .low, .low]
  | .hirosaki_koomori => [.high, .low, .low, .low]
  | .hirosaki_LL => [.low, .low]
  | .hirosaki_LLL => [.low, .low, .low]
  | .hirosaki_HLLLH => [.high, .low, .low, .low, .high]
  | .hirosaki_HLHLH => [.high, .low, .high, .low, .high]
  | .hirosaki_LHLF => [.low, .high, .low, .falling]
  | .hirosaki_HHH => [.high, .high, .high]
  | .hirosaki_LHH => [.low, .high, .high]

theorem Word.tones_datum :
    ∀ x : Word, _root_.Jardine2017.Examples.tones x.datum = x.tones := by
  decide +kernel

end Jardine2017.Examples
