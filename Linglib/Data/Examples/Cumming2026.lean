module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Cumming2026` — typed example data

Auto-generated from `Linglib/Data/Examples/Cumming2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Cumming2026.Examples`.
-/

@[expose] public section

namespace Cumming2026.Examples

def ex_1 : Datum :=
  { id := "cumming2026_1"
    source := ⟨"cumming-2026", "(1)"⟩
    language := "stan1293"
    primaryText := "Alma will enjoy the meal."
    context := "Alma is about to eat a meal the speaker has good grounds for thinking she will enjoy: she enjoyed it when the speaker prepared it before, the speaker has sampled it, and it tastes good."
    judgment := .acceptable
    paperFeatures := [("form", "future (will)"), ("timeline", "evidence < speech < event")] }

def ex_2_prior : Datum :=
  { id := "cumming2026_2_prior"
    source := ⟨"cumming-2026", "(2)"⟩
    language := "stan1293"
    primaryText := "Alma enjoyed the meal."
    context := "The next day, with only the prior inferential grounds of (1)."
    judgment := .acceptable
    paperFeatures := [("form", "simple past"), ("timeline", "evidence < event < speech"), ("felicity", "infelicitous")] }

def ex_2_downstream : Datum :=
  { id := "cumming2026_2_downstream"
    source := ⟨"cumming-2026", "(2)"⟩
    language := "stan1293"
    primaryText := "Alma enjoyed the meal."
    context := "Alma told the speaker after the meal that she enjoyed it."
    judgment := .acceptable
    paperFeatures := [("form", "simple past"), ("timeline", "event < evidence < speech")] }

def ex_4a : Datum :=
  { id := "cumming2026_4a"
    source := ⟨"cumming-2026", "(4a)"⟩
    language := "stan1293"
    primaryText := "Alma will have enjoyed the meal."
    context := "The next day, with only the prior inferential grounds of (1)."
    judgment := .acceptable
    paperFeatures := [("form", "will have V-ed"), ("timeline", "evidence < event < speech")] }

def ex_11c : Datum :=
  { id := "cumming2026_11c"
    source := ⟨"cumming-2026", "(11c)"⟩
    language := "stan1293"
    primaryText := "Alma will be enjoying the meal (right now)."
    judgment := .acceptable
    paperFeatures := [("form", "will now be V-ing"), ("timeline", "evidence < event = speech")] }

def ex_12b : Datum :=
  { id := "cumming2026_12b"
    source := ⟨"cumming-2026", "(12b)"⟩
    language := "stan1293"
    primaryText := "Alma is enjoying the meal (right now)."
    judgment := .acceptable
    paperFeatures := [("form", "present progressive"), ("timeline", "evidence < event = speech"), ("felicity", "infelicitous")] }

def ex_21a_inferential : Datum :=
  { id := "cumming2026_21a_inferential"
    source := ⟨"cumming-2026", "(21a)"⟩
    language := "stan1293"
    primaryText := "The Fed will have raised interest rates at today's meeting."
    judgment := .acceptable
    paperFeatures := [("form", "will have V-ed"), ("timeline", "evidence < event < speech")] }

def ex_21a_abductive : Datum :=
  { id := "cumming2026_21a_abductive"
    source := ⟨"cumming-2026", "(21a)"⟩
    language := "stan1293"
    primaryText := "The Fed will have raised interest rates at today's meeting."
    context := "After the meeting, having just read in the evening paper that the rates were raised."
    judgment := .acceptable
    paperFeatures := [("form", "will have V-ed"), ("timeline", "event < evidence < speech"), ("felicity", "infelicitous")] }

def ex_13a : Datum :=
  { id := "cumming2026_13a"
    source := ⟨"lee-2013", "(1a)"⟩
    language := "kore1280"
    primaryText := "Pi-ka o-∅-te-la."
    glossedWords := [⟨['P', 'i', '-', 'k', 'a'], ['r', 'a', 'i', 'n', '-', 'N', 'O', 'M'], [⟨['P', 'i'], ['r', 'a', 'i', 'n'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', '-', '∅', '-', 't', 'e', '-', 'l', 'a'], ['f', 'a', 'l', 'l', '-', 'P', 'R', 'E', 'S', '-', 'T', 'E', '-', 'D', 'E', 'C', 'L'], [⟨['o'], ['f', 'a', 'l', 'l'], none⟩, ⟨['∅'], ['P', 'R', 'E', 'S'], some '-'⟩, ⟨['t', 'e'], ['T', 'E'], some '-'⟩, ⟨['l', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Yenghi saw it raining yesterday; now she says."
    judgment := .acceptable
    paperFeatures := [("form", "-te PRES"), ("timeline", "evidence = event < speech")] }

def ex_13b : Datum :=
  { id := "cumming2026_13b"
    source := ⟨"lee-2013", "(1b)"⟩
    language := "kore1280"
    primaryText := "Pi-ka o-ass-te-la."
    glossedWords := [⟨['P', 'i', '-', 'k', 'a'], ['r', 'a', 'i', 'n', '-', 'N', 'O', 'M'], [⟨['P', 'i'], ['r', 'a', 'i', 'n'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', '-', 'a', 's', 's', '-', 't', 'e', '-', 'l', 'a'], ['f', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '-', 'T', 'E', '-', 'D', 'E', 'C', 'L'], [⟨['o'], ['f', 'a', 'l', 'l'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'e'], ['T', 'E'], some '-'⟩, ⟨['l', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Yenghi saw yesterday that the ground was wet; now she says."
    judgment := .acceptable
    paperFeatures := [("form", "-te PAST"), ("timeline", "event < evidence < speech")] }

def ex_13c : Datum :=
  { id := "cumming2026_13c"
    source := ⟨"lee-2013", "(1c)"⟩
    language := "kore1280"
    primaryText := "Pi-ka o-kyess-te-la."
    glossedWords := [⟨['P', 'i', '-', 'k', 'a'], ['r', 'a', 'i', 'n', '-', 'N', 'O', 'M'], [⟨['P', 'i'], ['r', 'a', 'i', 'n'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', '-', 'k', 'y', 'e', 's', 's', '-', 't', 'e', '-', 'l', 'a'], ['f', 'a', 'l', 'l', '-', 'F', 'U', 'T', '-', 'T', 'E', '-', 'D', 'E', 'C', 'L'], [⟨['o'], ['f', 'a', 'l', 'l'], none⟩, ⟨['k', 'y', 'e', 's', 's'], ['F', 'U', 'T'], some '-'⟩, ⟨['t', 'e'], ['T', 'E'], some '-'⟩, ⟨['l', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Yenghi saw the overcast sky yesterday; now she says."
    judgment := .acceptable
    paperFeatures := [("form", "-te FUT"), ("timeline", "evidence < event < speech")] }

def ex_14a : Datum :=
  { id := "cumming2026_14a"
    source := ⟨"lee-2011", "(65b)"⟩
    language := "kore1280"
    primaryText := "Cikum pi-ka o-∅-ney."
    glossedWords := [⟨['C', 'i', 'k', 'u', 'm'], ['n', 'o', 'w'], [⟨['C', 'i', 'k', 'u', 'm'], ['n', 'o', 'w'], none⟩]⟩, ⟨['p', 'i', '-', 'k', 'a'], ['r', 'a', 'i', 'n', '-', 'N', 'O', 'M'], [⟨['p', 'i'], ['r', 'a', 'i', 'n'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', '-', '∅', '-', 'n', 'e', 'y'], ['f', 'a', 'l', 'l', '-', 'P', 'R', 'E', 'S', '-', 'N', 'E', 'Y', '.', 'D', 'E', 'C', 'L'], [⟨['o'], ['f', 'a', 'l', 'l'], none⟩, ⟨['∅'], ['P', 'R', 'E', 'S'], some '-'⟩, ⟨['n', 'e', 'y'], ['N', 'E', 'Y', '.', 'D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Chelswu sees it raining now and says."
    judgment := .acceptable
    paperFeatures := [("form", "-ney PRES"), ("timeline", "evidence = event = speech")] }

def ex_14b : Datum :=
  { id := "cumming2026_14b"
    source := ⟨"lee-2011", "(67b)"⟩
    language := "kore1280"
    primaryText := "Cokum cen-ey pi-ka o-ass-ney."
    glossedWords := [⟨['C', 'o', 'k', 'u', 'm'], ['l', 'i', 't', 't', 'l', 'e'], [⟨['C', 'o', 'k', 'u', 'm'], ['l', 'i', 't', 't', 'l', 'e'], none⟩]⟩, ⟨['c', 'e', 'n', '-', 'e', 'y'], ['a', 'g', 'o', '-', 'a', 't'], [⟨['c', 'e', 'n'], ['a', 'g', 'o'], none⟩, ⟨['e', 'y'], ['a', 't'], some '-'⟩]⟩, ⟨['p', 'i', '-', 'k', 'a'], ['r', 'a', 'i', 'n', '-', 'N', 'O', 'M'], [⟨['p', 'i'], ['r', 'a', 'i', 'n'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', '-', 'a', 's', 's', '-', 'n', 'e', 'y'], ['f', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T', '-', 'N', 'E', 'Y', '.', 'D', 'E', 'C', 'L'], [⟨['o'], ['f', 'a', 'l', 'l'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['n', 'e', 'y'], ['N', 'E', 'Y', '.', 'D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Chelswu sees the wet ground now and says."
    judgment := .acceptable
    paperFeatures := [("form", "-ney PAST"), ("timeline", "event < evidence = speech")] }

def ex_14c : Datum :=
  { id := "cumming2026_14c"
    source := ⟨"lee-2011", "(69b)"⟩
    language := "kore1280"
    primaryText := "Onul pam-ey pi-ka o-kyess-ney."
    glossedWords := [⟨['O', 'n', 'u', 'l'], ['t', 'o', 'd', 'a', 'y'], [⟨['O', 'n', 'u', 'l'], ['t', 'o', 'd', 'a', 'y'], none⟩]⟩, ⟨['p', 'a', 'm', '-', 'e', 'y'], ['n', 'i', 'g', 'h', 't', '-', 'a', 't'], [⟨['p', 'a', 'm'], ['n', 'i', 'g', 'h', 't'], none⟩, ⟨['e', 'y'], ['a', 't'], some '-'⟩]⟩, ⟨['p', 'i', '-', 'k', 'a'], ['r', 'a', 'i', 'n', '-', 'N', 'O', 'M'], [⟨['p', 'i'], ['r', 'a', 'i', 'n'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', '-', 'k', 'y', 'e', 's', 's', '-', 'n', 'e', 'y'], ['f', 'a', 'l', 'l', '-', 'F', 'U', 'T', '-', 'N', 'E', 'Y', '.', 'D', 'E', 'C', 'L'], [⟨['o'], ['f', 'a', 'l', 'l'], none⟩, ⟨['k', 'y', 'e', 's', 's'], ['F', 'U', 'T'], some '-'⟩, ⟨['n', 'e', 'y'], ['N', 'E', 'Y', '.', 'D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Chelswu sees the cloudy sky now and says."
    judgment := .acceptable
    paperFeatures := [("form", "-ney FUT"), ("timeline", "evidence = speech < event")] }

def ex_15_nfut : Datum :=
  { id := "cumming2026_15_nfut"
    source := ⟨"koev-2017", "(24)"⟩
    language := "bulg1262"
    primaryText := "Včera v Pariž valja-∅-l-o."
    glossedWords := [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], [⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], none⟩]⟩, ⟨['v', 'a', 'l', 'j', 'a', '-', '∅', '-', 'l', '-', 'o'], ['r', 'a', 'i', 'n', '-', 'N', 'F', 'U', 'T', '-', 'E', 'V', '-', 'N', 'E', 'U', 'T'], [⟨['v', 'a', 'l', 'j', 'a'], ['r', 'a', 'i', 'n'], none⟩, ⟨['∅'], ['N', 'F', 'U', 'T'], some '-'⟩, ⟨['l'], ['E', 'V'], some '-'⟩, ⟨['o'], ['N', 'E', 'U', 'T'], some '-'⟩]⟩]
    context := "You learned earlier today that it had rained yesterday in Paris."
    judgment := .acceptable
    paperFeatures := [("form", "NFUT + -l"), ("timeline", "event < evidence < speech")] }

def ex_15_fut : Datum :=
  { id := "cumming2026_15_fut"
    source := ⟨"koev-2017", "(24)"⟩
    language := "bulg1262"
    primaryText := "Včera v Pariž štja-l-o da vali."
    glossedWords := [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], [⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], none⟩]⟩, ⟨['š', 't', 'j', 'a', '-', 'l', '-', 'o'], ['w', 'i', 'l', 'l', '-', 'E', 'V', '-', 'N', 'E', 'U', 'T'], [⟨['š', 't', 'j', 'a'], ['w', 'i', 'l', 'l'], none⟩, ⟨['l'], ['E', 'V'], some '-'⟩, ⟨['o'], ['N', 'E', 'U', 'T'], some '-'⟩]⟩, ⟨['d', 'a'], ['t', 'o'], [⟨['d', 'a'], ['t', 'o'], none⟩]⟩, ⟨['v', 'a', 'l', 'i'], ['r', 'a', 'i', 'n'], [⟨['v', 'a', 'l', 'i'], ['r', 'a', 'i', 'n'], none⟩]⟩]
    context := "You learned earlier today that it had rained yesterday in Paris."
    judgment := .unacceptable
    paperFeatures := [("form", "FUT + -l"), ("timeline", "event < evidence < speech")] }

def ex_16_fut : Datum :=
  { id := "cumming2026_16_fut"
    source := ⟨"koev-2017", "(25)"⟩
    language := "bulg1262"
    primaryText := "Včera v Pariž štja-l-o da vali."
    glossedWords := [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], [⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], none⟩]⟩, ⟨['š', 't', 'j', 'a', '-', 'l', '-', 'o'], ['w', 'i', 'l', 'l', '-', 'E', 'V', '-', 'N', 'E', 'U', 'T'], [⟨['š', 't', 'j', 'a'], ['w', 'i', 'l', 'l'], none⟩, ⟨['l'], ['E', 'V'], some '-'⟩, ⟨['o'], ['N', 'E', 'U', 'T'], some '-'⟩]⟩, ⟨['d', 'a'], ['t', 'o'], [⟨['d', 'a'], ['t', 'o'], none⟩]⟩, ⟨['v', 'a', 'l', 'i'], ['r', 'a', 'i', 'n'], [⟨['v', 'a', 'l', 'i'], ['r', 'a', 'i', 'n'], none⟩]⟩]
    context := "The day before yesterday you watched the weather forecast and learned that it was going to rain yesterday in Paris."
    judgment := .acceptable
    paperFeatures := [("form", "FUT + -l"), ("timeline", "evidence < event < speech")] }

def ex_16_nfut : Datum :=
  { id := "cumming2026_16_nfut"
    source := ⟨"koev-2017", "(25)"⟩
    language := "bulg1262"
    primaryText := "Včera v Pariž valja-∅-l-o."
    glossedWords := [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['V', 'č', 'e', 'r', 'a'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], [⟨['P', 'a', 'r', 'i', 'ž'], ['P', 'a', 'r', 'i', 's'], none⟩]⟩, ⟨['v', 'a', 'l', 'j', 'a', '-', '∅', '-', 'l', '-', 'o'], ['r', 'a', 'i', 'n', '-', 'N', 'F', 'U', 'T', '-', 'E', 'V', '-', 'N', 'E', 'U', 'T'], [⟨['v', 'a', 'l', 'j', 'a'], ['r', 'a', 'i', 'n'], none⟩, ⟨['∅'], ['N', 'F', 'U', 'T'], some '-'⟩, ⟨['l'], ['E', 'V'], some '-'⟩, ⟨['o'], ['N', 'E', 'U', 'T'], some '-'⟩]⟩]
    context := "The day before yesterday you watched the weather forecast and learned that it was going to rain yesterday in Paris."
    judgment := .unacceptable
    paperFeatures := [("form", "NFUT + -l"), ("timeline", "evidence < event < speech")] }

def ex_33a : Datum :=
  { id := "cumming2026_33a"
    source := ⟨"koev-2017", "(15)"⟩
    language := "bulg1262"
    primaryText := "Utre v Sofia valja-∅-l-o."
    glossedWords := [⟨['U', 't', 'r', 'e'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['U', 't', 'r', 'e'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['S', 'o', 'f', 'i', 'a'], ['S', 'o', 'f', 'i', 'a'], [⟨['S', 'o', 'f', 'i', 'a'], ['S', 'o', 'f', 'i', 'a'], none⟩]⟩, ⟨['v', 'a', 'l', 'j', 'a', '-', '∅', '-', 'l', '-', 'o'], ['r', 'a', 'i', 'n', '-', 'N', 'F', 'U', 'T', '-', 'E', 'V', '-', 'N', 'E', 'U', 'T'], [⟨['v', 'a', 'l', 'j', 'a'], ['r', 'a', 'i', 'n'], none⟩, ⟨['∅'], ['N', 'F', 'U', 'T'], some '-'⟩, ⟨['l'], ['E', 'V'], some '-'⟩, ⟨['o'], ['N', 'E', 'U', 'T'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("form", "NFUT + -l"), ("timeline", "evidence = speech < event")] }

def ex_33b : Datum :=
  { id := "cumming2026_33b"
    source := ⟨"koev-2017", "(16)"⟩
    language := "bulg1262"
    primaryText := "Utre toj bi-∅-l v Sofia."
    glossedWords := [⟨['U', 't', 'r', 'e'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['U', 't', 'r', 'e'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['t', 'o', 'j'], ['h', 'e'], [⟨['t', 'o', 'j'], ['h', 'e'], none⟩]⟩, ⟨['b', 'i', '-', '∅', '-', 'l'], ['b', 'e', '-', 'N', 'F', 'U', 'T', '-', 'E', 'V'], [⟨['b', 'i'], ['b', 'e'], none⟩, ⟨['∅'], ['N', 'F', 'U', 'T'], some '-'⟩, ⟨['l'], ['E', 'V'], some '-'⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['S', 'o', 'f', 'i', 'a'], ['S', 'o', 'f', 'i', 'a'], [⟨['S', 'o', 'f', 'i', 'a'], ['S', 'o', 'f', 'i', 'a'], none⟩]⟩]
    context := "The speaker knows only of the plan."
    judgment := .acceptable
    paperFeatures := [("form", "NFUT + -l"), ("timeline", "evidence = speech < event"), ("scheduled", "yes")] }

def ex_34 : Datum :=
  { id := "cumming2026_34"
    source := ⟨"lee-2013", "(9a)"⟩
    language := "kore1280"
    primaryText := "Obama-ka naycwu-ey hankwuk-ey o-∅-te-la."
    glossedWords := [⟨['O', 'b', 'a', 'm', 'a', '-', 'k', 'a'], ['O', 'b', 'a', 'm', 'a', '-', 'N', 'O', 'M'], [⟨['O', 'b', 'a', 'm', 'a'], ['O', 'b', 'a', 'm', 'a'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['n', 'a', 'y', 'c', 'w', 'u', '-', 'e', 'y'], ['n', 'e', 'x', 't', '.', 'w', 'e', 'e', 'k', '-', 'a', 't'], [⟨['n', 'a', 'y', 'c', 'w', 'u'], ['n', 'e', 'x', 't', '.', 'w', 'e', 'e', 'k'], none⟩, ⟨['e', 'y'], ['a', 't'], some '-'⟩]⟩, ⟨['h', 'a', 'n', 'k', 'w', 'u', 'k', '-', 'e', 'y'], ['K', 'o', 'r', 'e', 'a', '-', 't', 'o'], [⟨['h', 'a', 'n', 'k', 'w', 'u', 'k'], ['K', 'o', 'r', 'e', 'a'], none⟩, ⟨['e', 'y'], ['t', 'o'], some '-'⟩]⟩, ⟨['o', '-', '∅', '-', 't', 'e', '-', 'l', 'a'], ['c', 'o', 'm', 'e', '-', 'P', 'R', 'E', 'S', '-', 'T', 'E', '-', 'D', 'E', 'C', 'L'], [⟨['o'], ['c', 'o', 'm', 'e'], none⟩, ⟨['∅'], ['P', 'R', 'E', 'S'], some '-'⟩, ⟨['t', 'e'], ['T', 'E'], some '-'⟩, ⟨['l', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    context := "Yenghi read the newspaper yesterday, which mentioned Obama's visit to Korea next week; now she says."
    judgment := .acceptable
    paperFeatures := [("form", "-te PRES"), ("timeline", "evidence < speech < event"), ("scheduled", "yes")] }

def ex_28b : Datum :=
  { id := "cumming2026_28b"
    source := ⟨"ninan-2022", "p. 433"⟩
    language := "stan1293"
    primaryText := "He's great. He spent the weekend in New York."
    context := "Jack told the speaker on Thursday that he was leaving the next day for a weekend in New York; on Monday, without having heard from him, the speaker is asked how Jack is doing."
    judgment := .acceptable
    paperFeatures := [("form", "simple past"), ("timeline", "evidence < event < speech"), ("scheduled", "yes")] }

def ex_29 : Datum :=
  { id := "cumming2026_29"
    source := ⟨"cariani-2021", "p. 262"⟩
    language := "stan1293"
    primaryText := "Simona returned them."
    context := "At 1 p.m. Simona told Akari she would be at the library at 2 p.m. to return some books; at 2:30 p.m. Jess asks Akari whether the books were returned."
    judgment := .acceptable
    paperFeatures := [("form", "simple past"), ("timeline", "evidence < event < speech"), ("scheduled", "yes")] }

def ex_30 : Datum :=
  { id := "cumming2026_30"
    source := ⟨"cumming-2026", "(30)"⟩
    language := "stan1293"
    primaryText := "Alma is enjoying the meal tonight."
    judgment := .ungrammatical
    paperFeatures := [("form", "present progressive"), ("timeline", "evidence = speech < event")] }

def ex_31a : Datum :=
  { id := "cumming2026_31a"
    source := ⟨"cumming-2026", "(31a)"⟩
    language := "stan1293"
    primaryText := "Jack is spending next weekend in New York."
    context := "The scenario of (28)."
    judgment := .acceptable
    paperFeatures := [("form", "present progressive"), ("timeline", "evidence < speech < event"), ("scheduled", "yes")] }

def ex_31b : Datum :=
  { id := "cumming2026_31b"
    source := ⟨"cumming-2026", "(31b)"⟩
    language := "stan1293"
    primaryText := "Simona is returning the books later today."
    context := "The scenario of (29)."
    judgment := .acceptable
    paperFeatures := [("form", "present progressive"), ("timeline", "evidence < speech < event"), ("scheduled", "yes")] }

def all : List Datum := [ex_1, ex_2_prior, ex_2_downstream, ex_4a, ex_11c, ex_12b, ex_21a_inferential, ex_21a_abductive, ex_13a, ex_13b, ex_13c, ex_14a, ex_14b, ex_14c, ex_15_nfut, ex_15_fut, ex_16_fut, ex_16_nfut, ex_33a, ex_33b, ex_34, ex_28b, ex_29, ex_30, ex_31a, ex_31b]

/-- The tense of the sentence, alone or under an evidential. -/
inductive Form where
  /-- future (will): *will* of a future event -/
  | willFuture
  /-- simple past: the English simple past -/
  | simplePast
  /-- will have V-ed: *will have* of a past event -/
  | willHave
  /-- will now be V-ing: *will be* of a present event -/
  | willNow
  /-- present progressive: the English present progressive -/
  | presentProgressive
  /-- -te PAST: Korean *-te* over the past *-ess* -/
  | tePast
  /-- -te PRES: Korean *-te* over the null present -/
  | tePresent
  /-- -te FUT: Korean *-te* over the future *-kyess* -/
  | teFuture
  /-- -ney PAST: Korean *-ney* over the past *-ess* -/
  | neyPast
  /-- -ney PRES: Korean *-ney* over the null present -/
  | neyPresent
  /-- -ney FUT: Korean *-ney* over the future *-kyess* -/
  | neyFuture
  /-- NFUT + -l: Bulgarian *-l* with the null nonfuture -/
  | lNonfuture
  /-- FUT + -l: Bulgarian *-l* with the future *šte* -/
  | lFuture
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `form`. -/
def form (e : Datum) : Option Form :=
  e.parse? "form" [("future (will)", .willFuture), ("simple past", .simplePast), ("will have V-ed", .willHave),
    ("will now be V-ing", .willNow), ("present progressive", .presentProgressive),
    ("-te PAST", .tePast), ("-te PRES", .tePresent), ("-te FUT", .teFuture),
    ("-ney PAST", .neyPast), ("-ney PRES", .neyPresent), ("-ney FUT", .neyFuture),
    ("NFUT + -l", .lNonfuture), ("FUT + -l", .lFuture)]

/-- The order in the scenario of the event, the acquisition of the evidence and speech. -/
inductive Timeline where
  /-- evidence < speech < event: the evidence is acquired before speech, and the event is after it -/
  | evidenceSpeechEvent
  /-- evidence < event < speech: the evidence is acquired before the event, and the event is before speech -/
  | evidenceEventSpeech
  /-- event < evidence < speech: the evidence is acquired after the event and before speech -/
  | eventEvidenceSpeech
  /-- evidence < event = speech: the evidence is acquired before an event under way at speech -/
  | evidenceEventAtSpeech
  /-- evidence = event < speech: the evidence is acquired during the event, before speech -/
  | evidenceAtEventSpeech
  /-- evidence = event = speech: the evidence is acquired at speech from an event under way -/
  | allAtSpeech
  /-- event < evidence = speech: the evidence is acquired at speech, after the event -/
  | eventEvidenceAtSpeech
  /-- evidence = speech < event: the evidence is acquired at speech, before the event -/
  | evidenceAtSpeechEvent
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `timeline`. -/
def timeline (e : Datum) : Option Timeline :=
  e.parse? "timeline" [("evidence < speech < event", .evidenceSpeechEvent),
    ("evidence < event < speech", .evidenceEventSpeech),
    ("event < evidence < speech", .eventEvidenceSpeech),
    ("evidence < event = speech", .evidenceEventAtSpeech),
    ("evidence = event < speech", .evidenceAtEventSpeech),
    ("evidence = event = speech", .allAtSpeech),
    ("event < evidence = speech", .eventEvidenceAtSpeech),
    ("evidence = speech < event", .evidenceAtSpeechEvent)]

/-- Whether the event is planned or scheduled. -/
inductive Scheduled where
  /-- yes: the event is planned or scheduled -/
  | yes
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `scheduled`. -/
def scheduled (e : Datum) : Option Scheduled :=
  e.parse? "scheduled" [("yes", .yes)]

/-- The examples of the paper. -/
inductive Example where
  | ex_1
  | ex_2_prior
  | ex_2_downstream
  | ex_4a
  | ex_11c
  | ex_12b
  | ex_21a_inferential
  | ex_21a_abductive
  | ex_13a
  | ex_13b
  | ex_13c
  | ex_14a
  | ex_14b
  | ex_14c
  | ex_15_nfut
  | ex_15_fut
  | ex_16_fut
  | ex_16_nfut
  | ex_33a
  | ex_33b
  | ex_34
  | ex_28b
  | ex_29
  | ex_30
  | ex_31a
  | ex_31b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_1, .ex_2_prior, .ex_2_downstream, .ex_4a, .ex_11c, .ex_12b, .ex_21a_inferential,
    .ex_21a_abductive, .ex_13a, .ex_13b, .ex_13c, .ex_14a, .ex_14b, .ex_14c, .ex_15_nfut,
    .ex_15_fut, .ex_16_fut, .ex_16_nfut, .ex_33a, .ex_33b, .ex_34, .ex_28b, .ex_29, .ex_30,
    .ex_31a, .ex_31b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_1 => _root_.Cumming2026.Examples.ex_1
  | .ex_2_prior => _root_.Cumming2026.Examples.ex_2_prior
  | .ex_2_downstream => _root_.Cumming2026.Examples.ex_2_downstream
  | .ex_4a => _root_.Cumming2026.Examples.ex_4a
  | .ex_11c => _root_.Cumming2026.Examples.ex_11c
  | .ex_12b => _root_.Cumming2026.Examples.ex_12b
  | .ex_21a_inferential => _root_.Cumming2026.Examples.ex_21a_inferential
  | .ex_21a_abductive => _root_.Cumming2026.Examples.ex_21a_abductive
  | .ex_13a => _root_.Cumming2026.Examples.ex_13a
  | .ex_13b => _root_.Cumming2026.Examples.ex_13b
  | .ex_13c => _root_.Cumming2026.Examples.ex_13c
  | .ex_14a => _root_.Cumming2026.Examples.ex_14a
  | .ex_14b => _root_.Cumming2026.Examples.ex_14b
  | .ex_14c => _root_.Cumming2026.Examples.ex_14c
  | .ex_15_nfut => _root_.Cumming2026.Examples.ex_15_nfut
  | .ex_15_fut => _root_.Cumming2026.Examples.ex_15_fut
  | .ex_16_fut => _root_.Cumming2026.Examples.ex_16_fut
  | .ex_16_nfut => _root_.Cumming2026.Examples.ex_16_nfut
  | .ex_33a => _root_.Cumming2026.Examples.ex_33a
  | .ex_33b => _root_.Cumming2026.Examples.ex_33b
  | .ex_34 => _root_.Cumming2026.Examples.ex_34
  | .ex_28b => _root_.Cumming2026.Examples.ex_28b
  | .ex_29 => _root_.Cumming2026.Examples.ex_29
  | .ex_30 => _root_.Cumming2026.Examples.ex_30
  | .ex_31a => _root_.Cumming2026.Examples.ex_31a
  | .ex_31b => _root_.Cumming2026.Examples.ex_31b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Cumming2026.Examples.all := rfl

/-- The value the example records under `form`. -/
def Example.form : Example → Option Form
  | .ex_1 => some .willFuture
  | .ex_2_prior => some .simplePast
  | .ex_2_downstream => some .simplePast
  | .ex_4a => some .willHave
  | .ex_11c => some .willNow
  | .ex_12b => some .presentProgressive
  | .ex_21a_inferential => some .willHave
  | .ex_21a_abductive => some .willHave
  | .ex_13a => some .tePresent
  | .ex_13b => some .tePast
  | .ex_13c => some .teFuture
  | .ex_14a => some .neyPresent
  | .ex_14b => some .neyPast
  | .ex_14c => some .neyFuture
  | .ex_15_nfut => some .lNonfuture
  | .ex_15_fut => some .lFuture
  | .ex_16_fut => some .lFuture
  | .ex_16_nfut => some .lNonfuture
  | .ex_33a => some .lNonfuture
  | .ex_33b => some .lNonfuture
  | .ex_34 => some .tePresent
  | .ex_28b => some .simplePast
  | .ex_29 => some .simplePast
  | .ex_30 => some .presentProgressive
  | .ex_31a => some .presentProgressive
  | .ex_31b => some .presentProgressive

theorem Example.form_datum :
    ∀ x : Example, _root_.Cumming2026.Examples.form x.datum = x.form := by
  decide +kernel

/-- The value the example records under `timeline`. -/
def Example.timeline : Example → Option Timeline
  | .ex_1 => some .evidenceSpeechEvent
  | .ex_2_prior => some .evidenceEventSpeech
  | .ex_2_downstream => some .eventEvidenceSpeech
  | .ex_4a => some .evidenceEventSpeech
  | .ex_11c => some .evidenceEventAtSpeech
  | .ex_12b => some .evidenceEventAtSpeech
  | .ex_21a_inferential => some .evidenceEventSpeech
  | .ex_21a_abductive => some .eventEvidenceSpeech
  | .ex_13a => some .evidenceAtEventSpeech
  | .ex_13b => some .eventEvidenceSpeech
  | .ex_13c => some .evidenceEventSpeech
  | .ex_14a => some .allAtSpeech
  | .ex_14b => some .eventEvidenceAtSpeech
  | .ex_14c => some .evidenceAtSpeechEvent
  | .ex_15_nfut => some .eventEvidenceSpeech
  | .ex_15_fut => some .eventEvidenceSpeech
  | .ex_16_fut => some .evidenceEventSpeech
  | .ex_16_nfut => some .evidenceEventSpeech
  | .ex_33a => some .evidenceAtSpeechEvent
  | .ex_33b => some .evidenceAtSpeechEvent
  | .ex_34 => some .evidenceSpeechEvent
  | .ex_28b => some .evidenceEventSpeech
  | .ex_29 => some .evidenceEventSpeech
  | .ex_30 => some .evidenceAtSpeechEvent
  | .ex_31a => some .evidenceSpeechEvent
  | .ex_31b => some .evidenceSpeechEvent

theorem Example.timeline_datum :
    ∀ x : Example, _root_.Cumming2026.Examples.timeline x.datum = x.timeline := by
  decide +kernel

/-- The value the example records under `scheduled`. -/
def Example.scheduled : Example → Option Scheduled
  | .ex_1 => none
  | .ex_2_prior => none
  | .ex_2_downstream => none
  | .ex_4a => none
  | .ex_11c => none
  | .ex_12b => none
  | .ex_21a_inferential => none
  | .ex_21a_abductive => none
  | .ex_13a => none
  | .ex_13b => none
  | .ex_13c => none
  | .ex_14a => none
  | .ex_14b => none
  | .ex_14c => none
  | .ex_15_nfut => none
  | .ex_15_fut => none
  | .ex_16_fut => none
  | .ex_16_nfut => none
  | .ex_33a => none
  | .ex_33b => some .yes
  | .ex_34 => some .yes
  | .ex_28b => some .yes
  | .ex_29 => some .yes
  | .ex_30 => none
  | .ex_31a => some .yes
  | .ex_31b => some .yes

theorem Example.scheduled_datum :
    ∀ x : Example, _root_.Cumming2026.Examples.scheduled x.datum = x.scheduled := by
  decide +kernel

end Cumming2026.Examples
