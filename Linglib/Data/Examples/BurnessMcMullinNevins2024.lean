module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `BurnessMcMullinNevins2024` — typed example data

Auto-generated from `Linglib/Data/Examples/BurnessMcMullinNevins2024.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace BurnessMcMullinNevins2024.Examples`.
-/

@[expose] public section

namespace BurnessMcMullinNevins2024.Examples

def ex_1a : Datum :=
  { id := "burnessmcmullinnevins2024_1a"
    source := ⟨"burness-mcmullin-nevins-2024", "(1a)"⟩
    language := "nucl1301"
    primaryText := "ip-ler"
    glossedWords := [⟨['i', 'p', '-', 'l', 'e', 'r'], ['r', 'o', 'p', 'e', '-', 'P', 'L'], [⟨['i', 'p'], ['r', 'o', 'p', 'e'], none⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1b : Datum :=
  { id := "burnessmcmullinnevins2024_1b"
    source := ⟨"burness-mcmullin-nevins-2024", "(1b)"⟩
    language := "nucl1301"
    primaryText := "ev-ler"
    glossedWords := [⟨['e', 'v', '-', 'l', 'e', 'r'], ['h', 'o', 'u', 's', 'e', '-', 'P', 'L'], [⟨['e', 'v'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1c : Datum :=
  { id := "burnessmcmullinnevins2024_1c"
    source := ⟨"burness-mcmullin-nevins-2024", "(1c)"⟩
    language := "nucl1301"
    primaryText := "pul-lar"
    glossedWords := [⟨['p', 'u', 'l', '-', 'l', 'a', 'r'], ['s', 't', 'a', 'm', 'p', '-', 'P', 'L'], [⟨['p', 'u', 'l'], ['s', 't', 'a', 'm', 'p'], none⟩, ⟨['l', 'a', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1d : Datum :=
  { id := "burnessmcmullinnevins2024_1d"
    source := ⟨"burness-mcmullin-nevins-2024", "(1d)"⟩
    language := "nucl1301"
    primaryText := "son-lar"
    glossedWords := [⟨['s', 'o', 'n', '-', 'l', 'a', 'r'], ['e', 'n', 'd', '-', 'P', 'L'], [⟨['s', 'o', 'n'], ['e', 'n', 'd'], none⟩, ⟨['l', 'a', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1e : Datum :=
  { id := "burnessmcmullinnevins2024_1e"
    source := ⟨"burness-mcmullin-nevins-2024", "(1e)"⟩
    language := "nucl1301"
    primaryText := "ip-ler-in"
    glossedWords := [⟨['i', 'p', '-', 'l', 'e', 'r', '-', 'i', 'n'], ['r', 'o', 'p', 'e', '-', 'P', 'L', '-', 'G', 'E', 'N'], [⟨['i', 'p'], ['r', 'o', 'p', 'e'], none⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1f : Datum :=
  { id := "burnessmcmullinnevins2024_1f"
    source := ⟨"burness-mcmullin-nevins-2024", "(1f)"⟩
    language := "nucl1301"
    primaryText := "ev-ler-in"
    glossedWords := [⟨['e', 'v', '-', 'l', 'e', 'r', '-', 'i', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'P', 'L', '-', 'G', 'E', 'N'], [⟨['e', 'v'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1g : Datum :=
  { id := "burnessmcmullinnevins2024_1g"
    source := ⟨"burness-mcmullin-nevins-2024", "(1g)"⟩
    language := "nucl1301"
    primaryText := "pul-lar-ɯn"
    glossedWords := [⟨['p', 'u', 'l', '-', 'l', 'a', 'r', '-', 'ɯ', 'n'], ['s', 't', 'a', 'm', 'p', '-', 'P', 'L', '-', 'G', 'E', 'N'], [⟨['p', 'u', 'l'], ['s', 't', 'a', 'm', 'p'], none⟩, ⟨['l', 'a', 'r'], ['P', 'L'], some '-'⟩, ⟨['ɯ', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_1h : Datum :=
  { id := "burnessmcmullinnevins2024_1h"
    source := ⟨"burness-mcmullin-nevins-2024", "(1h)"⟩
    language := "nucl1301"
    primaryText := "son-lar-ɯn"
    glossedWords := [⟨['s', 'o', 'n', '-', 'l', 'a', 'r', '-', 'ɯ', 'n'], ['e', 'n', 'd', '-', 'P', 'L', '-', 'G', 'E', 'N'], [⟨['s', 'o', 'n'], ['e', 'n', 'd'], none⟩, ⟨['l', 'a', 'r'], ['P', 'L'], some '-'⟩, ⟨['ɯ', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_3e : Datum :=
  { id := "burnessmcmullinnevins2024_3e"
    source := ⟨"burness-mcmullin-nevins-2024", "(3e)"⟩
    language := "nucl1301"
    primaryText := "takvim-ler"
    glossedWords := [⟨['t', 'a', 'k', 'v', 'i', 'm', '-', 'l', 'e', 'r'], ['c', 'a', 'l', 'e', 'n', 'd', 'a', 'r', '-', 'P', 'L'], [⟨['t', 'a', 'k', 'v', 'i', 'm'], ['c', 'a', 'l', 'e', 'n', 'd', 'a', 'r'], none⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_3f : Datum :=
  { id := "burnessmcmullinnevins2024_3f"
    source := ⟨"burness-mcmullin-nevins-2024", "(3f)"⟩
    language := "nucl1301"
    primaryText := "mezat-lar"
    glossedWords := [⟨['m', 'e', 'z', 'a', 't', '-', 'l', 'a', 'r'], ['a', 'u', 'c', 't', 'i', 'o', 'n', '-', 'P', 'L'], [⟨['m', 'e', 'z', 'a', 't'], ['a', 'u', 'c', 't', 'i', 'o', 'n'], none⟩, ⟨['l', 'a', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_4a : Datum :=
  { id := "burnessmcmullinnevins2024_4a"
    source := ⟨"burness-mcmullin-nevins-2024", "(4a)"⟩
    language := "nucl1301"
    primaryText := "ytʃ-gen-ler"
    glossedWords := [⟨['y', 't', 'ʃ', '-', 'g', 'e', 'n', '-', 'l', 'e', 'r'], ['t', 'h', 'r', 'e', 'e', '-', 'N', 'M', 'L', 'Z', '-', 'P', 'L'], [⟨['y', 't', 'ʃ'], ['t', 'h', 'r', 'e', 'e'], none⟩, ⟨['g', 'e', 'n'], ['N', 'M', 'L', 'Z'], some '-'⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_4b : Datum :=
  { id := "burnessmcmullinnevins2024_4b"
    source := ⟨"burness-mcmullin-nevins-2024", "(4b)"⟩
    language := "nucl1301"
    primaryText := "tʃok-gen-ler"
    glossedWords := [⟨['t', 'ʃ', 'o', 'k', '-', 'g', 'e', 'n', '-', 'l', 'e', 'r'], ['m', 'a', 'n', 'y', '-', 'N', 'M', 'L', 'Z', '-', 'P', 'L'], [⟨['t', 'ʃ', 'o', 'k'], ['m', 'a', 'n', 'y'], none⟩, ⟨['g', 'e', 'n'], ['N', 'M', 'L', 'Z'], some '-'⟩, ⟨['l', 'e', 'r'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_7a : Datum :=
  { id := "burnessmcmullinnevins2024_7a"
    source := ⟨"burness-mcmullin-nevins-2024", "(7a)"⟩
    language := "nucl1301"
    primaryText := "ip-in"
    glossedWords := [⟨['i', 'p', '-', 'i', 'n'], ['r', 'o', 'p', 'e', '-', 'G', 'E', 'N'], [⟨['i', 'p'], ['r', 'o', 'p', 'e'], none⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_7b : Datum :=
  { id := "burnessmcmullinnevins2024_7b"
    source := ⟨"burness-mcmullin-nevins-2024", "(7b)"⟩
    language := "nucl1301"
    primaryText := "sap-ɯn"
    glossedWords := [⟨['s', 'a', 'p', '-', 'ɯ', 'n'], ['s', 't', 'a', 'l', 'k', '-', 'G', 'E', 'N'], [⟨['s', 'a', 'p'], ['s', 't', 'a', 'l', 'k'], none⟩, ⟨['ɯ', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_7c : Datum :=
  { id := "burnessmcmullinnevins2024_7c"
    source := ⟨"burness-mcmullin-nevins-2024", "(7c)"⟩
    language := "nucl1301"
    primaryText := "jyz-yn"
    glossedWords := [⟨['j', 'y', 'z', '-', 'y', 'n'], ['f', 'a', 'c', 'e', '-', 'G', 'E', 'N'], [⟨['j', 'y', 'z'], ['f', 'a', 'c', 'e'], none⟩, ⟨['y', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_7d : Datum :=
  { id := "burnessmcmullinnevins2024_7d"
    source := ⟨"burness-mcmullin-nevins-2024", "(7d)"⟩
    language := "nucl1301"
    primaryText := "son-un"
    glossedWords := [⟨['s', 'o', 'n', '-', 'u', 'n'], ['e', 'n', 'd', '-', 'G', 'E', 'N'], [⟨['s', 'o', 'n'], ['e', 'n', 'd'], none⟩, ⟨['u', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_8a : Datum :=
  { id := "burnessmcmullinnevins2024_8a"
    source := ⟨"burness-mcmullin-nevins-2024", "(8a)"⟩
    language := "nucl1301"
    primaryText := "usulʲ-y"
    glossedWords := [⟨['u', 's', 'u', 'l', 'ʲ', '-', 'y'], ['s', 'y', 's', 't', 'e', 'm', '-', 'A', 'C', 'C', '.', 'S', 'G'], [⟨['u', 's', 'u', 'l', 'ʲ'], ['s', 'y', 's', 't', 'e', 'm'], none⟩, ⟨['y'], ['A', 'C', 'C', '.', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_8a_star : Datum :=
  { id := "burnessmcmullinnevins2024_8a_star"
    source := ⟨"burness-mcmullin-nevins-2024", "(8a)"⟩
    language := "nucl1301"
    primaryText := "usulʲ-u"
    glossedWords := [⟨['u', 's', 'u', 'l', 'ʲ', '-', 'u'], ['s', 'y', 's', 't', 'e', 'm', '-', 'A', 'C', 'C', '.', 'S', 'G'], [⟨['u', 's', 'u', 'l', 'ʲ'], ['s', 'y', 's', 't', 'e', 'm'], none⟩, ⟨['u'], ['A', 'C', 'C', '.', 'S', 'G'], some '-'⟩]⟩]
    judgment := .ungrammatical }

def ex_8b : Datum :=
  { id := "burnessmcmullinnevins2024_8b"
    source := ⟨"burness-mcmullin-nevins-2024", "(8b)"⟩
    language := "nucl1301"
    primaryText := "sualʲ-i"
    glossedWords := [⟨['s', 'u', 'a', 'l', 'ʲ', '-', 'i'], ['q', 'u', 'e', 's', 't', 'i', 'o', 'n', '-', 'A', 'C', 'C', '.', 'S', 'G'], [⟨['s', 'u', 'a', 'l', 'ʲ'], ['q', 'u', 'e', 's', 't', 'i', 'o', 'n'], none⟩, ⟨['i'], ['A', 'C', 'C', '.', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_8b_star : Datum :=
  { id := "burnessmcmullinnevins2024_8b_star"
    source := ⟨"burness-mcmullin-nevins-2024", "(8b)"⟩
    language := "nucl1301"
    primaryText := "sualʲ-ɯ"
    glossedWords := [⟨['s', 'u', 'a', 'l', 'ʲ', '-', 'ɯ'], ['q', 'u', 'e', 's', 't', 'i', 'o', 'n', '-', 'A', 'C', 'C', '.', 'S', 'G'], [⟨['s', 'u', 'a', 'l', 'ʲ'], ['q', 'u', 'e', 's', 't', 'i', 'o', 'n'], none⟩, ⟨['ɯ'], ['A', 'C', 'C', '.', 'S', 'G'], some '-'⟩]⟩]
    judgment := .ungrammatical }

def ex_10a : Datum :=
  { id := "burnessmcmullinnevins2024_10a"
    source := ⟨"burness-mcmullin-nevins-2024", "(10a)"⟩
    language := "finn1318"
    primaryText := "pøytæ-næ"
    glossedWords := [⟨['p', 'ø', 'y', 't', 'æ', '-', 'n', 'æ'], ['t', 'a', 'b', 'l', 'e', '-', 'E', 'S', 'S'], [⟨['p', 'ø', 'y', 't', 'æ'], ['t', 'a', 'b', 'l', 'e'], none⟩, ⟨['n', 'æ'], ['E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_10b : Datum :=
  { id := "burnessmcmullinnevins2024_10b"
    source := ⟨"burness-mcmullin-nevins-2024", "(10b)"⟩
    language := "finn1318"
    primaryText := "pouta-na"
    glossedWords := [⟨['p', 'o', 'u', 't', 'a', '-', 'n', 'a'], ['f', 'i', 'n', 'e', '.', 'w', 'e', 'a', 't', 'h', 'e', 'r', '-', 'E', 'S', 'S'], [⟨['p', 'o', 'u', 't', 'a'], ['f', 'i', 'n', 'e', '.', 'w', 'e', 'a', 't', 'h', 'e', 'r'], none⟩, ⟨['n', 'a'], ['E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_10c : Datum :=
  { id := "burnessmcmullinnevins2024_10c"
    source := ⟨"burness-mcmullin-nevins-2024", "(10c)"⟩
    language := "finn1318"
    primaryText := "koti-na"
    glossedWords := [⟨['k', 'o', 't', 'i', '-', 'n', 'a'], ['h', 'o', 'm', 'e', '-', 'E', 'S', 'S'], [⟨['k', 'o', 't', 'i'], ['h', 'o', 'm', 'e'], none⟩, ⟨['n', 'a'], ['E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_10d : Datum :=
  { id := "burnessmcmullinnevins2024_10d"
    source := ⟨"burness-mcmullin-nevins-2024", "(10d)"⟩
    language := "finn1318"
    primaryText := "pappi-na"
    glossedWords := [⟨['p', 'a', 'p', 'p', 'i', '-', 'n', 'a'], ['p', 'r', 'i', 'e', 's', 't', '-', 'E', 'S', 'S'], [⟨['p', 'a', 'p', 'p', 'i'], ['p', 'r', 'i', 'e', 's', 't'], none⟩, ⟨['n', 'a'], ['E', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_19a : Datum :=
  { id := "burnessmcmullinnevins2024_19a"
    source := ⟨"burness-mcmullin-nevins-2024", "(19a)"⟩
    language := "kara1500"
    primaryText := "brore-ni"
    glossedWords := [⟨['b', 'r', 'o', 'r', 'e', '-', 'n', 'i'], ['d', 'e', 'e', 'r', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['b', 'r', 'o', 'r', 'e'], ['d', 'e', 'e', 'r'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("root", "brɔrɛ")] }

def ex_19b : Datum :=
  { id := "burnessmcmullinnevins2024_19b"
    source := ⟨"burness-mcmullin-nevins-2024", "(19b)"⟩
    language := "kara1500"
    primaryText := "bedo-ni"
    glossedWords := [⟨['b', 'e', 'd', 'o', '-', 'n', 'i'], ['f', 'i', 'l', 'h', 'o', 't', 'e', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['b', 'e', 'd', 'o'], ['f', 'i', 'l', 'h', 'o', 't', 'e'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("root", "bɛdɔ")] }

def ex_19c : Datum :=
  { id := "burnessmcmullinnevins2024_19c"
    source := ⟨"burness-mcmullin-nevins-2024", "(19c)"⟩
    language := "kara1500"
    primaryText := "krɔbi-ni"
    glossedWords := [⟨['k', 'r', 'ɔ', 'b', 'i', '-', 'n', 'i'], ['m', 'o', 'n', 'k', 'e', 'y', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['k', 'r', 'ɔ', 'b', 'i'], ['m', 'o', 'n', 'k', 'e', 'y'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("root", "krɔbɪ")] }

def ex_19c_star : Datum :=
  { id := "burnessmcmullinnevins2024_19c_star"
    source := ⟨"burness-mcmullin-nevins-2024", "(19c)"⟩
    language := "kara1500"
    primaryText := "krobi-ni"
    glossedWords := [⟨['k', 'r', 'o', 'b', 'i', '-', 'n', 'i'], ['m', 'o', 'n', 'k', 'e', 'y', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['k', 'r', 'o', 'b', 'i'], ['m', 'o', 'n', 'k', 'e', 'y'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("root", "krɔbɪ")] }

def ex_19d : Datum :=
  { id := "burnessmcmullinnevins2024_19d"
    source := ⟨"burness-mcmullin-nevins-2024", "(19d)"⟩
    language := "kara1500"
    primaryText := "kɔɗu-ni"
    glossedWords := [⟨['k', 'ɔ', 'ɗ', 'u', '-', 'n', 'i'], ['t', 'u', 'r', 't', 'l', 'e', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['k', 'ɔ', 'ɗ', 'u'], ['t', 'u', 'r', 't', 'l', 'e'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("root", "kɔɗʊ")] }

def ex_19d_star : Datum :=
  { id := "burnessmcmullinnevins2024_19d_star"
    source := ⟨"burness-mcmullin-nevins-2024", "(19d)"⟩
    language := "kara1500"
    primaryText := "koɗu-ni"
    glossedWords := [⟨['k', 'o', 'ɗ', 'u', '-', 'n', 'i'], ['t', 'u', 'r', 't', 'l', 'e', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['k', 'o', 'ɗ', 'u'], ['t', 'u', 'r', 't', 'l', 'e'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("root", "kɔɗʊ")] }

def ex_23 : Datum :=
  { id := "burnessmcmullinnevins2024_23"
    source := ⟨"burness-mcmullin-nevins-2024", "(23)"⟩
    language := "kara1500"
    primaryText := "kɔluko-ni"
    glossedWords := [⟨['k', 'ɔ', 'l', 'u', 'k', 'o', '-', 'n', 'i'], ['c', 'a', 'j', 'á', '-', 's', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], [⟨['k', 'ɔ', 'l', 'u', 'k', 'o'], ['c', 'a', 'j', 'á'], none⟩, ⟨['n', 'i'], ['s', 'i', 'm', 'i', 'l', 'a', 'r', '.', 't', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("root", "kɔlʊkɔ")] }

def all : List Datum := [ex_1a, ex_1b, ex_1c, ex_1d, ex_1e, ex_1f, ex_1g, ex_1h, ex_3e, ex_3f, ex_4a, ex_4b, ex_7a, ex_7b, ex_7c, ex_7d, ex_8a, ex_8a_star, ex_8b, ex_8b_star, ex_10a, ex_10b, ex_10c, ex_10d, ex_19a, ex_19b, ex_19c, ex_19c_star, ex_19d, ex_19d_star, ex_23]

/-- The Karajá roots, by their underlying forms. -/
inductive Root where
  /-- brɔrɛ: /brɔrɛ/ 'deer' -/
  | deer
  /-- bɛdɔ: /bɛdɔ/ 'filhote' -/
  | filhote
  /-- krɔbɪ: /krɔbɪ/ 'monkey' -/
  | monkey
  /-- kɔɗʊ: /kɔɗʊ/ 'turtle' -/
  | turtle
  /-- kɔlʊkɔ: /kɔlʊkɔ/ 'cajá' -/
  | caja
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `root`. -/
def root (e : Datum) : Option Root :=
  e.parse? "root" [("brɔrɛ", .deer), ("bɛdɔ", .filhote), ("krɔbɪ", .monkey), ("kɔɗʊ", .turtle),
    ("kɔlʊkɔ", .caja)]

/-- The examples of the chapter. -/
inductive Example where
  | ex_1a
  | ex_1b
  | ex_1c
  | ex_1d
  | ex_1e
  | ex_1f
  | ex_1g
  | ex_1h
  | ex_3e
  | ex_3f
  | ex_4a
  | ex_4b
  | ex_7a
  | ex_7b
  | ex_7c
  | ex_7d
  | ex_8a
  | ex_8a_star
  | ex_8b
  | ex_8b_star
  | ex_10a
  | ex_10b
  | ex_10c
  | ex_10d
  | ex_19a
  | ex_19b
  | ex_19c
  | ex_19c_star
  | ex_19d
  | ex_19d_star
  | ex_23
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_1a, .ex_1b, .ex_1c, .ex_1d, .ex_1e, .ex_1f, .ex_1g, .ex_1h, .ex_3e, .ex_3f, .ex_4a,
    .ex_4b, .ex_7a, .ex_7b, .ex_7c, .ex_7d, .ex_8a, .ex_8a_star, .ex_8b, .ex_8b_star, .ex_10a,
    .ex_10b, .ex_10c, .ex_10d, .ex_19a, .ex_19b, .ex_19c, .ex_19c_star, .ex_19d, .ex_19d_star,
    .ex_23]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_1a => _root_.BurnessMcMullinNevins2024.Examples.ex_1a
  | .ex_1b => _root_.BurnessMcMullinNevins2024.Examples.ex_1b
  | .ex_1c => _root_.BurnessMcMullinNevins2024.Examples.ex_1c
  | .ex_1d => _root_.BurnessMcMullinNevins2024.Examples.ex_1d
  | .ex_1e => _root_.BurnessMcMullinNevins2024.Examples.ex_1e
  | .ex_1f => _root_.BurnessMcMullinNevins2024.Examples.ex_1f
  | .ex_1g => _root_.BurnessMcMullinNevins2024.Examples.ex_1g
  | .ex_1h => _root_.BurnessMcMullinNevins2024.Examples.ex_1h
  | .ex_3e => _root_.BurnessMcMullinNevins2024.Examples.ex_3e
  | .ex_3f => _root_.BurnessMcMullinNevins2024.Examples.ex_3f
  | .ex_4a => _root_.BurnessMcMullinNevins2024.Examples.ex_4a
  | .ex_4b => _root_.BurnessMcMullinNevins2024.Examples.ex_4b
  | .ex_7a => _root_.BurnessMcMullinNevins2024.Examples.ex_7a
  | .ex_7b => _root_.BurnessMcMullinNevins2024.Examples.ex_7b
  | .ex_7c => _root_.BurnessMcMullinNevins2024.Examples.ex_7c
  | .ex_7d => _root_.BurnessMcMullinNevins2024.Examples.ex_7d
  | .ex_8a => _root_.BurnessMcMullinNevins2024.Examples.ex_8a
  | .ex_8a_star => _root_.BurnessMcMullinNevins2024.Examples.ex_8a_star
  | .ex_8b => _root_.BurnessMcMullinNevins2024.Examples.ex_8b
  | .ex_8b_star => _root_.BurnessMcMullinNevins2024.Examples.ex_8b_star
  | .ex_10a => _root_.BurnessMcMullinNevins2024.Examples.ex_10a
  | .ex_10b => _root_.BurnessMcMullinNevins2024.Examples.ex_10b
  | .ex_10c => _root_.BurnessMcMullinNevins2024.Examples.ex_10c
  | .ex_10d => _root_.BurnessMcMullinNevins2024.Examples.ex_10d
  | .ex_19a => _root_.BurnessMcMullinNevins2024.Examples.ex_19a
  | .ex_19b => _root_.BurnessMcMullinNevins2024.Examples.ex_19b
  | .ex_19c => _root_.BurnessMcMullinNevins2024.Examples.ex_19c
  | .ex_19c_star => _root_.BurnessMcMullinNevins2024.Examples.ex_19c_star
  | .ex_19d => _root_.BurnessMcMullinNevins2024.Examples.ex_19d
  | .ex_19d_star => _root_.BurnessMcMullinNevins2024.Examples.ex_19d_star
  | .ex_23 => _root_.BurnessMcMullinNevins2024.Examples.ex_23

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.BurnessMcMullinNevins2024.Examples.all := rfl

/-- The value the example records under `root`. -/
def Example.root : Example → Option Root
  | .ex_1a => none
  | .ex_1b => none
  | .ex_1c => none
  | .ex_1d => none
  | .ex_1e => none
  | .ex_1f => none
  | .ex_1g => none
  | .ex_1h => none
  | .ex_3e => none
  | .ex_3f => none
  | .ex_4a => none
  | .ex_4b => none
  | .ex_7a => none
  | .ex_7b => none
  | .ex_7c => none
  | .ex_7d => none
  | .ex_8a => none
  | .ex_8a_star => none
  | .ex_8b => none
  | .ex_8b_star => none
  | .ex_10a => none
  | .ex_10b => none
  | .ex_10c => none
  | .ex_10d => none
  | .ex_19a => some .deer
  | .ex_19b => some .filhote
  | .ex_19c => some .monkey
  | .ex_19c_star => some .monkey
  | .ex_19d => some .turtle
  | .ex_19d_star => some .turtle
  | .ex_23 => some .caja

theorem Example.root_datum :
    ∀ x : Example, _root_.BurnessMcMullinNevins2024.Examples.root x.datum = x.root := by
  decide +kernel

end BurnessMcMullinNevins2024.Examples
