module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `ElkinsRoyerScott2026` — typed example data

Auto-generated from `Linglib/Data/Examples/ElkinsRoyerScott2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace ElkinsRoyerScott2026.Examples`.
-/

@[expose] public section

namespace ElkinsRoyerScott2026.Examples

def ex_11a : Datum :=
  { id := "elkinsroyerscott2026_11a"
    source := ⟨"elkins-royer-scott-2026", "(11a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma chn= ajqel-n=i."
    glossedTokens := [("Ma", "PROX"), ("chn=", "B1SG="), ("ajqel-n=i", "run-AP=DA")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['c', 'h', 'n', '='], ['B', '1', 'S', 'G', '='], [⟨['c', 'h', 'n'], ['B', '1', 'S', 'G'], none⟩]⟩, ⟨['a', 'j', 'q', 'e', 'l', '-', 'n', '=', 'i'], ['r', 'u', 'n', '-', 'A', 'P', '=', 'D', 'A'], [⟨['a', 'j', 'q', 'e', 'l'], ['r', 'u', 'n'], none⟩, ⟨['n'], ['A', 'P'], some '-'⟩, ⟨['i'], ['D', 'A'], some '='⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "unergative"), ("voice", "AGT"), ("directional", "absent"), ("variety", "SJA")] }

def ex_11b : Datum :=
  { id := "elkinsroyerscott2026_11b"
    source := ⟨"elkins-royer-scott-2026", "(11b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma chn= el ajqel-n=i."
    glossedTokens := [("Ma", "PROX"), ("chn=", "B1SG="), ("el", "DIR:out"), ("ajqel-n=i", "run-AP=DA")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['c', 'h', 'n', '='], ['B', '1', 'S', 'G', '='], [⟨['c', 'h', 'n'], ['B', '1', 'S', 'G'], none⟩]⟩, ⟨['e', 'l'], ['D', 'I', 'R', ':', 'o', 'u', 't'], [⟨['e', 'l'], ['D', 'I', 'R', ':', 'o', 'u', 't'], none⟩]⟩, ⟨['a', 'j', 'q', 'e', 'l', '-', 'n', '=', 'i'], ['r', 'u', 'n', '-', 'A', 'P', '=', 'D', 'A'], [⟨['a', 'j', 'q', 'e', 'l'], ['r', 'u', 'n'], none⟩, ⟨['n'], ['A', 'P'], some '-'⟩, ⟨['i'], ['D', 'A'], some '='⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "unergative"), ("voice", "AGT"), ("directional", "present"), ("variety", "SJA")] }

def ex_14b : Datum :=
  { id := "elkinsroyerscott2026_14b"
    source := ⟨"scott-2023", "p. 76"⟩
    reportedIn := some ⟨"elkins-royer-scott-2026", "(14b)"⟩
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ tzaj t-laq'o-'n Xwan jun xkoy."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("tzaj", "DIR:come"), ("t-laq'o-'n", "A2/3SG-buy-DS"), ("Xwan", "Xwan"), ("jun", "one"), ("xkoy", "tomato")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['t', 'z', 'a', 'j'], ['D', 'I', 'R', ':', 'c', 'o', 'm', 'e'], [⟨['t', 'z', 'a', 'j'], ['D', 'I', 'R', ':', 'c', 'o', 'm', 'e'], none⟩]⟩, ⟨['t', '-', 'l', 'a', 'q', '\'', 'o', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'b', 'u', 'y', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['l', 'a', 'q', '\'', 'o'], ['b', 'u', 'y'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], [⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], none⟩]⟩, ⟨['j', 'u', 'n'], ['o', 'n', 'e'], [⟨['j', 'u', 'n'], ['o', 'n', 'e'], none⟩]⟩, ⟨['x', 'k', 'o', 'y'], ['t', 'o', 'm', 'a', 't', 'o'], [⟨['x', 'k', 'o', 'y'], ['t', 'o', 'm', 'a', 't', 'o'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "present"), ("variety", "SJA")] }

def ex_14b_noDir : Datum :=
  { id := "elkinsroyerscott2026_14b_noDir"
    source := ⟨"scott-2023", "p. 76"⟩
    reportedIn := some ⟨"elkins-royer-scott-2026", "(14b)"⟩
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ t-laq'o-'n Xwan jun xkoy."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("t-laq'o-'n", "A2/3SG-buy-DS"), ("Xwan", "Xwan"), ("jun", "one"), ("xkoy", "tomato")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['t', '-', 'l', 'a', 'q', '\'', 'o', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'b', 'u', 'y', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['l', 'a', 'q', '\'', 'o'], ['b', 'u', 'y'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], [⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], none⟩]⟩, ⟨['j', 'u', 'n'], ['o', 'n', 'e'], [⟨['j', 'u', 'n'], ['o', 'n', 'e'], none⟩]⟩, ⟨['x', 'k', 'o', 'y'], ['t', 'o', 'm', 'a', 't', 'o'], [⟨['x', 'k', 'o', 'y'], ['t', 'o', 'm', 'a', 't', 'o'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "SJA")] }

def ex_15 : Datum :=
  { id := "elkinsroyerscott2026_15"
    source := ⟨"elkins-royer-scott-2026", "(15)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ w-il xuuj."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("w-il", "A1SG-see"), ("xuuj", "woman")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['w', '-', 'i', 'l'], ['A', '1', 'S', 'G', '-', 's', 'e', 'e'], [⟨['w'], ['A', '1', 'S', 'G'], none⟩, ⟨['i', 'l'], ['s', 'e', 'e'], some '-'⟩]⟩, ⟨['x', 'u', 'u', 'j'], ['w', 'o', 'm', 'a', 'n'], [⟨['x', 'u', 'u', 'j'], ['w', 'o', 'm', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "TS")] }

def ex_15_dir : Datum :=
  { id := "elkinsroyerscott2026_15_dir"
    source := ⟨"elkins-royer-scott-2026", "(15)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ xi' w-il xuuj."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("xi'", "DIR:go"), ("w-il", "A1SG-see"), ("xuuj", "woman")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['x', 'i', '\''], ['D', 'I', 'R', ':', 'g', 'o'], [⟨['x', 'i', '\''], ['D', 'I', 'R', ':', 'g', 'o'], none⟩]⟩, ⟨['w', '-', 'i', 'l'], ['A', '1', 'S', 'G', '-', 's', 'e', 'e'], [⟨['w'], ['A', '1', 'S', 'G'], none⟩, ⟨['i', 'l'], ['s', 'e', 'e'], some '-'⟩]⟩, ⟨['x', 'u', 'u', 'j'], ['w', 'o', 'm', 'a', 'n'], [⟨['x', 'u', 'u', 'j'], ['w', 'o', 'm', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := [("Ma ∅ tzaj w-il xuuj.", .ungrammatical), ("Ma ∅ kub' w-il xuuj.", .ungrammatical)]
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "present"), ("variety", "TS")] }

def ex_17 : Datum :=
  { id := "elkinsroyerscott2026_17"
    source := ⟨"elkins-royer-scott-2026", "(17)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma qo scha-n=i."
    glossedTokens := [("Ma", "PROX"), ("qo", "1PL"), ("scha-n=i", "play-AP=DA")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['q', 'o'], ['1', 'P', 'L'], [⟨['q', 'o'], ['1', 'P', 'L'], none⟩]⟩, ⟨['s', 'c', 'h', 'a', '-', 'n', '=', 'i'], ['p', 'l', 'a', 'y', '-', 'A', 'P', '=', 'D', 'A'], [⟨['s', 'c', 'h', 'a'], ['p', 'l', 'a', 'y'], none⟩, ⟨['n'], ['A', 'P'], some '-'⟩, ⟨['i'], ['D', 'A'], some '='⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "unergative"), ("voice", "AGT"), ("directional", "absent"), ("variety", "SJA")] }

def ex_18 : Datum :=
  { id := "elkinsroyerscott2026_18"
    source := ⟨"elkins-royer-scott-2026", "(18)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ kub' pax xk'utz'ib'il."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("kub'", "DIR:down"), ("pax", "break"), ("xk'utz'ib'il", "computer")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['k', 'u', 'b', '\''], ['D', 'I', 'R', ':', 'd', 'o', 'w', 'n'], [⟨['k', 'u', 'b', '\''], ['D', 'I', 'R', ':', 'd', 'o', 'w', 'n'], none⟩]⟩, ⟨['p', 'a', 'x'], ['b', 'r', 'e', 'a', 'k'], [⟨['p', 'a', 'x'], ['b', 'r', 'e', 'a', 'k'], none⟩]⟩, ⟨['x', 'k', '\'', 'u', 't', 'z', '\'', 'i', 'b', '\'', 'i', 'l'], ['c', 'o', 'm', 'p', 'u', 't', 'e', 'r'], [⟨['x', 'k', '\'', 'u', 't', 'z', '\'', 'i', 'b', '\'', 'i', 'l'], ['c', 'o', 'm', 'p', 'u', 't', 'e', 'r'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "unaccusative"), ("voice", "UNAC"), ("directional", "present"), ("variety", "SJA")] }

def ex_18_noDir : Datum :=
  { id := "elkinsroyerscott2026_18_noDir"
    source := ⟨"elkins-royer-scott-2026", "(18)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ pax xk'utz'ib'il."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("pax", "break"), ("xk'utz'ib'il", "computer")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'a', 'x'], ['b', 'r', 'e', 'a', 'k'], [⟨['p', 'a', 'x'], ['b', 'r', 'e', 'a', 'k'], none⟩]⟩, ⟨['x', 'k', '\'', 'u', 't', 'z', '\'', 'i', 'b', '\'', 'i', 'l'], ['c', 'o', 'm', 'p', 'u', 't', 'e', 'r'], [⟨['x', 'k', '\'', 'u', 't', 'z', '\'', 'i', 'b', '\'', 'i', 'l'], ['c', 'o', 'm', 'p', 'u', 't', 'e', 'r'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("construction", "unaccusative"), ("voice", "UNAC"), ("directional", "absent"), ("variety", "SJA")] }

def ex_20a : Datum :=
  { id := "elkinsroyerscott2026_20a"
    source := ⟨"elkins-royer-scott-2026", "(20a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ kub' b'uch-j vas."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("kub'", "DIR:down"), ("b'uch-j", "shatter-PASS"), ("vas", "glass")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['k', 'u', 'b', '\''], ['D', 'I', 'R', ':', 'd', 'o', 'w', 'n'], [⟨['k', 'u', 'b', '\''], ['D', 'I', 'R', ':', 'd', 'o', 'w', 'n'], none⟩]⟩, ⟨['b', '\'', 'u', 'c', 'h', '-', 'j'], ['s', 'h', 'a', 't', 't', 'e', 'r', '-', 'P', 'A', 'S', 'S'], [⟨['b', '\'', 'u', 'c', 'h'], ['s', 'h', 'a', 't', 't', 'e', 'r'], none⟩, ⟨['j'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], [⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "passive"), ("voice", "-j"), ("directional", "present"), ("variety", "SJA")] }

def ex_20a_noDir : Datum :=
  { id := "elkinsroyerscott2026_20a_noDir"
    source := ⟨"elkins-royer-scott-2026", "(20a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ b'uch-j vas."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("b'uch-j", "shatter-PASS"), ("vas", "glass")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['b', '\'', 'u', 'c', 'h', '-', 'j'], ['s', 'h', 'a', 't', 't', 'e', 'r', '-', 'P', 'A', 'S', 'S'], [⟨['b', '\'', 'u', 'c', 'h'], ['s', 'h', 'a', 't', 't', 'e', 'r'], none⟩, ⟨['j'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], [⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "passive"), ("voice", "-j"), ("directional", "absent"), ("variety", "SJA")] }

def ex_20b : Datum :=
  { id := "elkinsroyerscott2026_20b"
    source := ⟨"elkins-royer-scott-2026", "(20b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ kub' b'u'ch-an Pey vas."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("kub'", "DIR:down"), ("b'u'ch-an", "shatter-DS"), ("Pey", "Pey"), ("vas", "glass")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['k', 'u', 'b', '\''], ['D', 'I', 'R', ':', 'd', 'o', 'w', 'n'], [⟨['k', 'u', 'b', '\''], ['D', 'I', 'R', ':', 'd', 'o', 'w', 'n'], none⟩]⟩, ⟨['b', '\'', 'u', '\'', 'c', 'h', '-', 'a', 'n'], ['s', 'h', 'a', 't', 't', 'e', 'r', '-', 'D', 'S'], [⟨['b', '\'', 'u', '\'', 'c', 'h'], ['s', 'h', 'a', 't', 't', 'e', 'r'], none⟩, ⟨['a', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['P', 'e', 'y'], ['P', 'e', 'y'], [⟨['P', 'e', 'y'], ['P', 'e', 'y'], none⟩]⟩, ⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], [⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "present"), ("variety", "SJA")] }

def ex_20b_noDir : Datum :=
  { id := "elkinsroyerscott2026_20b_noDir"
    source := ⟨"elkins-royer-scott-2026", "(20b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ b'u'ch-an Pey vas."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("b'u'ch-an", "shatter-DS"), ("Pey", "Pey"), ("vas", "glass")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['b', '\'', 'u', '\'', 'c', 'h', '-', 'a', 'n'], ['s', 'h', 'a', 't', 't', 'e', 'r', '-', 'D', 'S'], [⟨['b', '\'', 'u', '\'', 'c', 'h'], ['s', 'h', 'a', 't', 't', 'e', 'r'], none⟩, ⟨['a', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['P', 'e', 'y'], ['P', 'e', 'y'], [⟨['P', 'e', 'y'], ['P', 'e', 'y'], none⟩]⟩, ⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], [⟨['v', 'a', 's'], ['g', 'l', 'a', 's', 's'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "SJA")] }

def ex_35 : Datum :=
  { id := "elkinsroyerscott2026_35"
    source := ⟨"elkins-royer-scott-2026", "(35)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ tzaj t-xhq'e-'n Pegr Xwan."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("tzaj", "DIR:come"), ("t-xhq'e-'n", "A2/3SG-hug-DS"), ("Pegr", "Pegr"), ("Xwan", "Xwan")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['t', 'z', 'a', 'j'], ['D', 'I', 'R', ':', 'c', 'o', 'm', 'e'], [⟨['t', 'z', 'a', 'j'], ['D', 'I', 'R', ':', 'c', 'o', 'm', 'e'], none⟩]⟩, ⟨['t', '-', 'x', 'h', 'q', '\'', 'e', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'h', 'u', 'g', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['x', 'h', 'q', '\'', 'e'], ['h', 'u', 'g'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['P', 'e', 'g', 'r'], ['P', 'e', 'g', 'r'], [⟨['P', 'e', 'g', 'r'], ['P', 'e', 'g', 'r'], none⟩]⟩, ⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], [⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "present"), ("variety", "TS")] }

def ex_35_noDir : Datum :=
  { id := "elkinsroyerscott2026_35_noDir"
    source := ⟨"elkins-royer-scott-2026", "(35)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ t-xhq'e-'n Pegr Xwan."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("t-xhq'e-'n", "A2/3SG-hug-DS"), ("Pegr", "Pegr"), ("Xwan", "Xwan")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['t', '-', 'x', 'h', 'q', '\'', 'e', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'h', 'u', 'g', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['x', 'h', 'q', '\'', 'e'], ['h', 'u', 'g'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['P', 'e', 'g', 'r'], ['P', 'e', 'g', 'r'], [⟨['P', 'e', 'g', 'r'], ['P', 'e', 'g', 'r'], none⟩]⟩, ⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], [⟨['X', 'w', 'a', 'n'], ['X', 'w', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "TS")] }

def ex_45a : Datum :=
  { id := "elkinsroyerscott2026_45a"
    source := ⟨"elkins-royer-scott-2026", "(45a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma chin chmo-n-i."
    glossedTokens := [("Ma", "PROX"), ("chin", "B1S"), ("chmo-n-i", "weave-AP=DA")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['c', 'h', 'i', 'n'], ['B', '1', 'S'], [⟨['c', 'h', 'i', 'n'], ['B', '1', 'S'], none⟩]⟩, ⟨['c', 'h', 'm', 'o', '-', 'n', '-', 'i'], ['w', 'e', 'a', 'v', 'e', '-', 'A', 'P', '=', 'D', 'A'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "antipassive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "SJA")] }

def ex_45b : Datum :=
  { id := "elkinsroyerscott2026_45b"
    source := ⟨"scott-2023", "p. 80"⟩
    reportedIn := some ⟨"elkins-royer-scott-2026", "(45b)"⟩
    method := some .elicitation
    language := "mamm1241"
    primaryText := "N=chin b'yo-n=i t-i=y ew."
    glossedTokens := [("N=chin", "IPFV=B1SG"), ("b'yo-n=i", "hit-AP=DA"), ("t-i=y", "A2/3SG-RN:PAT=DA"), ("ew", "yesterday")]
    glossedWords := [⟨['N', '=', 'c', 'h', 'i', 'n'], ['I', 'P', 'F', 'V', '=', 'B', '1', 'S', 'G'], [⟨['N'], ['I', 'P', 'F', 'V'], none⟩, ⟨['c', 'h', 'i', 'n'], ['B', '1', 'S', 'G'], some '='⟩]⟩, ⟨['b', '\'', 'y', 'o', '-', 'n', '=', 'i'], ['h', 'i', 't', '-', 'A', 'P', '=', 'D', 'A'], [⟨['b', '\'', 'y', 'o'], ['h', 'i', 't'], none⟩, ⟨['n'], ['A', 'P'], some '-'⟩, ⟨['i'], ['D', 'A'], some '='⟩]⟩, ⟨['t', '-', 'i', '=', 'y'], ['A', '2', '/', '3', 'S', 'G', '-', 'R', 'N', ':', 'P', 'A', 'T', '=', 'D', 'A'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['i'], ['R', 'N', ':', 'P', 'A', 'T'], some '-'⟩, ⟨['y'], ['D', 'A'], some '='⟩]⟩, ⟨['e', 'w'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['e', 'w'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "antipassive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "SJA")] }

def ex_47a : Datum :=
  { id := "elkinsroyerscott2026_47a"
    source := ⟨"elkins-royer-scott-2026", "(47a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ja xin xjaal e-∅-b'iyoo-n t-e jel b'alam."
    glossedTokens := [("Ja", "DEM"), ("xin", "CLF"), ("xjaal", "man"), ("e-∅-b'iyoo-n", "COM-B2/3SG-kill-AP"), ("t-e", "A2/3SG-RN"), ("jel", "CLF"), ("b'alam", "jaguar")]
    glossedWords := [⟨['J', 'a'], ['D', 'E', 'M'], [⟨['J', 'a'], ['D', 'E', 'M'], none⟩]⟩, ⟨['x', 'i', 'n'], ['C', 'L', 'F'], [⟨['x', 'i', 'n'], ['C', 'L', 'F'], none⟩]⟩, ⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], [⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], none⟩]⟩, ⟨['e', '-', '∅', '-', 'b', '\'', 'i', 'y', 'o', 'o', '-', 'n'], ['C', 'O', 'M', '-', 'B', '2', '/', '3', 'S', 'G', '-', 'k', 'i', 'l', 'l', '-', 'A', 'P'], [⟨['e'], ['C', 'O', 'M'], none⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], some '-'⟩, ⟨['b', '\'', 'i', 'y', 'o', 'o'], ['k', 'i', 'l', 'l'], some '-'⟩, ⟨['n'], ['A', 'P'], some '-'⟩]⟩, ⟨['t', '-', 'e'], ['A', '2', '/', '3', 'S', 'G', '-', 'R', 'N'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['e'], ['R', 'N'], some '-'⟩]⟩, ⟨['j', 'e', 'l'], ['C', 'L', 'F'], [⟨['j', 'e', 'l'], ['C', 'L', 'F'], none⟩]⟩, ⟨['b', '\'', 'a', 'l', 'a', 'm'], ['j', 'a', 'g', 'u', 'a', 'r'], [⟨['b', '\'', 'a', 'l', 'a', 'm'], ['j', 'a', 'g', 'u', 'a', 'r'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "antipassive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "TS")] }

def ex_47b : Datum :=
  { id := "elkinsroyerscott2026_47b"
    source := ⟨"elkins-royer-scott-2026", "(47b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "E ∅ kub' t-b'iyo-'n xin xjaal jel b'alam."
    glossedTokens := [("E", "COM"), ("∅", "B2/3SG"), ("kub'", "DIR"), ("t-b'iyo-'n", "A2/3SG-kill-DS"), ("xin", "CLF"), ("xjaal", "man"), ("jel", "CLF"), ("b'alam", "jaguar")]
    glossedWords := [⟨['E'], ['C', 'O', 'M'], [⟨['E'], ['C', 'O', 'M'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['k', 'u', 'b', '\''], ['D', 'I', 'R'], [⟨['k', 'u', 'b', '\''], ['D', 'I', 'R'], none⟩]⟩, ⟨['t', '-', 'b', '\'', 'i', 'y', 'o', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'k', 'i', 'l', 'l', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['b', '\'', 'i', 'y', 'o'], ['k', 'i', 'l', 'l'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['x', 'i', 'n'], ['C', 'L', 'F'], [⟨['x', 'i', 'n'], ['C', 'L', 'F'], none⟩]⟩, ⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], [⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], none⟩]⟩, ⟨['j', 'e', 'l'], ['C', 'L', 'F'], [⟨['j', 'e', 'l'], ['C', 'L', 'F'], none⟩]⟩, ⟨['b', '\'', 'a', 'l', 'a', 'm'], ['j', 'a', 'g', 'u', 'a', 'r'], [⟨['b', '\'', 'a', 'l', 'a', 'm'], ['j', 'a', 'g', 'u', 'a', 'r'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "present"), ("variety", "TS")] }

def ex_47b_noDir : Datum :=
  { id := "elkinsroyerscott2026_47b_noDir"
    source := ⟨"elkins-royer-scott-2026", "(47b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "E ∅ t-b'iyo-'n xin xjaal jel b'alam."
    glossedTokens := [("E", "COM"), ("∅", "B2/3SG"), ("t-b'iyo-'n", "A2/3SG-kill-DS"), ("xin", "CLF"), ("xjaal", "man"), ("jel", "CLF"), ("b'alam", "jaguar")]
    glossedWords := [⟨['E'], ['C', 'O', 'M'], [⟨['E'], ['C', 'O', 'M'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['t', '-', 'b', '\'', 'i', 'y', 'o', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'k', 'i', 'l', 'l', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['b', '\'', 'i', 'y', 'o'], ['k', 'i', 'l', 'l'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['x', 'i', 'n'], ['C', 'L', 'F'], [⟨['x', 'i', 'n'], ['C', 'L', 'F'], none⟩]⟩, ⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], [⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], none⟩]⟩, ⟨['j', 'e', 'l'], ['C', 'L', 'F'], [⟨['j', 'e', 'l'], ['C', 'L', 'F'], none⟩]⟩, ⟨['b', '\'', 'a', 'l', 'a', 'm'], ['j', 'a', 'g', 'u', 'a', 'r'], [⟨['b', '\'', 'a', 'l', 'a', 'm'], ['j', 'a', 'g', 'u', 'a', 'r'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "absent"), ("variety", "TS")] }

def ex_48a : Datum :=
  { id := "elkinsroyerscott2026_48a"
    source := ⟨"elkins-royer-scott-2026", "(48a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "E ∅ pj-eet q'a Miguel t-u'n xin xjaal."
    glossedTokens := [("E", "COM"), ("∅", "B2/3SG"), ("pj-eet", "hit-PASS"), ("q'a", "CLF"), ("Miguel", "Miguel"), ("t-u'n", "A2/3SG-by"), ("xin", "CLF"), ("xjaal", "man")]
    glossedWords := [⟨['E'], ['C', 'O', 'M'], [⟨['E'], ['C', 'O', 'M'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['p', 'j', '-', 'e', 'e', 't'], ['h', 'i', 't', '-', 'P', 'A', 'S', 'S'], [⟨['p', 'j'], ['h', 'i', 't'], none⟩, ⟨['e', 'e', 't'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['q', '\'', 'a'], ['C', 'L', 'F'], [⟨['q', '\'', 'a'], ['C', 'L', 'F'], none⟩]⟩, ⟨['M', 'i', 'g', 'u', 'e', 'l'], ['M', 'i', 'g', 'u', 'e', 'l'], [⟨['M', 'i', 'g', 'u', 'e', 'l'], ['M', 'i', 'g', 'u', 'e', 'l'], none⟩]⟩, ⟨['t', '-', 'u', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'b', 'y'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['u', '\'', 'n'], ['b', 'y'], some '-'⟩]⟩, ⟨['x', 'i', 'n'], ['C', 'L', 'F'], [⟨['x', 'i', 'n'], ['C', 'L', 'F'], none⟩]⟩, ⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], [⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "passive"), ("voice", "-Vt"), ("directional", "absent"), ("variety", "TS")] }

def ex_48b : Datum :=
  { id := "elkinsroyerscott2026_48b"
    source := ⟨"elkins-royer-scott-2026", "(48b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "mamm1241"
    primaryText := "E tz'=ok t-pju-'n xin xjaal q'a Miguel."
    glossedTokens := [("E", "COM"), ("tz'=ok", "B2/3SG=DIR"), ("t-pju-'n", "A2/3SG-hit-DS"), ("xin", "CLF"), ("xjaal", "man"), ("q'a", "CLF"), ("Miguel", "Miguel")]
    glossedWords := [⟨['E'], ['C', 'O', 'M'], [⟨['E'], ['C', 'O', 'M'], none⟩]⟩, ⟨['t', 'z', '\'', '=', 'o', 'k'], ['B', '2', '/', '3', 'S', 'G', '=', 'D', 'I', 'R'], [⟨['t', 'z', '\''], ['B', '2', '/', '3', 'S', 'G'], none⟩, ⟨['o', 'k'], ['D', 'I', 'R'], some '='⟩]⟩, ⟨['t', '-', 'p', 'j', 'u', '-', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'h', 'i', 't', '-', 'D', 'S'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['p', 'j', 'u'], ['h', 'i', 't'], some '-'⟩, ⟨['\'', 'n'], ['D', 'S'], some '-'⟩]⟩, ⟨['x', 'i', 'n'], ['C', 'L', 'F'], [⟨['x', 'i', 'n'], ['C', 'L', 'F'], none⟩]⟩, ⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], [⟨['x', 'j', 'a', 'a', 'l'], ['m', 'a', 'n'], none⟩]⟩, ⟨['q', '\'', 'a'], ['C', 'L', 'F'], [⟨['q', '\'', 'a'], ['C', 'L', 'F'], none⟩]⟩, ⟨['M', 'i', 'g', 'u', 'e', 'l'], ['M', 'i', 'g', 'u', 'e', 'l'], [⟨['M', 'i', 'g', 'u', 'e', 'l'], ['M', 'i', 'g', 'u', 'e', 'l'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "transitive"), ("voice", "AGT"), ("directional", "present"), ("variety", "TS")] }

def ex_49a : Datum :=
  { id := "elkinsroyerscott2026_49a"
    source := ⟨"england-1983", "p. 205"⟩
    reportedIn := some ⟨"elkins-royer-scott-2026", "(49a)"⟩
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ juus-j chib'j t-u'n Mal."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("juus-j", "burn-PASS"), ("chib'j", "meat/food"), ("t-u'n", "A2/3SG-by"), ("Mal", "Maria")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['j', 'u', 'u', 's', '-', 'j'], ['b', 'u', 'r', 'n', '-', 'P', 'A', 'S', 'S'], [⟨['j', 'u', 'u', 's'], ['b', 'u', 'r', 'n'], none⟩, ⟨['j'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['c', 'h', 'i', 'b', '\'', 'j'], ['m', 'e', 'a', 't', '/', 'f', 'o', 'o', 'd'], [⟨['c', 'h', 'i', 'b', '\'', 'j'], ['m', 'e', 'a', 't', '/', 'f', 'o', 'o', 'd'], none⟩]⟩, ⟨['t', '-', 'u', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'b', 'y'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['u', '\'', 'n'], ['b', 'y'], some '-'⟩]⟩, ⟨['M', 'a', 'l'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'l'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "passive"), ("voice", "-j"), ("directional", "absent"), ("variety", "Ixt")] }

def ex_49b : Datum :=
  { id := "elkinsroyerscott2026_49b"
    source := ⟨"england-1983", "p. 203"⟩
    reportedIn := some ⟨"elkins-royer-scott-2026", "(49b)"⟩
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma ∅ tzeeq'a-njtz Cheep t-u'n Kyel."
    glossedTokens := [("Ma", "PROX"), ("∅", "B2/3SG"), ("tzeeq'a-njtz", "hit-PASS"), ("Cheep", "José"), ("t-u'n", "A2/3SG-by"), ("Kyel", "Miguel")]
    glossedWords := [⟨['M', 'a'], ['P', 'R', 'O', 'X'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩]⟩, ⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], [⟨['∅'], ['B', '2', '/', '3', 'S', 'G'], none⟩]⟩, ⟨['t', 'z', 'e', 'e', 'q', '\'', 'a', '-', 'n', 'j', 't', 'z'], ['h', 'i', 't', '-', 'P', 'A', 'S', 'S'], [⟨['t', 'z', 'e', 'e', 'q', '\'', 'a'], ['h', 'i', 't'], none⟩, ⟨['n', 'j', 't', 'z'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['C', 'h', 'e', 'e', 'p'], ['J', 'o', 's', 'é'], [⟨['C', 'h', 'e', 'e', 'p'], ['J', 'o', 's', 'é'], none⟩]⟩, ⟨['t', '-', 'u', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'b', 'y'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['u', '\'', 'n'], ['b', 'y'], some '-'⟩]⟩, ⟨['K', 'y', 'e', 'l'], ['M', 'i', 'g', 'u', 'e', 'l'], [⟨['K', 'y', 'e', 'l'], ['M', 'i', 'g', 'u', 'e', 'l'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "passive"), ("voice", "-njtz"), ("directional", "absent"), ("variety", "Ixt")] }

def ex_50 : Datum :=
  { id := "elkinsroyerscott2026_50"
    source := ⟨"england-1983", "p. 207"⟩
    reportedIn := some ⟨"elkins-royer-scott-2026", "(50)"⟩
    method := some .elicitation
    language := "mamm1241"
    primaryText := "Ma=a' ch-ex q'i-b'aj eky' t-u'n Mal."
    glossedTokens := [("Ma=a'", "PROX=EMPH"), ("ch-ex", "B2/3PL-DIR:go"), ("q'i-b'aj", "take/bring-PASS"), ("eky'", "hen"), ("t-u'n", "A2/3SG-by"), ("Mal", "Maria")]
    glossedWords := [⟨['M', 'a', '=', 'a', '\''], ['P', 'R', 'O', 'X', '=', 'E', 'M', 'P', 'H'], [⟨['M', 'a'], ['P', 'R', 'O', 'X'], none⟩, ⟨['a', '\''], ['E', 'M', 'P', 'H'], some '='⟩]⟩, ⟨['c', 'h', '-', 'e', 'x'], ['B', '2', '/', '3', 'P', 'L', '-', 'D', 'I', 'R', ':', 'g', 'o'], [⟨['c', 'h'], ['B', '2', '/', '3', 'P', 'L'], none⟩, ⟨['e', 'x'], ['D', 'I', 'R', ':', 'g', 'o'], some '-'⟩]⟩, ⟨['q', '\'', 'i', '-', 'b', '\'', 'a', 'j'], ['t', 'a', 'k', 'e', '/', 'b', 'r', 'i', 'n', 'g', '-', 'P', 'A', 'S', 'S'], [⟨['q', '\'', 'i'], ['t', 'a', 'k', 'e', '/', 'b', 'r', 'i', 'n', 'g'], none⟩, ⟨['b', '\'', 'a', 'j'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['e', 'k', 'y', '\''], ['h', 'e', 'n'], [⟨['e', 'k', 'y', '\''], ['h', 'e', 'n'], none⟩]⟩, ⟨['t', '-', 'u', '\'', 'n'], ['A', '2', '/', '3', 'S', 'G', '-', 'b', 'y'], [⟨['t'], ['A', '2', '/', '3', 'S', 'G'], none⟩, ⟨['u', '\'', 'n'], ['b', 'y'], some '-'⟩]⟩, ⟨['M', 'a', 'l'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'l'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "passive"), ("voice", "-b'aj"), ("directional", "present"), ("variety", "Ixt")] }

def all : List Datum := [ex_11a, ex_11b, ex_14b, ex_14b_noDir, ex_15, ex_15_dir, ex_17, ex_18, ex_18_noDir, ex_20a, ex_20a_noDir, ex_20b, ex_20b_noDir, ex_35, ex_35_noDir, ex_45a, ex_45b, ex_47a, ex_47b, ex_47b_noDir, ex_48a, ex_48b, ex_49a, ex_49b, ex_50]

/-- The clause type the paper assigns the example. -/
inductive Construction where
  /-- transitive: a transitive clause, with an agent and a theme -/
  | transitive
  /-- unaccusative: an underived unaccusative, its sole argument a theme -/
  | unaccusative
  /-- unergative: an unergative, its sole argument an agent -/
  | unergative
  /-- antipassive: an antipassive, with no theme -/
  | antipassive
  /-- passive: a passive, its theme the subject -/
  | passive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `construction`. -/
def construction (e : Datum) : Option Construction :=
  e.parse? "construction" [("transitive", .transitive), ("unaccusative", .unaccusative), ("unergative", .unergative),
    ("antipassive", .antipassive), ("passive", .passive)]

/-- The v/Voice head of the clause, by the paper's table of Mam Voice heads. -/
inductive Voice where
  /-- AGT: agentive Voice, the suffix -n -/
  | agentive
  /-- -Vt: the passive -Vt -/
  | passiveVt
  /-- -j: the causer passive -j -/
  | passiveJ
  /-- -njtz: the causer passive -njtz -/
  | passiveNjtz
  /-- -b'aj: the passive -b'aj -/
  | passiveBaj
  /-- UNAC: unaccusative Voice, with no morph -/
  | unaccusative
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `voice`. -/
def voice (e : Datum) : Option Voice :=
  e.parse? "voice" [("AGT", .agentive), ("-Vt", .passiveVt), ("-j", .passiveJ), ("-njtz", .passiveNjtz),
    ("-b'aj", .passiveBaj), ("UNAC", .unaccusative)]

/-- Whether the verbal complex has a directional. -/
inductive Directional where
  /-- present: a directional precedes the verb -/
  | present
  /-- absent: no directional -/
  | absent
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `directional`. -/
def directional (e : Datum) : Option Directional :=
  e.parse? "directional" [("present", .present), ("absent", .absent)]

/-- The variety of Mam the example is from. -/
inductive Variety where
  /-- SJA: San Juan Atitán Mam -/
  | sanJuanAtitan
  /-- TS: Todos Santos Cuchumatán Mam -/
  | todosSantos
  /-- Ixt: San Ildefonso Ixtahuacán Mam -/
  | ixtahuacan
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `variety`. -/
def variety (e : Datum) : Option Variety :=
  e.parse? "variety" [("SJA", .sanJuanAtitan), ("TS", .todosSantos), ("Ixt", .ixtahuacan)]

/-- The examples of the source on directionals across verb classes and voices. -/
inductive Example where
  | ex_11a
  | ex_11b
  | ex_14b
  | ex_14b_noDir
  | ex_15
  | ex_15_dir
  | ex_17
  | ex_18
  | ex_18_noDir
  | ex_20a
  | ex_20a_noDir
  | ex_20b
  | ex_20b_noDir
  | ex_35
  | ex_35_noDir
  | ex_45a
  | ex_45b
  | ex_47a
  | ex_47b
  | ex_47b_noDir
  | ex_48a
  | ex_48b
  | ex_49a
  | ex_49b
  | ex_50
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_11a, .ex_11b, .ex_14b, .ex_14b_noDir, .ex_15, .ex_15_dir, .ex_17, .ex_18, .ex_18_noDir,
    .ex_20a, .ex_20a_noDir, .ex_20b, .ex_20b_noDir, .ex_35, .ex_35_noDir, .ex_45a, .ex_45b,
    .ex_47a, .ex_47b, .ex_47b_noDir, .ex_48a, .ex_48b, .ex_49a, .ex_49b, .ex_50]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_11a => _root_.ElkinsRoyerScott2026.Examples.ex_11a
  | .ex_11b => _root_.ElkinsRoyerScott2026.Examples.ex_11b
  | .ex_14b => _root_.ElkinsRoyerScott2026.Examples.ex_14b
  | .ex_14b_noDir => _root_.ElkinsRoyerScott2026.Examples.ex_14b_noDir
  | .ex_15 => _root_.ElkinsRoyerScott2026.Examples.ex_15
  | .ex_15_dir => _root_.ElkinsRoyerScott2026.Examples.ex_15_dir
  | .ex_17 => _root_.ElkinsRoyerScott2026.Examples.ex_17
  | .ex_18 => _root_.ElkinsRoyerScott2026.Examples.ex_18
  | .ex_18_noDir => _root_.ElkinsRoyerScott2026.Examples.ex_18_noDir
  | .ex_20a => _root_.ElkinsRoyerScott2026.Examples.ex_20a
  | .ex_20a_noDir => _root_.ElkinsRoyerScott2026.Examples.ex_20a_noDir
  | .ex_20b => _root_.ElkinsRoyerScott2026.Examples.ex_20b
  | .ex_20b_noDir => _root_.ElkinsRoyerScott2026.Examples.ex_20b_noDir
  | .ex_35 => _root_.ElkinsRoyerScott2026.Examples.ex_35
  | .ex_35_noDir => _root_.ElkinsRoyerScott2026.Examples.ex_35_noDir
  | .ex_45a => _root_.ElkinsRoyerScott2026.Examples.ex_45a
  | .ex_45b => _root_.ElkinsRoyerScott2026.Examples.ex_45b
  | .ex_47a => _root_.ElkinsRoyerScott2026.Examples.ex_47a
  | .ex_47b => _root_.ElkinsRoyerScott2026.Examples.ex_47b
  | .ex_47b_noDir => _root_.ElkinsRoyerScott2026.Examples.ex_47b_noDir
  | .ex_48a => _root_.ElkinsRoyerScott2026.Examples.ex_48a
  | .ex_48b => _root_.ElkinsRoyerScott2026.Examples.ex_48b
  | .ex_49a => _root_.ElkinsRoyerScott2026.Examples.ex_49a
  | .ex_49b => _root_.ElkinsRoyerScott2026.Examples.ex_49b
  | .ex_50 => _root_.ElkinsRoyerScott2026.Examples.ex_50

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.ElkinsRoyerScott2026.Examples.all := rfl

/-- The value the example records under `construction`. -/
def Example.construction : Example → Option Construction
  | .ex_11a => some .unergative
  | .ex_11b => some .unergative
  | .ex_14b => some .transitive
  | .ex_14b_noDir => some .transitive
  | .ex_15 => some .transitive
  | .ex_15_dir => some .transitive
  | .ex_17 => some .unergative
  | .ex_18 => some .unaccusative
  | .ex_18_noDir => some .unaccusative
  | .ex_20a => some .passive
  | .ex_20a_noDir => some .passive
  | .ex_20b => some .transitive
  | .ex_20b_noDir => some .transitive
  | .ex_35 => some .transitive
  | .ex_35_noDir => some .transitive
  | .ex_45a => some .antipassive
  | .ex_45b => some .antipassive
  | .ex_47a => some .antipassive
  | .ex_47b => some .transitive
  | .ex_47b_noDir => some .transitive
  | .ex_48a => some .passive
  | .ex_48b => some .transitive
  | .ex_49a => some .passive
  | .ex_49b => some .passive
  | .ex_50 => some .passive

theorem Example.construction_datum :
    ∀ x : Example, _root_.ElkinsRoyerScott2026.Examples.construction x.datum = x.construction := by
  decide +kernel

/-- The value the example records under `voice`. -/
def Example.voice : Example → Option Voice
  | .ex_11a => some .agentive
  | .ex_11b => some .agentive
  | .ex_14b => some .agentive
  | .ex_14b_noDir => some .agentive
  | .ex_15 => some .agentive
  | .ex_15_dir => some .agentive
  | .ex_17 => some .agentive
  | .ex_18 => some .unaccusative
  | .ex_18_noDir => some .unaccusative
  | .ex_20a => some .passiveJ
  | .ex_20a_noDir => some .passiveJ
  | .ex_20b => some .agentive
  | .ex_20b_noDir => some .agentive
  | .ex_35 => some .agentive
  | .ex_35_noDir => some .agentive
  | .ex_45a => some .agentive
  | .ex_45b => some .agentive
  | .ex_47a => some .agentive
  | .ex_47b => some .agentive
  | .ex_47b_noDir => some .agentive
  | .ex_48a => some .passiveVt
  | .ex_48b => some .agentive
  | .ex_49a => some .passiveJ
  | .ex_49b => some .passiveNjtz
  | .ex_50 => some .passiveBaj

theorem Example.voice_datum :
    ∀ x : Example, _root_.ElkinsRoyerScott2026.Examples.voice x.datum = x.voice := by
  decide +kernel

/-- The value the example records under `directional`. -/
def Example.directional : Example → Option Directional
  | .ex_11a => some .absent
  | .ex_11b => some .present
  | .ex_14b => some .present
  | .ex_14b_noDir => some .absent
  | .ex_15 => some .absent
  | .ex_15_dir => some .present
  | .ex_17 => some .absent
  | .ex_18 => some .present
  | .ex_18_noDir => some .absent
  | .ex_20a => some .present
  | .ex_20a_noDir => some .absent
  | .ex_20b => some .present
  | .ex_20b_noDir => some .absent
  | .ex_35 => some .present
  | .ex_35_noDir => some .absent
  | .ex_45a => some .absent
  | .ex_45b => some .absent
  | .ex_47a => some .absent
  | .ex_47b => some .present
  | .ex_47b_noDir => some .absent
  | .ex_48a => some .absent
  | .ex_48b => some .present
  | .ex_49a => some .absent
  | .ex_49b => some .absent
  | .ex_50 => some .present

theorem Example.directional_datum :
    ∀ x : Example, _root_.ElkinsRoyerScott2026.Examples.directional x.datum = x.directional := by
  decide +kernel

/-- The value the example records under `variety`. -/
def Example.variety : Example → Option Variety
  | .ex_11a => some .sanJuanAtitan
  | .ex_11b => some .sanJuanAtitan
  | .ex_14b => some .sanJuanAtitan
  | .ex_14b_noDir => some .sanJuanAtitan
  | .ex_15 => some .todosSantos
  | .ex_15_dir => some .todosSantos
  | .ex_17 => some .sanJuanAtitan
  | .ex_18 => some .sanJuanAtitan
  | .ex_18_noDir => some .sanJuanAtitan
  | .ex_20a => some .sanJuanAtitan
  | .ex_20a_noDir => some .sanJuanAtitan
  | .ex_20b => some .sanJuanAtitan
  | .ex_20b_noDir => some .sanJuanAtitan
  | .ex_35 => some .todosSantos
  | .ex_35_noDir => some .todosSantos
  | .ex_45a => some .sanJuanAtitan
  | .ex_45b => some .sanJuanAtitan
  | .ex_47a => some .todosSantos
  | .ex_47b => some .todosSantos
  | .ex_47b_noDir => some .todosSantos
  | .ex_48a => some .todosSantos
  | .ex_48b => some .todosSantos
  | .ex_49a => some .ixtahuacan
  | .ex_49b => some .ixtahuacan
  | .ex_50 => some .ixtahuacan

theorem Example.variety_datum :
    ∀ x : Example, _root_.ElkinsRoyerScott2026.Examples.variety x.datum = x.variety := by
  decide +kernel

end ElkinsRoyerScott2026.Examples
