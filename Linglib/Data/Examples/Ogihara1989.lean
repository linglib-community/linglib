module

public import Linglib.Data.Examples.Schema

/-!
# `Ogihara1989` — typed example data

Auto-generated from `Linglib/Data/Examples/Ogihara1989.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Ogihara1989.Examples`.
-/

@[expose] public section

namespace Ogihara1989.Examples

def ex_1_46a : Datum :=
  { id := "ogihara1989_1_46a"
    source := ⟨"partee-1973", ""⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I didn't turn off the stove."
    context := "Uttered when the speaker is driving down the freeway."
    judgment := .acceptable
    readings := [("no past time at which I turn off the stove", .unacceptable), ("some past time at which I do not turn off the stove", .unacceptable), ("no subinterval of the contextually salient past interval at which I turn off the stove", .acceptable)]
    paperFeatures := [("use", "deictic")] }

def ex_1_47 : Datum :=
  { id := "ogihara1989_1_47"
    source := ⟨"partee-1973", ""⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Sheila had a party last Friday, and Sam got drunk."
    judgment := .acceptable
    readings := [("Sam got drunk at the time of Sheila's party", .acceptable)]
    paperFeatures := [("use", "anaphoric")] }

def ex_1_57 : Datum :=
  { id := "ogihara1989_1_57"
    source := ⟨"ogihara-1989", "ch. 1, (57)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Bill: Did you see Mary? I have to talk to her. John: Yes, I saw her, but I don't know where she is now. Bill: What time did you see her? John: Sometime this morning. I don't remember exactly when."
    judgment := .acceptable
    readings := [("John saw Mary at some time within the contextually relevant interval", .acceptable), ("John saw Mary at some past time", .unacceptable)]
    paperFeatures := [("restriction", "contextual")] }

def ex_2_1a : Datum :=
  { id := "ogihara1989_2_1a"
    source := ⟨"ogihara-1989", "ch. 2, (1a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary was ill."
    judgment := .acceptable
    readings := [("shifted", .acceptable), ("simultaneous", .acceptable)] }

def ex_2_2a : Datum :=
  { id := "ogihara1989_2_2a"
    source := ⟨"ogihara-1989", "ch. 2, (2a)"⟩
    language := "nucl1643"
    primaryText := "John-wa Mary-ga byookidat-ta to it-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'w', 'a'], ['J', 'o', 'h', 'n', '-', 'T', 'O', 'P'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['w', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'g', 'a'], ['M', 'a', 'r', 'y', '-', 'N', 'O', 'M'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'y', 'o', 'o', 'k', 'i', 'd', 'a', 't', '-', 't', 'a'], ['b', 'e', '.', 'i', 'l', 'l', '-', 'P', 'S', 'T'], [⟨['b', 'y', 'o', 'o', 'k', 'i', 'd', 'a', 't'], ['b', 'e', '.', 'i', 'l', 'l'], none⟩, ⟨['t', 'a'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['t', 'o'], ['C', 'O', 'M', 'P'], [⟨['t', 'o'], ['C', 'O', 'M', 'P'], none⟩]⟩, ⟨['i', 't', '-', 't', 'a'], ['s', 'a', 'y', '-', 'P', 'S', 'T'], [⟨['i', 't'], ['s', 'a', 'y'], none⟩, ⟨['t', 'a'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("shifted", .acceptable), ("simultaneous", .unacceptable)] }

def ex_2_2b : Datum :=
  { id := "ogihara1989_2_2b"
    source := ⟨"ogihara-1989", "ch. 2, (2b)"⟩
    language := "nucl1643"
    primaryText := "John-wa Mary-ga byookid-a to it-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'w', 'a'], ['J', 'o', 'h', 'n', '-', 'T', 'O', 'P'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['w', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'g', 'a'], ['M', 'a', 'r', 'y', '-', 'N', 'O', 'M'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'y', 'o', 'o', 'k', 'i', 'd', '-', 'a'], ['b', 'e', '.', 'i', 'l', 'l', '-', 'P', 'R', 'E', 'S'], [⟨['b', 'y', 'o', 'o', 'k', 'i', 'd'], ['b', 'e', '.', 'i', 'l', 'l'], none⟩, ⟨['a'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩, ⟨['t', 'o'], ['C', 'O', 'M', 'P'], [⟨['t', 'o'], ['C', 'O', 'M', 'P'], none⟩]⟩, ⟨['i', 't', '-', 't', 'a'], ['s', 'a', 'y', '-', 'P', 'S', 'T'], [⟨['i', 't'], ['s', 'a', 'y'], none⟩, ⟨['t', 'a'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("simultaneous", .acceptable), ("shifted", .unacceptable)] }

def ex_2_25a : Datum :=
  { id := "ogihara1989_2_25a"
    source := ⟨"ogihara-1989", "ch. 2, (25a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary is in Austin."
    judgment := .acceptable
    readings := [("simultaneous", .unacceptable)] }

def ex_2_25b : Datum :=
  { id := "ogihara1989_2_25b"
    source := ⟨"ogihara-1989", "ch. 2, (25b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary was in Austin."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_25c : Datum :=
  { id := "ogihara1989_2_25c"
    source := ⟨"ogihara-1989", "ch. 2, (25c)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John will say that Mary is in Austin."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_27 : Datum :=
  { id := "ogihara1989_2_27"
    source := ⟨"ogihara-1989", "ch. 2, (27)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John saw a man who was laughing."
    judgment := .acceptable
    readings := [("shifted", .acceptable), ("simultaneous", .acceptable), ("subsequent", .acceptable)] }

def ex_2_28 : Datum :=
  { id := "ogihara1989_2_28"
    source := ⟨"ogihara-1989", "ch. 2, (28)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary was sick."
    judgment := .acceptable
    readings := [("shifted", .acceptable), ("simultaneous", .acceptable), ("subsequent", .unacceptable)] }

def ex_2_33a : Datum :=
  { id := "ogihara1989_2_33a"
    source := ⟨"ogihara-1989", "ch. 2, (33a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Two years ago today, John met a man who would become his great supporter."
    judgment := .acceptable
    readings := [("before the speech time", .acceptable)] }

def ex_2_33b : Datum :=
  { id := "ogihara1989_2_33b"
    source := ⟨"ogihara-1989", "ch. 2, (33b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Two years ago today, John met a man who will become his great supporter."
    judgment := .acceptable
    readings := [("before the speech time", .unacceptable), ("after the speech time", .acceptable)] }

def ex_2_34 : Datum :=
  { id := "ogihara1989_2_34"
    source := ⟨"ogihara-1989", "ch. 2, (34)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "At the airport, John will meet a man who is holding a copy of L&P in his hand."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_37 : Datum :=
  { id := "ogihara1989_2_37"
    source := ⟨"ogihara-1989", "ch. 2, (37)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that he would buy a fish that was still alive."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable), ("after the speech time", .acceptable)] }

def ex_2_47a : Datum :=
  { id := "ogihara1989_2_47a"
    source := ⟨"ogihara-1989", "ch. 2, (47a)"⟩
    language := "nucl1643"
    primaryText := "John-wa warat-te ir-u otoko ni at-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'w', 'a'], ['J', 'o', 'h', 'n', '-', 'T', 'O', 'P'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['w', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['w', 'a', 'r', 'a', 't', '-', 't', 'e'], ['l', 'a', 'u', 'g', 'h', '-', 'T', 'E'], [⟨['w', 'a', 'r', 'a', 't'], ['l', 'a', 'u', 'g', 'h'], none⟩, ⟨['t', 'e'], ['T', 'E'], some '-'⟩]⟩, ⟨['i', 'r', '-', 'u'], ['P', 'R', 'O', 'G', '-', 'P', 'R', 'E', 'S'], [⟨['i', 'r'], ['P', 'R', 'O', 'G'], none⟩, ⟨['u'], ['P', 'R', 'E', 'S'], some '-'⟩]⟩, ⟨['o', 't', 'o', 'k', 'o'], ['m', 'a', 'n'], [⟨['o', 't', 'o', 'k', 'o'], ['m', 'a', 'n'], none⟩]⟩, ⟨['n', 'i'], ['D', 'A', 'T'], [⟨['n', 'i'], ['D', 'A', 'T'], none⟩]⟩, ⟨['a', 't', '-', 't', 'a'], ['s', 'e', 'e', '-', 'P', 'S', 'T'], [⟨['a', 't'], ['s', 'e', 'e'], none⟩, ⟨['t', 'a'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("simultaneous", .acceptable), ("subsequent", .acceptable), ("shifted", .unacceptable)] }

def ex_2_47b : Datum :=
  { id := "ogihara1989_2_47b"
    source := ⟨"ogihara-1989", "ch. 2, (47b)"⟩
    language := "nucl1643"
    primaryText := "John-wa warat-te ir-ta otoko ni at-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'w', 'a'], ['J', 'o', 'h', 'n', '-', 'T', 'O', 'P'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['w', 'a'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['w', 'a', 'r', 'a', 't', '-', 't', 'e'], ['l', 'a', 'u', 'g', 'h', '-', 'T', 'E'], [⟨['w', 'a', 'r', 'a', 't'], ['l', 'a', 'u', 'g', 'h'], none⟩, ⟨['t', 'e'], ['T', 'E'], some '-'⟩]⟩, ⟨['i', 'r', '-', 't', 'a'], ['P', 'R', 'O', 'G', '-', 'P', 'S', 'T'], [⟨['i', 'r'], ['P', 'R', 'O', 'G'], none⟩, ⟨['t', 'a'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['o', 't', 'o', 'k', 'o'], ['m', 'a', 'n'], [⟨['o', 't', 'o', 'k', 'o'], ['m', 'a', 'n'], none⟩]⟩, ⟨['n', 'i'], ['D', 'A', 'T'], [⟨['n', 'i'], ['D', 'A', 'T'], none⟩]⟩, ⟨['a', 't', '-', 't', 'a'], ['s', 'e', 'e', '-', 'P', 'S', 'T'], [⟨['a', 't'], ['s', 'e', 'e'], none⟩, ⟨['t', 'a'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("shifted", .acceptable), ("subsequent", .acceptable)] }

def ex_2_59 : Datum :=
  { id := "ogihara1989_2_59"
    source := ⟨"ogihara-1989", "ch. 2, (59)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John will have claimed that he was sick."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_60b : Datum :=
  { id := "ogihara1989_2_60b"
    source := ⟨"ogihara-1989", "ch. 2, (60b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John's earlier claim that Mary would win the prize is well-known."
    judgment := .acceptable }

def ex_2_61 : Datum :=
  { id := "ogihara1989_2_61"
    source := ⟨"ogihara-1989", "ch. 2, (61)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "Everybody is amused by John's current claim that Mary would win the prize."
    context := "On the intended reading, the winning follows the speech time."
    judgment := .unacceptable }

def ex_2_70 : Datum :=
  { id := "ogihara1989_2_70"
    source := ⟨"ogihara-1989", "ch. 2, (70)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John met a man who would buy a fish which was still alive."
    judgment := .acceptable
    readings := [("simultaneous", .unacceptable)] }

def ex_2_97 : Datum :=
  { id := "ogihara1989_2_97"
    source := ⟨"ogihara-1989", "ch. 2, (97)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I told Bill that you would say that you only had three magic tricks to do, but it looks as if you have brought enough equipment to do six or seven."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_103 : Datum :=
  { id := "ogihara1989_2_103"
    source := ⟨"ogihara-1989", "ch. 2, (103)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "I told Bill that you will say that you only had three magic tricks to do."
    context := "On the reading on which your having is simultaneous with your saying."
    judgment := .unacceptable
    readings := [("simultaneous", .unacceptable)] }

def ex_2_104 : Datum :=
  { id := "ogihara1989_2_104"
    source := ⟨"ogihara-1989", "ch. 2, (104)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John promised to say that he did not know anything about the crime."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_105 : Datum :=
  { id := "ogihara1989_2_105"
    source := ⟨"ogihara-1989", "ch. 2, (105)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John will promise to say that he did not know anything about the crime."
    judgment := .acceptable
    readings := [("simultaneous", .unacceptable)] }

def ex_2_125 : Datum :=
  { id := "ogihara1989_2_125"
    source := ⟨"ogihara-1989", "ch. 2, (125)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary would come to Austin."
    judgment := .acceptable
    readings := [("after the speech time", .acceptable)] }

def ex_2_139a : Datum :=
  { id := "ogihara1989_2_139a"
    source := ⟨"ogihara-1989", "ch. 2, (139a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John thought that Bill will claim that he did not know anything about the crime."
    judgment := .acceptable
    readings := [("simultaneous", .unacceptable), ("shifted", .acceptable)] }

def ex_2_139b : Datum :=
  { id := "ogihara1989_2_139b"
    source := ⟨"ogihara-1989", "ch. 2, (139b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John thought that Bill would claim that he did not know anything about the crime."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_2_139c : Datum :=
  { id := "ogihara1989_2_139c"
    source := ⟨"ogihara-1989", "ch. 2, (139c)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John asked Bill to claim that he did not know anything about the crime."
    judgment := .acceptable
    readings := [("simultaneous", .acceptable)] }

def ex_4_17d : Datum :=
  { id := "ogihara1989_4_17d"
    source := ⟨"ogihara-1989", "ch. 4, (17d)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary is in the room."
    context := "At 10 A.M. John and Bill are peeping into a room where Sue is. John, near-sighted, says Mary is in the room. Bill denies it. One minute later Sue is still in the room and Bill reports this to Kent, adding: But that's not true. The one that is in the room is Sue."
    judgment := .acceptable
    verdict := some true }

def ex_4_24_Case_1 : Datum :=
  { id := "ogihara1989_4_24_Case_1"
    source := ⟨"ogihara-1989", "ch. 4, (24) Case 1"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said in June that Mary is pregnant."
    context := "On June 20th John says Mary is pregnant, and she is. On December 20th Bill verifies that she is still pregnant."
    judgment := .acceptable }

def ex_4_24_Case_2 : Datum :=
  { id := "ogihara1989_4_24_Case_2"
    source := ⟨"ogihara-1989", "ch. 4, (24) Case 2"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said in June that Mary is pregnant."
    context := "On June 20th John says Mary is pregnant, and she is. On December 20th Bill learns that she has had a miscarriage."
    judgment := .unacceptable }

def ex_4_27d : Datum :=
  { id := "ogihara1989_4_27d"
    source := ⟨"ogihara-1989", "ch. 4, (27d)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary is in the room."
    context := "As in (17), except that Sue leaves the room before Kent joins them."
    judgment := .unacceptable }

def ex_4_28 : Datum :=
  { id := "ogihara1989_4_28"
    source := ⟨"ogihara-1989", "ch. 4, (28)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary is in the room. Yeah, he was right! She is in there now."
    context := "As in (27), except that Mary comes in just before Sue leaves."
    judgment := .unacceptable }

def ex_4_34d : Datum :=
  { id := "ogihara1989_4_34d"
    source := ⟨"ogihara-1989", "ch. 4, (34d)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said that Mary is in the room."
    context := "As in (17), except that Bill convinces John that it is Sue. One minute later Sue is still in the room."
    judgment := .acceptable }

def ex_4_35 : Datum :=
  { id := "ogihara1989_4_35"
    source := ⟨"ogihara-1989", "ch. 4, (35)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John told me, before he died, that Mary is pregnant."
    judgment := .acceptable }

def ex_4_43c : Datum :=
  { id := "ogihara1989_4_43c"
    source := ⟨"ogihara-1989", "ch. 4, (43c)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John said yesterday that Mary is standing in the room. But that's Sue, not Mary."
    context := "As in (27) on the first day. On the following day Sue, who went home for the night, is inside the room again."
    judgment := .unacceptable }

def all : List Datum := [ex_1_46a, ex_1_47, ex_1_57, ex_2_1a, ex_2_2a, ex_2_2b, ex_2_25a, ex_2_25b, ex_2_25c, ex_2_27, ex_2_28, ex_2_33a, ex_2_33b, ex_2_34, ex_2_37, ex_2_47a, ex_2_47b, ex_2_59, ex_2_60b, ex_2_61, ex_2_70, ex_2_97, ex_2_103, ex_2_104, ex_2_105, ex_2_125, ex_2_139a, ex_2_139b, ex_2_139c, ex_4_17d, ex_4_24_Case_1, ex_4_24_Case_2, ex_4_27d, ex_4_28, ex_4_34d, ex_4_35, ex_4_43c]

end Ogihara1989.Examples
