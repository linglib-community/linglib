module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Wilder2013` — typed example data

Auto-generated from `Linglib/Data/Examples/Wilder2013.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Wilder2013.Examples`.
-/

@[expose] public section

namespace Wilder2013.Examples

def ex10b : Datum :=
  { id := "wilder2013_ex10b"
    source := ⟨"wilder-2013", "(10b)"⟩
    language := "stan1293"
    primaryText := "He does have a lot of patients."
    context := "They said he didn't have a lot of patients, but …"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "root")] }

def ex11b : Datum :=
  { id := "wilder2013_ex11b"
    source := ⟨"wilder-2013", "(11b)"⟩
    language := "stan1293"
    primaryText := "Well, he does have a lot of patients."
    context := "A: Is he a good doctor?"
    judgment := .acceptable
    paperFeatures := [("pattern", "CT"), ("environment", "root"), ("ctConstituent", "vp")] }

def ex12b : Datum :=
  { id := "wilder2013_ex12b"
    source := ⟨"wilder-2013", "(12b)"⟩
    language := "stan1293"
    primaryText := "Mary does have a lot of patients."
    context := "I can't imagine that Bill has a lot of patients, but.."
    judgment := .acceptable
    paperFeatures := [("pattern", "CT"), ("environment", "root"), ("ctConstituent", "subject")] }

def ex51 : Datum :=
  { id := "wilder2013_ex51"
    source := ⟨"wilder-2013", "(51)"⟩
    language := "stan1293"
    primaryText := "You're wrong – she did leave her husband."
    context := "A: Sue didn't leave her husband."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "root")] }

def ex52 : Datum :=
  { id := "wilder2013_ex52"
    source := ⟨"wilder-2013", "(52)"⟩
    language := "stan1293"
    primaryText := "In fact, she did leave her husband."
    context := "A: Sue might have left her husband."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "root")] }

def ex53 : Datum :=
  { id := "wilder2013_ex53"
    source := ⟨"wilder-2013", "(53)"⟩
    language := "stan1293"
    primaryText := "But she did leave her husband."
    context := "A: We are surprised that Sue didn't leave her husband."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "root")] }

def ex74b : Datum :=
  { id := "wilder2013_ex74b"
    source := ⟨"wilder-2013", "(74b)"⟩
    language := "stan1293"
    primaryText := "Mary does have a lot of patients."
    context := "Bill doesn't have a lot of patients, but …"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "root")] }

def ex27a : Datum :=
  { id := "wilder2013_ex27a"
    source := ⟨"wilder-2013", "(27a)"⟩
    language := "stan1293"
    primaryText := "I believe that he does treat his patients politely."
    context := "Although you say that your doctor doesn't treat his patients politely, …"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "believeComplement")] }

def ex27b : Datum :=
  { id := "wilder2013_ex27b"
    source := ⟨"wilder-2013", "(27b)"⟩
    language := "stan1293"
    primaryText := "I believe that he does treat his patients politely."
    context := "Is he good doctor? …"
    judgment := .acceptable
    paperFeatures := [("pattern", "CT"), ("environment", "believeComplement"), ("ctConstituent", "vp")] }

def ex27c : Datum :=
  { id := "wilder2013_ex27c"
    source := ⟨"wilder-2013", "(27c)"⟩
    language := "stan1293"
    primaryText := "I believe that Dr. Smith does treat them politely."
    context := "Do the doctors in this hospital treat their patients politely? …"
    judgment := .acceptable
    paperFeatures := [("pattern", "CT"), ("environment", "believeComplement"), ("ctConstituent", "subject")] }

def ex27d : Datum :=
  { id := "wilder2013_ex27d"
    source := ⟨"wilder-2013", "(27d)"⟩
    language := "stan1293"
    primaryText := "However, it would appear that they did win it."
    context := "Nobody expected that France would win their first game."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "believeComplement")] }

def ex27e : Datum :=
  { id := "wilder2013_ex27e"
    source := ⟨"wilder-2013", "(27e)"⟩
    language := "stan1293"
    primaryText := "It would appear that the French did win against England."
    context := "Is the French team doing well this time?"
    judgment := .acceptable
    paperFeatures := [("pattern", "CT"), ("environment", "believeComplement"), ("ctConstituent", "vp")] }

def ex27f : Datum :=
  { id := "wilder2013_ex27f"
    source := ⟨"wilder-2013", "(27f)"⟩
    language := "stan1293"
    primaryText := "It seems that Spain did beat the Italians."
    context := "Did the French beat the Italians?"
    judgment := .acceptable
    paperFeatures := [("pattern", "CT"), ("environment", "believeComplement"), ("ctConstituent", "subject")] }

def ex28a : Datum :=
  { id := "wilder2013_ex28a"
    source := ⟨"wilder-2013", "(28a)"⟩
    language := "stan1293"
    primaryText := "I'm beginning to wonder if he does treat his patients politely."
    context := "A: We heard that your doctor doesn't treat his patients politely."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "interrogativeComplement")] }

def ex28b : Datum :=
  { id := "wilder2013_ex28b"
    source := ⟨"wilder-2013", "(28b)"⟩
    language := "stan1293"
    primaryText := "I'm beginning to wonder if he does treat his patients politely."
    context := "Is he good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "interrogativeComplement"), ("ctConstituent", "vp")] }

def ex28c : Datum :=
  { id := "wilder2013_ex28c"
    source := ⟨"wilder-2013", "(28c)"⟩
    language := "stan1293"
    primaryText := "I don't know if Dr. Smith does treat his patients politely."
    context := "Do the doctors in this hospital treat their patients politely?"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "interrogativeComplement"), ("ctConstituent", "subject")] }

def ex28d : Datum :=
  { id := "wilder2013_ex28d"
    source := ⟨"wilder-2013", "(28d)"⟩
    language := "stan1293"
    primaryText := "She asked which doctor does treat his patients politely."
    context := "When she heard that your doctor doesn't treat his patients politely,"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "interrogativeComplement")] }

def ex28e : Datum :=
  { id := "wilder2013_ex28e"
    source := ⟨"wilder-2013", "(28e)"⟩
    language := "stan1293"
    primaryText := "Mary asked me which doctor does treat his patients politely."
    context := "Is he good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "interrogativeComplement"), ("ctConstituent", "vp")] }

def ex29a : Datum :=
  { id := "wilder2013_ex29a"
    source := ⟨"wilder-2013", "(29a)"⟩
    language := "stan1293"
    primaryText := "Sue resents it that he does treat his patients politely."
    context := "Paul would be horrified if he wouldn't treat his patients politely, while"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "factiveComplement")] }

def ex29b : Datum :=
  { id := "wilder2013_ex29b"
    source := ⟨"wilder-2013", "(29b)"⟩
    language := "stan1293"
    primaryText := "Sue resents it that he does treat his patients politely."
    context := "Is he a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "factiveComplement"), ("ctConstituent", "vp")] }

def ex29c : Datum :=
  { id := "wilder2013_ex29c"
    source := ⟨"wilder-2013", "(29c)"⟩
    language := "stan1293"
    primaryText := "Sue resents it that Dr. Smith does treat his patients politely."
    context := "Do the doctors in this hospital treat their patients politely? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "factiveComplement"), ("ctConstituent", "subject")] }

def ex30a : Datum :=
  { id := "wilder2013_ex30a"
    source := ⟨"wilder-2013", "(30a)"⟩
    language := "stan1293"
    primaryText := "It's precisely this doctor who does treat his patients politely."
    context := "Sue claimed that Dr. Smith doesn't treat his patients politely, but"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "itCleft")] }

def ex30b : Datum :=
  { id := "wilder2013_ex30b"
    source := ⟨"wilder-2013", "(30b)"⟩
    language := "stan1293"
    primaryText := "It's precisely this doctor who does treat his patients politely."
    context := "Is Dr. Smith a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "itCleft"), ("ctConstituent", "vp")] }

def ex30c : Datum :=
  { id := "wilder2013_ex30c"
    source := ⟨"wilder-2013", "(30c)"⟩
    language := "stan1293"
    primaryText := "It's his patients that he does treat politely."
    context := "Although Sue claimed that he doesn't treat his patients politely,"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "itCleft")] }

def ex30d : Datum :=
  { id := "wilder2013_ex30d"
    source := ⟨"wilder-2013", "(30d)"⟩
    language := "stan1293"
    primaryText := "It's his patients that he does treat politely."
    context := "Is Dr. Smith a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "itCleft"), ("ctConstituent", "vp")] }

def ex31a : Datum :=
  { id := "wilder2013_ex31a"
    source := ⟨"wilder-2013", "(31a)"⟩
    language := "stan1293"
    primaryText := "I've chosen another doctor who does treat his patients politely."
    context := "Dr. Smith doesn't treat his patients politely, so"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "restrictiveRelative")] }

def ex31b : Datum :=
  { id := "wilder2013_ex31b"
    source := ⟨"wilder-2013", "(31b)"⟩
    language := "stan1293"
    primaryText := "I've chosen another doctor who does treat his patients politely."
    context := "Is Dr. Smith a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "restrictiveRelative"), ("ctConstituent", "vp")] }

def ex31c : Datum :=
  { id := "wilder2013_ex31c"
    source := ⟨"wilder-2013", "(31c)"⟩
    language := "stan1293"
    primaryText := "I've spoken to several patients who he does treat politely."
    context := "Although Sue claimed that Dr. Smith doesn't treat patients politely,"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "restrictiveRelative")] }

def ex31d : Datum :=
  { id := "wilder2013_ex31d"
    source := ⟨"wilder-2013", "(31d)"⟩
    language := "stan1293"
    primaryText := "I've spoken to several patients who he does treat politely."
    context := "Is Dr. Smith a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "restrictiveRelative"), ("ctConstituent", "vp")] }

def ex32a : Datum :=
  { id := "wilder2013_ex32a"
    source := ⟨"wilder-2013", "(32a)"⟩
    language := "stan1293"
    primaryText := "I chose him precisely because he does treat his patients politely."
    context := "She claimed that he doesn't treat his patients politely, but …"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "adverbialClause")] }

def ex32b : Datum :=
  { id := "wilder2013_ex32b"
    source := ⟨"wilder-2013", "(32b)"⟩
    language := "stan1293"
    primaryText := "Sue likes him because he does treat his patients politely."
    context := "Is he a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "adverbialClause"), ("ctConstituent", "vp")] }

def ex33a : Datum :=
  { id := "wilder2013_ex33a"
    source := ⟨"wilder-2013", "(33a)"⟩
    language := "stan1293"
    primaryText := "I refused to pay him until he did treat her politely."
    context := "She told me that he didn't treat her politely, so …"
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "adverbialClause")] }

def ex33b : Datum :=
  { id := "wilder2013_ex33b"
    source := ⟨"wilder-2013", "(33b)"⟩
    language := "stan1293"
    primaryText := "People won't choose him until he does have a lot of patients."
    context := "Is he a good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "adverbialClause"), ("ctConstituent", "vp")] }

def ex40b : Datum :=
  { id := "wilder2013_ex40b"
    source := ⟨"wilder-2013", "(40b)"⟩
    language := "stan1293"
    primaryText := "Which doctor does treat his patients politely?"
    context := "We heard that your doctor doesn't treat his patients politely."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "whSubjectQuestion")] }

def ex41b : Datum :=
  { id := "wilder2013_ex41b"
    source := ⟨"wilder-2013", "(41b)"⟩
    language := "stan1293"
    primaryText := "Which doctor does treat his patients politely?"
    context := "Is he good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "whSubjectQuestion"), ("ctConstituent", "vp")] }

def ex44b : Datum :=
  { id := "wilder2013_ex44b"
    source := ⟨"wilder-2013", "(44b)"⟩
    language := "stan1293"
    primaryText := "His patients, he does treat politely."
    context := "We heard that your doctor doesn't treat his patients politely."
    judgment := .acceptable
    paperFeatures := [("pattern", "VF"), ("environment", "objectPreposing")] }

def ex45b : Datum :=
  { id := "wilder2013_ex45b"
    source := ⟨"wilder-2013", "(45b)"⟩
    language := "stan1293"
    primaryText := "His patients, he does treat politely."
    context := "Is he good doctor? …"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "objectPreposing"), ("ctConstituent", "vp")] }

def ex113b : Datum :=
  { id := "wilder2013_ex113b"
    source := ⟨"wilder-2013", "(113b)"⟩
    language := "stan1293"
    primaryText := "Fred did eat the beans."
    context := "What about Fred? What did he eat?"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "root"), ("ctConstituent", "subject")] }

def ex114b : Datum :=
  { id := "wilder2013_ex114b"
    source := ⟨"wilder-2013", "(114b)"⟩
    language := "stan1293"
    primaryText := "Fred did eat the beans."
    context := "What about the beans? Who ate those?"
    judgment := .ungrammatical
    paperFeatures := [("pattern", "CT"), ("environment", "root"), ("ctConstituent", "object")] }

def ex126a : Datum :=
  { id := "wilder2013_ex126a"
    source := ⟨"wilder-2013", "(126a)"⟩
    language := "stan1293"
    primaryText := "Yes, I believe that he does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .acceptable
    paperFeatures := [("environment", "believeComplement")] }

def ex126b : Datum :=
  { id := "wilder2013_ex126b"
    source := ⟨"wilder-2013", "(126b)"⟩
    language := "stan1293"
    primaryText := "Yes, it would appear that he does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .acceptable
    paperFeatures := [("environment", "believeComplement")] }

def ex127a : Datum :=
  { id := "wilder2013_ex127a"
    source := ⟨"wilder-2013", "(127a)"⟩
    language := "stan1293"
    primaryText := "Yes, I wonder if he does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .unacceptable
    paperFeatures := [("environment", "interrogativeComplement")] }

def ex127b : Datum :=
  { id := "wilder2013_ex127b"
    source := ⟨"wilder-2013", "(127b)"⟩
    language := "stan1293"
    primaryText := "Yes, Mary asked me which doctor does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .unacceptable
    paperFeatures := [("environment", "interrogativeComplement")] }

def ex127c : Datum :=
  { id := "wilder2013_ex127c"
    source := ⟨"wilder-2013", "(127c)"⟩
    language := "stan1293"
    primaryText := "Yes, Sue resents it that he does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .unacceptable
    paperFeatures := [("environment", "factiveComplement")] }

def ex127d : Datum :=
  { id := "wilder2013_ex127d"
    source := ⟨"wilder-2013", "(127d)"⟩
    language := "stan1293"
    primaryText := "Yes, it's precisely this doctor who does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .unacceptable
    paperFeatures := [("environment", "itCleft")] }

def ex127e : Datum :=
  { id := "wilder2013_ex127e"
    source := ⟨"wilder-2013", "(127e)"⟩
    language := "stan1293"
    primaryText := "Yes, I've chosen another doctor who does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .unacceptable
    paperFeatures := [("environment", "restrictiveRelative")] }

def ex127f : Datum :=
  { id := "wilder2013_ex127f"
    source := ⟨"wilder-2013", "(127f)"⟩
    language := "stan1293"
    primaryText := "Yes, Sue likes him because he does treat his patients politely."
    context := "Does he treat his patients politely?"
    judgment := .unacceptable
    paperFeatures := [("environment", "adverbialClause")] }

def ex137c : Datum :=
  { id := "wilder2013_ex137c"
    source := ⟨"wilder-2013", "(137c)"⟩
    language := "stan1293"
    primaryText := "Yes, he works hard."
    context := "Does he work hard?"
    judgment := .acceptable
    paperFeatures := [("environment", "root")] }

def all : List Datum := [ex10b, ex11b, ex12b, ex51, ex52, ex53, ex74b, ex27a, ex27b, ex27c, ex27d, ex27e, ex27f, ex28a, ex28b, ex28c, ex28d, ex28e, ex29a, ex29b, ex29c, ex30a, ex30b, ex30c, ex30d, ex31a, ex31b, ex31c, ex31d, ex32a, ex32b, ex33a, ex33b, ex40b, ex41b, ex44b, ex45b, ex113b, ex114b, ex126a, ex126b, ex127a, ex127b, ex127c, ex127d, ex127e, ex127f, ex137c]

/-- The clause type under which the paper gives a row: its headings for (27)–(33) and its descriptions of the others. -/
inductive Heading where
  /-- root: root -/
  | root
  /-- believeComplement: believeComplement -/
  | believeComplement
  /-- interrogativeComplement: interrogativeComplement -/
  | interrogativeComplement
  /-- factiveComplement: factiveComplement -/
  | factiveComplement
  /-- itCleft: itCleft -/
  | itCleft
  /-- restrictiveRelative: restrictiveRelative -/
  | restrictiveRelative
  /-- adverbialClause: adverbialClause -/
  | adverbialClause
  /-- whSubjectQuestion: whSubjectQuestion -/
  | whSubjectQuestion
  /-- objectPreposing: objectPreposing -/
  | objectPreposing
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `environment`. -/
def heading (e : Datum) : Option Heading :=
  e.parse? "environment" [("root", .root), ("believeComplement", .believeComplement),
    ("interrogativeComplement", .interrogativeComplement),
    ("factiveComplement", .factiveComplement), ("itCleft", .itCleft),
    ("restrictiveRelative", .restrictiveRelative), ("adverbialClause", .adverbialClause),
    ("whSubjectQuestion", .whSubjectQuestion), ("objectPreposing", .objectPreposing)]

/-- The constituent bearing the contrastive-topic accent. -/
inductive Constituent where
  /-- subject: subject -/
  | subject
  /-- vp: vp -/
  | vp
  /-- object: object -/
  | object
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `ctConstituent`. -/
def ctConstituent (e : Datum) : Option Constituent :=
  e.parse? "ctConstituent" [("subject", .subject), ("vp", .vp), ("object", .object)]

end Wilder2013.Examples
