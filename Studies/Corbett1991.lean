module

public import Linglib.Core.Order.Monotone.Extension
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Syntax.Agreement.Hierarchy
public import Linglib.Syntax.Agreement.ResolutionRule
public import Linglib.Syntax.Gender.Assignment
public import Linglib.Syntax.Gender.Basic
public import Linglib.Semantics.Plurality.Cardinality
public import Linglib.Syntax.Person.Participants
public import Linglib.Languages.Tamil.Gender
public import Linglib.Languages.Swahili.Nouns
public import Linglib.Languages.Afar.Gender
public import Linglib.Languages.Romanian.Gender
public import Linglib.Languages.Slavic.Russian.Gender
public import Linglib.Languages.Slavic.Russian.Agreement
public import Linglib.Languages.Hausa.Gender
public import Linglib.Languages.Latin.Gender
public import Linglib.Languages.Icelandic.Nouns
public import Linglib.Languages.German.Determiners
public import Linglib.Languages.Romance.French.Gender
public import Linglib.Languages.Slavic.Serbian.Gender
public import Linglib.Languages.Slavic.Slovenian.Gender
public import Linglib.Data.Examples.Gloss
public import Linglib.Data.Examples.Corbett1991
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Languages

/-!
# Corbett (1991): Gender

A language's genders are its agreement classes, assigned to nouns by ordered rules that read
meaning or form, never form alone. In Tamil the meaning of a noun determines its gender; in
Russian, Swahili, Afar and Hausa it does not, and some nouns whose gender follows their meaning
have the form that would give them that gender. An unattested system in which the two kinds of
rules never agree has a semantic core all the same. German diminutives put a formal rule before
the semantic one. Hybrid nouns take semantic agreement more readily rightwards along the Agreement
Hierarchy, and in coastal Bantu semantic agreement spreads leftwards along it stage by stage.
Coordinations resolve by ordered rules reading the conjuncts' person, meaning or gender. In French,
Icelandic, Slovene and Latin, nouns for people resolve to the gender the language assigns to nouns
for the people together, as long as the gender of each follows its meaning.
Serbo-Croat moves from syntactic to semantic resolution through a stage varying between the two,
conditioned by meaning, not declension.

## Implementation notes

* Assignment rules, agreement classes, the hierarchy and resolution rules are the substrate's.
  Rules read a language's language file nouns or genders where there is a language file; Lak,
  Slovene and
  Ojibwa have study-local genders.
* A hybrid records the availability of semantic agreement only where the book reports it;
  §8.3 divides the attributive position into the possessive and the rest (`FinePosition`).
* Number resolution counts the conjuncts, which no resolution rule can
  (`Slovene.numberResolve_ne_resolve`), so it is stated directly and matched to the substrate's
  `Number.resolve`.
* The rules of §9.6 for nouns for people read the set of the genders of a noun's referents, where
  those of chapters 2 and 3 read the one gender a noun restricts its referents to. Romanian and
  Polish, for which the book makes the same claim, are not treated.
* The judgments are read off the book's glosses: a coordination's target form and its
  conjuncts' genders from their category labels, its nouns by the language file nouns their glosses
  name, the agreements of stacked targets from their labels. Rows still name the hybrid, target
  and agreement of chapter 8, the Swahili concords of chapter 3, and the conjuncts of Czech,
  Archi, Luganda and Polish, whose rules read person or meaning that no language file yet gives.
* Russian's agreement classes are read off the targets of its language file, those of
  attributive agreement off the long adjective, a regular modifier, where §6.4.1 tabulates the
  determiner *ètot*, which it says marks the same distinctions.
* Not modelled: chapters 4, 5, 7 and 10, Russian acronyms and indeclinables, and the optional
  Polish resolution rules of (60) to (62).

## TODO

* The notions of a subgender and a dependent target gender (§6.4.1), which rest on a judgment
  of minimal difference, and consistent agreement patterns (§6.4.5).
* §9.8: resolution is never less semantic than assignment.
* §9.6.2: resolved forms are the semantically justified ones that mark number clearly, which
  excludes the Slovene neuter.
* §9.7: the rules of the younger Ojibwa speaker of (83) and (84), which read biological
  animacy.

## References

* [G. G. Corbett, *Gender* (1991)][corbett-1991]
* [G. G. Corbett, *The agreement hierarchy* (1979)][corbett-1979]
* [G. G. Corbett, *Hierarchies, Targets and Controllers* (1983)][corbett-1983]
* [A. A. Zaliznjak, *K voprosu o grammatičeskix kategorijax roda i oduševlennosti*
  (1964)][zaliznjak-1964]
* [J. H. Greenberg, *Some universals of grammar* (1963)][greenberg-1963]
* [C. F. Hockett, *A Course in Modern Linguistics* (1958)][hockett-1958]
* [B. Heine, *African noun class systems* (1982)][heine-1982]
* [T. Givón, *The resolution of gender conflicts in Bantu conjunction* (1970)][givon-1970]
* [R. M. W. Dixon, *The Dyirbal Language of North Queensland* (1972)][dixon-1972]
* [G. R. Tucker, W. E. Lambert, A. A. Rigault, *The French Speaker's Skill with Grammatical
  Gender* (1977)][tucker-lambert-rigault-1977]
-/

@[expose] public section

namespace Corbett1991

open Agreement Agreement.ResolutionRule
open Gender (AssignmentRule)
open Gender.AssignmentRule (assign semanticAssign formalAssign semanticCore overlap)

/-! ### Assignment systems -/

/-- A language's gender is strict semantic on the nouns `ns` when nouns of one meaning have one
gender. -/
abbrev StrictSemantic {N σ G : Type*} (ns : List N) (sem : N → σ) (gender : N → G) : Prop :=
  ∀ m ∈ ns, ∀ n ∈ ns, sem m = sem n → gender m = gender n

/-! ### Tamil: a strict semantic system (§2.1.1) -/

namespace Tamil

open _root_.Tamil.Gender

/-- The rules read rationality and the gender the noun restricts its referents to. -/
def sem (n : Tamil.Gender.Noun) : Bool × Option ReferentGender := (n.rational, n.referentGender)

/-- Table 2.1 makes male rationals masculine, female rationals feminine and the residue
neuter. -/
def assignmentRules : List (AssignmentRule (Bool × Option ReferentGender) Unit Value) :=
  [.semantic fun
    | (true, some .male) => some .masc
    | (true, some .female) => some .fem
    | _ => none,
  .formal fun _ ↦ some .neut]

/-- The meaning of a Tamil noun determines its gender. -/
theorem strictSemantic : StrictSemantic allNouns sem (·.gender) := by decide

theorem semanticCore_nonempty : (semanticCore assignmentRules sem).Nonempty := ⟨aaN, rfl⟩

theorem assign_eq_gender : ∀ n ∈ allNouns, assign assignmentRules (sem n) () = n.gender := by
  decide

end Tamil

/-! ### Russian: a morphological system (§3.1.1) -/

namespace Russian

open _root_.Russian.Gender

/-- The declensional types of Figure 3.1 are the four paradigms and the irregular third. -/
inductive Declension where
  | I
  | II
  | III
  | IV
  | irregularIII
  deriving DecidableEq, Repr, Fintype

/-- Corbett's typing of the language file's declension classes puts *znamja* and *put'* in the
irregular third declension. -/
def declension (n : Russian.Gender.Noun) : Declension :=
  if n = znamja ∨ n = put' then .irregularIII else
    match n.declClass with
    | .I => .I
    | .II => .II
    | .III => .III
    | .IV => .IV

/-- The gender the noun restricts its referents to. -/
def sem (n : Russian.Gender.Noun) : Option ReferentGender := n.referentGender

/-- The rules of §3.1.1 for declinable nouns make males masculine and females feminine, then
declension I masculine, declensions II and III feminine and the rest neuter. The rules for
acronyms and indeclinables (Figure 3.4) are not modelled. -/
def assignmentRules : List (AssignmentRule (Option ReferentGender) Declension Value) :=
  [.semantic (Option.map Value.ofReferentGender),
  .formal fun
    | .I => some .masc
    | .II | .III => some .fem
    | .IV | .irregularIII => some .neut]

theorem not_strictSemantic : ¬ StrictSemantic allNouns sem (·.gender) := by decide

/-- The declension of every noun of the semantic core but *djadja* 'uncle' gives it the gender its
meaning does. -/
theorem mem_overlap_iff : ∀ n ∈ allNouns, n ∈ semanticCore assignmentRules sem →
    (n ∈ overlap assignmentRules sem declension ↔ n ≠ djadja) := by
  decide

theorem assign_eq_gender :
    ∀ n ∈ allNouns, n ≠ put' → assign assignmentRules (sem n) (declension n) = n.gender := by
  decide

theorem djadja_precedence :
    formalAssign assignmentRules (declension djadja) = some .fem ∧
      assign assignmentRules (sem djadja) (declension djadja) = some .masc := by
  decide

-- §8.1
theorem vrac_by_declension :
    assign assignmentRules (sem vrač) (declension vrač) = some .masc := by
  decide

end Russian

/-! ### Swahili: morphological classes and animate concord (§3.1.2) -/

namespace Swahili

open _root_.Swahili

/-- The semantic rules read evaluative derivation and animacy. -/
def sem (n : Swahili.Noun) : Option Evaluative × Animacy := (n.evaluative, n.animacy)

/-- The augmentative rule sends augmentatives to 5/6. -/
def augmentative : Option Evaluative × Animacy → Option _root_.Swahili.Gender
  | (some .augmentative, _) => some .genderC
  | _ => none

/-- The diminutive rule sends diminutives to 7/8. -/
def diminutive : Option Evaluative × Animacy → Option _root_.Swahili.Gender
  | (some .diminutive, _) => some .genderD
  | _ => none

/-- The animacy rule sends animates to 1/2. -/
def animate : Option Evaluative × Animacy → Option _root_.Swahili.Gender
  | (_, a) => if .animate ≤ a then some .genderA else none

/-- The rules of §3.1.2 send augmentatives to 5/6, diminutives to 7/8 and remaining animates
to 1/2, then each morphological class to its own gender, over the language file's five genders (the
book's 11/10 and 15 are not among them). The book has no rule for morphological class 1/2, whose
nouns are all animate. -/
def assignmentRules : List (AssignmentRule (Option Evaluative × Animacy)
    _root_.Swahili.Gender _root_.Swahili.Gender) :=
  [.semantic augmentative, .semantic diminutive, .semantic animate, .formal some]

theorem not_strictSemantic : ¬ StrictSemantic allNouns sem (·.gender) := by decide

theorem overlap_nonempty : (overlap assignmentRules sem Noun.morphClass).Nonempty :=
  ⟨kitoto, by decide⟩

theorem assign_eq_gender :
    ∀ n ∈ allNouns, assign assignmentRules (sem n) n.morphClass = n.gender := by
  decide

theorem genderA_semantic :
    ∀ n ∈ allNouns, assign assignmentRules (sem n) n.morphClass = some .genderA →
      n ∈ semanticCore assignmentRules sem := by
  decide

-- p. 47: the semantic rules apply in their order
theorem animate_first_misassigns :
    let rules' : List (AssignmentRule _ _root_.Swahili.Gender _) :=
      [.semantic animate, .semantic augmentative, .semantic diminutive, .formal some]
    assign rules' (sem joka) joka.morphClass = some .genderA ∧ joka.gender = .genderC ∧
      assign rules' (sem kitoto) kitoto.morphClass = some .genderA ∧
        kitoto.gender = .genderD := by
  decide

end Swahili

/-! ### Afar and Hausa: phonological systems (§3.2.1, §3.2.2) -/

namespace Afar

open _root_.Afar.Gender

/-- The gender the noun restricts its referents to. -/
def sem (n : Afar.Gender.Noun) : Option ReferentGender := n.referentGender

/-- The referents' sex first; then a citation form ending in an accented vowel is feminine,
the rest masculine. -/
def assignmentRules : List (AssignmentRule (Option ReferentGender) Bool Value) :=
  [.semantic (Option.map Value.ofReferentGender),
  .formal fun acc ↦ if acc then some .fem else some .masc]

theorem not_strictSemantic : ¬ StrictSemantic allNouns sem (·.gender) := by decide

-- p. 63: the shape of a noun of the semantic core almost always shows its gender
theorem mem_overlap_iff : ∀ n ∈ allNouns, n ∈ semanticCore assignmentRules sem →
    (n ∈ overlap assignmentRules sem Noun.finalAccentedVowel ↔ n ∉ [abba, gabbixeera]) := by
  decide

theorem assign_eq_gender :
    ∀ n ∈ allNouns, n ≠ doonik →
      assign assignmentRules (sem n) n.finalAccentedVowel = n.gender := by
  decide

theorem abba_precedence :
    formalAssign assignmentRules abba.finalAccentedVowel = some .fem ∧
      assign assignmentRules (sem abba) abba.finalAccentedVowel = some .masc := by
  decide

end Afar

namespace Hausa

open _root_.Hausa

/-- The gender the noun restricts its referents to. -/
def sem (n : Hausa.Noun) : Option ReferentGender := n.referentGender

/-- The referents' sex first; then a noun in *-ā* is feminine, the rest masculine. -/
def assignmentRules : List (AssignmentRule (Option ReferentGender) Bool Gender.Value) :=
  [.semantic (Option.map Gender.Value.ofReferentGender),
  .formal fun aa ↦ if aa then some .feminine else some .masculine]

theorem not_strictSemantic : ¬ StrictSemantic allNouns sem (·.gender) := by decide

theorem mem_overlap_iff : ∀ n ∈ allNouns, n ∈ semanticCore assignmentRules sem →
    (n ∈ overlap assignmentRules sem (fun n ↦ decide n.EndsInAa) ↔ n ∉ [mace, uba]) := by
  decide

theorem assign_eq_gender :
    ∀ n ∈ allNouns, n ∉ [gida, kada] →
      assign assignmentRules (sem n) (decide n.EndsInAa) = n.gender := by
  decide

end Hausa

/-! ### Overlapping criteria (§3.3.2) -/

namespace ConflictingRules

/-- The genders of the imagined language. -/
inductive Value where
  | masculine
  | feminine
  deriving DecidableEq, Repr, Fintype

/-- Table 3.10: male humans are masculine and female humans feminine, and of the other nouns those
beginning with a vowel are masculine and those beginning with a consonant feminine. -/
def assignmentRules : List (AssignmentRule (Option ReferentGender) Bool Value) :=
  [.semantic (Option.map fun
    | .male => .masculine
    | .female => .feminine),
  .formal fun vowelInitial ↦ if vowelInitial then some .masculine else some .feminine]

/-- In the unattested system of Table 3.10, whose nouns for male humans all begin with a consonant
and whose nouns for female humans all begin with a vowel, the semantic and the formal rules do not
overlap, though the semantic core is all the nouns for humans. -/
theorem overlap_eq_empty {N : Type*} {sem : N → Option ReferentGender} {vowelInitial : N → Bool}
    (hm : ∀ n, sem n = some .male → vowelInitial n = false)
    (hf : ∀ n, sem n = some .female → vowelInitial n = true) :
    semanticCore assignmentRules sem = {n | (sem n).isSome} ∧
      overlap assignmentRules sem vowelInitial = ∅ := by
  constructor <;> ext n <;> rcases h : sem n with _ | _ | _ <;>
    simp [semanticCore, overlap, assignmentRules, semanticAssign, formalAssign, h, hm n, hf n]

end ConflictingRules

/-! ### German: a formal rule before the semantic rule (§3.1.3) -/

namespace German

open _root_.German.Gender

/-- The suffix rule precedes the rule for sex. -/
def assignmentRules : List (AssignmentRule (Option ReferentGender) (Option Suffix) Value) :=
  [.formal (Option.map Suffix.gender), .semantic (Option.map Value.ofReferentGender)]

/-- The language file's nouns in a suffix, each with its suffix. -/
def nouns : List (Suffix × GenderedNoun Value) :=
  [(.heit, krankheit), (.schaft, herrschaft), (.ung, bedeutung), (.lein, buechlein),
    (.chen, maedchen), (.lein, fraeulein), (.chen, buebchen)]

theorem assign_eq_gender :
    ∀ p ∈ nouns, assign assignmentRules p.2.referentGender (some p.1) = p.2.gender := by
  decide

/-- With the rule for sex first, as in Russian, the nouns given the wrong gender are the diminutives
that denote a male or a female, *Mädchen* 'girl' among them. -/
theorem assign_reverse_ne_iff :
    ∀ p ∈ nouns, assign assignmentRules.reverse p.2.referentGender (some p.1) ≠ p.2.gender ↔
      p.2 ∈ [maedchen, fraeulein, buebchen] := by
  decide

end German

/-! ### Controller and target genders (chapter 6)

The map between two numbers' target genders is parallel, convergent or crossed, and
[greenberg-1963]'s universal that the plural never distinguishes more genders than the singular
is stated over target genders, since in agreement classes the two numbers are not told apart. -/

namespace Romanian

open _root_.Romanian.Gender

-- Figure 6.1
theorem crossed :
    Gender.Crossed (Value.adjForm · .singular) (Value.adjForm · .plural) := by
  decide

theorem card_range_adjForm :
    Fintype.card (Set.range Value.adjForm) = 3 ∧
      Fintype.card (Set.range (Value.adjForm · .singular)) = 2 ∧
        Fintype.card (Set.range (Value.adjForm · .plural)) = 2 := by
  decide

/-- A row's noun, the number its copula shows, *e* 'is' or *sînt* 'are', and the ending of its
adjective *bun* 'good'. -/
def adjectiveRow? (row : Datum) :
    Option (_root_.Romanian.Gender.Noun × Number.SgPl × AdjForm) := do
  let n ← row.parse? "noun" (allNouns.map fun n ↦ (n.form, n))
  let v ← row.surfaceTokens.findSome? (List.lookup · [("e", .singular), ("sînt", .plural)])
  let f ← row.surfaceTokens.findSome? (List.lookup · [("bun", AdjForm.zero), ("bună", .ă),
    ("buni", .i), ("bune", .e)])
  pure (n, v, f)

-- (5), (10)
theorem rows : Datum.Checks adjectiveRow? (fun r ↦ .ofProp (r.1.gender.adjForm r.2.1 = r.2.2))
    Examples.all 6 := by
  decide +kernel

end Romanian

namespace Russian

open _root_.Russian.Agreement

-- p. 165: the attributive modifier distinguishes six agreement classes, each of the three
-- genders with an animate and an inanimate subgender
theorem card_agreementClasses_longAdjective :
    Nat.card (Quotient (Gender.agreementClasses (longAdjective.along .gender))) = 6 := by
  have h : Function.Injective (longAdjective.along .gender) := by decide
  rw [Nat.card_congr (Setoid.quotientKerEquivRange _), Nat.card_range_of_injective h,
    Nat.card_eq_fintype_card]
  rfl

-- p. 165: the subgenders differ only in the accusative, and of the plural unless masculine
theorem along_longAdjective_ne_iff (g : _root_.Russian.Gender.Value) (x : Agreement.Cell Value) :
    longAdjective.along .gender (g, .animate) x ≠
        longAdjective.along .gender (g, .inanimate) x ↔
      x .case = .acc ∧ (g = .masc ∨ x .number = .plural) :=
  (by decide : ∀ g n (c : Value .case), longEnding g .animate n c ≠ longEnding g .inanimate n c ↔
    c = .acc ∧ (g = .masc ∨ n = .plural)) g (x .number) (x .case)

-- p. 165: predicate agreement reflects the three genders and not the subgenders
theorem agreementClasses_shortAdjective :
    Gender.agreementClasses (shortAdjective.along .gender) = Setoid.ker Prod.fst := by
  ext g h
  simp only [Setoid.ker_def]
  refine ⟨fun e ↦ (by decide : Function.Injective (shortEnding · .singular))
    (congrFun e fun
      | .person => .third | .number => .singular | .gender => g
      | .case => .nom | .definiteness => ()),
    fun e ↦ funext fun x ↦ congrArg (shortEnding · (x .number)) e⟩

theorem agreementClasses_pastVerb :
    Gender.agreementClasses (pastVerb.along .gender) = Setoid.ker Prod.fst := by
  ext g h
  simp only [Setoid.ker_def]
  refine ⟨fun e ↦ injective_pastEnding
    (congrFun e fun
      | .person => .third | .number => .singular | .gender => g
      | .case => .nom | .definiteness => ()),
    fun e ↦ funext fun x ↦ congrArg (pastEnding · (x .number)) e⟩

end Russian

namespace German

open _root_.German.Determiners in
-- Figure 6.7
theorem convergent :
    Gender.Convergent (fun g ↦ definite (.sg g) .nom) fun _ ↦ definite .pl .nom := by
  decide

end German

namespace Lak

/-- The four genders of Lak and the three sets of verbal agreement markers of Figure 6.5. -/
inductive Value where
  | I
  | II
  | III
  | IV
  deriving DecidableEq, Repr, Fintype

/-- The three sets of forms are prefixal `Ø`/`b`/`d` and internal or suffixal `w`/`w`/`r`. -/
inductive Marker where
  | zeroW
  | bW
  | dR
  deriving DecidableEq, Repr, Fintype

/-- The singular marker of each gender. -/
def Value.sgMarker : Value → Marker
  | .I => .zeroW
  | .II => .dR
  | .III => .bW
  | .IV => .dR

/-- The plural marker of each gender. -/
def Value.plMarker : Value → Marker
  | .I | .II | .III => .bW
  | .IV => .dR

-- Figure 6.10
theorem crossed : Gender.Crossed Value.sgMarker Value.plMarker := by decide

theorem card_plMarker_le :
    Fintype.card (Set.range Value.plMarker) ≤ Fintype.card (Set.range Value.sgMarker) := by
  decide

end Lak

namespace Slovene

open _root_.Slovenian.Gender

/-- The endings of the past active participle, by which an agreeing predicate's forms for the
three genders (Table 9.3) are parallel between singular and plural and convergent with the
dual, where feminine and neuter share a form (Figure 6.11). -/
inductive Ending where
  | zero
  | a
  | o
  | i
  | e
  deriving DecidableEq, Repr, Fintype

/-- The singular ending of each gender. -/
def sgEnding : Value → Ending
  | .masculine => .zero
  | .feminine => .a
  | .neuter => .o

/-- The dual ending of each gender. -/
def duEnding : Value → Ending
  | .masculine => .a
  | .feminine | .neuter => .i

/-- The plural ending of each gender. -/
def plEnding : Value → Ending
  | .masculine => .i
  | .feminine => .e
  | .neuter => .a

theorem parallel_sg_pl : Gender.Parallel sgEnding plEnding := by decide

theorem convergent_sg_du : Gender.Convergent sgEnding duEnding := by decide

theorem convergent_pl_du : Gender.Convergent plEnding duEnding := by decide

end Slovene

namespace Tamil

open _root_.Tamil.Gender

-- Figure 6.8
theorem convergent : Gender.Convergent Value.sgConcord Value.plConcord := by decide

theorem card_plConcord_lt :
    Nat.card (Set.range Value.plConcord) < Nat.card (Set.range Value.sgConcord) :=
  convergent.card_range_lt

end Tamil

/-! ### Hybrid nouns and the Agreement Hierarchy (chapter 8)

The hybrids of Table 8.1 and the English boat nouns of §6.4.5, each as the availability of
semantic agreement at the positions for which the book has data. -/

/-- Table 8.1: the availability of semantic agreement at a position, in the five degrees the
table's notation distinguishes, from syntactic agreement alone, through each with a less frequent
variant of the other and both alike, to semantic agreement alone. -/
inductive Availability where
  | syntacticOnly
  | mostlySyntactic
  | both
  | mostlySemantic
  | semanticOnly
  deriving DecidableEq, Repr, Fintype

namespace Availability

/-- Availabilities are ordered by the likelihood of semantic agreement. -/
instance : LinearOrder Availability := LinearOrder.lift' Availability.ctorIdx (by decide)

instance : BoundedOrder Availability where
  bot := .syntacticOnly
  bot_le a := by cases a <;> decide
  top := .semanticOnly
  le_top a := by cases a <;> decide

/-- Which agreement an availability admits: each, unless only the other is found. -/
def Allows (a : Availability) : Kind → Prop
  | .syntactic => a ≠ .semanticOnly
  | .semantic => a ≠ .syntacticOnly

instance (a : Availability) : DecidablePred a.Allows
  | .syntactic => inferInstanceAs (Decidable (a ≠ .semanticOnly))
  | .semantic => inferInstanceAs (Decidable (a ≠ .syntacticOnly))

theorem monotone_allows_semantic : Monotone (Allows · .semantic) :=
  (by decide : ∀ a b : Availability, a ≤ b → a.Allows .semantic → b.Allows .semantic)

theorem antitone_allows_syntactic : Antitone (Allows · .syntactic) :=
  (by decide : ∀ a b : Availability, a ≤ b → b.Allows .syntactic → a.Allows .syntactic)

end Availability

/-- French titles such as *Sa Sainteté*: feminine throughout, a masculine personal pronoun
less often. -/
def frenchTitles : Position → Option Availability := fun
  | .attributive | .predicate | .relativePronoun => some .syntacticOnly
  | .personalPronoun => some .mostlySyntactic

/-- German *Mädchen* 'girl': neuter, the personal pronoun neuter or feminine; the predicate
shows no gender. -/
def madchen : Position → Option Availability := fun
  | .attributive | .relativePronoun => some .syntacticOnly
  | .personalPronoun => some .both
  | .predicate => none

/-- Spoken Polish *łajdaki* 'wretches': non-masculine personal except for a masculine personal
personal pronoun. -/
def lajdaki : Position → Option Availability := fun
  | .attributive | .predicate | .relativePronoun => some .syntacticOnly
  | .personalPronoun => some .semanticOnly

/-- Spanish titles: a feminine attributive, masculine elsewhere. -/
def spanishTitles : Position → Option Availability := fun
  | .attributive => some .syntacticOnly
  | .predicate | .relativePronoun | .personalPronoun => some .semanticOnly

/-- Konkani nouns denoting young females: a feminine attributive, neuter elsewhere; the relative
pronoun is not available. -/
def konkani : Position → Option Availability := fun
  | .attributive => some .syntacticOnly
  | .predicate | .personalPronoun => some .semanticOnly
  | .relativePronoun => none

/-- Russian *vrač* 'doctor' denoting a woman: the attributive masculine and less often feminine,
the predicate either, the pronouns feminine and less often masculine. -/
def vrac : Position → Option Availability := fun
  | .attributive => some .mostlySyntactic
  | .predicate => some .both
  | .relativePronoun | .personalPronoun => some .mostlySemantic

/-- Serbo-Croat plural *gazde* 'landlords': the attributive feminine and less often masculine,
the predicate either, the relative pronoun mostly and the personal pronoun only masculine. -/
def gazde : Position → Option Availability := fun
  | .attributive => some .mostlySyntactic
  | .predicate => some .both
  | .relativePronoun => some .mostlySemantic
  | .personalPronoun => some .semanticOnly

/-- English boat nouns (§6.4.5): the relative pronoun *which*, the personal pronoun *she* or
*it*. -/
def boat : Position → Option Availability := fun
  | .relativePronoun => some .syntacticOnly
  | .personalPronoun => some .both
  | _ => none

/-- The hybrids by the names the rows use. -/
def hybridNames : List (String × (Position → Option Availability)) :=
  [("frenchTitles", frenchTitles),
    ("mädchen", madchen),
    ("łajdaki", lajdaki),
    ("spanishTitles", spanishTitles),
    ("konkani", konkani),
    ("vrač", vrac),
    ("gazde", gazde),
    ("boat", boat)]

/-- Every hybrid of Table 8.1, and the English boat nouns, is monotone along the Agreement
Hierarchy where it is recorded. -/
theorem hybrids_monotoneOn : ∀ h ∈ hybridNames,
    MonotoneOn (fun i ↦ (h.2 i).getD .syntacticOnly) {i | (h.2 i).isSome} := by
  simp only [MonotoneOn, Set.mem_ofPred_eq]; decide

-- Each record is part of one with a value at every position along which the likelihood of
-- semantic agreement never decreases.
theorem hybrids_exists_monotone : ∀ h ∈ hybridNames, ∃ g : Position → Availability,
    Monotone g ∧ Set.EqOn (fun i ↦ (h.2 i).getD .syntacticOnly) g {i | (h.2 i).isSome} :=
  fun h hh ↦ (hybrids_monotoneOn h hh).exists_monotone_extension_of_finite (Set.toFinite _)

/-- At the corpus level, 16.9 per cent of 3,835 of Panov's respondents favour feminine
agreement with *vrač* for the attributive and 51.7 per cent of 3,806 for the predicate. -/
def vracFeminine : Position → Option ℚ
  | .attributive => some (169 / 1000)
  | .predicate => some (517 / 1000)
  | _ => none

theorem vracFeminine_monotoneOn :
    MonotoneOn (fun i ↦ (vracFeminine i).getD 0) {i | (vracFeminine i).isSome} := by
  simp only [MonotoneOn, Set.mem_ofPred_eq]; decide +kernel

/-! ### The spread of semantic agreement in Bantu (§8.3)

Bantu nouns denoting animates outside gender 1/2 lose their syntactic agreement in stages,
attested side by side in neighbouring languages, and the last stages treat the attributive
possessive apart from the other attributive modifiers, a finer division of the hierarchy. -/

/-- The positions of the hierarchy with the attributive divided into the possessive and the
other attributive modifiers, the possessive before them. -/
inductive FinePosition where
  | possessive
  | attributive
  | predicate
  | relativePronoun
  | personalPronoun
  deriving DecidableEq, Repr, Fintype

namespace FinePosition

instance : LinearOrder FinePosition := LinearOrder.lift' FinePosition.ctorIdx (by decide)

/-- The position of the hierarchy a fine position divides. -/
def toPosition : FinePosition → Position
  | .possessive | .attributive => .attributive
  | .predicate => .predicate
  | .relativePronoun => .relativePronoun
  | .personalPronoun => .personalPronoun

theorem toPosition_monotone : Monotone toPosition := by decide

end FinePosition

/-- The stages of the change, from its beginning in Chichewa, where only a personal pronoun far
from *kamwana* 'small child' may take gender 1/2, through Kimbundu, where semantic agreement is
possible except in attributive position, Chonyi, where it reaches the attributive, Kami, where
it is obligatory in the predicate, and urban Swahili, where it is obligatory except on an
attributive possessive, to Bondei, where it is obligatory everywhere. -/
inductive BantuStage where
  | chichewa
  | kimbundu
  | chonyi
  | kami
  | urbanSwahili
  | bondei
  deriving DecidableEq, Repr, Fintype

namespace BantuStage

instance : LinearOrder BantuStage := LinearOrder.lift' BantuStage.ctorIdx (by decide)

/-- The availability of semantic agreement at each stage, where the book reports it:
*kamwana* in Chichewa, (40) to (44); *kilumba* 'girl' in Kimbundu, (52) and (53); Kami
*ng'ombe* 'cows' and *mbudzi* 'goats', (54) and (55), the possessive reported with class 10
agreement only; Swahili *rafiki* 'friend', (47) to (49). -/
def hybrid : BantuStage → FinePosition → Option Availability
  | chichewa => fun
    | .possessive => none
    | .personalPronoun => some .mostlySyntactic
    | _ => some .syntacticOnly
  | kimbundu => fun
    | .attributive => some .syntacticOnly
    | .predicate => some .both
    | _ => none
  | chonyi => fun
    | .attributive | .predicate => some .both
    | _ => none
  | kami => fun
    | .possessive => some .syntacticOnly
    | .attributive => some .both
    | .predicate => some .semanticOnly
    | _ => none
  | urbanSwahili => fun
    | .possessive => some .both
    | _ => some .semanticOnly
  | bondei => fun _ ↦ some .semanticOnly

/-- Semantic agreement spreads leftwards along the Agreement Hierarchy: of two positions at two
stages, the later position at the later stage is never the less open to semantic agreement. -/
theorem monotoneOn_uncurry_hybrid :
    MonotoneOn (fun p ↦ (Function.uncurry hybrid p).getD .syntacticOnly)
      {p | (Function.uncurry hybrid p).isSome} := by
  simp only [MonotoneOn, Set.mem_ofPred_eq]; decide

theorem monotoneOn_hybrid (s : BantuStage) :
    MonotoneOn (fun i ↦ (s.hybrid i).getD .syntacticOnly) {i | (s.hybrid i).isSome} :=
  monotoneOn_uncurry_hybrid.comp
    ((monotone_const.prodMk monotone_id).monotoneOn _) fun _ h ↦ h

theorem monotoneOn_swap_hybrid (i : FinePosition) :
    MonotoneOn (fun s ↦ (hybrid s i).getD .syntacticOnly) {s | (hybrid s i).isSome} :=
  monotoneOn_uncurry_hybrid.comp
    ((monotone_id.prodMk monotone_const).monotoneOn _) fun _ h ↦ h

end BantuStage

/-! ### Reading the glosses

The rows are read off Corbett's glosses: a word's category labels name the gender, class or
number its form marks, and the lexical gloss of its first morph names the noun it is. -/

/-- What `table` reads off the first label of a gloss that it lists. -/
def readLabel {α : Type*} (table : List (List Char × α)) (g : GlossedWord) : Option α :=
  g.labels.findSome? (List.lookup · table)

/-- A gloss marks a non-singular number, `PL` or the book's `DUAL`. -/
def Nonsingular (g : GlossedWord) : Prop := "PL".toList ∈ g.labels ∨ "DUAL".toList ∈ g.labels

instance : DecidablePred Nonsingular := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The number a gloss marks, singular where it marks none. -/
def number (g : GlossedWord) : Number :=
  if "DUAL".toList ∈ g.labels then .dual
  else if "PL".toList ∈ g.labels then .plural else .singular

/-- The words of the lexical gloss of a word's first morph: *elder sister* in
`elder.sister-and`, *door the* in `door.FEM.the`. -/
def lexicalWords (g : GlossedWord) : List (List Char) :=
  ((Gloss.elements (g.glosses.headD [])).map Gloss.trim).filter
    fun e ↦ !decide (Gloss.IsLabel e)

/-- A gloss names the noun glossed `n` when its lexical words begin with those of `n`. -/
def Names (n : String) (g : GlossedWord) : Bool :=
  (Gloss.split [' '] n.toList).isPrefixOf (lexicalWords g)

/-- What `f` reads off each word of a row that glosses a noun of `lex`, with the word's gloss,
in order. -/
def glossed {N β : Type*} (gloss : N → String) (lex : List N) (f : N → GlossedWord → β)
    (row : Datum) : List β :=
  row.glossedWords.filterMap fun w ↦ (lex.find? fun n ↦ Names (gloss n) w).map (f · w)

/-! ### The judgments of chapter 8

A row with a `hybrid`, a `target` and an `agreement` feature is a use of a hybrid noun at a
position of the hierarchy, acceptable exactly when the hybrid's availability there admits
the agreement. A row with a `targets` feature shows two stacked or parallel targets of one
controller, whose agreements its glosses mark; by the constraints of §8.1.2 the further shows
semantic agreement when the two differ, so the agreement never decreases with distance from the
controller. -/

/-- The positions of the hierarchy by the names the rows use. -/
def positionNames : List (String × Position) :=
  [("attributive", .attributive), ("predicate", .predicate),
    ("relativePronoun", .relativePronoun), ("personalPronoun", .personalPronoun)]

/-- The fine positions by the names the rows use. -/
def finePositionNames : List (String × FinePosition) :=
  [("attributivePossessive", .possessive), ("attributive", .attributive),
    ("predicate", .predicate), ("relativePronoun", .relativePronoun),
    ("personalPronoun", .personalPronoun)]

/-- The stages by the hybrids whose names the rows use. -/
def stageNames : List (String × BantuStage) :=
  [("kamwana", .chichewa), ("kilumba", .kimbundu), ("ng'ombe", .kami), ("mbudzi", .kami),
    ("rafiki", .urbanSwahili)]

/-- The two agreements by the names the rows use. -/
def kindNames : List (String × Kind) := [("syntactic", .syntactic), ("semantic", .semantic)]

/-- A use of a hybrid of `hybrids` at a position of `positions`, with the agreement it shows. -/
def hybridUse? {ι : Type} (hybrids : List (String × (ι → Option Availability)))
    (positions : List (String × ι)) (row : Datum) :
    Option ((ι → Option Availability) × ι × Kind) := do
  let h ← row.parse? "hybrid" hybrids
  let t ← row.parse? "target" positions
  let k ← row.parse? "agreement" kindNames
  pure (h, t, k)

theorem hybrid_rows : Datum.Checks (hybridUse? hybridNames positionNames)
    (fun u ↦ .ofProp (∃ a ∈ u.1 u.2.1, a.Allows u.2.2)) Examples.all 30 := by
  decide +kernel

theorem stage_rows : Datum.Checks (hybridUse? (stageNames.map fun s ↦ (s.1, s.2.hybrid))
    finePositionNames) (fun u ↦ .ofProp (∃ a ∈ u.1 u.2.1, a.Allows u.2.2)) Examples.all 14 := by
  decide +kernel

-- Table 8.1, §8.3
theorem hybrid_rows_covered : ∀ row ∈ Examples.all, ∀ n ∈ row.feature? "hybrid",
    (n ∈ hybridNames.map Prod.fst ∨ n ∈ stageNames.map Prod.fst) ∧
      ∀ t ∈ row.feature? "target", t ∈ finePositionNames.map Prod.fst := by
  decide +kernel

/-- A controller whose agreement may be syntactic or semantic: its gloss, and the labels of its
syntactic and of its semantic agreements. -/
structure Controller where
  /-- The gloss of the noun. -/
  gloss : String
  /-- The labels of its syntactic agreements. -/
  syntactic : List (List Char)
  /-- The labels of its semantic agreements. -/
  semantic : List (List Char)

/-- The agreement a target's gloss shows with the controller. -/
def Controller.kind? (c : Controller) (g : GlossedWord) : Option Kind :=
  if g.labels.any c.semantic.contains then some .semantic
  else if g.labels.any c.syntactic.contains then some .syntactic else none

/-- The controllers of the stacked and parallel targets: Serbo-Croat *vođe* 'leaders' and
*Sarajlije* 'Sarajevans', declined like feminines but denoting men (§8.1.2), and Chichewa
*ngwazi* 'hero' and Swahili *rafiki* 'friend', of gender 9/10 in form and 1/2 in meaning (§8.1.2,
§8.3). -/
def controllers : List Controller :=
  [⟨"leaders", ["FEM".toList], ["MASC".toList]⟩, ⟨"Sarajevans", ["FEM".toList], ["MASC".toList]⟩,
    ⟨"hero", ["9".toList, "10".toList], ["1".toList, "2".toList]⟩,
    ⟨"friend", ["9".toList, "10".toList], ["1".toList, "2".toList]⟩]

/-- The agreements of a row's two stacked or parallel targets as their glosses mark them, the
one nearer the controller first. -/
def targetPair? (row : Datum) : Option (Kind × Kind) := do
  guard (row.feature? "targets").isSome
  let gs := row.glossedWords
  let (c, i) ← gs.zipIdx.findSome? fun (g, i) ↦
    (controllers.find? fun c ↦ Names c.gloss g).map (·, i)
  match gs.zipIdx.filterMap fun (g, j) ↦ (c.kind? g).map (if i ≤ j then j - i else i - j, ·) with
  | [a, b] => some (if a.1 ≤ b.1 then (a.2, b.2) else (b.2, a.2))
  | _ => none

theorem stacked_rows :
    Datum.Checks targetPair? (fun p ↦ .ofProp (p.1 ≤ p.2)) Examples.all 8 := by
  decide +kernel

/-! ### Resolution (chapter 9) -/

/-- The person resolution rules of §9.1.1, Czech's and claimed universal, give the first
person if a conjunct is first person, else the second if one is second, else the third. -/
def personRules : List (ResolutionRule Person Person) :=
  [.any (· = .first) .first, .any (· = .second) .second, otherwise .third]

theorem resolve_personRules_cons (c : Person) (cs : List Person) :
    resolve personRules (c :: cs) = (resolve personRules cs).map (c ⊔ ·) := by
  cases c <;> by_cases h1 : Person.first ∈ cs <;> by_cases h2 : Person.second ∈ cs <;>
    simp [personRules, h1, h2] <;> decide

-- p. 262: the first person takes precedence over the second, and the second over the third
theorem resolve_personRules (cs : List Person) :
    resolve personRules cs = some (cs.foldr (· ⊔ ·) ⊥) := by
  induction cs with
  | nil => decide
  | cons c cs ih => rw [resolve_personRules_cons, ih]; rfl

-- p. 263: the rules have a semantic basis, the person of the conjuncts' referents together
theorem resolve_personRules_eq_ofParticipants {cs : List Person}
    {ss : List (Finset SpeechAct.Role)} (h : List.Forall₂ (fun c s ↦ s ∈ c.participantSets) cs ss) :
    resolve personRules cs = some (Person.ofParticipants (ss.foldr (· ∪ ·) ∅)) := by
  rw [resolve_personRules]
  congr 1
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [List.foldr_cons, List.foldr_cons, Person.ofParticipants_union, ← ih,
      ← Person.mem_participantSets_iff_eq_ofParticipants.1 hs]

/-- By the number resolution rules of §9.1.2, two singular conjuncts alone take the dual where
the system has one, any other coordination with a non-plural conjunct takes the plural, and one
of plurals alone resolves nothing, so that gender resolution is not triggered. -/
def numberResolve (ns : Finset Number) (cs : List Number) : Option Number :=
  if .dual ∈ ns ∧ cs = [.singular, .singular] then some .dual
  else if ∀ c ∈ cs, c = .plural then none else some .plural

namespace Tamil

open _root_.Tamil.Gender

/-- Whether a gender is one of the rational genders. -/
def Rational : Value → Prop := (· ≠ .neut)

instance : DecidablePred Rational := fun v ↦ inferInstanceAs (Decidable (v ≠ .neut))

/-- By §9.3, all rationals take the rational form and all non-rationals the neuter, and a
mixture has no resolved form. -/
def rules : List (ResolutionRule Value PlConcord) :=
  [.all Rational .rational, .all (¬ Rational ·) .neuter]

-- (16)
theorem resolve_masc_fem : resolve rules [.masc, .fem] = some .rational := by decide

-- (18)
theorem resolve_masc_neut : resolve rules [.masc, .neut] = none := by decide

theorem resolve_factorsThrough :
    Function.FactorsThrough (resolve rules) (List.map (decide <| Rational ·)) :=
  ResolutionRule.resolve_factorsThrough fun r hr a b h ↦ by
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [pred, decide_eq_decide.mp h]

end Tamil

namespace Archi

/-- The plural target genders are I/II for rationals and III/IV for the rest
(Figure 6.12). -/
inductive PlForm where
  | I_II
  | III_IV
  deriving DecidableEq, Repr, Fintype

/-- By §9.3, a conjunct denoting a rational brings gender I/II and any other III/IV; the
descriptor is rationality, so *xalq'* 'people' resolves by what it denotes. -/
def rules : List (ResolutionRule Bool PlForm) := [.any (· = true) .I_II, otherwise .III_IV]

theorem resolve_rational_nonrational : resolve rules [true, false] = some .I_II := by decide

end Archi

namespace Luganda

/-- The resolved forms are the class 2 and class 8 markers. -/
inductive PlForm where
  | cl2
  | cl8
  deriving DecidableEq, Repr, Fintype

/-- By §9.3, all humans take class 2, no humans class 8, and a mixture class 8 if resolution
is forced at all. -/
def rules : List (ResolutionRule Bool PlForm) :=
  [.all (· = true) .cl2, .all (· = false) .cl8, otherwise .cl8]

end Luganda

namespace French

open _root_.French.Gender

/-- The type-A rules of §9.4 give the masculine if a conjunct is masculine and the feminine
otherwise. -/
def rulesA : List (ResolutionRule Value Value) :=
  [.any (· = .masculine) .masculine, otherwise .feminine]

/-- The type-B rules give the feminine if all conjuncts are feminine and the masculine
otherwise. -/
def rulesB : List (ResolutionRule Value Value) :=
  [.all (· = .feminine) .feminine, otherwise .masculine]

-- p. 280
theorem resolve_rulesA_eq_rulesB (cs : List Value) : resolve rulesA cs = resolve rulesB cs :=
  resolve_any_otherwise fun c ↦ by cases c <;> decide

end French

namespace Slovene

/-- The numbers of Slovene. -/
def numbers : Finset Number := {.singular, .dual, .plural}

theorem resolve_numbers :
    ∀ a b,
      Number.resolve numbers a b = if a = .singular ∧ b = .singular then .dual else .plural := by
  decide

-- p. 264
theorem numberResolve_eq_resolve (c d : Number) (cs : List Number)
    (h : ∃ x ∈ c :: d :: cs, x ≠ .plural) :
    numberResolve numbers (c :: d :: cs) = some ((d :: cs).foldl (Number.resolve numbers) c) := by
  have hpl : ∀ l : List Number, l.foldl (Number.resolve numbers) .plural = .plural := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x l ih => simpa using ih
  have hall : ¬ ∀ x ∈ c :: d :: cs, x = .plural := fun hp ↦ by
    obtain ⟨x, hx, hne⟩ := h; exact hne (hp x hx)
  by_cases hsg : c = .singular ∧ d = .singular ∧ cs = []
  · obtain ⟨rfl, rfl, rfl⟩ := hsg
    rfl
  · rw [numberResolve, ite_eq_right (by simp [numbers]; tauto), ite_eq_right hall, List.foldl_cons,
      resolve_numbers]
    rcases cs with _ | ⟨x, cs⟩
    · simp_all
    · split_ifs <;> simp [resolve_numbers, hpl]

theorem numberResolve_ne_resolve (rs : List (ResolutionRule Number Number)) :
    numberResolve numbers ≠ resolve rs := fun h ↦ by
  have := congrFun h [.singular, .singular]
  rw [resolve_congr rs (ds := [.singular, .singular, .singular]) (by simp), ← congrFun h] at this
  exact absurd this (by decide)

open _root_.Slovenian.Gender in
/-- By §9.4, all feminines take the feminine and anything else the masculine, a type-B system
in which the neuter never results from resolution. -/
def rules : List (ResolutionRule Value Value) :=
  [.all (· = .feminine) .feminine, otherwise .masculine]

open _root_.Slovenian.Gender in
-- (52)
theorem resolve_neuters :
    resolve rules [.neuter, .neuter, .neuter] = some .masculine ∧
      numberResolve numbers [.singular, .singular, .singular] = some .plural := by
  decide

open _root_.Slovenian.Gender in
theorem resolve_ne_neut (cs : List Value) : resolve rules cs ≠ some .neuter := fun h ↦ by
  simpa [rules] using mem_map_out_of_resolve_eq_some h

end Slovene

namespace Icelandic

/-- By §9.4, homogeneous masculines or feminines keep their gender and any mixture takes the
neuter, the semantically justified gender for beings of both sexes; the rules are syntactic,
reading the conjuncts' genders. -/
def rules : List (ResolutionRule _root_.Icelandic.Gender.Value _root_.Icelandic.Gender.Value) :=
  [.all (· = .masculine) .masculine, .all (· = .feminine) .feminine, otherwise .neuter]

end Icelandic

namespace Latin

open _root_.Latin.Gender

/-- §9.5 has two syntactic rules for homogeneous genders, a semantic rule for humans, and the
neuter otherwise. -/
def rules : List (ResolutionRule _root_.Latin.Gender.Noun Value) :=
  [.all (·.gender = .masc) .masc, .all (·.gender = .fem) .fem, .all (·.animacy = .human) .masc,
    otherwise .neut]

end Latin

namespace Polish

/-- The plural agreement forms. -/
inductive PlForm where
  | mascPers
  | nonMascPers
  deriving DecidableEq, Repr, Fintype

/-- The obligatory rules of §9.5 give the masculine personal if a conjunct is masculine
personal and the non-masculine personal otherwise. The optional rules of (60) to (62) are not
modelled. -/
def rules : List (ResolutionRule Bool PlForm) :=
  [.any (· = true) .mascPers, otherwise .nonMascPers]

end Polish

namespace Romanian

open _root_.Romanian.Gender

/-- Whether a noun denotes a male animate. -/
def MaleAnimate (n : Romanian.Gender.Noun) : Prop :=
  .animate ≤ n.animacy ∧ n.referentGender = some .male

instance : DecidablePred MaleAnimate := fun _ ↦ by unfold MaleAnimate; infer_instance

/-- Collapsed over the language file's nouns, §9.5 gives the masculine if a conjunct is a male
animate or all are masculine, and the feminine otherwise. -/
def rules : List (ResolutionRule Romanian.Gender.Noun Value) :=
  [.any MaleAnimate .masc, .all (·.gender = .masc) .masc, otherwise .fem]

-- (69)
theorem resolve_perete_scaun : resolve rules [perete, scaun] = some .fem := by decide

end Romanian

namespace SerboCroat

open _root_.Serbian.Gender

/-! #### From syntactic to semantic resolution (§9.7)

A conjunct is a language file noun, read for its gender by a syntactic rule and for the sex of its
referents by a semantic one. -/

/-- Stage 1, as still in Slovene: the feminine if all conjuncts are feminine, else the
masculine. -/
def stage1 : List (ResolutionRule (GenderedNoun Value) Value) :=
  [.all (·.gender = .feminine) .feminine, otherwise .masculine]

/-- Stage 3, hypothetical: the feminine if all conjuncts denote females, else the masculine. -/
def stage3 : List (ResolutionRule (GenderedNoun Value) Value) :=
  [.all (·.referentGender = some .female) .feminine, otherwise .masculine]

/-- Stage 2, present Serbo-Croat in the book's alternative formulation: the feminine if all
conjuncts denote females, optionally the feminine if all are feminine, else the masculine. The
two grammars apply the optional rule and pass it over. -/
def stage2 : List (List (ResolutionRule (GenderedNoun Value) Value)) :=
  [[.all (·.referentGender = some .female) .feminine, .all (·.gender = .feminine) .feminine,
      otherwise .masculine],
    [.all (·.referentGender = some .female) .feminine, otherwise .masculine]]

theorem stage1_factorsThrough :
    Function.FactorsThrough (resolve stage1) (List.map (·.gender)) :=
  ResolutionRule.resolve_factorsThrough fun r hr a b h ↦ by
    simp only [stage1, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [pred, otherwise, h]

theorem stage3_factorsThrough :
    Function.FactorsThrough (resolve stage3) (List.map (·.referentGender)) :=
  ResolutionRule.resolve_factorsThrough fun r hr a b h ↦ by
    simp only [stage3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [pred, otherwise, h]

/-- Where nouns denoting females are feminine, as the semantic assignment rule makes them, the
grammars of stage 2 are those of stages 1 and 3: the optional rule keeps the old syntactic
system, and dropping it leaves the semantic one. -/
theorem stage2_map_resolve {cs : List (GenderedNoun Value)}
    (h : ∀ c ∈ cs, c.referentGender = some .female → c.gender = .feminine) :
    stage2.map (resolve · cs) = [resolve stage1 cs, resolve stage3 cs] := by
  simp only [stage2, stage1, stage3, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact resolve_cons_cons_of_applies_imp (fun ha c hc ↦ h c hc (ha c hc)) rfl

-- p. 303: the option makes stage 2 a mixed system, reading the conjuncts' genders and meanings
theorem stage2_mixed :
    ¬ Function.FactorsThrough (fun cs ↦ stage2.map (resolve · cs)) (List.map (·.gender)) ∧
      ¬ Function.FactorsThrough (fun cs ↦ stage2.map (resolve · cs))
        (List.map (·.referentGender)) :=
  ⟨fun h ↦ absurd (h (a := [zena, zena]) (b := [stula, staka]) rfl) (by decide),
    fun h ↦ absurd (h (a := [stula, staka]) (b := [pesak, pesak]) rfl) (by decide)⟩

/-- The nouns of the -Ø declension among the examples (pp. 300–301). -/
def zeroDeclension : List (GenderedNoun Value) := [opreznost, suptilnost, lakomislenost]

/-- The book's first formulation of stage 2, with a morphological condition: the feminine if all
conjuncts are feminine, a rule that is optional when a conjunct is of the -Ø declension, else
the masculine. The two grammars apply the rule and pass it over where they may. -/
def morphological : List (List (ResolutionRule (GenderedNoun Value) Value)) :=
  [stage1, [.all (fun c ↦ c.gender = .feminine ∧ c ∉ zeroDeclension) .feminine,
    otherwise .masculine]]

/-- Two feminines in *-a* with a masculine predicate, (78), refute the morphological condition,
and the semantic condition allows them: the option rests on the conjuncts denoting
inanimates. -/
theorem not_morphological :
    (∀ g ∈ morphological, resolve g [stula, staka] ≠ some .masculine) ∧
      ∃ g ∈ stage2, resolve g [stula, staka] = some .masculine := by
  decide +kernel

-- p. 302: no masculine agreement with feminines denoting persons
theorem females_fem : ∀ g ∈ stage2, resolve g [zena, zena] = some .feminine := by decide

end SerboCroat

namespace Ojibwa

/-- The animate and the inanimate genders. -/
inductive Value where
  | animate
  | inanimate
  deriving DecidableEq, Repr, Fintype

/-- By §9.7, homogeneous conjuncts keep their gender, and animate and inanimate cannot be
conjoined. -/
def rules : List (ResolutionRule Value Value) :=
  [.all (· = .animate) .animate, .all (· = .inanimate) .inanimate]

theorem resolve_mixed : resolve rules [.animate, .inanimate] = none := by decide

end Ojibwa

/-! ### Resolution from assignment (§9.6)

The gender a language assigns to nouns for people of both sexes is the one that conjuncts of
different sexes resolve to. A semantic rule here reads the set of the genders of a noun's referents,
and a coordination denotes its conjuncts' referents together. -/

/-- The rules of a language whose nouns for people of both sexes are those for males make a noun
with a male referent `m` and any other noun for people `f`. -/
def maleFirst {G : Type*} (m f : G) : List (AssignmentRule (Finset ReferentGender) Unit G) :=
  [.semantic fun s ↦ if .male ∈ s then some m else none,
  .semantic fun s ↦ if .female ∈ s then some f else none]

/-- Resolution gives a coordination the gender assigned to its referents together, provided it does
so for conjuncts of at most three kinds, males, females and people of both sexes, and the gender of
each conjunct is the one assigned to its own referents. -/
theorem resolve_eq_assign_of_sublists {N G : Type*} {rs : List (ResolutionRule G G)}
    {R : List (AssignmentRule (Finset ReferentGender) Unit G)}
    (h : ∀ l ∈ [{.male}, {.female}, {.male, .female}].sublists, l ≠ [] →
      resolve rs (l.filterMap (assign R · ())) = assign R (l.foldr (· ∪ ·) ∅) ())
    (h₀ : assign R ∅ () = none) {cs : List N} (hcs : cs ≠ []) {den : N → Finset ReferentGender}
    {gender : N → G} (hc : ∀ c ∈ cs, assign R (den c) () = some (gender c)) :
    resolve rs (cs.map gender) = assign R ((cs.map den).foldr (· ∪ ·) ∅) () := by
  set L : List (Finset ReferentGender) := [{.male}, {.female}, {.male, .female}]
  have hL : ∀ s : Finset ReferentGender, s ≠ ∅ → s ∈ L := by decide
  have hmem (s) : s ∈ L.filter (· ∈ cs.map den) ↔ s ∈ cs.map den := by
    simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hs
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hs
    exact hL _ fun h0 ↦ by simpa [h0, h₀] using hc c hc'
  have hfold {l l' : List (Finset ReferentGender)} (hl : ∀ s, s ∈ l ↔ s ∈ l') :
      l.foldr (· ∪ ·) ∅ = l'.foldr (· ∪ ·) ∅ := by
    have key (l : List (Finset ReferentGender)) (g) :
        g ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, g ∈ s := by
      induction l <;> simp_all
    ext g
    simp only [key, hl]
  have hmap {l : List N} (hl : ∀ c ∈ l, assign R (den c) () = some (gender c)) :
      l.map gender = (l.map den).filterMap (assign R · ()) := by
    induction l <;> simp_all
  rw [hmap hc, hfold fun s ↦ (hmem s).symm, ← h _ (List.mem_sublists.2 List.filter_sublist)]
  · exact resolve_congr rs fun g ↦ by simp only [List.mem_filterMap, hmem]
  · obtain ⟨c, hc'⟩ := List.exists_mem_of_ne_nil cs hcs
    exact List.ne_nil_of_mem ((hmem _).2 (List.mem_map_of_mem hc'))

section

variable {N : Type*} {cs : List N} {den : N → Finset ReferentGender}

-- p. 292: *les Américains* 'the Americans' is masculine and denotes people of both sexes
/-- In French a coordination of nouns for people resolves to the gender assigned to the people
together. -/
theorem French.resolve_eq_assign {gender : N → _root_.French.Gender.Value} (hcs : cs ≠ [])
    (hc : ∀ c ∈ cs, assign (maleFirst .masculine .feminine) (den c) () = some (gender c)) :
    resolve French.rulesA (cs.map gender) =
      assign (maleFirst .masculine .feminine) ((cs.map den).foldr (· ∪ ·) ∅) () :=
  resolve_eq_assign_of_sublists (by decide) rfl hcs hc

/-- Icelandic nouns for people of both sexes are neuter, as *hjón* 'man and wife' is (p. 298). -/
def Icelandic.assignmentRules :
    List (AssignmentRule (Finset ReferentGender) Unit _root_.Icelandic.Gender.Value) :=
  .semantic (fun s ↦ if s = {.male, .female} then some .neuter else none) ::
    maleFirst .masculine .feminine

theorem Icelandic.assign_hjon : assign Icelandic.assignmentRules {.male, .female} () =
    some _root_.Icelandic.Nouns.hjon.gender := by
  decide

theorem Icelandic.resolve_eq_assign {gender : N → _root_.Icelandic.Gender.Value} (hcs : cs ≠ [])
    (hc : ∀ c ∈ cs, assign Icelandic.assignmentRules (den c) () = some (gender c)) :
    resolve Icelandic.rules (cs.map gender) =
      assign Icelandic.assignmentRules ((cs.map den).foldr (· ∪ ·) ∅) () :=
  resolve_eq_assign_of_sublists (by decide) rfl hcs hc

theorem Latin.assign_liberi : assign (maleFirst .masc .fem) {.male, .female} () =
    some _root_.Latin.Gender.liberi.gender := by
  decide

theorem Latin.resolve_eq_assign {cs : List _root_.Latin.Gender.Noun}
    {den : _root_.Latin.Gender.Noun → Finset ReferentGender} (hcs : cs ≠ [])
    (hh : ∀ c ∈ cs, c.animacy = .human)
    (hc : ∀ c ∈ cs, assign (maleFirst .masc .fem) (den c) () = some c.gender) :
    resolve Latin.rules cs =
      assign (maleFirst .masc .fem) ((cs.map den).foldr (· ∪ ·) ∅) () := by
  rw [← resolve_eq_assign_of_sublists (gender := (·.gender))
    (rs := [.all (· = .masc) .masc, .all (· = .fem) .fem, otherwise .masc])
    (by decide) rfl hcs hc]
  simp +contextual [Latin.rules, resolve_cons, hh]

theorem Slovene.resolve_eq_assign {gender : N → _root_.Slovenian.Gender.Value} (hcs : cs ≠ [])
    (hc : ∀ c ∈ cs, assign (maleFirst .masculine .feminine) (den c) () = some (gender c)) :
    resolve Slovene.rules (cs.map gender) =
      assign (maleFirst .masculine .feminine) ((cs.map den).foldr (· ∪ ·) ∅) () :=
  resolve_eq_assign_of_sublists (by decide) rfl hcs hc

end

open _root_.Slovenian.Gender in
/-- The Slovene rules read the genders of the conjuncts and not their meanings, so with a noun whose
gender does not follow its meaning, the neuter *dekletce* 'little girl', two females resolve to the
masculine though a noun for females is feminine. -/
theorem Slovene.resolve_marina_dekletce :
    resolve Slovene.rules ([marina, dekletce].map (·.gender)) = some .masculine ∧
      assign (maleFirst Value.masculine .feminine) {.female} () = some .feminine := by
  decide

/-- Semantic resolution, the hypothetical last stage of Serbo-Croat, gives a coordination the gender
assigned to its referents together whatever the genders of the conjuncts. -/
theorem SerboCroat.resolve_stage3_eq_assign
    {cs : List (GenderedNoun _root_.Serbian.Gender.Value)} (hcs : cs ≠ [])
    (hc : ∀ c ∈ cs, c.referentGender.isSome) :
    resolve SerboCroat.stage3 cs = assign (maleFirst .masculine .feminine)
      ((cs.map (·.referentGender.toFinset)).foldr (· ∪ ·) ∅) () := by
  rw [← resolve_eq_assign_of_sublists
    (gender := fun c ↦ if c.referentGender = some .female then .feminine else .masculine)
    (rs := [.all (· = .feminine) .feminine, otherwise .masculine]) (by decide) rfl hcs
    fun c h ↦ ?_]
  · simp [SerboCroat.stage3, resolve_cons]
  · obtain ⟨_ | _, hg⟩ := Option.isSome_iff_exists.1 (hc c h) <;> rw [hg] <;> decide

/-! ### The judgments of chapter 9

A coordination is read off its glosses: its target is the last word whose gloss marks a
non-singular number with a form the language's rules select, as `new-MASC.PL` on French *neuf-s*
in (43), and its conjuncts are the words whose glosses name the language's language file nouns, or
whose labels mark the gender the rules read, as `book.MASC`. Where the rules read a conjunct's
person or meaning and no language file gives the nouns, a `conjunct` feature names it. A
coordination
is acceptable exactly when the language's rules select the target's form. -/

/-- The form a coordination's target shows: what `form` reads off the gloss of the last word
whose form it reads. -/
def target? {G : Type*} (form : GlossedWord → Option G) (row : Datum) : Option G :=
  row.glossedWords.reverse.findSome? form

/-- The form of `table` a target's gloss marks along with a non-singular number. -/
def pluralForm {G : Type*} (table : List (List Char × G)) (g : GlossedWord) : Option G :=
  if Nonsingular g then readLabel table g else none

/-- The conjuncts the labels of a row's glosses mark: the words whose gloss labels a value of
`table` and no non-singular number. -/
def labelled {α : Type*} (table : List (List Char × α)) (row : Datum) : List α :=
  row.glossedWords.filterMap fun w ↦ if Nonsingular w then none else readLabel table w

/-- A coordination of `lang`: at least two conjuncts as `conjuncts` reads them, and the form
its target shows. -/
def coordination? {α G : Type*} (lang : Glottocode) (conjuncts : Datum → List α)
    (form : GlossedWord → Option G) (row : Datum) : Option (List α × G) :=
  if row.language = lang ∧ 2 ≤ (conjuncts row).length then
    (target? form row).map (conjuncts row, ·)
  else none

/-- The genders by the labels the book glosses them with. -/
def genderLabels {G : Type*} (masc fem neut : G) : List (List Char × G) :=
  [("MASC".toList, masc), ("FEM".toList, fem), ("NEUT".toList, neut)]

theorem czech_rows : Datum.Checks
    (coordination? .czech
      (fun r ↦
        (r.parseAll? "conjunct" [("1", Person.first), ("2", .second), ("3", .third)]).getD [])
      (pluralForm [("1ST".toList, Person.first), ("2ND".toList, .second)]))
    (fun p ↦ .ofProp (resolve personRules p.1 = some p.2)) Examples.all 3 := by
  decide +kernel

open _root_.Tamil.Gender in
theorem tamil_rows : Datum.Checks
    (coordination? .tamil (glossed (·.gloss) allNouns fun n _ ↦ n)
      (pluralForm [("RATIONAL".toList, PlConcord.rational), ("NEUT".toList, .neuter)]))
    (fun p ↦ .ofProp (resolve Tamil.rules (p.1.map (·.gender)) = some p.2)) Examples.all 5 := by
  decide +kernel

theorem archi_rows : Datum.Checks
    (coordination? .archi
      (fun r ↦ (r.parseAll? "conjunct" [("rational", true), ("nonrational", false)]).getD [])
      (pluralForm [("I/II".toList, Archi.PlForm.I_II), ("III/IV".toList, .III_IV)]))
    (fun p ↦ .ofProp (resolve Archi.rules p.1 = some p.2)) Examples.all 7 := by
  decide +kernel

-- the class 2 and class 8 prefixes are plural, so a Luganda target is read off its class alone
theorem luganda_rows : Datum.Checks
    (coordination? .ganda
      (fun r ↦ (r.parseAll? "conjunct" [("human", true), ("nonhuman", false)]).getD [])
      (readLabel [("2".toList, Luganda.PlForm.cl2), ("8".toList, .cl8)]))
    (fun p ↦ .ofProp (resolve Luganda.rules p.1 = some p.2)) Examples.all 4 := by
  decide +kernel

open _root_.French.Gender in
theorem french_rows : Datum.Checks
    (coordination? .french (labelled [("MASC".toList, Value.masculine), ("FEM".toList, .feminine)])
      (pluralForm [("MASC".toList, Value.masculine), ("FEM".toList, .feminine)]))
    (fun p ↦ .ofProp (resolve French.rulesA p.1 = some p.2)) Examples.all 4 := by
  decide +kernel

open _root_.Slovenian.Gender in
theorem slovene_rows : Datum.Checks
    (coordination? .slovenian (glossed (·.gloss) allNouns fun n _ ↦ n.gender)
      (pluralForm (genderLabels .masculine .feminine .neuter)))
    (fun p ↦ .ofProp (resolve Slovene.rules p.1 = some p.2)) Examples.all 7 := by
  decide +kernel

open _root_.Slovenian.Gender in
theorem slovene_number_rows : Datum.Checks
    (coordination? .slovenian (glossed (·.gloss) allNouns fun _ g ↦ number g)
      fun g ↦ if Nonsingular g then some (number g) else none)
    (fun p ↦ .ofProp (numberResolve Slovene.numbers p.1 = some p.2)) Examples.all 10 := by
  decide +kernel

open _root_.Icelandic.Gender in
theorem icelandic_rows : Datum.Checks
    (coordination? .icelandic (labelled (genderLabels .masculine .feminine .neuter))
      (pluralForm (genderLabels .masculine .feminine .neuter)))
    (fun p ↦ .ofProp (resolve Icelandic.rules p.1 = some p.2)) Examples.all 2 := by
  decide +kernel

theorem polish_rows : Datum.Checks
    (coordination? .polish
      (fun r ↦ (r.parseAll? "conjunct" [("mascPers", true), ("fem", false)]).getD [])
      (pluralForm [("MASC_PERS".toList, Polish.PlForm.mascPers),
        ("NON_MASC_PERS".toList, .nonMascPers)]))
    (fun p ↦ .ofProp (resolve Polish.rules p.1 = some p.2)) Examples.all 2 := by
  decide +kernel

open _root_.Latin.Gender in
theorem latin_rows : Datum.Checks
    (coordination? .latin (glossed (·.gloss) allNouns fun n _ ↦ n)
      (pluralForm (genderLabels .masc .fem .neut)))
    (fun p ↦ .ofProp (resolve Latin.rules p.1 = some p.2)) Examples.all 2 := by
  decide +kernel

open _root_.Romanian.Gender in
theorem romanian_resolution_rows : Datum.Checks
    (coordination? .romanian (glossed (·.gloss) allNouns fun n _ ↦ n)
      (pluralForm (genderLabels .masc .fem .neut)))
    (fun p ↦ .ofProp (resolve Romanian.rules p.1 = some p.2)) Examples.all 9 := by
  decide +kernel

open _root_.Serbian.Gender in
theorem serboCroat_rows : Datum.Checks
    (coordination? .serbianCroatianBosnian (glossed (·.gloss) allNouns fun n _ ↦ n)
      (pluralForm (genderLabels .masculine .feminine .neuter)))
    (fun p ↦ .ofProp (∃ g ∈ SerboCroat.stage2, resolve g p.1 = some p.2)) Examples.all 5 := by
  decide +kernel

-- Delisle's informant; the younger speaker of (83) and (84) has the rules of p. 305
theorem ojibwa_rows : Datum.Checks
    (fun r ↦ if r.feature? "speaker" = some "younger" then none else coordination? .ojibwa
      (labelled [("ANIM".toList, Ojibwa.Value.animate), ("INAN".toList, .inanimate)])
      (pluralForm [("ANIM".toList, Ojibwa.Value.animate), ("INAN".toList, .inanimate)]) r)
    (fun p ↦ .ofProp (resolve Ojibwa.rules p.1 = some p.2)) Examples.all 4 := by
  decide +kernel

/-! ### The judgments of chapter 3

A Swahili row with a `noun` and a `concord` feature is acceptable exactly when the concord
is the gender the assignment rules give the noun. -/

open _root_.Swahili in
theorem swahili_rows : Datum.Checks
    (fun row ↦ do
      let n ← row.parse? "noun" (allNouns.map fun n ↦ (n.form, n))
      let g ← row.parse? "concord" [("1/2", Gender.genderA), ("3/4", .genderB), ("7/8", .genderD)]
      pure (n, g))
    (fun p ↦ .ofProp (assign Swahili.assignmentRules (Swahili.sem p.1) p.1.morphClass = p.2))
    Examples.all 6 := by
  decide +kernel

end Corbett1991
