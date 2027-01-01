module

public import Linglib.Morphology.Exponence.SubsetRule
public import Linglib.Data.Wordlist.HeinMurphy2025
public import Linglib.Phonology.RuleInteraction
public import Linglib.Syntax.Number.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Grade

/-!
# Hein and Murphy (2025): Directional syncretism without directional rules

In a *directional syncretism* one cell of a paradigm takes the exponent of another. The Latin
neuter *bellum* has the accusative ending *-um* in the nominative, where the masculine *servus* has
*-us*, and the neuter *vulgus* has the nominative *-us* in the accusative. A syncretism that runs in
both directions between two cells is *divergent*. Distributed Morphology derives syncretism by
*impoverishment*, the deletion of features before exponents are inserted, and deletion can only
bring in an exponent that was compatible with the cell to begin with. If both endings are
compatible with both cases, nothing decides between them in *servus*, and divergent syncretism was
held to show that morphology needs directional rules.

The paper answers with a proposal of Noyer's. Markedness is read off a hierarchy of cells. When
impoverishment deletes a value that is marked in its context, a redundancy rule inserts the
opposite value; a deleted unmarked value is not replaced. Deleting [−superior] in the accusative of
*vulgus* gives the nominative, and deleting [+superior] in the nominative of *bellum* gives a bundle
that is neither case, where only the underspecified *-um* fits. A divergent syncretism is thus one
change of a feature and one retreat to a more general exponent.

We prove that deletion alone derives no divergent syncretism over a class that undergoes no
impoverishment, whatever the items and however they compete. We also prove the paper's Unmarkedness
Hypothesis in its second version, on which syncretism lowers the markedness of the context of
insertion and not of the exponent. The analyses of Latin, Bonan, Nimboran, and Kashmiri are then
checked against the paradigms. In Kashmiri the rule makes two cells of a conjugation identical, so
that every vocabulary gives them one exponent, and the paradigm follows on the opposite ranking of
the two tenses, with the series C as the elsewhere form. The paradigm that the paper constructs as a
potential counterexample is derived with items that mention no class.

## Implementation notes

* Redundancy rules are not listed. Which value is inserted is computed from the hierarchy, as the
  paper says it can be read off.
* Items are rules of the Subset Principle over the bundle of one terminal, since no analysis here
  has an item conditioned by another terminal.
* The paper leaves the measure of markedness informal. We count the features of a bundle first,
  which puts the underdetermined bundle lowest, and then compare the cells of the hierarchy.
* The Nimboran verb stem is selected by the number of the subject before the rule that gives plural
  subjects the dual suffix, and the suffix after it. Read after that rule, the items would give the
  stem of the dual to the plural of the second person and of the first person inclusive.
* The analysis of Bonan assumes, as the paper does conditionally, that the dative is more marked
  than the accusative.

## TODO

The paper's analyses of Polish, Macedonian, and Romanian are not formalized. The one of Macedonian
has items conditioned by a neighbouring terminal.

## References

* [hein-murphy-2025]
* [noyer-1998]
* [harley-2008]
* [baerman-2004]
-/

@[expose] public section

namespace HeinMurphy2025

open Morphology

/-! ### Impoverishment with redundancy rules -/

section Impoverishment

variable {Φ : Type*}

/-- A feature bundle is a finite set of valued features, `(f, true)` standing for [+f] and
`(f, false)` for [−f]. -/
abbrev Bundle (Φ : Type*) := Finset (Φ × Bool)

/-- The opposite value of a feature. -/
def opp (v : Φ × Bool) : Φ × Bool := (v.1, !v.2)

@[simp] theorem opp_opp (v : Φ × Bool) : opp (opp v) = v := by simp [opp]

@[simp] theorem opp_ne (v : Φ × Bool) : opp v ≠ v := by simp [opp, Prod.ext_iff]

theorem eq_or_eq_opp {v w : Φ × Bool} (h : w.1 = v.1) : w = v ∨ w = opp v := by
  obtain ⟨f, s⟩ := v
  obtain ⟨g, t⟩ := w
  cases s <;> cases t <;> simp_all [opp]

variable [DecidableEq Φ]

/-- `flipAt v b` is the bundle `b` with the valued feature `v` replaced by its opposite. -/
def flipAt (v : Φ × Bool) (b : Bundle Φ) : Bundle Φ := insert (opp v) (b.erase v)

/-- A bundle is consistent when it has at most one value of each feature. -/
def IsConsistent (b : Bundle Φ) : Prop := ∀ v ∈ b, opp v ∉ b

/-- A markedness hierarchy lists the feature specifications of the cells of a paradigm, the most
marked first. -/
abbrev Hierarchy (Φ : Type*) := List (Bundle Φ)

/-- A value `v` is contextually marked in `b` when the hierarchy ranks a cell that `b` contains
above the cell that differs from it in having the opposite of `v`. -/
def IsMarked (H : Hierarchy Φ) (b : Bundle Φ) (v : Φ × Bool) : Prop :=
  ∃ y ∈ H, y ⊆ b ∧ v ∈ y ∧ flipAt v y ∈ H ∧ H.idxOf y < H.idxOf (flipAt v y)

instance (H : Hierarchy Φ) (b : Bundle Φ) : DecidablePred (IsMarked H b) := fun _ ↦
  inferInstanceAs (Decidable (∃ y ∈ H, _))

/-- An impoverishment rule deletes the features of its target in bundles that contain its
context. -/
structure Impoverishment (Φ : Type*) where
  /-- The features deleted. -/
  target : Bundle Φ
  /-- The features whose presence the rule requires. -/
  context : Bundle Φ

/-- Impoverishment deletes the target, and a redundancy rule then inserts the opposite of each
deleted value that was contextually marked. A deleted unmarked value is not replaced. -/
def Impoverishment.apply (H : Hierarchy Φ) (r : Impoverishment Φ) (b : Bundle Φ) : Bundle Φ :=
  if r.context ⊆ b then b \ r.target ∪ {v ∈ r.target ∩ b | IsMarked H b v}.image opp else b

/-- The bundle that a list of impoverishment rules, applied in order, derives. -/
def derive (H : Hierarchy Φ) (rs : List (Impoverishment Φ)) (b : Bundle Φ) : Bundle Φ :=
  rs.foldl (fun b r ↦ r.apply H b) b

/-- The markedness of a bundle counts its features, and among bundles with as many features
compares the cells of the hierarchy that they contain. -/
def markedness (H : Hierarchy Φ) (b : Bundle Φ) : ℕ ×ₗ ℕ :=
  toLex (b.card, ∑ y ∈ H.toFinset with y ⊆ b, (H.length - H.idxOf y))

variable {H : Hierarchy Φ} {r : Impoverishment Φ} {b y z : Bundle Φ} {v w : Φ × Bool}

theorem mem_flipAt : w ∈ flipAt v b ↔ w = opp v ∨ w ≠ v ∧ w ∈ b := by simp [flipAt]

theorem IsConsistent.eq_of_subset (hb : IsConsistent b) (hy : y ⊆ b) (hz : z ⊆ b)
    (h : y.image Prod.fst = z.image Prod.fst) : y = z := by
  have key {y z : Bundle Φ} (hy : y ⊆ b) (hz : z ⊆ b)
      (h : y.image Prod.fst = z.image Prod.fst) : y ⊆ z := fun w hw ↦ by
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem Prod.fst hw)
    rcases eq_or_eq_opp huw with rfl | rfl
    · exact hu
    · exact absurd (hz hu) (hb _ (hy hw))
  exact (key hy hz h).antisymm (key hz hy h.symm)

theorem IsConsistent.flipAt (hb : IsConsistent b) : IsConsistent (flipAt v b) := by
  intro w hw hw'
  rw [mem_flipAt] at hw hw'
  rcases hw with rfl | ⟨hwv, hw⟩
  · rw [opp_opp] at hw'
    exact hw'.elim (fun h ↦ opp_ne v h.symm) fun h ↦ h.1 rfl
  · rcases hw' with h | ⟨-, h⟩
    · exact hwv (by simpa using congrArg opp h)
    · exact hb w hw h

theorem apply_eq_erase (hc : r.context ⊆ b) (ht : r.target ∩ b = {v}) (hv : ¬ IsMarked H b v) :
    r.apply H b = b.erase v := by
  rw [Impoverishment.apply, ite_eq_left hc, ht, ← Finset.sdiff_inter_self_right, ht]
  simp [Finset.filter_singleton, hv, Finset.sdiff_singleton_eq_erase]

/-- Deleting a contextually marked value changes it into the unmarked one. -/
theorem apply_eq_flipAt (hc : r.context ⊆ b) (ht : r.target ∩ b = {v}) (hv : IsMarked H b v) :
    r.apply H b = flipAt v b := by
  rw [Impoverishment.apply, ite_eq_left hc, ht, ← Finset.sdiff_inter_self_right, ht]
  simp [Finset.filter_singleton, hv, Finset.sdiff_singleton_eq_erase, flipAt]

theorem markedness_apply_lt (hH : ∀ y ∈ H, ∀ z ∈ H, y.image Prod.fst = z.image Prod.fst)
    (hb : IsConsistent b) (hc : r.context ⊆ b) (ht : r.target ∩ b = {v}) :
    markedness H (r.apply H b) < markedness H b := by
  have hvb : v ∈ b := (Finset.mem_inter.1 (ht ▸ Finset.mem_singleton_self v)).2
  by_cases hv : IsMarked H b v
  · rw [apply_eq_flipAt hc ht hv]
    obtain ⟨y, hy, hyb, hvy, hz, hlt⟩ := hv
    have single {b y : Bundle Φ} (hb : IsConsistent b) (hy : y ∈ H) (hyb : y ⊆ b) :
        {z ∈ H.toFinset | z ⊆ b} = {y} := by
      ext z
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ hb.eq_of_subset h.2 hyb (hH z h.1 y hy), fun h ↦ h ▸ ⟨hy, hyb⟩⟩
    have hzb : flipAt v y ⊆ flipAt v b :=
      Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hyb)
    refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨?_, ?_⟩)
    · rw [flipAt, Finset.card_insert_of_notMem fun h ↦ hb v hvb (Finset.mem_of_mem_erase h),
        Finset.card_erase_add_one hvb]
    · simp only [single hb hy hyb, single hb.flipAt hz hzb, Finset.sum_singleton]
      have := List.idxOf_lt_length_of_mem hz
      omega
  · rw [apply_eq_erase hc ht hv]
    exact Prod.Lex.toLex_lt_toLex.2 (.inl (Finset.card_erase_lt_of_mem hvb))

theorem isConsistent_apply_and_markedness_apply_lt
    (hH : ∀ y ∈ H, ∀ z ∈ H, y.image Prod.fst = z.image Prod.fst)
    (hr : ∀ v ∈ r.target, ∀ w ∈ r.target, v.1 = w.1) (hb : IsConsistent b) (h : r.apply H b ≠ b) :
    IsConsistent (r.apply H b) ∧ markedness H (r.apply H b) < markedness H b := by
  have hc : r.context ⊆ b := by_contra fun hc ↦ h (ite_eq_right hc)
  obtain ⟨v, hv⟩ : (r.target ∩ b).Nonempty := by
    refine Finset.ne_empty_iff_nonempty.1 fun h0 ↦ h ?_
    simpa [Impoverishment.apply, hc, h0] using (Finset.disjoint_iff_inter_eq_empty.2 h0).symm
  have ht : r.target ∩ b = {v} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw ↦ ?_⟩
    rw [Finset.mem_inter] at hv hw
    exact (eq_or_eq_opp (hr w hw.1 v hv.1)).resolve_right fun h ↦ hb v hv.2 (h ▸ hw.2)
  refine ⟨?_, markedness_apply_lt hH hb hc ht⟩
  by_cases hm : IsMarked H b v
  · exact apply_eq_flipAt hc ht hm ▸ hb.flipAt
  · exact apply_eq_erase hc ht hm ▸ fun w hw hw' ↦
      hb w (Finset.mem_of_mem_erase hw) (Finset.mem_of_mem_erase hw')

theorem markedness_derive_lt (hH : ∀ y ∈ H, ∀ z ∈ H, y.image Prod.fst = z.image Prod.fst)
    {rs : List (Impoverishment Φ)} (hr : ∀ r ∈ rs, ∀ v ∈ r.target, ∀ w ∈ r.target, v.1 = w.1)
    (hb : IsConsistent b) (h : derive H rs b ≠ b) :
    markedness H (derive H rs b) < markedness H b := by
  induction rs generalizing b with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    have hrs := fun r' hr' ↦ hr r' (List.mem_cons_of_mem _ hr')
    change derive H rs (r.apply H b) ≠ b at h
    change markedness H (derive H rs (r.apply H b)) < _
    by_cases h₁ : r.apply H b = b
    · rw [h₁] at h ⊢
      exact ih hrs hb h
    · obtain ⟨hb', hlt⟩ :=
        isConsistent_apply_and_markedness_apply_lt hH (hr r List.mem_cons_self) hb h₁
      by_cases h₂ : derive H rs (r.apply H b) = r.apply H b
      · rwa [h₂]
      · exact (ih hrs hb' h₂).trans hlt

theorem derive_nil_subset (rs : List (Impoverishment Φ)) (b : Bundle Φ) : derive [] rs b ⊆ b := by
  induction rs generalizing b with
  | nil => exact Finset.Subset.rfl
  | cons r rs ih =>
    refine (ih _).trans ?_
    simp only [Impoverishment.apply]
    split_ifs <;> simp [IsMarked, Finset.sdiff_subset]

/-! ### Divergent bidirectional syncretism -/

variable {E α : Type*} [LinearOrder α] {V : RuleSet (SubsetRule (Bundle Φ) E)}
  {f : SubsetRule (Bundle Φ) E → α} {i j : SubsetRule (Bundle Φ) E}

/-- **The Unmarkedness Hypothesis**, (80). Where rules that each target one feature change the
exponent of a bundle, they have lowered its markedness. The cells of the hierarchy are specified for
the same features. -/
theorem markedness_derive_lt_of_realize_ne
    (hH : ∀ y ∈ H, ∀ z ∈ H, y.image Prod.fst = z.image Prod.fst)
    {rs : List (Impoverishment Φ)} (hr : ∀ r ∈ rs, ∀ v ∈ r.target, ∀ w ∈ r.target, v.1 = w.1)
    (hb : IsConsistent b) (h : V.realize f (derive H rs b) ≠ V.realize f b) :
    markedness H (derive H rs b) < markedness H b :=
  markedness_derive_lt hH hr hb fun h' ↦ h (congrArg _ h')

/-- **Deletion alone derives no divergent syncretism.** Let a class `c₂` that undergoes no
impoverishment have the item `i` in the cell `x` and `j` in the cell `y`. If rules that only delete
spread `j` to `x` in the class `c₁` and `i` to `y` in the class `c₃`, and no item mentions `c₁` or
`c₃`, then `i` and `j` are one item. -/
theorem eq_of_divergent_of_deletion {x y c₁ c₂ c₃ : Bundle Φ} {rs : List (Impoverishment Φ)}
    (hV : ∀ k ∈ V, Disjoint k.features (c₁ ∪ c₃))
    (hx : V.selectBy f (x ∪ c₂) = some i) (hy : V.selectBy f (y ∪ c₂) = some j)
    (hyx : V.selectBy f (derive [] rs (x ∪ c₁)) = some j)
    (hxy : V.selectBy f (derive [] rs (y ∪ c₃)) = some i) : i = j := by
  have hi := (RuleSet.selectMinimal_applies hxy).trans (derive_nil_subset _ _)
  have hj := (RuleSet.selectMinimal_applies hyx).trans (derive_nil_subset _ _)
  have hi' := (Finset.disjoint_union_right.1 (hV i (RuleSet.selectMinimal_mem hx))).2
  have hj' := (Finset.disjoint_union_right.1 (hV j (RuleSet.selectMinimal_mem hy))).1
  exact RuleSet.selectBy_eq_of_applies_of_applies hx hy
    ((hj'.left_le_of_le_sup_right hj).trans Finset.subset_union_left)
    ((hi'.left_le_of_le_sup_right hi).trans Finset.subset_union_left)

-- the exponent that retreats is underspecified, and the one that it replaces is specified
theorem notMem_and_opp_mem_of_spreads (hb : IsConsistent y)
    (hx : V.selectBy f (flipAt v y) = some i) (hy : V.selectBy f y = some j)
    (hj : j.features ⊆ flipAt v y) (hij : i ≠ j) : v ∉ j.features ∧ opp v ∈ i.features := by
  refine ⟨fun h ↦ hb.flipAt v (hj h) (by simp [flipAt]), by_contra fun h ↦ hij ?_⟩
  refine RuleSet.selectBy_eq_of_applies_of_applies hx hy hj fun w hw ↦ ?_
  rcases mem_flipAt.1 (RuleSet.selectMinimal_applies hx hw) with rfl | h'
  exacts [absurd hw h, h'.2]

end Impoverishment

/-! ### The analyses -/

/-- The features of the paper's case, tense, person, gender, number, and class decompositions. -/
inductive Feature where
  | superior | structural | dependent | recent | remote | first | second | masc | sg | pl | durative
  | noun | alpha | klass (n : Fin 5)
  deriving DecidableEq

open Feature

/-- [+f]. -/
abbrev plus (f : Feature) : Feature × Bool := (f, true)

/-- [−f]. -/
abbrev minus (f : Feature) : Feature × Bool := (f, false)

/-- The ending of a lexeme of the tables in a cell, where the tables have one. -/
def ending (l : Wordlist.Lexeme) (c : Wordlist.Cell) : Option String :=
  (l.forms c).head?.bind (·.morphs.getLast?)

namespace Latin

/-- The case and declension class of the Latin forms. -/
def context (l : Wordlist.Lexeme) (c : Wordlist.Cell) : Bundle Feature :=
  (if c = .nom_sg then {plus superior, plus structural} else {minus superior, plus structural}) ∪
  {plus (klass (match l with | .bellum => 1 | .servus => 2 | _ => 3))}

/-- (71): the accusative is more marked than the nominative. -/
def hierarchy : Hierarchy Feature :=
  [{minus superior, plus structural}, {plus superior, plus structural}]

/-- (76). -/
def vocabulary : RuleSet (SubsetRule (Bundle Feature) String) :=
  [⟨{plus superior, plus structural}, "us"⟩, ⟨{plus structural}, "um"⟩]

/-- (72) and (75). -/
def rules : List (Impoverishment Feature) :=
  [⟨{minus superior}, {plus structural, plus (klass 3)}⟩,
    ⟨{plus superior}, {plus structural, plus (klass 1)}⟩]

/-- The analysis derives the divergent syncretism of Latin. -/
theorem realize_eq_ending : ∀ l ∈ [Wordlist.Lexeme.bellum, .servus, .vulgus],
    ∀ c ∈ [Wordlist.Cell.nom_sg, .acc_sg],
      vocabulary.realize SubsetRule.card (derive hierarchy rules (context l c)) = ending l c := by
  decide +kernel

-- (81)
theorem markedness_lt :
    markedness hierarchy {plus structural} <
        markedness hierarchy {plus superior, plus structural} ∧
      markedness hierarchy {plus superior, plus structural} <
        markedness hierarchy {minus superior, plus structural} := by
  decide

-- against (78), the exponent that replaces *-um* in *vulgus* has more features
theorem selectBy_vulgus_acc_sg :
    vocabulary.selectBy SubsetRule.card (context .vulgus .acc_sg) = some ⟨{plus structural}, "um"⟩ ∧
      vocabulary.selectBy SubsetRule.card (derive hierarchy rules (context .vulgus .acc_sg)) =
        some ⟨{plus superior, plus structural}, "us"⟩ := by
  decide +kernel

/-- Footnote 10: the vocabulary in which *-us* is the elsewhere ending. -/
def elsewhereVocabulary : RuleSet (SubsetRule (Bundle Feature) String) :=
  [⟨∅, "us"⟩, ⟨{plus structural}, "um"⟩]

-- deletion suffices once the nominative of the masculine class is impoverished too
theorem realize_elsewhereVocabulary_eq_ending : ∀ l ∈ [Wordlist.Lexeme.bellum, .servus, .vulgus],
    ∀ c ∈ [Wordlist.Cell.nom_sg, .acc_sg],
      elsewhereVocabulary.realize SubsetRule.card
          (derive [] [⟨{plus structural}, {plus superior, plus (klass 2)}⟩,
            ⟨{plus structural}, {plus (klass 3)}⟩] (context l c)) = ending l c := by
  decide +kernel

end Latin

namespace Bonan

/-- (28): the case of the Bonan forms, and whether the lexeme is a noun or a pronoun. -/
def context (l : Wordlist.Lexeme) (c : Wordlist.Cell) : Bundle Feature :=
  (match c with
    | .gen => {plus structural, minus dependent}
    | .acc => {plus structural, plus dependent}
    | _ => {minus structural, plus dependent}) ∪
  {(noun, decide (l = .house))}

/-- The dative is more marked than the accusative, and the accusative than the genitive. -/
def hierarchy : Hierarchy Feature :=
  [{minus structural, plus dependent}, {plus structural, plus dependent},
    {plus structural, minus dependent}]

/-- (90). -/
def overlapping : RuleSet (SubsetRule (Bundle Feature) String) :=
  [⟨{plus structural}, "ne"⟩, ⟨{plus dependent}, "de"⟩]

/-- (93). -/
def vocabulary : RuleSet (SubsetRule (Bundle Feature) String) :=
  [⟨{plus structural, minus dependent}, "ne"⟩, ⟨{plus dependent}, "de"⟩]

/-- (91a). -/
def pronounRule : Impoverishment Feature := ⟨{plus structural}, {plus dependent, minus noun}⟩

/-- (91b). -/
def nounRule : Impoverishment Feature := ⟨{plus dependent}, {plus structural, plus noun}⟩

-- (92) and (95)
theorem realize_eq_ending : ∀ l ∈ [Wordlist.Lexeme.house, .he],
    ∀ c ∈ [Wordlist.Cell.gen, .acc, .dat],
      overlapping.realize SubsetRule.card (derive [] [pronounRule, nounRule] (context l c)) =
          ending l c ∧
        vocabulary.realize SubsetRule.card (derive hierarchy [nounRule] (context l c)) =
          ending l c := by
  decide +kernel

end Bonan

namespace Nimboran

/-- The bundle of a subject, [±1] and [±2] its person and [±masc] its gender, on a verb that is
durative or not. -/
def context (one two m dur : Bool) (n : Number) : Bundle Feature :=
  (match n with
    | .singular => {plus sg, minus pl}
    | .dual => {minus sg, minus pl}
    | .plural => {minus sg, plus pl}
    | _ => ∅) ∪
  {(first, one), (second, two), (masc, m), (durative, dur)}

/-- (62): the dual is more marked than the plural, and the plural than the singular. -/
def hierarchy : Hierarchy Feature :=
  [{minus sg, minus pl}, {minus sg, plus pl}, {plus sg, minus pl}]

/-- (67a). -/
def numberRule₁ : Impoverishment Feature := ⟨{plus pl}, {plus second, minus sg, minus durative}⟩

/-- (67b), whose redundancy rule (67c) the hierarchy determines. -/
def numberRule₂ : Impoverishment Feature := ⟨{minus pl}, {minus sg, plus durative}⟩

/-- (67d). -/
def numberRule₃ : Impoverishment Feature := ⟨{plus sg, minus sg}, {plus durative}⟩

/-- (67e). -/
def genderRule : Impoverishment Feature :=
  ⟨{minus masc}, {minus first, minus second, minus sg, plus pl}⟩

/-- The three forms of a verb stem. -/
inductive Stem where
  | A | B | C
  deriving DecidableEq

/-- (63). -/
def stems : RuleSet (SubsetRule (Bundle Feature) Stem) :=
  [⟨{plus sg}, .A⟩, ⟨{plus pl}, .C⟩, ⟨∅, .B⟩]

/-- (58). -/
def numberSuffixes : RuleSet (SubsetRule (Bundle Feature) String) :=
  [⟨{minus sg}, "k"⟩, ⟨{plus pl}, "i"⟩]

/-- The number suffixes compete by the number of their features, and [±pl] outranks [±sg] between
suffixes with as many. -/
def numberScore (i : SubsetRule (Bundle Feature) String) : ℕ ×ₗ ℕ :=
  toLex (i.card, if pl ∈ i.features.image Prod.fst then 1 else 0)

/-- (65). -/
def genderSuffixes : RuleSet (SubsetRule (Bundle Feature) String) :=
  [⟨{minus masc}, "um"⟩, ⟨∅, "am"⟩]

-- (56)
theorem realize_numberSuffixes (one two m dur : Bool) : ∀ n ∈ [Number.singular, .dual, .plural],
    numberSuffixes.realize numberScore
        (derive hierarchy [numberRule₁, numberRule₂, numberRule₃] (context one two m dur n)) =
      if n = .singular then none
      else if dur ∨ n = .plural ∧ two = false then some "i" else some "k" := by
  revert one two m dur; decide +kernel

-- (57)
theorem realize_genderSuffixes (m dur : Bool) : ∀ n ∈ [Number.singular, .dual, .plural],
    genderSuffixes.realize SubsetRule.card
        (derive hierarchy [numberRule₁, numberRule₂, numberRule₃, genderRule]
          (context false false m dur n)) =
      some (if m ∨ n = .plural ∧ dur = false then "am" else "um") := by
  revert m dur; decide +kernel

-- deleting [±sg] in the durative takes away the context of the gender rule
theorem bleeds_genderRule : Phonology.Bleeds (numberRule₃.apply hierarchy) (genderRule.context ⊆ ·)
    (context false false false true .plural) := by
  rw [Phonology.bleeds_iff]; decide

-- (55)
theorem realize_stems (one two m dur : Bool) : ∀ n ∈ [Number.singular, .dual, .plural],
    stems.realize SubsetRule.card
        (derive hierarchy [numberRule₂, numberRule₃] (context one two m dur n)) =
      some (if n = .singular then (if dur then .B else .A)
        else if dur ∨ n = .plural then .C else .B) := by
  revert one two m dur; decide

theorem realize_stems_numberRule₁ (one m : Bool) :
    stems.realize SubsetRule.card
      (derive hierarchy [numberRule₁, numberRule₂, numberRule₃]
        (context one true m false .plural)) = some .B := by
  revert one m; decide

end Nimboran

namespace Kashmiri

/-- The past tenses of Kashmiri. -/
inductive Past where
  | recent | indefinite | remote
  deriving DecidableEq, Fintype

/-- (99): the decomposition of the past tenses, in the second conjugation [+α] or the third [−α]. -/
def context (a : Bool) : Past → Bundle Feature
  | .recent => {plus recent, minus remote, (alpha, a)}
  | .indefinite => {minus recent, minus remote, (alpha, a)}
  | .remote => {minus recent, plus remote, (alpha, a)}

/-- The sets of agreement forms that a tense of a conjugation takes. -/
inductive Series where
  | A | B | C | D
  deriving DecidableEq

/-- (97). -/
def series : Bool → Past → Series
  | true => fun | .recent => .A | .indefinite => .B | .remote => .C
  | false => fun | .recent => .B | .indefinite => .C | .remote => .D

/-- The remote past is less marked than the indefinite past. -/
def hierarchy : Hierarchy Feature :=
  [{minus recent, minus remote}, {minus recent, plus remote}]

/-- (100). -/
def vocabulary : RuleSet (SubsetRule (Bundle Feature) Series) :=
  [⟨{minus remote, plus recent, plus alpha}, .A⟩, ⟨{plus remote, minus recent, minus alpha}, .D⟩,
    ⟨{plus remote, minus recent}, .C⟩, ⟨{minus remote}, .B⟩]

/-- (101). -/
def rule : Impoverishment Feature := ⟨{minus remote}, {minus recent, minus alpha}⟩

theorem apply_indefinite :
    rule.apply hierarchy (context false .indefinite) = context false .remote := by
  decide

/-- In the third conjugation every vocabulary gives the impoverished indefinite past the exponent of
the remote past. -/
theorem realize_indefinite_eq_remote {E α : Type*} [LinearOrder α]
    (V : RuleSet (SubsetRule (Bundle Feature) E)) (f : SubsetRule (Bundle Feature) E → α) :
    V.realize f (rule.apply hierarchy (context false .indefinite)) =
      V.realize f (rule.apply hierarchy (context false .remote)) := by
  rw [apply_indefinite, show rule.apply hierarchy (context false .remote) = context false .remote by
    decide]

theorem realize_vocabulary (a : Bool) (t : Past) :
    vocabulary.realize SubsetRule.card (rule.apply hierarchy (context a t)) =
      some (if a = false ∧ t = .indefinite then .D else series a t) := by
  revert a t; decide

/-- The items with C as the elsewhere series in place of a series for the remote past. -/
def elsewhereVocabulary : RuleSet (SubsetRule (Bundle Feature) Series) :=
  [⟨{minus remote, plus recent, plus alpha}, .A⟩, ⟨{plus remote, minus recent, minus alpha}, .D⟩,
    ⟨∅, .C⟩, ⟨{minus remote}, .B⟩]

/-- With C as the elsewhere series and the remote past more marked than the indefinite, the rule
only deletes, and the paradigm of Kashmiri is derived. -/
theorem realize_elsewhereVocabulary (a : Bool) (t : Past) :
    elsewhereVocabulary.realize SubsetRule.card (rule.apply hierarchy.reverse (context a t)) =
      some (series a t) := by
  revert a t; decide

end Kashmiri

namespace Hypothetical

/-- The cells of (103). -/
inductive Cell where
  | y | x | z
  deriving DecidableEq, Fintype

/-- The cells decomposed as nominative, accusative, and dative, in the class `n + 1`. -/
def context (n : Fin 4) (c : Cell) : Bundle Feature :=
  (match c with
    | .y => {plus superior, plus structural}
    | .x => {minus superior, plus structural}
    | .z => {minus superior, minus structural}) ∪
  {plus (klass n.succ)}

/-- The forms of (103). -/
inductive Exponent where
  | A | B | C | D
  deriving DecidableEq

/-- (103). -/
def paradigm : Cell → Fin 4 → Exponent
  | .y => ![.C, .A, .A, .B]
  | .x => ![.C, .A, .B, .B]
  | .z => ![.D, .C, .D, .C]

/-- The cell `z` is more marked than `x`, and `x` than `y`. -/
def hierarchy : Hierarchy Feature :=
  [{minus superior, minus structural}, {minus superior, plus structural},
    {plus superior, plus structural}]

/-- Items for (103) that mention no class. -/
def vocabulary : RuleSet (SubsetRule (Bundle Feature) Exponent) :=
  [⟨{plus superior, plus structural}, .A⟩, ⟨{plus structural}, .B⟩, ⟨{minus structural}, .D⟩,
    ⟨∅, .C⟩]

/-- Rules for (103). -/
def rules : List (Impoverishment Feature) :=
  [⟨{plus structural}, {plus (klass 1)}⟩,
    ⟨{minus superior}, {plus structural, plus (klass 2)}⟩,
    ⟨{plus superior}, {plus structural, plus (klass 4)}⟩,
    ⟨{minus superior}, {minus structural, plus (klass 2)}⟩,
    ⟨{minus structural}, {plus (klass 2)}⟩,
    ⟨{minus superior}, {minus structural, plus (klass 4)}⟩,
    ⟨{minus structural}, {plus (klass 4)}⟩]

/-- The paradigm (103) is derived with C as the elsewhere exponent and B underspecified for
[±superior]. -/
theorem realize_eq_paradigm (c : Cell) (n : Fin 4) :
    vocabulary.realize SubsetRule.card (derive hierarchy rules (context n c)) =
      some (paradigm c n) := by
  revert c n; decide

end Hypothetical

end HeinMurphy2025
