module

public import Linglib.Discourse.Strategy

/-!
# Roberts (2012): information structure in discourse

Roberts takes a discourse to be organized by the questions its participants are committed to
answering. A question denotes the set of its alternatives, a complete answer decides every
alternative, and a partial answer decides at least one. The questions under discussion form a stack
on which the complete answers to a question contextually entail partial answers to every question
below it, and a strategy of inquiry is the tree of questions that such stacks trace out.

We formalize her two worked discourses. In the first, *who ate what?* is pursued through what each
person ate, and what a person ate through a yes/no question for each food. The strategy is well
formed in every context, and answering its subquestions answers it completely. With only one of the
yes/no questions, resolving the subquestion still resolves what the person ate, since an affirmative
answer names something eaten, but answering the subquestion no longer answers it completely.

In the second, *isn't John allergic to clams?* follows *what kinds of seafood will John eat?*, and
what reasons he has for not eating clams is the question that bridges them. The first is a
subquestion of the bridging question, and the bridging question is a subquestion of the one about
seafood. The question about the allergy is not itself a subquestion of the one about seafood, since
John may lack the allergy and still have another reason, so being a contextual subquestion is not
transitive. Whether John will eat clams is completely answered by asking about each reason, but only
in the context, which says that he eats them if and only if he has no reason not to.

A move is relevant to the question under discussion when it is an assertion that partially answers
the question, or a question that is part of a strategy to answer it. A question is relevant exactly
when it is a contextual subquestion. *Isn't John allergic to clams?* is therefore not relevant to
the question about seafood, although the assertion that he is allergic is. The assertion that he is
not allergic is not relevant either.

## Implementation notes

A yes/no question has one alternative, the proposition it asks about, so it is the declarative
`ofSet p` and not `polar p`. Its complete answers are the states that decide `p`.

The common ground of the second discourse holds the generalizations about eating. That John is
allergic to clams, which the source also lists there, is what the question asks about and is left
out. The reasons for not eating clams are an allergy and keeping kosher, and the kinds of seafood
are clams and salmon.

## References

* [roberts-2012]
-/

@[expose] public section

open Inquisitive Inquisitive.Proposition Question

namespace Roberts2012

/-! ### Who ate what? -/

/-- The two people of the model. -/
inductive Person | hilary | robin

/-- The two kinds of food of the model. -/
inductive Food | bagels | tofu

instance : Nonempty Person := ⟨.hilary⟩

instance : Nonempty Food := ⟨.bagels⟩

/-- A world says who ate what. -/
abbrev World := Person → Food → Prop

/-- The proposition that `x` ate `y`. -/
def ate (x : Person) (y : Food) : Set World := {w | w x y}

/-- *Who ate what?* -/
def whoWhat : Proposition (Set World) :=
  generate (Set.range fun p : Person × Food ↦ ate p.1 p.2)

/-- *What did `x` eat?* -/
def what (x : Person) : Proposition (Set World) := generate (Set.range (ate x))

theorem eq_of_ate_subset {x x' : Person} {y y' : Food} (h : ate x y ⊆ ate x' y') :
    x = x' ∧ y = y' :=
  have h := @h (fun a b ↦ a = x ∧ b = y) ⟨rfl, rfl⟩
  ⟨h.1.symm, h.2.symm⟩

theorem isAntichain_whoWhat :
    IsAntichain (· ⊆ ·) (Set.range fun p : Person × Food ↦ ate p.1 p.2) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne h
  exact hne (congrArg (fun p : Person × Food ↦ ate p.1 p.2) (Prod.ext_iff.2 (eq_of_ate_subset h)))

theorem isAntichain_what (x : Person) : IsAntichain (· ⊆ ·) (Set.range (ate x)) :=
  isAntichain_whoWhat.subset (by rintro _ ⟨y, rfl⟩; exact ⟨(x, y), rfl⟩)

theorem alt_whoWhat : alt whoWhat = Set.range fun p : Person × Food ↦ ate p.1 p.2 :=
  alt_generate_of_isAntichain (Set.range_nonempty _) isAntichain_whoWhat

theorem alt_what (x : Person) : alt (what x) = Set.range (ate x) :=
  alt_generate_of_isAntichain (Set.range_nonempty _) (isAntichain_what x)

-- (11a), (11b)
theorem completeAnswers_what (x : Person) :
    (what x).completeAnswers = ⋂ y, (ofSet (ate x y)).completeAnswers := by
  rw [what, completeAnswers_generate (isAntichain_what x), Set.biInter_range]

-- (11c)
theorem completeAnswers_whoWhat : whoWhat.completeAnswers = ⋂ x, (what x).completeAnswers := by
  simp only [whoWhat, completeAnswers_generate isAntichain_whoWhat, Set.biInter_range,
    completeAnswers_what]
  exact iInf_prod

/-- The strategy that asks what `x` ate by asking about each food. -/
def whatStrategy (x : Person) : Strategy World :=
  .node (what x) [.leaf (ofSet (ate x .bagels)), .leaf (ofSet (ate x .tofu))]

/-- The strategy of the discourse D₀. -/
def whoWhatStrategy : Strategy World :=
  .node whoWhat [whatStrategy .hilary, whatStrategy .robin]

/-- The strategy of D₀ is well formed in every context. -/
theorem wellFormed_whoWhatStrategy (C : Set World) : whoWhatStrategy.WellFormed C := by
  have h₁ x y : IsSubquestionOf C (ofSet (ate x y)) (what x) :=
    isSubquestionOf_of_alt_subset C (by simp) (by simp [alt_what])
  have h₂ x : IsSubquestionOf C (what x) whoWhat :=
    isSubquestionOf_of_alt_subset C (alt_what x ▸ Set.range_nonempty _) <| by
      rw [alt_what, alt_whoWhat]
      rintro _ ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  have h₃ x y : IsSubquestionOf C (ofSet (ate x y)) whoWhat :=
    isSubquestionOf_of_alt_subset C (by simp) <| by
      rw [alt_whoWhat, alt_ofSet]
      rintro _ rfl
      exact ⟨(x, y), rfl⟩
  simp [whoWhatStrategy, whatStrategy, RoseTree.leaf, RoseTree.isSubtree_node_iff, h₁, h₂, h₃,
    or_imp, forall_and]

/-- In every context, completely answering the subquestions of D₀ completely answers *who ate
what?*. -/
theorem answersCompletely_whoWhatStrategy (C : Set World) :
    whoWhatStrategy.AnswersCompletely C := by
  have h x : (whatStrategy x).AnswersCompletely C := by
    refine .node_pair ?_ (.leaf _ _) (.leaf _ _)
    rw [completeAnswers_what]
    exact fun σ hσ ↦ Set.mem_iInter.2 fun | .bagels => hσ.1 | .tofu => hσ.2
  refine .node_pair ?_ (h _) (h _)
  rw [completeAnswers_whoWhat]
  exact fun σ hσ ↦ Set.mem_iInter.2 fun | .hilary => hσ.1 | .robin => hσ.2

/-- Without contextual information, asking only whether `x` ate bagels is enough to resolve what `x`
ate, but not to answer it completely. -/
theorem isComplete_and_not_answersCompletely (x : Person) :
    Strategy.IsComplete Set.univ (.node (what x) [.leaf (ofSet (ate x .bagels))]) ∧
      ¬ Strategy.AnswersCompletely Set.univ (.node (what x) [.leaf (ofSet (ate x .bagels))]) := by
  refine ⟨Strategy.isComplete_node_iff.2 ⟨fun _ ↦ ?_, by simp⟩, fun h ↦ ?_⟩
  · simpa [RoseTree.leaf, what, ← mem_iff_ofSet_le] using .inr ⟨.bagels, subset_rfl⟩
  · have h := (Strategy.answersCompletely_node_iff.1 h).1 (by simp) (ate x .bagels)
      (by simp [RoseTree.leaf, CompletelyAnsweredBy])
    rw [Set.univ_inter] at h
    rcases h (ate x .tofu) (by simp [alt_what]) with h | h
    · exact absurd (eq_of_ate_subset h).2 (by simp)
    · exact @h (fun _ _ ↦ True) trivial trivial

/-! ### What kinds of seafood will John eat? -/

/-- A world of the discourse (13) says which reasons John has for not eating clams and which kinds
of seafood he will eat. -/
structure Seafood where
  /-- John is allergic to clams. -/
  allergic : Prop
  /-- John keeps kosher. -/
  kosher : Prop
  /-- John will eat clams. -/
  clams : Prop
  /-- John will eat salmon. -/
  salmon : Prop

/-- In the context, John will eat clams if and only if he has no reason not to. -/
def context : Set Seafood := {w | w.clams ↔ ¬ w.allergic ∧ ¬ w.kosher}

/-- (13a): the question *what kinds of seafood will John eat?* -/
def seafood : Proposition (Set Seafood) := ofSet {w | w.clams} ⊔ ofSet {w | w.salmon}

/-- (13b): the question *isn't John allergic to clams?* -/
def allergy : Proposition (Set Seafood) := ofSet {w | w.allergic}

/-- (14): the question *what reasons would John have for not eating clams?* -/
def reasons : Proposition (Set Seafood) := ofSet {w | w.allergic} ⊔ ofSet {w | w.kosher}

theorem alt_seafood : alt seafood = {{w | w.clams}, {w | w.salmon}} :=
  alt_ofSet_sup_ofSet (fun h ↦ @h ⟨False, False, True, False⟩ trivial)
    fun h ↦ @h ⟨False, False, False, True⟩ trivial

theorem alt_reasons : alt reasons = {{w | w.allergic}, {w | w.kosher}} :=
  alt_ofSet_sup_ofSet (fun h ↦ @h ⟨True, False, True, False⟩ trivial)
    fun h ↦ @h ⟨False, True, False, True⟩ trivial

-- p. 19: (13a) does not contextually entail an answer to (13b).
theorem exists_completeAnswers_seafood_not_allergy :
    ∃ σ ∈ seafood.completeAnswers, ¬ allergy.CompletelyAnsweredBy (context ∩ σ) := by
  refine ⟨{w | ¬ w.clams ∧ ¬ w.salmon}, ?_, fun h ↦ ?_⟩
  · rw [mem_completeAnswers, CompletelyAnsweredBy, alt_seafood]
    rintro _ (rfl | rfl)
    exacts [.inr fun _ h ↦ h.1, .inr fun _ h ↦ h.2]
  · have ha : (⟨True, False, False, False⟩ : Seafood) ∈
        context ∩ {w | ¬ w.clams ∧ ¬ w.salmon} := by simp [context]
    have hk : (⟨False, True, False, False⟩ : Seafood) ∈
        context ∩ {w | ¬ w.clams ∧ ¬ w.salmon} := by simp [context]
    rcases completelyAnsweredBy_ofSet_iff.1 h with h | h
    exacts [h hk, h ha trivial]

-- p. 19: the answer *yes, he is* contextually entails a partial answer to (13a).
theorem partiallyAnsweredBy_seafood_of_allergic :
    seafood.PartiallyAnsweredBy (context ∩ {w | w.allergic}) :=
  ⟨{w | w.clams}, by simp [alt_seafood], .inr fun _ hw hc ↦ (hw.1.1 hc).1 hw.2⟩

theorem isSubquestionOf_allergy_reasons (C : Set Seafood) : IsSubquestionOf C allergy reasons :=
  isSubquestionOf_of_alt_subset C (by simp [allergy]) (by simp [allergy, alt_reasons])

theorem isSubquestionOf_reasons_seafood : IsSubquestionOf context reasons seafood := by
  intro σ hσ
  refine ⟨{w | w.clams}, by simp [alt_seafood], ?_⟩
  rcases hσ {w | w.allergic} (by simp [alt_reasons]) with ha | ha
  · exact .inr fun w hw hc ↦ (hw.1.1 hc).1 (ha hw.2)
  rcases hσ {w | w.kosher} (by simp [alt_reasons]) with hk | hk
  · exact .inr fun w hw hc ↦ (hw.1.1 hc).2 (hk hw.2)
  · exact .inl fun w hw ↦ hw.1.2 ⟨ha hw.2, hk hw.2⟩

-- p. 19: the answer *no, he isn't* leaves open whether John will eat clams.
theorem not_partiallyAnsweredBy_seafood_of_not_allergic :
    ¬ seafood.PartiallyAnsweredBy (context ∩ {w | ¬ w.allergic}) := by
  rintro ⟨p, hp, hσ⟩
  have hc : (⟨False, False, True, True⟩ : Seafood) ∈ context ∩ {w | ¬ w.allergic} := by
    simp [context]
  have hk : (⟨False, True, False, False⟩ : Seafood) ∈ context ∩ {w | ¬ w.allergic} := by
    simp [context]
  rw [alt_seafood] at hp
  rcases hp with rfl | rfl <;> rcases hσ with h | h
  exacts [h hk, h hc trivial, h hk, h hc trivial]

theorem not_isSubquestionOf_allergy_seafood : ¬ IsSubquestionOf context allergy seafood :=
  fun h ↦ not_partiallyAnsweredBy_seafood_of_not_allergic <|
    h _ (completelyAnsweredBy_ofSet_iff.2 (.inr fun _ h ↦ h))

/-- The strategy that pursues the question about seafood through the reasons, and the reasons
through the allergy, is not well formed, although each question in it is a contextual subquestion
of its parent. -/
theorem not_wellFormed_bridged :
    ¬ Strategy.WellFormed context (.node seafood [.node reasons [.leaf allergy]]) := fun h ↦
  not_isSubquestionOf_allergy_seafood <|
    (Strategy.wellFormed_node_iff.1 h).1 _ (.head _) (.leaf allergy) (.of_mem_children (.head _))

/-- The strategy that asks whether John will eat clams by asking about each reason not to. -/
def clamsStrategy : Strategy Seafood :=
  .node (ofSet {w | w.clams}) [.leaf allergy, .leaf (ofSet {w | w.kosher})]

/-- In the context, answering whether John has each reason answers whether he will eat clams. -/
theorem answersCompletely_clamsStrategy : clamsStrategy.AnswersCompletely context := by
  refine Strategy.answersCompletely_node_iff.2 ⟨fun _ σ hσ ↦ ?_, by simp⟩
  have ha := completelyAnsweredBy_ofSet_iff.1 (hσ (.leaf allergy) (by simp))
  have hk := completelyAnsweredBy_ofSet_iff.1 (hσ (.leaf (ofSet {w | w.kosher})) (by simp))
  refine completelyAnsweredBy_ofSet_iff.2 ?_
  rcases ha with ha | ha
  · exact .inr fun w hw hc ↦ (hw.1.1 hc).1 (ha hw.2)
  rcases hk with hk | hk
  · exact .inr fun w hw hc ↦ (hw.1.1 hc).2 (hk hw.2)
  · exact .inl fun w hw ↦ hw.1.2 ⟨ha hw.2, hk hw.2⟩

/-- Without the context, the reasons leave open whether John will eat clams. -/
theorem not_answersCompletely_univ_clamsStrategy :
    ¬ clamsStrategy.AnswersCompletely Set.univ := by
  intro h
  have h := (Strategy.answersCompletely_node_iff.1 h).1 (by simp) {w | w.allergic ∧ w.kosher} (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      RoseTree.leaf, RoseTree.value_node, mem_completeAnswers, allergy,
      completelyAnsweredBy_ofSet_iff]
    exact ⟨.inl fun _ h ↦ h.1, .inl fun _ h ↦ h.2⟩)
  rcases completelyAnsweredBy_ofSet_iff.1 h with h | h
  · exact @h ⟨True, True, False, True⟩ ⟨trivial, trivial, trivial⟩
  · exact @h ⟨True, True, True, True⟩ ⟨trivial, trivial, trivial⟩ trivial

/-! ### Relevance -/

/-- A move of a discourse is an assertion or a question. -/
inductive Move (W : Type*) where
  /-- The assertion of a proposition. -/
  | assertion (p : Set W)
  /-- The asking of a question. -/
  | question (r : Proposition (Set W))

/-- (15): a move is relevant to the question `q` in the context `C` when it is an assertion that
partially answers `q`, or a question that is part of a strategy to answer `q`. -/
def Move.IsRelevant {W : Type*} (C : Set W) (q : Proposition (Set W)) : Move W → Prop
  | .assertion p => q.PartiallyAnsweredBy (C ∩ p)
  | .question r => ∃ t : Strategy W, t.value = q ∧ t.WellFormed C ∧
      ∃ s, RoseTree.IsSubtree s t ∧ s.value = r

/-- A question is relevant to another if and only if it is a contextual subquestion of it. -/
theorem isRelevant_question_iff {W : Type*} {C : Set W} {q r : Proposition (Set W)}
    (hq : (alt q).Nonempty) : (Move.question r).IsRelevant C q ↔ IsSubquestionOf C r q :=
  Strategy.exists_wellFormed_iff_isSubquestionOf hq

theorem isRelevant_reasons : (Move.question reasons).IsRelevant context seafood :=
  (isRelevant_question_iff (by simp [alt_seafood])).2 isSubquestionOf_reasons_seafood

/-- The question whether John is allergic to clams is not relevant to the question about seafood,
and of its two answers only the affirmative one is. -/
theorem isRelevant_allergy :
    ¬ (Move.question allergy).IsRelevant context seafood ∧
      (Move.assertion {w | w.allergic}).IsRelevant context seafood ∧
      ¬ (Move.assertion {w | ¬ w.allergic}).IsRelevant context seafood :=
  ⟨fun h ↦ not_isSubquestionOf_allergy_seafood
      ((isRelevant_question_iff (by simp [alt_seafood])).1 h),
    partiallyAnsweredBy_seafood_of_allergic, not_partiallyAnsweredBy_seafood_of_not_allergic⟩

end Roberts2012
