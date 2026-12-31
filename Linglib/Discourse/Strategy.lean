module

public import Linglib.Core.Data.RoseTree.Context
public import Linglib.Core.Data.RoseTree.Licensed
public import Linglib.Semantics.Questions.Inquisitive.OfPartition

/-!
# Strategies of inquiry

A *strategy of inquiry* is a tree of questions. The children of a question are the subquestions
pursued to answer it, so that *who ate what?* may be pursued by asking *what did Hilary
eat?* and *what did Robin eat?*. While the question at a node is being pursued, the questions on the
path from the root to that node are the ones under discussion. They form a stack with the question
at the node on top.

A strategy is well formed in a context when every question in it is a contextual subquestion of
every question above it, that is, when each of its complete answers contextually entails a partial
answer to the higher question.

There are two ways for the subquestions of a question to settle it. They may be such that resolving
all of them resolves the question, or such that completely answering all of them completely answers
it. Both are relative to a context, whose information may be used along with the answers to the
subquestions. With no information in the context the two agree on partition questions. On a question
whose alternatives are only its positive answers, resolving the question takes one of them, and
answering it completely takes a decision on each.

A sentence with a contrastive topic evokes a set of questions, and it indicates a strategy when at
least two of the subquestions pursued are among them.

## Main definitions

* `Question.Strategy`: strategies of inquiry.
* `Question.Strategy.WellFormed`: every question is a contextual subquestion of those above it.
* `Question.Strategy.IsComplete`: resolving the children of a node resolves its question in the
  context.
* `Question.Strategy.AnswersCompletely`: completely answering the children of a node completely
  answers its question in the context.
* `Question.Strategy.IsIndicatedBy`: at least two of the subquestions belong to a set of questions.

## Main results

* `Question.Strategy.wellFormed_iff_forall_pairwise`: a strategy is well formed if and only if the
  stack of questions at each of its nodes is.
* `Question.Strategy.exists_wellFormed_iff_isSubquestionOf`: a question is part of a well-formed
  strategy to answer another if and only if it is a contextual subquestion of it.
* `Question.Strategy.AnswersCompletely.mem_completeAnswers`: a context that completely answers every
  leaf completely answers the root.

## Implementation notes

Roberts leaves the substrategies of a question unordered. The children of a `RoseTree` are ordered,
as in Büring's trees.

Being a contextual subquestion is not a transitive relation, so well-formedness relates each
question to every question above it and not only to its parent.

## References

* [roberts-2012]
* [buring-2003]
-/

@[expose] public section

namespace Question

open Inquisitive Inquisitive.Proposition

/-- A strategy of inquiry is a rose tree of questions whose children are the subquestions pursued to
answer their parent ([roberts-2012] definition (12); [buring-2003]'s d-trees). -/
abbrev Strategy (W : Type*) := RoseTree (Proposition (Set W))

namespace Strategy

variable {W : Type*}

/-- A strategy is well formed in the context `C` when every question below a node is a contextual
subquestion of the question at that node ([roberts-2012] (10g-iii), (12)). -/
def WellFormed (C : Set W) (t : Strategy W) : Prop :=
  ∀ s, RoseTree.IsSubtree s t → ∀ c ∈ s.children, ∀ r, RoseTree.IsSubtree r c →
    Proposition.IsSubquestionOf C r.value s.value

@[simp] theorem wellFormed_node_iff {C : Set W} {q : Proposition (Set W)} {cs : List (Strategy W)} :
    WellFormed C (.node q cs) ↔
      (∀ c ∈ cs, ∀ r, RoseTree.IsSubtree r c → Proposition.IsSubquestionOf C r.value q) ∧
        ∀ c ∈ cs, WellFormed C c := by
  simp only [WellFormed, RoseTree.isSubtree_node_iff, or_imp, forall_and, forall_eq,
    RoseTree.value_node, RoseTree.children_node, forall_exists_index, and_imp]
  exact and_congr_right fun _ ↦ ⟨fun h c hc s hs ↦ h s c hc hs, fun h s c hc hs ↦ h c hc s hs⟩

theorem WellFormed.leaf (C : Set W) (q : Proposition (Set W)) :
    WellFormed C (.leaf q : Strategy W) := by
  simp

theorem WellFormed.isSubquestionOf_root {C : Set W} {t : Strategy W} (h : WellFormed C t)
    (hne : (Proposition.alt t.value).Nonempty) {r : Strategy W} (hr : RoseTree.IsSubtree r t) :
    Proposition.IsSubquestionOf C r.value t.value := by
  obtain ⟨q, cs⟩ := t
  obtain rfl | ⟨c, hc, hr⟩ := RoseTree.isSubtree_node_iff.1 hr
  · exact .refl _ hne
  · exact h _ (.refl _) c hc r hr

/-- A question is part of a well-formed strategy to answer `q` if and only if it is a contextual
subquestion of `q`. -/
theorem exists_wellFormed_iff_isSubquestionOf {C : Set W} {q r : Proposition (Set W)}
    (hq : (Proposition.alt q).Nonempty) :
    (∃ t : Strategy W, t.value = q ∧ WellFormed C t ∧
      ∃ s, RoseTree.IsSubtree s t ∧ s.value = r) ↔ Proposition.IsSubquestionOf C r q := by
  constructor
  · rintro ⟨t, rfl, ht, s, hs, rfl⟩
    exact ht.isSubquestionOf_root hq hs
  · refine fun h ↦ ⟨.node q [.leaf r], rfl, ?_, .leaf r, .of_mem_children (.head _), rfl⟩
    simpa [RoseTree.leaf, RoseTree.isSubtree_node_iff] using h

/-- A strategy is well formed if and only if, on the path from its root to each node, every question
is a contextual subquestion of all those before it. The questions on such a path, the root's first,
are the stack of questions under discussion when the question at the node is raised. -/
theorem wellFormed_iff_forall_pairwise {C : Set W} {t : Strategy W} :
    WellFormed C t ↔ ∀ (c : RoseTree.Context (Proposition (Set W))) (s : Strategy W),
      RoseTree.Context.plug c s = t →
        (c.map (·.value) ++ [s.value]).Pairwise fun q r ↦ IsSubquestionOf C r q := by
  constructor
  · rintro h c s rfl
    induction c with
    | nil => simp
    | cons f c ih =>
      rw [RoseTree.Context.plug_cons, RoseTree.Frame.plug, wellFormed_node_iff] at h
      rw [List.map_cons, List.cons_append]
      refine List.pairwise_cons.2 ⟨fun q hq ↦ ?_, ih (h.2 _ (List.mem_append_right _ (.head _)))⟩
      obtain ⟨u, hu, rfl⟩ :
          ∃ u, RoseTree.IsSubtree u (RoseTree.Context.plug c s) ∧ u.value = q := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hq
        rcases hq with ⟨g, hg, rfl⟩ | rfl
        · obtain ⟨d, e, rfl⟩ := List.append_of_mem hg
          exact ⟨_, RoseTree.isSubtree_iff_exists_plug.2
            ⟨d, (RoseTree.Context.plug_append ..).symm⟩, rfl⟩
        · exact ⟨s, RoseTree.isSubtree_iff_exists_plug.2 ⟨c, rfl⟩, rfl⟩
      exact h.1 _ (List.mem_append_right _ (.head _)) u hu
  · intro h s hs u hu r hr
    obtain ⟨c, rfl⟩ := RoseTree.isSubtree_iff_exists_plug.1 hs
    obtain ⟨d, rfl⟩ := RoseTree.isSubtree_iff_exists_plug.1 hr
    obtain ⟨a, cs⟩ := s
    obtain ⟨l, m, rfl⟩ := List.append_of_mem hu
    have := h (c ++ ⟨a, l, m⟩ :: d) r (by rw [RoseTree.Context.plug_append]; rfl)
    simp only [List.map_append, List.map_cons, List.append_assoc, List.pairwise_append,
      List.cons_append, List.pairwise_cons] at this
    exact this.2.1.1 _ (by simp)

/-- A strategy is complete in the context `C` when at every branching node a state that resolves the
children's questions, together with `C`, resolves the parent's question. Leaves are complete. -/
def IsComplete (C : Set W) (t : Strategy W) : Prop :=
  t.Licensed fun q qs ↦ qs ≠ [] → (qs : Multiset (Proposition (Set W))).inf ≤ q.relativeTo C

@[simp] theorem isComplete_node_iff {C : Set W} {q : Proposition (Set W)} {cs : List (Strategy W)} :
    IsComplete C (.node q cs) ↔
      (cs ≠ [] →
        ((cs.map RoseTree.value : Multiset (Proposition (Set W)))).inf ≤ q.relativeTo C) ∧
        ∀ c ∈ cs, IsComplete C c := by
  rw [IsComplete, RoseTree.licensed_node_iff, ne_eq, List.map_eq_nil_iff]
  rfl

theorem IsComplete.leaf (C : Set W) (q : Proposition (Set W)) :
    IsComplete C (.leaf q : Strategy W) :=
  isComplete_node_iff.mpr ⟨fun h ↦ absurd rfl h, nofun⟩

/-- A strategy answers completely in the context `C` when at every branching node a state that
completely answers each child's question, together with `C`, completely answers the parent's
([roberts-2012] (9), (11)). Leaves answer completely. -/
def AnswersCompletely (C : Set W) (t : Strategy W) : Prop :=
  t.Licensed fun q qs ↦
    qs ≠ [] → ∀ σ, (∀ q' ∈ qs, σ ∈ q'.completeAnswers) → C ∩ σ ∈ q.completeAnswers

@[simp] theorem answersCompletely_node_iff {C : Set W} {q : Proposition (Set W)}
    {cs : List (Strategy W)} :
    AnswersCompletely C (.node q cs) ↔
      (cs ≠ [] → ∀ σ, (∀ c ∈ cs, σ ∈ c.value.completeAnswers) → C ∩ σ ∈ q.completeAnswers) ∧
        ∀ c ∈ cs, AnswersCompletely C c := by
  rw [AnswersCompletely, RoseTree.licensed_node_iff]
  simp only [ne_eq, List.map_eq_nil_iff, List.forall_mem_map, AnswersCompletely]

theorem AnswersCompletely.leaf (C : Set W) (q : Proposition (Set W)) :
    AnswersCompletely C (.leaf q : Strategy W) :=
  answersCompletely_node_iff.mpr ⟨fun h ↦ absurd rfl h, nofun⟩

/-- A strategy that answers completely in a context does so in every context with more
information. -/
theorem AnswersCompletely.anti {C D : Set W} (h : D ⊆ C) :
    ∀ {t : Strategy W}, AnswersCompletely C t → AnswersCompletely D t
  | .node q cs, ht => by
    rw [answersCompletely_node_iff] at ht ⊢
    exact ⟨fun hne σ hσ ↦ (ht.1 hne σ hσ).anti (Set.inter_subset_inter_left _ h),
      fun c hc ↦ (ht.2 c hc).anti h⟩

theorem AnswersCompletely.node_pair {C : Set W} {q : Proposition (Set W)} {s t : Strategy W}
    (h : s.value.completeAnswers ∩ t.value.completeAnswers ⊆ q.completeAnswers)
    (hs : s.AnswersCompletely C) (ht : t.AnswersCompletely C) :
    AnswersCompletely C (.node q [s, t]) :=
  answersCompletely_node_iff.mpr
    ⟨fun _ σ hσ ↦ (h ⟨hσ s (by simp), hσ t (by simp)⟩).anti Set.inter_subset_right,
      by simp [hs, ht]⟩

/-- If a strategy answers completely in the context `C`, and `C` completely answers the question at
every leaf, then `C` completely answers the question at the root. A question is removed from the
stack once the common ground answers it ([roberts-2012] (17b)), so when the last leaf is removed the
root is too. -/
theorem AnswersCompletely.mem_completeAnswers {C : Set W} :
    ∀ {t : Strategy W}, AnswersCompletely C t →
      (∀ s, RoseTree.IsSubtree s t → s.children = [] → C ∈ s.value.completeAnswers) →
        C ∈ t.value.completeAnswers
  | .node _ [], _, hl => hl _ (.refl _) rfl
  | .node q (c :: cs), h, hl => by
    have h' := answersCompletely_node_iff.1 h
    have := h'.1 (by simp) C fun d hd ↦ (h'.2 d hd).mem_completeAnswers fun s hs hc ↦
      hl s (RoseTree.isSubtree_node_iff.2 (.inr ⟨d, hd, hs⟩)) hc
    rwa [Set.inter_self] at this

/-! ### Indicating a strategy -/

/-- A set `T` of questions indicates a strategy when at least two of the questions directly below
its root belong to `T`. A sentence that answers one of them and has a contrastive topic must
indicate the strategy with its contrastive-topic value `T` ([buring-2003] (13), (14)). -/
def IsIndicatedBy (t : Strategy W) (T : Set (Proposition (Set W))) : Prop :=
  ({q | q ∈ t.children.map RoseTree.value} ∩ T).Nontrivial

end Strategy

end Question
