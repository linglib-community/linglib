module

public import Linglib.Discourse.Strategy
public import Linglib.Semantics.Focus.ContrastiveTopic

/-!
# Büring (2003): contrastive topics and strategies

Büring represents a discourse as a tree of moves, in which a question dominates its subquestions and
its answers. A sentence with a contrastive topic can answer a question of the tree only if it
indicates a strategy there: at least two questions, drawn from the one it answers and the sisters of
that one, belong to the contrastive-topic value of the sentence.

We formalize the pair *FRED ate the BEANS* with the contrastive topic on *Fred* and the focus on
*the beans*, and with the two marks exchanged. The first indicates the strategy that divides *who
ate what?* by what each person ate, and the second indicates the strategy that divides it by who ate
each food. Neither can replace the other, although the alternatives of both together make up the
same question *who ate what?*.

A contrastive topic is excluded where the strategy asks about only one person. A single question and
its answer are still a possible discourse, since they are part of a larger tree in which the
question has a sister.

## Implementation notes

The people and the foods are arbitrary types, and a tree has a finite list of subquestions. Moves
that are assertions are not nodes of a strategy, so the condition on an answer is stated at the node
above the question it answers.

## References

* [buring-2003]
-/

@[expose] public section

open Inquisitive Inquisitive.Proposition Question Focus

namespace Buring2003

variable {E D : Type*}

/-- A world says who ate what. -/
abbrev World (E D : Type*) := E → D → Prop

/-- The proposition that `x` ate `y`. -/
def ate (x : E) (y : D) : Set (World E D) := {w | w x y}

/-- *What did `x` eat?* -/
def what (x : E) : Proposition (Set (World E D)) := generate (Set.range (ate x))

/-- *Who ate `y`?* -/
def who (y : D) : Proposition (Set (World E D)) := generate (Set.range (ate · y))

/-- *Who ate what?* -/
def whoWhat : Proposition (Set (World E D)) := generate (⋃ x, Set.range (ate x))

theorem ate_subset_iff {x x' : E} {y y' : D} : ate x y ⊆ ate x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact subset_rfl⟩
  have h := @h (fun a b ↦ a = x ∧ b = y) ⟨rfl, rfl⟩
  exact ⟨h.1.symm, h.2.symm⟩

theorem ate_ne_empty (x : E) (y : D) : ate x y ≠ ∅ :=
  Set.Nonempty.ne_empty ⟨fun _ _ ↦ True, trivial⟩

@[simp] theorem ate_mem_what {x x' : E} {y : D} : ate x y ∈ what x' ↔ x = x' := by
  simp [what, ate_ne_empty, ate_subset_iff]

@[simp] theorem ate_mem_who {x : E} {y y' : D} : ate x y ∈ who y' ↔ y = y' := by
  simp [who, ate_ne_empty, ate_subset_iff]

theorem isAntichain_range_ate {ι : Type*} (f : ι → E × D) :
    IsAntichain (· ⊆ ·) (Set.range fun i ↦ ate (f i).1 (f i).2) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne h
  exact hne (congrArg (fun p : E × D ↦ ate p.1 p.2) (Prod.ext_iff.2 (ate_subset_iff.1 h)))

theorem what_injective [Nonempty D] :
    Function.Injective (what : E → Proposition (Set (World E D))) :=
  fun x _ h ↦ ate_mem_what.1 (h ▸ ate_mem_what.2 rfl : ate x (Classical.arbitrary D) ∈ _)

theorem who_injective [Nonempty E] :
    Function.Injective (who : D → Proposition (Set (World E D))) :=
  fun y _ h ↦ ate_mem_who.1 (h ▸ ate_mem_who.2 rfl : ate (Classical.arbitrary E) y ∈ _)

theorem what_ne_who [Nontrivial D] (x : E) (y : D) : what x ≠ who y := fun h ↦
  have ⟨y', hy⟩ := exists_ne y
  hy (ate_mem_who.1 (h ▸ ate_mem_what.2 rfl : ate x y' ∈ who y))

/-! ### The two contrastive-topic values -/

/-- (12): *FRED ate the BEANS* with a contrastive topic on the subject and a focus on the object, as
a function of the topic. -/
def topicFocus (y : D) (x : E) : WithAlternatives (Set (World E D)) :=
  .map₂ ate (.unfeatured x) (.focused y)

/-- (16): *FRED ate the BEANS* with a focus on the subject and a contrastive topic on the object, as
a function of the topic. -/
def focusTopic (x : E) (y : D) : WithAlternatives (Set (World E D)) :=
  .map₂ ate (.focused x) (.unfeatured y)

-- (19a)
theorem ctValue_topicFocus (y : D) :
    ctValue (topicFocus y) .univ = Set.range (what : E → Proposition (Set (World E D))) := by
  simp only [ctValue_univ, topicFocus, WithAlternatives.alternatives_map₂,
    WithAlternatives.unfeatured_alternatives, WithAlternatives.focused_alternatives,
    Set.image2_singleton_left, Set.image_univ]
  rfl

-- (19b)
theorem ctValue_focusTopic (x : E) :
    ctValue (focusTopic x) .univ = Set.range (who : D → Proposition (Set (World E D))) := by
  simp only [ctValue_univ, focusTopic, WithAlternatives.alternatives_map₂,
    WithAlternatives.unfeatured_alternatives, WithAlternatives.focused_alternatives,
    Set.image2_singleton_right, Set.image_univ]
  rfl

/-- The two sentences have the same alternatives in all, those of *who ate what?* (18), so only the
division of that question tells them apart. -/
theorem sSup_ctValue_eq (x : E) (y : D) :
    sSup (ctValue (topicFocus y) .univ) = (whoWhat : Proposition (Set (World E D))) ∧
      sSup (ctValue (focusTopic x) .univ) = (whoWhat : Proposition (Set (World E D))) := by
  constructor <;> rw [sSup_ctValue, whoWhat] <;> congr 1 <;> ext p <;>
    simp [topicFocus, focusTopic]
  exact exists_comm

/-! ### Strategies -/

/-- (15): the strategy that asks who ate what by asking what each person in `xs` ate. -/
def byPerson (xs : List E) : Strategy (World E D) := .node whoWhat (xs.map (.leaf <| what ·))

/-- (17): the strategy that asks who ate what by asking who ate each food in `ys`. -/
def byFood (ys : List D) : Strategy (World E D) := .node whoWhat (ys.map (.leaf <| who ·))

/-- A contrastive topic on the subject and a focus on the object indicate the strategy that goes
person by person, if it asks about two people, and never the one that goes food by food. -/
theorem isIndicatedBy_topicFocus [Nontrivial D] (y : D) (xs : List E) (ys : List D) :
    ((byPerson xs).IsIndicatedBy (ctValue (topicFocus y) .univ) ↔ {x | x ∈ xs}.Nontrivial) ∧
      ¬ (byFood ys).IsIndicatedBy (ctValue (topicFocus (E := E) y) .univ) := by
  rw [ctValue_topicFocus]
  constructor
  · rw [← Set.image_nontrivial (what_injective (E := E) (D := D)), Strategy.IsIndicatedBy]
    congr! 1
    ext q
    simp [byPerson, RoseTree.leaf]
    grind
  · rintro ⟨q, ⟨hq, x, rfl⟩, -⟩
    obtain ⟨y', -, h⟩ : ∃ y' ∈ ys, who y' = what x := by
      simpa [byFood, RoseTree.leaf] using hq
    exact what_ne_who x y' h.symm

/-- With the two marks exchanged, the sentence indicates the strategy that goes food by food, if it
asks about two foods, and never the one that goes person by person. -/
theorem isIndicatedBy_focusTopic [Nontrivial D] (x : E) (xs : List E) (ys : List D) :
    ((byFood ys).IsIndicatedBy (ctValue (focusTopic x) .univ) ↔ {y | y ∈ ys}.Nontrivial) ∧
      ¬ (byPerson xs).IsIndicatedBy (ctValue (focusTopic (D := D) x) .univ) := by
  rw [ctValue_focusTopic]
  have : Nonempty E := ⟨x⟩
  constructor
  · rw [← Set.image_nontrivial (who_injective (E := E) (D := D)), Strategy.IsIndicatedBy]
    congr! 1
    ext q
    simp [byFood, RoseTree.leaf]
    grind
  · rintro ⟨q, ⟨hq, y, rfl⟩, -⟩
    obtain ⟨x', -, h⟩ : ∃ x' ∈ xs, what x' = who y := by
      simpa [byPerson, RoseTree.leaf] using hq
    exact what_ne_who x' y h

/-! ### Parts of strategies -/

theorem wellFormed_byPerson [Nonempty D] (C : Set (World E D)) (xs : List E) :
    (byPerson xs).WellFormed C := by
  have h x : IsSubquestionOf C (what x) (whoWhat : Proposition (Set (World E D))) := by
    have : Nonempty E := ⟨x⟩
    have h₁ : alt (what x) = Set.range (ate (D := D) x) :=
      alt_generate_of_isAntichain (Set.range_nonempty _)
        (isAntichain_range_ate fun y : D ↦ (x, y))
    have h₂ : (⋃ x : E, Set.range (ate (D := D) x)) =
        Set.range fun p : E × D ↦ ate p.1 p.2 := by
      ext; simp
    refine isSubquestionOf_of_alt_subset C (h₁ ▸ Set.range_nonempty _) ?_
    rw [h₁, whoWhat, h₂,
      alt_generate_of_isAntichain (Set.range_nonempty _) (isAntichain_range_ate fun p ↦ p)]
    rintro _ ⟨y, rfl⟩
    exact ⟨(x, y), rfl⟩
  simp [byPerson, RoseTree.leaf, RoseTree.isSubtree_node_iff, h]

/-- (20), (21): when there is another person to ask about, *what did `x` eat?* is part of a
well-formed strategy that a contrastive topic on the subject of its answer indicates, although
nothing else of that strategy need have been uttered. -/
theorem exists_isIndicatedBy_topicFocus [Nontrivial E] [Nontrivial D] (C : Set (World E D))
    (x : E) (y : D) :
    ∃ t : Strategy (World E D), t.WellFormed C ∧ .leaf (what x) ∈ t.children ∧
      t.IsIndicatedBy (ctValue (topicFocus y) .univ) := by
  obtain ⟨x', hx⟩ := exists_ne x
  refine ⟨byPerson [x, x'], wellFormed_byPerson C _, by simp [byPerson],
    (isIndicatedBy_topicFocus y _ []).1.2 ⟨x, by simp, x', by simp, hx.symm⟩⟩

end Buring2003
