module

public import Linglib.Data.Examples.KeineBhatt2025
public import Linglib.Syntax.Binding.Tree
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Copy
public import Linglib.Syntax.Minimalist.Workspace.Merge
public import Mathlib.Tactic.Abel

/-!
# Keine and Bhatt (2025): Crossover asymmetries

A noun phrase that moves over a pronoun may fail to bind it. The failure is *strong* crossover if
the pronoun c-commands the position the phrase has left, and *weak* crossover if it does not. In
English the two go together, absent from A-movement and present in Ā-movement. Scrambling in Hindi
separates them. When the possessor of a scrambled object with accusative case is to bind a pronoun,
there is strong crossover and no weak crossover. When the scrambled phrase has nominative case,
there is neither.

Strong crossover is a Condition C effect. An R-expression, a quantified noun phrase included, is
free at each of its positions, and a moved phrase has a copy of its possessor in the position it
has left. The effect is absent where the lower position holds only the noun, the determiner and the
possessor being merged later. Merge requires only that one of its two inputs be a root, so a root
may merge with a noun inside another object, as Thoms and Heycock propose for English. A determiner
phrase needs case, so it can be completed late only where the landing site still receives case.
Nominative is assigned after scrambling and accusative before it.

Weak crossover depends on the landing site instead, as binding starts from A-positions only. With
the two conditions the model gives the judgments of the paper's examples, and strong crossover
occurs exactly where case is not assigned to the landing site.

## Implementation notes

* A term that moves leaves a copy, which is what the account of Condition C rests on. Merge at a
  root is then the Merge of Marcolli, Chomsky, and Berwick with copies in place of deletion, limited
  to one accessible term.
* Case is assigned to the positions that the assigner, or its mother, c-commands. Whether a landing
  site receives case then follows from where the assigner is, and the order of movement and case
  assignment is not stated apart.
* What the paper says of binding from a landing site is recorded as the kind of the landing site.
  The paper leaves the account of weak crossover open.
* A possessor binds without c-commanding the pronoun, as the paper assumes.
* The trees leave out what plays no part: the verbal projections that assign no case, and the
  clause below *seem*.

## TODO

* Relative clauses, which adjoin late to a whole determiner phrase, reciprocals, and the English
  headed relatives, which the paper treats as Ā-movement that permits a late determiner.

## References

* [keine-bhatt-2025]
* [marcolli-chomsky-berwick-2025]
* [thoms-heycock-2022]
-/

@[expose] public section

namespace KeineBhatt2025

open Minimalist Relation Examples

/-! ### Merge at a root -/

section Merge

open SyntacticObject Workspace

variable {α : Type*}

/-- (27): a step of Merge has a root among its inputs. Both inputs are roots, or one is a term of
the other, or one is a term of another member of the workspace. A term that merges again stays where
it was, as a copy. -/
inductive RootMerge : Workspace α → Workspace α → Prop
  | external {V W : Workspace α} (h : ExternalMerge V W) : RootMerge V W
  | internal {V W : Workspace α} (h : InternalMerge .copy V W) : RootMerge V W
  | remerge (W : Workspace α) {x n T : SyntacticObject α} (h : n < T) :
    RootMerge (x ::ₘ T ::ₘ W) ((x * n) ::ₘ T ::ₘ W)

variable {V W : Workspace α} {d p q n T : SyntacticObject α}

/-- Merge at a root keeps every term, so nothing is inserted below a determiner already merged
with its noun. -/
theorem RootMerge.terms_le (h : RootMerge V W) : V.terms ≤ W.terms := by
  cases h with
  | external h => exact h.terms_le
  | internal h => exact h.terms_le
  | remerge W h =>
    simp only [terms_cons, terms_mul]
    exact add_le_add_left ((Multiset.le_add_right _ _).trans (Multiset.le_cons_self _ _)) _

/-- Merge at a root is one application of Merge with copies that removes at most one accessible
term, or Internal Merge. -/
theorem rootMerge_iff : RootMerge V W ↔
    (∃ E, E.card ≤ 1 ∧ MergeStep .copy E V W) ∨ InternalMerge .copy V W := by
  constructor
  · rintro (h | h | ⟨U, h⟩)
    · exact .inl ⟨0, by simp, mergeStep_zero_iff.2 h⟩
    · exact .inr h
    · refine .inl ⟨_, (Multiset.card_singleton _).le, mergeStep_singleton_iff.2
        ⟨_, _, _, U, isCut_copy_singleton_iff.2 ⟨h, rfl⟩, rfl, ?_⟩⟩
      rw [mul_comm]
  · rintro (⟨E, hE, h⟩ | h)
    · obtain h0 | h1 : E.card = 0 ∨ E.card = 1 := by omega
      · obtain rfl := Multiset.card_eq_zero.1 h0
        exact .external (mergeStep_zero_iff.1 h)
      · obtain ⟨n, rfl⟩ := Multiset.card_eq_one.1 h1
        obtain ⟨y, T, R, U, hc, rfl, rfl⟩ := mergeStep_singleton_iff.1 h
        obtain ⟨hn, rfl⟩ := isCut_copy_singleton_iff.1 hc
        rw [mul_comm]
        exact .remerge U hn
    · exact .internal h

/-- (39), (58): a noun inside `T` is completed to a determiner phrase merged with `T`. -/
theorem reflTransGen_rootMerge_late (h : n < T) :
    ReflTransGen RootMerge {q, T, p, d} {d * (p * (q * n)) * T} := by
  have h₁ : RootMerge {q, T, p, d} {q * n, T, p, d} := .remerge {p, d} h
  have h₂ : RootMerge {q * n, T, p, d} {p * (q * n), T, d} := by
    have := ExternalMerge.merge {T, d} p (q * n)
    convert RootMerge.external this using 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have h₃ : RootMerge {p * (q * n), T, d} {d * (p * (q * n)), T} := by
    have := ExternalMerge.merge {T} d (p * (q * n))
    convert RootMerge.external this using 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  exact .tail (.tail (.tail (.single h₁) h₂) h₃) (.external (.merge 0 _ _))

end Merge

/-! ### The structures -/

/-- The items of the structures. -/
inductive Item
  /-- the determiner of the moved phrase -/
  | det
  /-- the possessor, an R-expression -/
  | possessor
  /-- the head that introduces the possessor -/
  | poss
  /-- the noun of the moved phrase -/
  | noun
  /-- the pronoun -/
  | pronoun
  /-- the rest of a noun phrase whose possessor is the pronoun -/
  | friend
  /-- a predicate that assigns no case to the moved phrase -/
  | pred
  /-- the head that assigns case to the moved phrase -/
  | assigner
  /-- the complementizer of a question -/
  | comp
  deriving DecidableEq

/-- The planar objects on the items. -/
abbrev Structure := PlanarSyntacticObject Item

/-- An item as a planar object. -/
abbrev leaf (i : Item) : Structure := FreeMagma.of i

/-- (37): the moved phrase. -/
def dp : Structure := leaf .det * (leaf .possessor * (leaf .poss * leaf .noun))

/-- The phrases on the spine of the moved phrase, each of which may be what starts low. -/
def spine : List Structure :=
  [dp, leaf .possessor * (leaf .poss * leaf .noun), leaf .poss * leaf .noun, leaf .noun]

/-- The argument that the movement crosses. -/
def crossed : Pronoun → Structure
  | .argument => leaf .pronoun
  | .inside => leaf .pronoun * leaf .friend

/-- The structure of a movement of `dp` over an argument, with `y` in the position it has left.
Accusative is assigned to that position, and nominative and the case of English subjects to the
landing site. -/
def clause (m : Movement) (p : Pronoun) (y : Structure) : Structure :=
  match m with
  | .accusativeScrambling => dp * (crossed p * (y * leaf .assigner))
  | .nominativeScrambling => dp * (crossed p * (y * leaf .pred)) * leaf .assigner
  | .aMovement => dp * (leaf .assigner * (crossed p * (y * leaf .pred)))
  | .aBarMovement => dp * (leaf .comp * (crossed p * (leaf .assigner * y)))

/-! ### Case and Condition C -/

variable (t : Structure)

/-- (30): the determiner phrase has an occurrence that receives case. -/
def CaseFilter : Prop :=
  ∃ a k : t.toTree.Positions, t.termAt a = dp.toSyntacticObject ∧
    t.termAt k = .leaf .assigner ∧
      (PhraseStructure.CCommands k a ∨ PhraseStructure.CCommands (Order.pred k) a)

instance : Decidable (CaseFilter t) := inferInstanceAs (Decidable (∃ _, _))

/-- The pronoun and the possessor are coindexed. -/
def Coindexed (a b : t.toTree.Positions) : Prop :=
  t.termAt a = .leaf .pronoun ∧ t.termAt b = .leaf .possessor

instance : DecidableRel (Coindexed t) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The binding configuration of the positions of `t`. Condition C consults no domain. -/
abbrev configuration : Binding.Configuration t.toTree.Positions :=
  (t.toTree.configuration fun _ ↦ ∅).comap Subtype.val

/-- (18), (19): the possessor is free at each of its positions. -/
def ConditionC : Prop := ∀ b, ¬ (configuration t).Bound (Coindexed t) b

instance : Decidable (ConditionC t) := inferInstanceAs (Decidable (∀ _, _))

/-- A movement over an argument converges if some phrase can start low so that the determiner
phrase has case and the possessor is free. -/
def Converges (m : Movement) (p : Pronoun) : Prop :=
  ∃ y ∈ spine, CaseFilter (clause m p y) ∧ ConditionC (clause m p y)

instance (m : Movement) (p : Pronoun) : Decidable (Converges m p) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- (38), (39): with the whole phrase low the possessor is bound, and with only the noun low the
phrase has no case. -/
theorem accusativeScrambling_argument :
    ¬ ConditionC (clause .accusativeScrambling .argument dp) ∧
      ¬ CaseFilter (clause .accusativeScrambling .argument (leaf .noun)) := by
  decide

/-- A movement over an argument converges exactly when the pronoun does not c-command the position
left or the landing site receives case. -/
theorem converges_iff (m : Movement) (p : Pronoun) :
    Converges m p ↔ p = .inside ∨ CaseFilter (clause m .argument (leaf .noun)) := by
  cases m <;> cases p <;> decide

/-! ### Crossover -/

/-- The landing sites that are A-positions, from which a phrase binds. -/
def LandsInA (m : Movement) : Prop := m ≠ .aBarMovement

instance : DecidablePred LandsInA := fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- Where the possessor is a quantifier it binds the pronoun, from the landing site. -/
def Licit (m : Movement) (p : Pronoun) (r : Possessor) : Prop :=
  Converges m p ∧ (r = .quantifier → LandsInA m)

instance (m : Movement) (p : Pronoun) (r : Possessor) : Decidable (Licit m p r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The model gives the judgments of the examples. -/
theorem judgment_iff (x : Example) : ∃ m p r, x.movement = some m ∧ x.pronoun = some p ∧
    x.possessor = some r ∧ (x.datum.judgment = .acceptable ↔ Licit m p r) := by
  cases x <;> exact ⟨_, _, _, rfl, rfl, rfl, by decide⟩

/-- (64): accusative scrambling alone has strong crossover without weak crossover. -/
theorem strong_not_weak_iff (m : Movement) :
    ¬ Licit m .argument .quantifier ∧ Licit m .inside .quantifier ↔
      m = .accusativeScrambling := by
  cases m <;> decide

/-! ### Pronunciation -/

/-- (58): the structure with the determiner and the possessor completed late. -/
abbrev late : Structure := clause .nominativeScrambling .argument (leaf .noun)

/-- With copies ordered by c-command, the noun of a phrase completed late is pronounced at both of
its positions. -/
theorem exists_pronounced_cCommands :
    ∃ a b : late.toTree.Positions, a ≠ b ∧ late.termAt a = .leaf .noun ∧ late.chain a b ∧
      a ∈ late.pronounced PhraseStructure.CCommands ∧
        b ∈ late.pronounced PhraseStructure.CCommands := by
  decide

/-- With copies ordered by precedence, the noun is pronounced once. -/
theorem existsUnique_pronounced_precedes :
    ∃ a : late.toTree.Positions,
      (late.termAt a = .leaf .noun ∧
        a ∈ late.pronounced (fun p q ↦ p.val.toList < q.val.toList)) ∧
      ∀ b : late.toTree.Positions, late.termAt b = .leaf .noun →
        b ∈ late.pronounced (fun p q ↦ p.val.toList < q.val.toList) → b = a := by
  decide

end KeineBhatt2025
