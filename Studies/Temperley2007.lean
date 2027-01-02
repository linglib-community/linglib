module

public import Linglib.Core.Order.ParentMap
public import Linglib.Data.Statistics.Temperley2007
public import Linglib.Syntax.WordOrder.ArcLength
public import Mathlib.Data.Fin.VecNotation
public import Studies.Hawkins1994

/-!
# Temperley (2007): Minimization of Dependency Length in Written English

Temperley derives preferences among constituent orders from the minimization of dependency length,
the distance in words between a head and its dependent. If a word has several dependents on one
side, the total length is least when the shorter phrases stand closer to the word. In head-first
languages this puts short phrases before long ones, in head-last languages long before short.

Hawkins's theory of Early Immediate Constituents prefers the orders with the shortest recognition
domain, the stretch of words from the one that constructs the first constituent to the one that
constructs the last. The two theories are compared on three points.

* For a head with three dependents after it, the recognition domain is the same whichever of the
  first two comes first, while the total dependency length is less with the shorter one first.
  Hawkins's left-to-right ratio then favors the shorter one too.
* The preference for long phrases before short ones in head-last languages follows from dependency
  length by the same reasoning as its mirror image.
* In Turkish, a head-first and a head-last noun phrase may come in either order before the verb.
  The recognition domain is shorter with the head-last one first, whatever their lengths. In the
  paper's two examples the total dependency length is less with the longer one first. Hawkins's
  counts bear out neither: in both situations the order with the longer dependencies is the more
  frequent, and overall the order with the longer recognition domain is.

## Implementation notes

* Dependency trees are parent maps and dependency length is the library's `totalLength` of an
  arrangement. It includes the dependencies inside the phrases, which the compared orders share and
  the paper's figures leave out. Inside a phrase every word depends on the head of the phrase.
* A phrase enters a recognition domain as Hawkins's immediate constituent, given by its words before
  and after its head.

## References

* [temperley-2007]
* [hawkins-1994]
-/

@[expose] public section

namespace Temperley2007

open Finset Hawkins1994 WordOrder

/-! ### Phrases as immediate constituents -/

section Constituent

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableLE α] {n : ℕ}

/-- The phrase of `w` as an immediate constituent: its words before and after `w`, which
constructs it. -/
def constituent (σ : Arrangement α n) (w : α) : IC :=
  ⟨#{x | w ≤ x ∧ σ x < σ w}, #{x | w ≤ x ∧ σ w < σ x}⟩

end Constituent

/-! ### Two dependents, (21) and (22) -/

/-- The tree of (21): a head, a phrase `A` of two words, and a phrase `B` of six. -/
abbrev twoDependents : ParentMap (Fin 9) := ⟨![0, 0, 1, 0, 3, 3, 3, 3, 3], 0, by decide⟩

/-- (21): the short phrase first. -/
abbrev ex21 : Arrangement twoDependents 9 := twoDependents.equiv

/-- (22): the long phrase first. -/
def ex22 : Arrangement twoDependents 9 :=
  twoDependents.equiv.trans
    ⟨![0, 7, 8, 1, 2, 3, 4, 5, 6], ![0, 3, 4, 5, 6, 7, 8, 1, 2], by decide, by decide⟩

private theorem ncard_Ici {V : Type*} [Fintype V] [DecidableEq V] {T : ParentMap V} (v : T) :
    (Set.Ici v).ncard = #{x | v ≤ x} := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; simp

/-- DLMR 3, p. 315, at (21) and (22): dependencies are shorter with the shorter phrase closer to the
head. -/
theorem totalLength_ex21_lt_ex22 : ex21.totalLength < ex22.totalLength := by
  have hs : ∀ ⦃v w : twoDependents⦄, 0 ⋖ v → 0 ⋖ w → ex21 v < ex21 w →
      (Set.Ici v).ncard ≤ (Set.Ici w).ncard := by simp only [ncard_Ici]; decide
  have h₁ : ex21.IsProjective := by decide
  have h₂ : ex22.IsProjective := by decide
  refine (Arrangement.totalLength_le_of_reorder (h := 0) h₁ h₂ (by decide) (by decide) (by decide)
    (by decide) hs).lt_of_ne' fun e ↦ ?_
  have := (Arrangement.totalLength_eq_iff_of_reorder (h := 0) h₁ h₂ (by decide) (by decide)
    (by decide) (by decide) hs).1 e
  revert this
  simp only [ncard_Ici]
  decide

-- p. 323: before the head, the longer phrase comes first "by exactly the same reasoning"
theorem totalLength_mirror_ex21_lt_ex22 : ex21.mirror.totalLength < ex22.mirror.totalLength := by
  simpa only [Arrangement.totalLength_mirror] using totalLength_ex21_lt_ex22

/-! ### Three dependents, (34) and (35) -/

/-- P. 321: the ratio of constituents to words does not depend on the order of the constituents
between the first and the last. -/
theorem icToWord_perm_middle (c d : IC) {l l' : List IC} (h : l.Perm l') :
    icToWord (c :: l ++ [d]) = icToWord (c :: l' ++ [d]) := by
  have hp : (c :: l ++ [d]).Perm (c :: l' ++ [d]) := (h.cons c).append_right _
  exact ((icToWord_le_icToWord_iff hp.symm (by simp) (by simp)).2 (by simp)).antisymm
    ((icToWord_le_icToWord_iff hp (by simp) (by simp)).2 (by simp))

/-- Note 12: after a head, the left-to-right ratio of three constituents constructed by their first
word is higher with the shorter of the first two first. -/
theorem leftToRight_lt_leftToRight_iff (a b c : ℕ) :
    leftToRight [⟨0, 0⟩, ⟨0, b⟩, ⟨0, a⟩, ⟨0, c⟩] <
      leftToRight [⟨0, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩] ↔ a < b := by
  have key (a b : ℕ) : leftToRight [⟨0, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩] =
      (1 + 2 / (a + 2) + 3 / (a + b + 3) + 4 / (a + b + 4)) / 4 := by
    have h₁ : wordsUpTo [⟨0, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩] 1 = 1 := by
      simp [wordsUpTo_eq, IC.words]
    have h₂ : wordsUpTo [⟨0, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩] 2 = a + 2 := by
      simp [wordsUpTo_eq, IC.words]; omega
    have h₃ : wordsUpTo [⟨0, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩] 3 = a + b + 3 := by
      simp [wordsUpTo_eq, IC.words]; omega
    have h₄ : wordsUpTo [⟨0, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩] 4 = a + b + 4 := by
      simp [wordsUpTo_eq, IC.words]; omega
    norm_num [leftToRight, Finset.sum_range_succ, h₁, h₂, h₃, h₄]
  rw [key, key, add_comm (b : ℚ) a, div_lt_div_iff_of_pos_right four_pos, add_lt_add_iff_right,
    add_lt_add_iff_right, add_lt_add_iff_left, div_lt_div_iff_of_pos_left two_pos (by positivity)
    (by positivity), add_lt_add_iff_right, Nat.cast_lt]

/-- The tree of (34): a head and phrases `C1`, `C2`, and `C3` of one, three, and two words. -/
abbrev threeDependents : ParentMap (Fin 7) := ⟨![0, 0, 0, 2, 2, 0, 5], 0, by decide⟩

/-- (34): the order `C1`, `C2`, `C3`. -/
abbrev ex34 : Arrangement threeDependents 7 := threeDependents.equiv

/-- (35): the order `C2`, `C1`, `C3`. -/
def ex35 : Arrangement threeDependents 7 :=
  threeDependents.equiv.trans ⟨![0, 4, 1, 2, 3, 5, 6], ![0, 2, 3, 4, 1, 5, 6], by decide, by decide⟩

/-- P. 321: (34) has the shorter dependencies, and its ratio of constituents to words is that of
(35). -/
theorem ex34_ex35 : ex34.totalLength < ex35.totalLength ∧
    icToWord [⟨0, 0⟩, constituent ex34 1, constituent ex34 2, constituent ex34 5] =
      icToWord [⟨0, 0⟩, constituent ex35 2, constituent ex35 1, constituent ex35 5] := by
  refine ⟨by decide, ?_⟩
  rw [show constituent ex35 2 = constituent ex34 2 by decide,
    show constituent ex35 1 = constituent ex34 1 by decide,
    show constituent ex35 5 = constituent ex34 5 by decide]
  exact icToWord_perm_middle _ _ (.swap _ _ [])

/-! ### Turkish, Figure 2 and Table 1 -/

/-- P. 323: before a verb, the recognition domain prefers a head-last noun phrase before a
head-first one, whatever the number `m` of words after the head of the head-first one and the
number `n` of words before the head of the head-last one. -/
theorem icToWord_lt_of_headLast_first (m : ℕ) {n : ℕ} (hn : 0 < n) :
    icToWord [⟨0, m⟩, ⟨n, 0⟩, ⟨0, 0⟩] < icToWord [⟨n, 0⟩, ⟨0, m⟩, ⟨0, 0⟩] :=
  lt_of_not_ge <| (icToWord_le_icToWord_iff (.swap _ _ _) (by simp) (by simp)).not.2 (by simpa using hn.ne')

/-- The tree of Figure 2: the verb is word 7, the head-first noun phrase begins with its head, word
0, and the head-last one ends with its head, word 6. -/
def clause : Lengths → ParentMap (Fin 8)
  | .mNPLonger => ⟨![7, 0, 0, 0, 0, 6, 7, 7], 7, by decide⟩
  | .nPmLonger => ⟨![7, 0, 6, 6, 6, 6, 7, 7], 7, by decide⟩

/-- The arrangements of Figure 2. -/
def fig2 : (l : Lengths) → Order → Arrangement (clause l) 8
  | l, .mNPFirst => (clause l).equiv
  | .mNPLonger, .nPmFirst => (clause .mNPLonger).equiv.trans
      ⟨![2, 3, 4, 5, 6, 0, 1, 7], ![5, 6, 0, 1, 2, 3, 4, 7], by decide, by decide⟩
  | .nPmLonger, .nPmFirst => (clause .nPmLonger).equiv.trans
      ⟨![5, 6, 0, 1, 2, 3, 4, 7], ![2, 3, 4, 5, 6, 0, 1, 7], by decide, by decide⟩

/-- The constituents of the verb phrase in the order of Figure 2. -/
def verbPhrase (l : Lengths) : Order → List IC
  | .mNPFirst => [constituent (fig2 l .mNPFirst) (0 : clause l),
      constituent (fig2 l .mNPFirst) (6 : clause l), ⟨0, 0⟩]
  | .nPmFirst => [constituent (fig2 l .nPmFirst) (6 : clause l),
      constituent (fig2 l .nPmFirst) (0 : clause l), ⟨0, 0⟩]

theorem domain_turkish (l : Lengths) (o : Order) :
    (recognitionDomain (verbPhrase l o)).ncard = (turkish l o).domain := by
  have h := card_recognitionDomain_add (l := verbPhrase l o) (by cases o <;> simp [verbPhrase])
  have e : verbPhrase l o = match l, o with
      | .mNPLonger, .mNPFirst => [⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 0⟩]
      | .mNPLonger, .nPmFirst => [⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩]
      | .nPmLonger, .mNPFirst => [⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 0⟩]
      | .nPmLonger, .nPmFirst => [⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩] := by
    cases l <;> cases o <;> decide
  cases l <;> cases o <;> simp only [e] at h ⊢ <;> simpa [IC.words, turkish] using h

/-- Table 1: dependency length favors the head-first noun phrase first exactly when it is the
longer. -/
theorem totalLength_turkish (l : Lengths) :
    ((fig2 l .mNPFirst).totalLength < (fig2 l .nPmFirst).totalLength ↔ l = .mNPLonger) ∧
      ((fig2 l .mNPFirst).totalLength < (fig2 l .nPmFirst).totalLength ↔
        (turkish l .mNPFirst).dependencyLength < (turkish l .nPmFirst).dependencyLength) := by
  cases l <;> decide

/-- P. 323: in both situations the order with the shorter dependencies is the less frequent, and
overall the order with the shorter recognition domain is. -/
theorem occurrences_turkish :
    (∀ l, (turkish l .mNPFirst).occurrences < (turkish l .nPmFirst).occurrences ↔
      (fig2 l .mNPFirst).totalLength < (fig2 l .nPmFirst).totalLength) ∧
      (∀ l, (turkish l .nPmFirst).domain < (turkish l .mNPFirst).domain) ∧
      (turkishOverall .nPmFirst).occurrences < (turkishOverall .mNPFirst).occurrences := by
  refine ⟨fun l ↦ ?_, by decide, by decide⟩
  cases l <;> decide

end Temperley2007
