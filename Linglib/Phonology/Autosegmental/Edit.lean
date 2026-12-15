/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Basic

/-!
# Adding and erasing an association line

Spreading an autosegment adds an association line, and delinking erases one. Both edits keep the
words of a representation and change one line, read in both orientations; a line out of range,
or one within a tier, is not added. A line can be added to a representation without crossing
exactly when every line between its two tiers lies to one side of it.

## Main definitions

* `AR.addLine X i j p q`: `X` with a line from position `p` of tier `i` to position `q` of
  tier `j`.
* `AR.eraseLine X i j p q`: `X` without that line.
* `AR.detach X i S`: `X` without the lines at the positions of tier `i` in `S`.

## Main results

* `AR.noCrossing_addLine_iff`: adding a line keeps the No-Crossing Constraint if and only if the
  line is comparable to every line between its tiers.

## Implementation notes

Each edit is the representation generated from the words by a relation on positions, the lines
of the original with one line added or taken away. Symmetry and range then come from the general
construction instead of a case split on the pair of tiers each edit touches.
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [DecidableEq ι] (X : AR τ) (i j : ι) (p q : ℕ)

/-- The representation with one more line, from position `p` of tier `i` to position `q` of tier
`j`; a line out of range or within a tier is not added. -/
def addLine : AR τ :=
  fromRel X.word fun i' j' p' q' ↦ X.Link i' j' p' q' ∨ i' = i ∧ j' = j ∧ p' = p ∧ q' = q

/-- The representation without the line from position `p` of tier `i` to position `q` of tier
`j`. -/
def eraseLine : AR τ :=
  fromRel X.word fun i' j' p' q' ↦ X.Link i' j' p' q' ∧ ¬ (i' = i ∧ j' = j ∧ p' = p ∧ q' = q) ∧
    ¬ (i' = j ∧ j' = i ∧ p' = q ∧ q' = p)

/-- The representation without any line at the positions of tier `i` that satisfy `S`. -/
def detach (S : ℕ → Prop) [DecidablePred S] : AR τ :=
  fromRel X.word fun i' j' p' q' ↦
    X.Link i' j' p' q' ∧ ¬ (i' = i ∧ S p') ∧ ¬ (j' = i ∧ S q')

@[simp] theorem word_detach (S : ℕ → Prop) [DecidablePred S] : (X.detach i S).word = X.word := rfl

@[simp] theorem word_addLine : (X.addLine i j p q).word = X.word := rfl

@[simp] theorem word_eraseLine : (X.eraseLine i j p q).word = X.word := rfl

variable {X i j p q} {i' j' : ι} {p' q' : ℕ}

theorem link_addLine : (X.addLine i j p q).Link i' j' p' q' ↔ X.Link i' j' p' q' ∨
    i ≠ j ∧ p < (X.word i).length ∧ q < (X.word j).length ∧
      (i' = i ∧ j' = j ∧ p' = p ∧ q' = q ∨ i' = j ∧ j' = i ∧ p' = q ∧ q' = p) := by
  simp only [addLine, link_fromRel]
  grind [Link.ne, Link.lt_left, Link.lt_right, Link.symm]

theorem link_eraseLine : (X.eraseLine i j p q).Link i' j' p' q' ↔ X.Link i' j' p' q' ∧
    ¬ (i' = i ∧ j' = j ∧ p' = p ∧ q' = q) ∧ ¬ (i' = j ∧ j' = i ∧ p' = q ∧ q' = p) := by
  simp only [eraseLine, link_fromRel]
  grind [Link.ne, Link.lt_left, Link.lt_right, Link.symm]

theorem link_detach {S : ℕ → Prop} [DecidablePred S] : (X.detach i S).Link i' j' p' q' ↔
    X.Link i' j' p' q' ∧ ¬ (i' = i ∧ S p') ∧ ¬ (j' = i ∧ S q') := by
  simp only [detach, link_fromRel]
  grind [Link.ne, Link.lt_left, Link.lt_right, Link.symm]

theorem detach_le {S : ℕ → Prop} [DecidablePred S] : X.detach i S ≤ X :=
  le_iff_link.2 ⟨rfl, fun _ _ _ _ h ↦ (link_detach.1 h).1⟩

theorem le_addLine : X ≤ X.addLine i j p q :=
  le_iff_link.2 ⟨rfl, fun _ _ _ _ h ↦ link_addLine.2 (.inl h)⟩

theorem eraseLine_le : X.eraseLine i j p q ≤ X :=
  le_iff_link.2 ⟨rfl, fun _ _ _ _ h ↦ (link_eraseLine.1 h).1⟩

theorem lines_addLine (hij : i ≠ j) (hp : p < (X.word i).length) (hq : q < (X.word j).length) :
    (X.addLine i j p q).lines i j = insert (p, q) (X.lines i j) := by
  ext ⟨r, s⟩
  simp [mem_lines, link_addLine, hij, hp, hq, or_comm]

theorem lines_addLine_of_ne (h : ¬ (i' = i ∧ j' = j)) (h' : ¬ (i' = j ∧ j' = i)) :
    (X.addLine i j p q).lines i' j' = X.lines i' j' := by
  ext ⟨r, s⟩
  rw [mem_lines, mem_lines, link_addLine]
  tauto

/-- A line can be added without crossing exactly when every line between its two tiers lies to
one side of it. -/
theorem noCrossing_addLine_iff (hij : i ≠ j) (hp : p < (X.word i).length)
    (hq : q < (X.word j).length) : (X.addLine i j p q).NoCrossing ↔
      X.NoCrossing ∧ ∀ l ∈ X.lines i j, (p, q) ≤ l ∨ l ≤ (p, q) := by
  have hl := congrArg (fun s : Finset (ℕ × ℕ) ↦ (s : Set (ℕ × ℕ))) (lines_addLine hij hp hq)
  simp only [Finset.coe_insert] at hl
  refine ⟨fun h ↦ ⟨h.anti le_addLine, fun l hl' ↦ ?_⟩, fun ⟨h, hc⟩ i' j' ↦ ?_⟩
  · exact (hl ▸ h i j).total (Set.mem_insert ..) (Set.mem_insert_of_mem _ hl')
  have key := hl ▸ (h i j).insert fun l hl' _ ↦ hc l hl'
  by_cases h₁ : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h₁
    exact key
  by_cases h₂ : i' = j ∧ j' = i
  · obtain ⟨rfl, rfl⟩ := h₂
    exact isChain_lines_comm.1 key
  · rw [lines_addLine_of_ne h₁ h₂]
    exact h i' j'

end Autosegmental.AR
