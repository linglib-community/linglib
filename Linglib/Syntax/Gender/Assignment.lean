/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Basic

/-!
# Gender assignment

A language assigns its nouns their genders by ordered rules. A semantic rule reads what a noun
means and a formal rule reads its form, its derivation, declension, or sound shape. A rule gives a
gender to the nouns it applies to, and a noun has the gender given by the first rule that applies
to it. In Russian the rule for sex precedes those for declension, so *djadja* 'uncle' is masculine
though its declension is that of feminines. In German the rule for diminutives precedes the one
for sex, so *Mädchen* 'girl' is neuter.

Each kind of rule taken alone also gives genders to some of the nouns. The semantic core is the
set of nouns to which the semantic rules give one, and the two kinds overlap on the nouns to which
they give the same one. The order between a semantic and a formal rule matters only for a noun to
which the two kinds give different genders. No language is known whose semantic core is empty, and
none with both kinds of rules in which they do not overlap.

## Main definitions

* `Gender.AssignmentRule`: a semantic or a formal rule.
* `Gender.AssignmentRule.assign`: the gender given by the first of a list of rules that applies.
* `Gender.AssignmentRule.semanticAssign`, `Gender.AssignmentRule.formalAssign`: the gender given
  by the rules of one kind alone.
* `Gender.AssignmentRule.semanticCore`: the nouns to which the semantic rules give a gender.
* `Gender.AssignmentRule.overlap`: the nouns to which both kinds of rules give one gender.

## Main results

* `Gender.AssignmentRule.assign_eq_or`: the gender of a noun is the one given by one kind of rule,
  or where that kind gives none, by the other.
* `Gender.AssignmentRule.assign_congr`: two orders of the rules that agree within each kind give a
  noun different genders only if the two kinds do.

## Implementation notes

The rules are typed by the meaning `σ` and the form `φ` they read, and a language file supplies
the maps from nouns to both. A default gender is a last rule that applies to every noun. It is
stated as a formal rule, so that the semantic core holds only the nouns whose meaning some rule
mentions.

## References

* [corbett-1991]
* [dahl-2000]
-/

@[expose] public section

namespace Gender

/-- An assignment rule gives a gender to the nouns it applies to, reading their meaning in `σ` or
their form in `φ`. -/
inductive AssignmentRule (σ φ G : Type*) where
  /-- A semantic rule reads the meaning of a noun. -/
  | semantic (r : σ → Option G)
  /-- A formal rule reads the form of a noun. -/
  | formal (r : φ → Option G)

namespace AssignmentRule

variable {N σ φ G : Type*}

/-- The gender a rule gives a noun of meaning `s` and form `f`, if it applies. -/
def apply : AssignmentRule σ φ G → σ → φ → Option G
  | semantic r, s, _ => r s
  | formal r, _, f => r f

/-- The gender given by the first rule that applies. -/
def assign (rs : List (AssignmentRule σ φ G)) (s : σ) (f : φ) : Option G :=
  rs.findSome? (·.apply s f)

/-- The gender given by the first semantic rule that applies. -/
def semanticAssign (rs : List (AssignmentRule σ φ G)) (s : σ) : Option G :=
  rs.findSome? fun
    | semantic r => r s
    | formal _ => none

/-- The gender given by the first formal rule that applies. -/
def formalAssign (rs : List (AssignmentRule σ φ G)) (f : φ) : Option G :=
  rs.findSome? fun
    | semantic _ => none
    | formal r => r f

variable {rs rs' : List (AssignmentRule σ φ G)} {s : σ} {f : φ} {g : G}

@[simp] theorem assign_nil : assign ([] : List (AssignmentRule σ φ G)) s f = none := rfl

theorem assign_cons (r : AssignmentRule σ φ G) :
    assign (r :: rs) s f = (r.apply s f).or (assign rs s f) := by
  cases h : r.apply s f <;> simp [assign, h]

theorem assign_append : assign (rs ++ rs') s f = (assign rs s f).or (assign rs' s f) := by
  simp [assign, List.findSome?_append]

@[simp] theorem semanticAssign_semantic_cons (r : σ → Option G) :
    semanticAssign (semantic r :: rs) s = (r s).or (semanticAssign rs s) := by
  cases h : r s <;> simp [semanticAssign, h]

@[simp] theorem semanticAssign_formal_cons (r : φ → Option G) :
    semanticAssign (formal r :: rs) s = semanticAssign rs s := rfl

@[simp] theorem formalAssign_semantic_cons (r : σ → Option G) :
    formalAssign (semantic r :: rs) f = formalAssign rs f := rfl

@[simp] theorem formalAssign_formal_cons (r : φ → Option G) :
    formalAssign (formal r :: rs) f = (r f).or (formalAssign rs f) := by
  cases h : r f <;> simp [formalAssign, h]

/-- The gender of a noun is the one given by one kind of rule or, where that kind gives none, the
one given by the other. -/
theorem assign_eq_or (rs : List (AssignmentRule σ φ G)) (s : σ) (f : φ) :
    assign rs s f = (semanticAssign rs s).or (formalAssign rs f) ∨
      assign rs s f = (formalAssign rs f).or (semanticAssign rs s) := by
  induction rs with
  | nil => exact .inl rfl
  | cons r rs ih =>
    cases r with
    | semantic r => cases h : r s <;> simp [assign_cons, apply, h, ih]
    | formal r => cases h : r f <;> simp [assign_cons, apply, h, ih]

theorem assign_of_semanticAssign_eq_none (h : semanticAssign rs s = none) :
    assign rs s f = formalAssign rs f := by
  simpa [h] using assign_eq_or rs s f

theorem assign_of_formalAssign_eq_none (h : formalAssign rs f = none) :
    assign rs s f = semanticAssign rs s := by
  simpa [h] using assign_eq_or rs s f

/-- Two orders of the rules that agree within each kind give a noun one gender unless the semantic
and the formal rules give it different ones. -/
theorem assign_congr (hs : semanticAssign rs s = semanticAssign rs' s)
    (hf : formalAssign rs f = formalAssign rs' f)
    (h : ∀ g ∈ semanticAssign rs s, ∀ g' ∈ formalAssign rs f, g = g') :
    assign rs s f = assign rs' s f := by
  have h₁ := assign_eq_or rs s f
  have h₂ := assign_eq_or rs' s f
  rw [← hs, ← hf] at h₂
  clear hs hf
  generalize semanticAssign rs s = a, formalAssign rs f = b at h h₁ h₂
  cases a <;> cases b <;> simp_all

variable (rs) (sem : N → σ) (form : N → φ)

/-- The semantic core is the set of nouns to which the semantic rules give a gender. -/
def semanticCore : Set N := {n | (semanticAssign rs (sem n)).isSome}

/-- The two kinds of rules overlap on the nouns to which they give the same gender. -/
def overlap : Set N := {n | ∃ g ∈ semanticAssign rs (sem n), g ∈ formalAssign rs (form n)}

instance : DecidablePred (· ∈ semanticCore rs sem) :=
  fun n ↦ inferInstanceAs (Decidable ((semanticAssign rs (sem n)).isSome = true))

instance [DecidableEq G] : DecidablePred (· ∈ overlap rs sem form) :=
  fun n ↦ inferInstanceAs <|
    Decidable (∃ g ∈ semanticAssign rs (sem n), g ∈ formalAssign rs (form n))

variable {rs sem form} {n : N}

theorem overlap_subset_semanticCore : overlap rs sem form ⊆ semanticCore rs sem :=
  fun _ ⟨_, hg, _⟩ ↦ Option.isSome_iff_exists.2 ⟨_, hg⟩

/-- Where the two kinds of rules overlap, the gender of a noun is the one both give, whatever the
order of the rules. -/
theorem assign_eq_semanticAssign_of_mem_overlap (h : n ∈ overlap rs sem form) :
    assign rs (sem n) (form n) = semanticAssign rs (sem n) := by
  obtain ⟨g, hs, hf⟩ := h
  rw [Option.mem_def] at hs hf
  simpa [hs, hf] using assign_eq_or rs (sem n) (form n)

end AssignmentRule

end Gender
