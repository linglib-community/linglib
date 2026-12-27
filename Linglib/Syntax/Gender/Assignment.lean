/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Restrict
public import Mathlib.Logic.Function.Basic

/-!
# Gender assignment systems

An assignment system gives each noun of a language its gender from what the noun means and from
its form. Its semantic rules are a partial function of the meaning and its formal rules,
morphological or phonological, a function of the form. The semantic rules take precedence, and the
formal rules decide the nouns they leave, the semantic residue.

The nouns the semantic rules cover are the semantic core. On the core, gender is a function of
meaning, so whether meaning determines the gender of every noun, as it does in a strict semantic
system such as that of Tamil, is a question about the residue alone. The two kinds of rules overlap
on the nouns of the core whose form would give them the gender their meaning does, and form
determines gender outright when they overlap on the whole core. No language is known whose
semantic core is empty, and none with both kinds of rules in which they do not overlap.

## Main definitions

* `Gender.IsNatural`: a noun's gender is the one a semantic rule gives its meaning.
* `Gender.AssignmentSystem`: the semantic rules and the formal rules of a language.
* `Gender.AssignmentSystem.assign`: the gender a system gives a noun.
* `Gender.AssignmentSystem.semanticCore`: the nouns the semantic rules cover.
* `Gender.AssignmentSystem.overlap`: the nouns to which both kinds of rules give one gender.

## Main results

* `Gender.AssignmentSystem.factorsThrough_sem_iff`: meaning determines gender exactly when it
  determines what the formal rules give the semantic residue.
* `Gender.AssignmentSystem.assign_eq_formal_comp_iff`: gender is what the formal rules give every
  noun exactly when the two kinds of rules overlap on the whole semantic core.
* `Gender.AssignmentSystem.isNatural_iff_mem_semanticCore`: the nouns with natural gender are
  those of the semantic core.

## Implementation notes

The system is typed by the meaning `σ` its semantic rules read and the form `φ` its formal
rules read; a language's language file supplies the maps from nouns to both. Several rules of one
kind applying in order are one partial function, the first defined value
(`List.findSome?`). The formal rules are total, a default gender being their last clause, so a
system with no formal rules has a constant one.

A formal rule that overrides a semantic one, as the German diminutives make *Männchen* 'little man'
neuter, is outside these systems.

A strict semantic system is not a separate definition: it is one whose `assign` factors through
the meaning. Constant formal rules suffice for that and are not necessary, since formal rules may
distinguish forms that no two nouns of the residue with one meaning have.

## References

* [corbett-1991]
* [dahl-2000]
* [kramer-2015]
-/

@[expose] public section

namespace Gender

section Natural

variable {N σ G : Type*}

/-- A noun's gender is natural when the semantic rule assigns it to the noun's meaning. -/
def IsNatural (rule : σ → Option G) (sem : N → σ) (gender : N → G) (n : N) : Prop :=
  rule (sem n) = some (gender n)

instance [DecidableEq G] (rule : σ → Option G) (sem : N → σ) (gender : N → G) :
    DecidablePred (IsNatural rule sem gender) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

end Natural

/-- An assignment system consists of the semantic rules and the formal rules. -/
structure AssignmentSystem (σ φ G : Type*) where
  /-- The semantic rules, the gender they give a meaning where they apply. -/
  semantic : σ → Option G
  /-- The formal rules, the gender they give a form. -/
  formal : φ → G

namespace AssignmentSystem

variable {N σ φ G : Type*} (A : AssignmentSystem σ φ G) (sem : N → σ) (form : N → φ)

/-- The gender of a noun is the one the semantic rules give its meaning where they apply, and
otherwise the one the formal rules give its form. -/
def assign (n : N) : G := (A.semantic (sem n)).getD (A.formal (form n))

/-- The semantic core is the set of nouns the semantic rules cover. -/
def semanticCore : Set N := {n | (A.semantic (sem n)).isSome}

/-- The two kinds of rules overlap on the nouns whose form would give them the gender the semantic
rules do. -/
def overlap : Set N := {n | A.semantic (sem n) = some (A.formal (form n))}

instance : DecidablePred (· ∈ A.semanticCore sem) :=
  fun n ↦ inferInstanceAs (Decidable ((A.semantic (sem n)).isSome = true))

instance [DecidableEq G] : DecidablePred (· ∈ A.overlap sem form) :=
  fun n ↦ inferInstanceAs (Decidable (A.semantic (sem n) = some (A.formal (form n))))

variable {A sem form} {n : N} {g : G}

/-- The semantic rules decide the nouns they cover. -/
theorem assign_of_semantic (hs : A.semantic (sem n) = some g) : A.assign sem form n = g := by
  simp [assign, hs]

/-- The formal rules decide in the semantic residue. -/
theorem assign_of_semantic_eq_none (h : A.semantic (sem n) = none) :
    A.assign sem form n = A.formal (form n) := by
  simp [assign, h]

theorem overlap_subset_semanticCore : A.overlap sem form ⊆ A.semanticCore sem :=
  fun n (hn : _ = _) ↦ by simp [semanticCore, hn]

theorem assign_eq_formal_iff :
    A.assign sem form n = A.formal (form n) ↔
      (n ∈ A.semanticCore sem → n ∈ A.overlap sem form) := by
  cases hs : A.semantic (sem n) <;> simp [assign, semanticCore, overlap, hs]

/-- Gender is what the formal rules give every noun exactly when the two kinds of rules overlap on
the whole semantic core. -/
theorem assign_eq_formal_comp_iff :
    A.assign sem form = A.formal ∘ form ↔ A.semanticCore sem ⊆ A.overlap sem form :=
  funext_iff.trans <| forall_congr' fun _ ↦ assign_eq_formal_iff

/-- Gender is a function of meaning on the semantic core. -/
theorem factorsThrough_semanticCore :
    ((A.semanticCore sem).domRestrict (A.assign sem form)).FactorsThrough
      ((A.semanticCore sem).domRestrict sem) :=
  fun a b hab ↦ by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 b.2
    have hab' : sem a = sem b := hab
    simp only [Set.domRestrict_apply, assign, hab', hg, Option.getD_some]

/-- Meaning determines gender exactly when it determines what the formal rules give the semantic
residue. -/
theorem factorsThrough_sem_iff :
    (A.assign sem form).FactorsThrough sem ↔
      ((A.semanticCore sem)ᶜ.domRestrict (A.formal ∘ form)).FactorsThrough
        ((A.semanticCore sem)ᶜ.domRestrict sem) := by
  have key {n} (hn : n ∉ A.semanticCore sem) : A.assign sem form n = A.formal (form n) :=
    assign_eq_formal_iff.2 (absurd · hn)
  refine ⟨fun h a b hab ↦ (key a.2).symm.trans ((h hab).trans (key b.2)), fun h a b hab ↦ ?_⟩
  by_cases hb : b ∈ A.semanticCore sem
  · have ha : a ∈ A.semanticCore sem := by simpa [semanticCore, hab] using hb
    exact factorsThrough_semanticCore (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  · have ha : a ∉ A.semanticCore sem := by simpa [semanticCore, hab] using hb
    rw [key ha, key hb]
    exact h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab

/-- A noun's gender is natural exactly when the noun lies in the semantic core. -/
theorem isNatural_iff_mem_semanticCore (n : N) :
    IsNatural A.semantic sem (A.assign sem form) n ↔ n ∈ A.semanticCore sem := by
  cases hs : A.semantic (sem n) <;> simp [IsNatural, semanticCore, assign, hs]

end AssignmentSystem

end Gender
