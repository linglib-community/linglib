/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Case.Assignment

/-!
# Dependent case

*Dependent case* is structural case assigned by the arrangement of the noun phrases of a domain.
Case that a lexical head has valued is kept. Otherwise a noun phrase with a distinct caseless one
below it takes the high case of the domain, one with a caseless one above it takes the low case, and
whatever remains takes the elsewhere case. The two dependent rules read the same configuration, so a
domain that has both marks the two noun phrases of a transitive clause at once.

Which of the dependent rules a domain has decides its alignment. A domain with the low case only is
accusative, and one with the high case only is ergative.

## Main definitions

* `DependentCase.Rules`: the rules of a domain, its high, low, and elsewhere case.
* `DependentCase.Rules.dependent`, `DependentCase.Rules.elsewhere`,
  `DependentCase.Rules.toCaseRule`: the dependent rules, the elsewhere rule, and the two as one case
  rule.
* `DependentCase.Rules.assign`: the case the rules give a list of noun phrases, highest first.

## Main results

* `DependentCase.Rules.toCaseRule_pass_of_mem`: what the rules give a noun phrase, under any
  relation of height.
* `DependentCase.Rules.dependent_eq_or_comm_iff`: when the order of the two dependent rules matters.
* `DependentCase.Rules.map_assign`: the assignment commutes with a renaming of the cases.

## Implementation notes

The cases are of any type, since a grammar names its own: Georgian has a dative where another
language has an accusative, and an account may take its cases from a syntactic theory.

Height is the study's relation (`CaseRule.pass`), c-command in the accounts that state these rules.
The rules are generic in what a noun phrase is, so a cyclic grammar can run them domain by domain.

A noun phrase with a caseless one on each side meets the description of both dependent rules, and
`Rules.dependent` gives it the high case. No source orders the two. Baker raises the question for
Diyari, where the goal of a ditransitive clause stands between the agent and the theme and is
accusative, and answers it by the domains, which leave no noun phrase newly between two others. The
order matters only for rules with two different dependent cases.

## References

* [marantz-1991]
* [baker-2015]
-/

@[expose] public section

namespace DependentCase

open Case CaseRule FeatureSlot

variable {ι κ κ' : Type*}

/-! ### Rules -/

/-- The rules of one domain: the case of a noun phrase above a distinct caseless one in it, the
case of one below, and the elsewhere case. -/
structure Rules (κ : Type*) where
  /-- The case of a noun phrase above a distinct caseless one in the domain. -/
  high : Option κ := none
  /-- The case of a noun phrase below one. -/
  low : Option κ := none
  /-- The elsewhere case. -/
  unmarked : Option κ := none
  deriving DecidableEq, Repr

namespace Rules

/-- The rules under other names for the cases. -/
def map (g : κ → κ') (r : Rules κ) : Rules κ' :=
  ⟨r.high.map g, r.low.map g, r.unmarked.map g⟩

variable (r : Rules κ)

/-- The dependent rules: the high case for a noun phrase with a caseless one below it, otherwise
the low case for one with a caseless one above it. -/
def dependent : CaseRule (κ × Mechanism) := fun a b ↦
  ((upward r.high a b).or (downward r.low a b)).map (·, .dependent)

/-- The elsewhere case, whatever surrounds the noun phrase. -/
def elsewhere : CaseRule (κ × Mechanism) := fun _ _ ↦ r.unmarked.map (·, .unmarked)

/-- The disjunctive hierarchy as one rule: the dependent rules where they apply, and otherwise the
elsewhere case. -/
def toCaseRule : CaseRule (κ × Mechanism) := fun a b ↦ (r.dependent a b).or (r.elsewhere a b)

/-- Which dependent rule comes first matters exactly for a noun phrase with a caseless one on each
side, under rules with two different dependent cases. -/
theorem dependent_eq_or_comm_iff {a b : ℕ} : r.dependent a b =
    ((downward r.low a b).or (upward r.high a b)).map (·, .dependent) ↔
      a = 0 ∨ b = 0 ∨ r.high = none ∨ r.low = none ∨ r.high = r.low := by
  obtain ⟨_ | hi, _ | lo, un⟩ := r <;> rcases a with _ | a <;> rcases b with _ | b <;>
    simp [dependent, upward, downward]

/-! ### The passes -/

section Pass

variable [DecidableEq ι] {lt : ι → ι → Prop} [DecidableRel lt] {D : Finset ι}
  {s : ι → FeatureSlot (κ × Mechanism)} {x : ι}

/-- The dependent rules and then the elsewhere case are the hierarchy in one pass. -/
theorem elsewhere_pass_dependent_pass :
    r.elsewhere.pass lt D (r.dependent.pass lt D s) = r.toCaseRule.pass lt D s :=
  pass_const_pass r.dependent _ D s

/-- An unvalued noun phrase of the domain takes the high case if a caseless one stands below it,
otherwise the low case if one stands above it, and otherwise the elsewhere case. -/
theorem toCaseRule_pass_of_mem (hx : x ∈ D) (hs : s x = .unvalued) : r.toCaseRule.pass lt D s x =
    .offer ((((if ∃ y ∈ caseless D s, lt x y then r.high else none).or
      (if ∃ y ∈ caseless D s, lt y x then r.low else none)).map (·, .dependent)).or
        (r.unmarked.map (·, .unmarked))) := by
  rw [pass_of_mem hx hs]
  simp only [toCaseRule, dependent, elsewhere, upward_apply, downward_apply, Finset.card_pos,
    Finset.filter_nonempty_iff]

end Pass

/-! ### The one-domain algorithm -/

section Assign

variable [DecidableEq ι]

/-- Case for the distinct noun phrases `xs`, listed from the highest down, `lex` giving the case a
lexical head has valued: the dependent rules, then the elsewhere case. -/
def assign (lex : ι → Option κ) (xs : List ι) : ι → FeatureSlot (κ × Mechanism) :=
  r.toCaseRule.pass (xs.idxOf ⁻¹'o (· < ·)) xs.toFinset (lexical fun x ↦ .offer (lex x))

/-- A noun phrase a lexical head has valued keeps its case. -/
theorem assign_of_lexical {lex : ι → Option κ} (xs : List ι) {x : ι} {c : κ}
    (hl : lex x = some c) : r.assign lex xs x = .valued (c, .lexical) :=
  CaseRule.pass_of_valued (by simp [lexical, hl])

/-- A noun phrase no lexical head has valued takes what the hierarchy says of the ones without
lexical case before it and after it. -/
theorem assign_getElem {lex : ι → Option κ} {xs : List ι} (hxs : xs.Nodup) {i : ℕ}
    (hi : i < xs.length) (hl : lex xs[i] = none) : r.assign lex xs xs[i] =
      .offer (r.toCaseRule ((xs.take i).countP fun y ↦ lex y = none)
        ((xs.drop (i + 1)).countP fun y ↦ lex y = none)) := by
  rw [assign, pass_getElem _ hxs.pairwise_idxOf_lt hi (by simp [lexical, hl])]
  simp [lexical]

/-- The assignment commutes with a renaming of the cases. -/
theorem map_assign (g : κ → κ') (lex : ι → Option κ) (xs : List ι) (x : ι) :
    (r.assign lex xs x).map (Prod.map g id) =
      (r.map g).assign (fun y ↦ (lex y).map g) xs x := by
  have hr : (fun a b ↦ (r.toCaseRule a b).map (Prod.map g id)) = (r.map g).toCaseRule := by
    funext a b
    obtain ⟨_ | hi, _ | lo, _ | un⟩ := r <;> rcases a with _ | a <;> rcases b with _ | b <;> rfl
  have hl : (fun y ↦ (lexical (fun z ↦ .offer (lex z)) y).map (Prod.map g id)) =
      lexical fun y ↦ .offer ((lex y).map g) := by
    funext y
    cases h : lex y <;> simp [lexical, h]
  rw [assign, map_pass, hr, hl, assign]

/-- The valuation of a noun phrase no dependent rule reaches: its lexical case, or the elsewhere
case. -/
def alone (l : Option κ) : Option (κ × Mechanism) :=
  (l.map (·, Mechanism.lexical)).or (r.unmarked.map (·, .unmarked))

/-- A sole noun phrase is never reached by a dependent rule. -/
theorem assign_singleton (lex : ι → Option κ) (x : ι) :
    r.assign lex [x] x = .offer (r.alone (lex x)) := by
  cases hx : lex x with
  | some c => simp [r.assign_of_lexical [x] hx, alone]
  | none =>
    simpa [toCaseRule, dependent, elsewhere, alone] using
      r.assign_getElem (xs := [x]) (List.nodup_singleton x) (i := 0) (by simp) hx

/-- Of two noun phrases the dependent rules reach both or neither: when neither has lexical case,
the higher takes the high case and the lower the low case, where the rules have one. -/
theorem assign_pair (lex : ι → Option κ) {x y : ι} (hxy : x ≠ y) :
    r.assign lex [x, y] x =
        .offer (if lex x = none ∧ lex y = none
          then (r.high.map (·, .dependent)).or (r.alone (lex x)) else r.alone (lex x)) ∧
      r.assign lex [x, y] y =
        .offer (if lex x = none ∧ lex y = none
          then (r.low.map (·, .dependent)).or (r.alone (lex y)) else r.alone (lex y)) := by
  have hnd : [x, y].Nodup := by simp [hxy]
  refine ⟨?_, ?_⟩
  · cases hx : lex x with
    | some c => simp [r.assign_of_lexical [x, y] hx, alone]
    | none =>
      have h := r.assign_getElem hnd (i := 0) (by simp) hx
      cases hy : lex y <;> simpa [toCaseRule, dependent, elsewhere, alone, hy] using h
  · cases hy : lex y with
    | some c => simp [r.assign_of_lexical [x, y] hy, alone]
    | none =>
      have h := r.assign_getElem hnd (i := 1) (by simp) hy
      cases hx : lex x <;> simpa [toCaseRule, dependent, elsewhere, alone, hx] using h

end Assign

end Rules

end DependentCase
