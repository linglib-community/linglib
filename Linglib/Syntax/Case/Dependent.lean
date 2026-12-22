/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Case.Assignment
public import Linglib.Syntax.Alignment.Basic
public import Linglib.Syntax.Feature.Case.Basic

/-!
# Dependent case

This file defines the assignment of structural case by the arrangement of the noun phrases of a
domain. Case that a lexical head has valued is kept. Otherwise a noun phrase with a distinct
caseless one below it takes the high case of the domain, one with a caseless one above it takes the
low case, and whatever remains takes the elsewhere case. The two dependent rules read the same
configuration, so a domain that has both marks the two noun phrases of a transitive clause at once.

Which of the dependent rules a domain has decides its alignment, the partition of S, A and P by
the marking of the rules. S is marked like A unless the high case is distinct from the elsewhere
case, S is marked like P unless the low case is, and A is marked like P only if the two dependent
cases are alike or are both the elsewhere case.

## Main definitions

* `DependentCase.Rules`: the rules of a domain, its high, low and elsewhere case.
* `DependentCase.Rules.ofAlignment`: the clausal rules of an alignment.
* `DependentCase.Rules.dependent`, `DependentCase.Rules.elsewhere`,
  `DependentCase.Rules.toCaseRule`: the dependent rules, the elsewhere rule, and the two as one
  case rule.
* `DependentCase.Rules.assign`: the case the rules give a list of noun phrases, highest first.
* `DependentCase.Rules.marking`: the marking the rules give the core roles.

## Main results

* `DependentCase.Rules.toCaseRule_pass_of_mem`: what the rules give a noun phrase, under any
  relation of height.
* `DependentCase.Rules.map_assign`: the assignment commutes with a renaming of the cases.
* `DependentCase.Rules.marking_S_eq_marking_A_iff`,
  `DependentCase.Rules.marking_S_eq_marking_P_iff`,
  `DependentCase.Rules.marking_A_eq_marking_P_iff`: the alignment of any rules.
* `DependentCase.Rules.isHorizontal_marking_iff`: rules mark A like P and unlike S exactly when one
  case, distinct from the elsewhere case, is both the high and the low case.

## Implementation notes

The cases are of any type, since a grammar names its own: Georgian has a dative where another
language has an accusative, and an account may take its cases from a syntactic theory.

Height is the study's relation (`CaseRule.pass`), c-command in the accounts that state these rules.
The rules are generic in what a noun phrase is, so a cyclic grammar can run them domain by domain.

A noun phrase with a caseless one on each side could take either dependent case. `Rules.dependent`
gives it the high case, a choice no source makes, since they state the rules for two noun phrases.
It matters only for rules with two dependent cases (`Rules.dependent_eq_or_comm`), and not where
the domains of a derivation leave no noun phrase between two others.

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

/-- The clausal rules of an alignment: accusative on the lower noun phrase, ergative on the higher,
both, or neither, with the elsewhere case absolutive where the higher one is marked and nominative
otherwise. A split-S system is not a dependent-case setting and gets the neutral rules. -/
def ofAlignment : Alignment.AlignmentType → Rules Case
  | .accusative => { low := some .acc, unmarked := some .nom }
  | .ergative => { high := some .erg, unmarked := some .abs }
  | .tripartite => { high := some .erg, low := some .acc, unmarked := some .abs }
  | .neutral | .active => { unmarked := some .nom }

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

/-- Which dependent rule comes first is no matter for a noun phrase with caseless ones on one side
only. -/
theorem dependent_eq_or_comm {a b : ℕ} (h : a = 0 ∨ b = 0) : r.dependent a b =
    ((downward r.low a b).or (upward r.high a b)).map (·, .dependent) := by
  rcases h with rfl | rfl <;> simp [dependent]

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

/-! ### Alignment -/

/-- The marking the rules give the core roles. -/
def marking (x : ArgumentRole) : Option κ := (r.toCaseRule.marking x).map (·.1)

/-- The marking is what the algorithm assigns the core roles: S alone in its domain, and A above P
in theirs. -/
theorem marking_eq_assign (x : ArgumentRole) : r.marking x =
    (r.assign (fun _ ↦ none) (if x = .S then [ArgumentRole.S] else [.A, .P]) x).value?.map
      (·.1) := by
  obtain ⟨hi, lo, un⟩ := r
  cases x <;> cases hi <;> cases lo <;> cases un <;> rfl

/-- An intransitive subject takes the elsewhere case. -/
theorem marking_S : r.marking .S = r.unmarked := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- A transitive subject takes the high case, if the rules have one, and else the elsewhere
case. -/
theorem marking_A : r.marking .A = r.high.or r.unmarked := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- A transitive object takes the low case, if the rules have one, and else the elsewhere case. -/
theorem marking_P : r.marking .P = r.low.or r.unmarked := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- The rules mark the two subjects alike unless they have a high case distinct from the elsewhere
case. -/
theorem marking_S_eq_marking_A_iff :
    r.marking .S = r.marking .A ↔ r.high = none ∨ r.high = r.unmarked := by
  rw [marking_S, marking_A]
  cases r.high <;> simp [eq_comm]

/-- The rules mark an intransitive subject like a transitive object unless they have a low case
distinct from the elsewhere case. -/
theorem marking_S_eq_marking_P_iff :
    r.marking .S = r.marking .P ↔ r.low = none ∨ r.low = r.unmarked := by
  rw [marking_S, marking_P]
  cases r.low <;> simp [eq_comm]

/-- The rules mark the two arguments of a transitive clause alike exactly when the dependent cases
are the same or neither is distinct from the elsewhere case. -/
theorem marking_A_eq_marking_P_iff : r.marking .A = r.marking .P ↔
    r.high = r.low ∨
      (r.high = none ∨ r.high = r.unmarked) ∧ (r.low = none ∨ r.low = r.unmarked) := by
  rw [marking_A, marking_P]
  obtain ⟨_ | hi, _ | lo, un⟩ := r <;> simp <;> grind

/-- The rules have horizontal alignment, with A marked like P and unlike S, exactly when one case
distinct from the elsewhere case is both the high and the low case. -/
theorem isHorizontal_marking_iff : Alignment.IsHorizontal r.marking ↔
    r.high = r.low ∧ r.high ≠ none ∧ r.high ≠ r.unmarked := by
  rw [Alignment.IsHorizontal, Ne, marking_S_eq_marking_A_iff, marking_A_eq_marking_P_iff]
  tauto

/-- The rules of an alignment mark the core roles with that alignment. -/
theorem classifies_marking_ofAlignment {a : Alignment.AlignmentType} (ha : a ≠ .active) :
    a.Classifies (ofAlignment a).marking := by
  cases a <;> first | exact absurd rfl ha | decide

end Rules

end DependentCase
