/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Alignment.Basic
public import Linglib.Syntax.Feature.Case.Dependent
public import Linglib.Syntax.Feature.Case.Function

/-!
# Case and alignment

A rule of case assignment marks the core roles, S alone in its domain and A above P in theirs, so
it has an alignment, the partition of S, A and P by their marking. The rules of dependent case
decide it by which of their cases are distinct from the elsewhere case. S is marked like A unless
the high case is, S is marked like P unless the low case is, and A is marked like P only if the two
dependent cases are alike or neither is distinct from the elsewhere case.

The names of the core cases also say something about alignment, since a nominative marks S and A but
not P, and an absolutive S and P but not A. The accusative and the ergative rules use the names in
that sense.

## Main definitions

* `CaseRule.marking`, `DependentCase.Rules.marking`: the marking a rule gives the core roles.
* `DependentCase.Rules.ofAlignment`: the clausal rules of an alignment.

## Main results

* `DependentCase.Rules.marking_S_eq_marking_A_iff`,
  `DependentCase.Rules.marking_S_eq_marking_P_iff`,
  `DependentCase.Rules.marking_A_eq_marking_P_iff`: the alignment of any rules of dependent case.
* `DependentCase.Rules.isHorizontal_marking_iff`: rules mark A like P and unlike S exactly when one
  case, distinct from the elsewhere case, is both the high and the low case.
* `DependentCase.Rules.classifies_marking_ofAlignment`: the rules of an alignment have it.
* `Case.isMarker_roles_functions`: the four core case values are named for roles that satisfy
  the definitions of their markers.
* `DependentCase.Rules.preimage_marking_ofAlignment`: the accusative and the ergative rules give
  each of their cases exactly the core roles it is named for.

## Implementation notes

The tripartite rules call their elsewhere case absolutive although it marks S alone, and the
neutral rules call theirs nominative although it marks P too. Neither is a marker of that name in
the sense of [haspelmath-2022] (`Alignment.IsTripartite.not_isAbsolutiveMarker`).

## References

* [baker-2015]
* [haspelmath-2022]
* [marantz-1991]
-/

@[expose] public section

variable {κ : Type*}

/-- The marking a rule gives the core roles, three of its cells: S alone in its domain, and A above
P in theirs. -/
def CaseRule.marking (r : CaseRule κ) : ArgumentRole → Option κ
  | .S => r 0 0
  | .A => r 0 1
  | .P => r 1 0
  | .R | .T => none

/-! ### The names of the core cases -/

namespace Case

open Alignment in
/-- The four core values are named for roles that meet [haspelmath-2022]'s definitions of the
nominative, accusative, ergative and absolutive markers. -/
theorem isMarker_roles_functions :
    IsNominativeMarker (Function.roles nom.functions) ∧
      IsAccusativeMarker (Function.roles acc.functions) ∧
      IsErgativeMarker (Function.roles erg.functions) ∧
      IsAbsolutiveMarker (Function.roles abs.functions) := by
  simp [IsNominativeMarker, IsAccusativeMarker, IsErgativeMarker, IsAbsolutiveMarker, functions]

end Case

/-! ### Dependent case -/

namespace DependentCase.Rules

/-- The clausal rules of an alignment: accusative on the lower noun phrase, ergative on the higher,
both, or neither, with the elsewhere case absolutive where the higher one is marked and nominative
otherwise. A split-S system is not a dependent-case setting and gets the neutral rules. -/
def ofAlignment : Alignment.AlignmentType → Rules Case
  | .accusative => { low := some .acc, unmarked := some .nom }
  | .ergative => { high := some .erg, unmarked := some .abs }
  | .tripartite => { high := some .erg, low := some .acc, unmarked := some .abs }
  | .neutral | .active => { unmarked := some .nom }

variable (r : Rules κ)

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

/-- The accusative and the ergative rules give each of their cases exactly the core roles it is
named for: nominative S and A, accusative P, ergative A, and absolutive S and P. -/
theorem preimage_marking_ofAlignment {a : Alignment.AlignmentType}
    (ha : a = .accusative ∨ a = .ergative) {c : Case}
    (hc : some c ∈ Set.range (ofAlignment a).marking) :
    (ofAlignment a).marking ⁻¹' {some c} = Case.Function.roles c.functions := by
  obtain ⟨x, hx⟩ := hc
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, Case.Function.mem_roles]
  revert hx
  rcases ha with rfl | rfl <;> revert x y c <;> decide

end DependentCase.Rules
