/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Alignment.Basic
public import Linglib.Syntax.Case.Dependent
public import Linglib.Syntax.Case.Function

/-!
# Case and alignment

The names of the core cases say something about alignment. A nominative marks S and A but not P, and
an absolutive S and P but not A, so a marking has a nominative exactly when it is accusative, and an
absolutive exactly when it is ergative. The accusative and the ergative are found under tripartite
alignment besides, where the marker of S has none of the four names, and under neutral and
horizontal alignment no marker has one. In the same way a marking has a dative exactly when it tells
the recipient from the theme.

A rule of case assignment marks the argument roles too, with S alone in its domain, A above P in
theirs, and R between A and T. So it has an alignment, and the rules of dependent case decide it by
which of their cases are distinct from the elsewhere case. S is marked like A unless the high case
is, S is marked like P unless the low case is, and A is marked like P only if the two dependent
cases are alike or neither is distinct from the elsewhere case. Among the objects of a ditransitive
clause, T is marked like P. If R is marked differently from T it is marked like A, so that the rules
of a single domain have no dative that is not the marker of the agent as well.

## Main definitions

* `CaseRule.marking`, `DependentCase.Rules.marking`: the marking a rule gives the argument roles.
* `DependentCase.Rules.ofAlignment`: the clausal rules of an alignment.

## Main results

* `Case.isMarker_nom_iff`, `Case.isMarker_acc_iff`, `Case.isMarker_erg_iff`,
  `Case.isMarker_abs_iff`, `Case.isMarker_dat_iff`: which markings have a marker of each value.
* `Case.exists_isMarker_iff`: which markers of the core roles have a name.
* `DependentCase.Rules.marking_S_eq_marking_A_iff`,
  `DependentCase.Rules.marking_S_eq_marking_P_iff`,
  `DependentCase.Rules.marking_A_eq_marking_P_iff`: the alignment of any rules of dependent case.
* `DependentCase.Rules.isHorizontal_marking_iff`: rules mark A like P and unlike S exactly when one
  case, distinct from the elsewhere case, is both the high and the low case.
* `DependentCase.Rules.marking_A_of_isMarker_dat`: a dative of the rules is the case of A.
* `DependentCase.Rules.classifies_marking_ofAlignment`: the rules of an alignment have it.
* `DependentCase.Rules.isMarker_marking_ofAlignment`: the cases of the accusative and the ergative
  rules are markers of the values they are called by.

## Implementation notes

The tripartite rules call their elsewhere case absolutive although it marks S alone, and the
neutral rules call theirs nominative although it marks P too. Neither is a marker of that name in
the sense of [haspelmath-2022], who leaves the marker of S under tripartite alignment without one.

`CaseRule.marking` reads A off a chain of two. In a chain of three it has two noun phrases below it
and not one, which makes no difference to the rules of dependent case, since they ask only whether
there is any.

R stands both below A and above T, and which dependent case it takes depends on the order in which
`DependentCase.Rules.dependent` tries the two. `DependentCase.Rules.marking_A_of_isMarker_dat` does
not depend on it. With the low case first, R would be marked like P, hence like T, and the rules
would have no dative.

## References

* [baker-2015]
* [haspelmath-2010]
* [haspelmath-2022]
* [marantz-1991]
-/

@[expose] public section

variable {κ : Type*}

/-! ### The names of the cases -/

namespace Case

open Alignment

variable {m : ArgumentRole → κ} {k : κ}

theorem isMarker_nom_iff : nom.IsMarker m k ↔ IsAccusative m ∧ m .S = k := by
  simp only [IsMarker, functions, IsAccusative, ArgumentRole.mem_core, Finset.mem_insert,
    Finset.mem_singleton, Function.argument.injEq]
  grind [ArgumentRole]

theorem isMarker_acc_iff :
    acc.IsMarker m k ↔ (IsAccusative m ∨ IsTripartite m) ∧ m .P = k := by
  simp only [IsMarker, functions, IsAccusative, IsTripartite, ArgumentRole.mem_core,
    Finset.mem_singleton, Function.argument.injEq]
  grind [ArgumentRole]

theorem isMarker_erg_iff :
    erg.IsMarker m k ↔ (IsErgative m ∨ IsTripartite m) ∧ m .A = k := by
  simp only [IsMarker, functions, IsErgative, IsTripartite, ArgumentRole.mem_core,
    Finset.mem_singleton, Function.argument.injEq]
  grind [ArgumentRole]

theorem isMarker_abs_iff : abs.IsMarker m k ↔ IsErgative m ∧ m .S = k := by
  simp only [IsMarker, functions, IsErgative, ArgumentRole.mem_core, Finset.mem_insert,
    Finset.mem_singleton, Function.argument.injEq]
  grind [ArgumentRole]

theorem isMarker_dat_iff : dat.IsMarker m k ↔ m .R ≠ m .T ∧ m .R = k := by
  simp only [IsMarker, functions, ArgumentRole.mem_core, Finset.mem_singleton,
    Function.argument.injEq]
  grind [ArgumentRole]

/-- The marker of a core role is a marker of a value named for that role exactly when the alignment
is accusative or ergative, or tripartite and the role is not S. -/
theorem exists_isMarker_iff {r : ArgumentRole} (hr : r ∈ ArgumentRole.core) :
    (∃ c : Case, .argument r ∈ c.functions ∧ c.IsMarker m (m r)) ↔
      IsAccusative m ∨ IsErgative m ∨ IsTripartite m ∧ r ≠ .S := by
  rw [ArgumentRole.mem_core] at hr
  constructor
  · rintro ⟨c, hc, h⟩
    cases c <;> simp [functions] at hc <;> simp only [isMarker_nom_iff, isMarker_acc_iff,
      isMarker_erg_iff, isMarker_abs_iff, isMarker_dat_iff] at h <;> grind
  · rintro (h | h | ⟨h, hS⟩) <;> rcases hr with rfl | rfl | rfl
    · exact ⟨nom, by decide, isMarker_nom_iff.2 ⟨h, rfl⟩⟩
    · exact ⟨nom, by decide, isMarker_nom_iff.2 ⟨h, h.1⟩⟩
    · exact ⟨acc, by decide, isMarker_acc_iff.2 ⟨.inl h, rfl⟩⟩
    · exact ⟨abs, by decide, isMarker_abs_iff.2 ⟨h, rfl⟩⟩
    · exact ⟨erg, by decide, isMarker_erg_iff.2 ⟨.inl h, rfl⟩⟩
    · exact ⟨abs, by decide, isMarker_abs_iff.2 ⟨h, h.1⟩⟩
    · exact absurd rfl hS
    · exact ⟨erg, by decide, isMarker_erg_iff.2 ⟨.inr h, rfl⟩⟩
    · exact ⟨acc, by decide, isMarker_acc_iff.2 ⟨.inr h, rfl⟩⟩

end Case

/-! ### The marking of a rule -/

/-- The marking a rule gives the argument roles, five of its cells: S alone in its domain, A above P
in theirs, and R below an agent and above T. -/
def CaseRule.marking (r : CaseRule κ) : ArgumentRole → Option κ
  | .S => r 0 0
  | .A => r 0 1
  | .P => r 1 0
  | .R => r 1 1
  | .T => r 2 0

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

/-- The marking the rules give the argument roles. -/
def marking (x : ArgumentRole) : Option κ := (r.toCaseRule.marking x).map (·.1)

/-- The marking is what the algorithm assigns the roles: S alone in its domain, A above P in theirs,
and A above R and R above T in theirs. -/
theorem marking_eq_assign (x : ArgumentRole) : r.marking x =
    (r.assign (fun _ ↦ none) (match x with
      | .S => [ArgumentRole.S] | .A | .P => [.A, .P] | .R | .T => [.A, .R, .T]) x).value?.map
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

/-- The theme of a ditransitive clause is marked like a transitive object. -/
theorem marking_T : r.marking .T = r.marking .P := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- The recipient takes the high case, if the rules have one, and is else marked like a transitive
object. -/
theorem marking_R : r.marking .R = r.high.or (r.marking .P) := by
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

variable {r} in
/-- A dative marker of the rules of one domain is also the marker of the transitive subject. -/
theorem marking_A_of_isMarker_dat {k : Option κ} (h : Case.dat.IsMarker r.marking k) :
    r.marking .A = k := by
  obtain ⟨hRT, rfl⟩ := Case.isMarker_dat_iff.1 h
  rw [marking_T, marking_R] at hRT
  rw [marking_R, marking_A]
  cases hh : r.high <;> simp_all

/-- The rules of an alignment mark the core roles with that alignment. -/
theorem classifies_marking_ofAlignment {a : Alignment.AlignmentType} (ha : a ≠ .active) :
    a.Classifies (ofAlignment a).marking := by
  cases a <;> first | exact absurd rfl ha | decide

/-- The cases of the accusative and the ergative rules are markers of the values they are called
by. -/
theorem isMarker_marking_ofAlignment {a : Alignment.AlignmentType}
    (ha : a = .accusative ∨ a = .ergative) {x : ArgumentRole} {c : Case}
    (hc : (ofAlignment a).marking x = some c) : c.IsMarker (ofAlignment a).marking (some c) := by
  revert hc
  rcases ha with rfl | rfl <;> revert x c <;> decide

end DependentCase.Rules
