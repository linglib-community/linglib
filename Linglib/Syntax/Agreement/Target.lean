/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.DependsOn
public import Linglib.Syntax.Agreement.Features
public import Linglib.Syntax.Agreement.Hierarchy

/-!
# Agreement targets

An agreement target is an element whose form agreement determines. A target is given by the
positions of the Agreement Hierarchy at which it occurs, its form in each cell of a paradigm,
and the dimensions it inflects for. A cell gives each dimension a value a language
distinguishes, and the target inflects for a dimension when changing that value alone changes the
form somewhere. What a target agrees in is thus read off its forms, and the targets of one
language may differ in it, as the two tenses of the Russian verb do. Read along one dimension,
the forms of a target are an agreement map from the values of that dimension, so that two genders
fall in one agreement class of a target when it takes the same form with each in every cell.

## Implementation notes

The inflection is a finset, certified against the form by `mem_inflection`, so that it can be
computed with, as the support of a `Finsupp` is certified by `Finsupp.mem_support_toFun`. It
carries no information: a target [is its positions and its form](##Agreement.Target.ext).

When each dimension has finitely many values, `mem_inflection` is decidable and is found by
`decide`, so a target is given by its positions, its form, and its inflection alone. A target
whose form has a parameter is built with `Agreement.Target.ofDependsOn`.

## References

* [corbett-1998]
* [corbett-2006]
-/

@[expose] public section

open Function

namespace Agreement

/-- The values a language distinguishes in each dimension: the three persons, and the types of its
numbers, genders, cases, and definiteness values, `Unit` where it distinguishes none. -/
abbrev Values (number : Type) (gender case definiteness : Type := Unit) : Dimension → Type
  | .person => Person
  | .number => number
  | .gender => gender
  | .case => case
  | .definiteness => definiteness

section Values

variable {N G C D : Type}

instance [Fintype N] [Fintype G] [Fintype C] [Fintype D] : ∀ d, Fintype (Values N G C D d)
  | .person => inferInstanceAs (Fintype Person)
  | .number => inferInstanceAs (Fintype N)
  | .gender => inferInstanceAs (Fintype G)
  | .case => inferInstanceAs (Fintype C)
  | .definiteness => inferInstanceAs (Fintype D)

instance [DecidableEq N] [DecidableEq G] [DecidableEq C] [DecidableEq D] :
    ∀ d, DecidableEq (Values N G C D d)
  | .person => inferInstanceAs (DecidableEq Person)
  | .number => inferInstanceAs (DecidableEq N)
  | .gender => inferInstanceAs (DecidableEq G)
  | .case => inferInstanceAs (DecidableEq C)
  | .definiteness => inferInstanceAs (DecidableEq D)

end Values

/-- A cell of a paradigm over the values `V d` of each dimension `d`, a value in each. -/
abbrev Cell (V : Dimension → Type*) := ∀ d, V d

/-- An agreement target over the values `V d` of each dimension `d` records the positions of the
Agreement Hierarchy at which it occurs, its form in each cell, and the dimensions it inflects
for. -/
structure Target (V : Dimension → Type*) (F : Type*) where
  /-- The positions of the Agreement Hierarchy at which the target occurs. -/
  positions : Finset Position
  /-- The form of the target in each cell. -/
  form : Cell V → F
  /-- The dimensions the target inflects for. -/
  inflection : Finset Dimension
  /-- The target inflects for a dimension exactly when two cells differing there alone take
  different forms. -/
  mem_inflection : ∀ d, d ∈ inflection ↔ ∃ x a, form (update x d a) ≠ form x := by decide

namespace Target

variable {V : Dimension → Type*} {F : Type*}

/-- The target with the given positions and form that inflects for `s`, given that the form
depends on `s` and that each dimension of `s` changes it somewhere. -/
def ofDependsOn (positions : Finset Position) (form : Cell V → F) (s : Finset Dimension)
    (h : DependsOn form s) (hs : ∀ d ∈ s, ∃ x a, form (update x d a) ≠ form x) :
    Target V F where
  positions := positions
  form := form
  inflection := s
  mem_inflection d := ⟨hs d, fun ⟨_, _, hx⟩ ↦ by_contra fun hd ↦
    hx (h fun _ hj ↦ update_of_ne (ne_of_mem_of_not_mem hj hd) ..)⟩

/-- A target is its positions and its form. -/
@[ext]
theorem ext {t u : Target V F} (hp : t.positions = u.positions) (hf : t.form = u.form) :
    t = u := by
  obtain ⟨p, f, s, hs⟩ := t
  obtain ⟨p', f', s', hs'⟩ := u
  obtain rfl : p = p' := hp
  obtain rfl : f = f' := hf
  obtain rfl : s = s' := Finset.ext fun d ↦ (hs d).trans (hs' d).symm
  rfl

/-- The agreement map of a target in the dimension `d`: its form in each cell as a function of
the value of `d`, the other values being those of the cell. -/
def along (t : Target V F) (d : Dimension) : V d → Cell V → F :=
  fun a x ↦ t.form (update x d a)

end Target

end Agreement
