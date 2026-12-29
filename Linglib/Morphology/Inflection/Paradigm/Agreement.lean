/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Agreement.Features
public import Linglib.Morphology.Exponence.Select
public import Linglib.Morphology.Inflection.Paradigm.Syncretism
public import Mathlib.Order.Comparable

/-!
# Agreement paradigms

An *agreement paradigm* is a table that pairs cells, which are feature bundles, with exponents. It
*realizes* a bundle, such as that of a controller, by the exponent of the most specific cell that
the bundle extends. The present tense of English *be* has a cell for the first person singular with
the exponent *am*, and a cell with no features with the exponent *are*, so a plural subject takes
*are*.

Cells are partial, so a target reads a controller only along the dimensions that its cells specify.
A bundle that extends no cell has no form.

## Main definitions

* `Agreement.Paradigm`: a table of cells and exponents.
* `Agreement.Paradigm.realize`: the exponent of the most specific cell a bundle extends.
* `Agreement.Paradigm.tabulate`: the paradigm of a function from cells to exponents.
* `Agreement.Paradigm.entries`: each exponent of a paradigm once, with what its cells share.

## Main results

* `Agreement.Paradigm.realize_congr`: bundles that agree wherever some cell is specified are
  realized alike.
* `Agreement.Paradigm.realize_of_mem`: a table of incomparable cells realizes each cell by its own
  exponent.

## Implementation notes

Each entry is a rule of exponence applying at the bundles that extend its cell, and realization is
the Elsewhere selection of a `Morphology.RuleSet` under inclusion of cells, so that it does not
depend on the order of the entries wherever the cells a bundle extends include a most specific one.

## References

* [corbett-1998]
* [kiparsky-1973]
-/

@[expose] public section

namespace Agreement

/-- An agreement paradigm, the table of a target's cells and the exponents realizing them. -/
abbrev Paradigm (Exp : Type*) := List (Features × Exp)

namespace Paradigm

open Morphology

variable {Exp : Type*} {p q : Paradigm Exp} {x y c : Features} {e : Exp}

/-- An entry is a rule of exponence applying at the bundles that extend its cell. -/
instance : ExponenceRule (Features × Exp) Features Exp := ⟨Prod.snd, fun e x ↦ e.1 ≤ x⟩

@[simp] theorem applies_iff {e : Features × Exp} : Applies e x ↔ e.1 ≤ x := Iff.rfl

instance : DecidableRel (Applies : Features × Exp → Features → Prop) :=
  fun e x ↦ inferInstanceAs (Decidable (e.1 ≤ x))

/-- A paradigm **realizes** a bundle by the exponent of the first of the most specific cells that
the bundle extends. -/
def realize (p : Paradigm Exp) (x : Features) : Option Exp :=
  RuleSet.realizeMinimal p (fun e ↦ OrderDual.toDual e.1) x

/-- The cells of the paradigm, in the order of its entries. -/
def cells (p : Paradigm Exp) : List Features := p.map (·.1)

theorem realize_eq_none_iff : p.realize x = none ↔ ∀ e ∈ p, ¬ e.1 ≤ x := by
  simp [realize, RuleSet.realizeMinimal_eq_none_iff, RuleSet.applicable]

theorem exists_mem_of_realize_eq_some (h : p.realize x = some e) :
    ∃ c, (c, e) ∈ p ∧ c ≤ x ∧ ∀ e' ∈ p, e'.1 ≤ x → ¬ c < e'.1 := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := RuleSet.selectMinimal_isElsewhereWinner hr
  exact ⟨r.1, hw.prop.1, hw.prop.2, fun e' he' hle hlt ↦
    hlt.not_ge (hw.le_of_le (j := e') ⟨he', hle⟩ hlt.le)⟩

/-- Bundles that agree wherever some cell is specified are realized alike. In Upper Sorbian *wón je
pisał* 'he wrote' the finite verb reads the person and number of its controller, and the participle
its number and gender ([corbett-1998] p. 201). -/
theorem realize_congr (h : ∀ c ∈ p.cells, ∀ d, c d ≠ none → x d = y d) :
    p.realize x = p.realize y := by
  refine RuleSet.realizeMinimal_congr (List.filter_congr fun e he ↦ decide_eq_decide.2 ?_)
  refine Features.le_iff.trans ((forall_congr' fun d ↦ ?_).trans Features.le_iff.symm)
  by_cases hd : e.1 d = none
  · simp [hd]
  · rw [h e.1 (List.mem_map_of_mem he) d hd]

/-- In a paradigm whose cells are pairwise incomparable, each cell is realized by its own
exponent. -/
theorem realize_of_mem (hp : p.cells.Pairwise (IncompRel (· ≤ ·))) (he : (c, e) ∈ p) :
    p.realize c = some e := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 fun h ↦ realize_eq_none_iff.1 h _ he le_rfl
  obtain ⟨c', hc', hle, -⟩ := exists_mem_of_realize_eq_some hr
  obtain rfl : c' = c := by
    by_contra hne
    exact (hp.forall (List.mem_map_of_mem hc') (List.mem_map_of_mem he) hne).1 hle
  have hnd : p.cells.Nodup := hp.imp fun h hcc ↦ h.1 hcc.le
  obtain rfl : r = e := (Prod.mk.inj (List.inj_on_of_nodup_map hnd hc' he rfl)).2
  exact hr

theorem realize_append_of_forall_not_le (h : ∀ e ∈ q, ¬ e.1 ≤ x) :
    (p ++ q).realize x = p.realize x := by
  have : RuleSet.applicable (p ++ q) x = RuleSet.applicable p x := by
    simpa [RuleSet.applicable, List.filter_append] using h
  simp only [realize, RuleSet.realizeMinimal, RuleSet.selectMinimal, this]

/-! ### Paradigms of functions -/

section Tabulate

variable {κ : Type*} {cell : κ → Features} {f : κ → Exp} {ks : List κ} {k : κ}

/-- The **paradigm of a function** `f` from cells to exponents has the exponent `f k` at the bundle
`cell k`, for each cell `k` of `ks`. -/
def tabulate (cell : κ → Features) (f : κ → Exp) (ks : List κ) : Paradigm Exp :=
  ks.map fun k ↦ (cell k, f k)

theorem realize_tabulate (hks : (ks.map cell).Pairwise (IncompRel (· ≤ ·))) (hk : k ∈ ks) :
    (tabulate cell f ks).realize (cell k) = some (f k) :=
  realize_of_mem (by rwa [cells, tabulate, List.map_map]) (List.mem_map_of_mem hk)

end Tabulate

/-- The **entries** of a paradigm list each exponent once, at the infimum of the cells it
realizes. -/
def entries [DecidableEq Exp] (p : Paradigm Exp) : Paradigm Exp :=
  ((List.finRange p.length).map fun i ↦
    (fibreInf (fun j : Fin p.length ↦ p[j].2) (fun j ↦ p[j].1) i, p[i].2)).dedup

end Paradigm

end Agreement
