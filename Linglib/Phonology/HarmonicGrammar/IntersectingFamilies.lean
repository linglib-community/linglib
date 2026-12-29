module

public import Linglib.Phonology.HarmonicGrammar.MaxEnt.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Intersecting constraint families

A square is four underlying forms that cross two binary factors, each form with two surface
variants. Two constraint families intersect on a square if each constraint is insensitive to one
of the factors, so that its violations are constant across the rows or across the columns. The
interaction contrast of a function `f` of the forms is `f tl - f tr - f bl + f br`, which vanishes
iff the differences of `f` along the two rows are equal. If the rows and the columns are
independent, then a sum of terms that each read the violations of one constraint has zero
interaction, and so do the MaxEnt log-odds of the two variants.

## Main definitions

* `Square X`: four forms `tl`, `tr`, `bl`, and `br`, rows by columns.
* `Square.Independent sq T a b`: each constraint of the tableau `T` is insensitive to the rows or
  to the columns of `sq`, on the variants `a` and `b`.
* `Square.interaction sq`: the linear map `f ↦ f tl - f tr - f bl + f br`.

## Main results

* `Square.interaction_eq_zero_iff`: the interaction vanishes iff the differences along the two
  rows are equal.
* `Square.Independent.interaction_sum_eq_zero`: under independence, a sum of terms that each read
  the violations of one constraint has zero interaction.
* `Square.Independent.interaction_logOdds_maxEnt`: under independence, the MaxEnt log-odds of the
  two variants have zero interaction.

## References

* [zuraw-hayes-2017]
* [hayes-2022]
* [magri-2025]
-/

@[expose] public section

namespace HarmonicGrammar

open Real OptimalityTheory

/-- Four underlying forms crossing two binary factors, rows by columns ((12) of [magri-2025]). -/
structure Square (X : Type*) where
  /-- The top-left form. -/
  tl : X
  /-- The top-right form. -/
  tr : X
  /-- The bottom-left form. -/
  bl : X
  /-- The bottom-right form. -/
  br : X

namespace Square

variable {X Y α β R : Type*} {n : ℕ} (sq : Square X)

/-- The square with its rows and columns exchanged. -/
def transpose : Square X := ⟨sq.tl, sq.bl, sq.tr, sq.br⟩

/-! ### Independence -/

/-- A function `f` of the forms is insensitive to the rows if it agrees on the two forms of each
column (Figure 4a of [magri-2025]). -/
def InsensitiveToRow (f : X → α) : Prop := f sq.tl = f sq.bl ∧ f sq.tr = f sq.br

/-- A function `f` of the forms is insensitive to the columns if it agrees on the two forms of
each row (Figure 4b of [magri-2025]). -/
def InsensitiveToCol (f : X → α) : Prop := f sq.tl = f sq.tr ∧ f sq.bl = f sq.br

/-- The rows and the columns are independent dimensions relative to the tableau `T` on the
surface variants `a` and `b` (§2.4 of [magri-2025]) if each constraint, read as its violations of
the two variants of a form, is insensitive to the rows or to the columns. -/
def Independent (T : Tableau (X × Y) (Fin n)) (a b : Y) : Prop :=
  ∀ k, sq.InsensitiveToRow (fun x ↦ (T (x, a) k, T (x, b) k)) ∨
    sq.InsensitiveToCol (fun x ↦ (T (x, a) k, T (x, b) k))

variable {sq}

theorem InsensitiveToRow.comp {f : X → α} (h : sq.InsensitiveToRow f) (g : α → β) :
    sq.InsensitiveToRow (g ∘ f) :=
  ⟨congrArg g h.1, congrArg g h.2⟩

theorem InsensitiveToCol.comp {f : X → α} (h : sq.InsensitiveToCol f) (g : α → β) :
    sq.InsensitiveToCol (g ∘ f) :=
  ⟨congrArg g h.1, congrArg g h.2⟩

/-! ### The interaction contrast -/

section Interaction

variable [CommRing R]

variable (sq) in
/-- The interaction contrast is the difference of `f` along the top row minus its difference
along the bottom row. -/
def interaction : (X → R) →ₗ[R] R :=
  .proj sq.tl - .proj sq.tr - .proj sq.bl + .proj sq.br

@[simp] theorem interaction_apply (f : X → R) :
    sq.interaction f = f sq.tl - f sq.tr - f sq.bl + f sq.br :=
  rfl

variable (sq) in
/-- The sum of `f` over the four forms. -/
def sum : (X → R) →ₗ[R] R :=
  .proj sq.tl + .proj sq.tr + .proj sq.bl + .proj sq.br

@[simp] theorem sum_apply (f : X → R) : sq.sum f = f sq.tl + f sq.tr + f sq.bl + f sq.br :=
  rfl

section Order

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem sum_le_sum {f g : X → R} (h : ∀ x, f x ≤ g x) : sq.sum f ≤ sq.sum g := by
  simp only [sum_apply]
  linarith [h sq.tl, h sq.tr, h sq.bl, h sq.br]

/-- The interaction of a nonnegative function is at most its sum over the four forms. -/
theorem abs_interaction_le_sum {f : X → R} (hf : ∀ x, 0 ≤ f x) :
    |sq.interaction f| ≤ sq.sum f := by
  rw [interaction_apply, sum_apply, abs_le]
  constructor <;> linarith [hf sq.tl, hf sq.tr, hf sq.bl, hf sq.br]

end Order

/-- The interaction vanishes iff the differences along the two rows are equal ((13) of
[magri-2025]). -/
theorem interaction_eq_zero_iff {f : X → R} :
    sq.interaction f = 0 ↔ f sq.tl - f sq.tr = f sq.bl - f sq.br := by
  rw [interaction_apply]
  constructor <;> intro h <;> linear_combination h

/-- The interaction vanishes iff the differences along the two columns are equal ((10) of
[magri-2025]). -/
theorem interaction_eq_zero_iff' {f : X → R} :
    sq.interaction f = 0 ↔ f sq.tl - f sq.bl = f sq.tr - f sq.br := by
  rw [interaction_apply]
  constructor <;> intro h <;> linear_combination h

@[simp] theorem interaction_transpose (f : X → R) :
    sq.transpose.interaction f = sq.interaction f := by
  simp only [transpose, interaction_apply]
  ring

theorem InsensitiveToRow.interaction_eq_zero {f : X → R} (h : sq.InsensitiveToRow f) :
    sq.interaction f = 0 := by
  rw [interaction_apply, h.1, h.2]
  ring

theorem InsensitiveToCol.interaction_eq_zero {f : X → R} (h : sq.InsensitiveToCol f) :
    sq.interaction f = 0 := by
  rw [interaction_apply, h.1, h.2]
  ring

/-- Under independence, a sum of terms, one for each constraint and each depending only on the
violations of that constraint by the two variants of a form, has zero interaction. -/
theorem Independent.interaction_sum_eq_zero {T : Tableau (X × Y) (Fin n)} {a b : Y}
    (h : sq.Independent T a b) (φ : Fin n → ℕ × ℕ → R) :
    sq.interaction (fun x ↦ ∑ k, φ k (T (x, a) k, T (x, b) k)) = 0 := by
  rw [show (fun x ↦ ∑ k, φ k (T (x, a) k, T (x, b) k)) =
      ∑ k, φ k ∘ fun x ↦ (T (x, a) k, T (x, b) k) by ext; simp, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ (h k).elim (·.comp _ |>.interaction_eq_zero)
    (·.comp _ |>.interaction_eq_zero)

theorem Independent.interaction_harmony_sub {T : Tableau (X × Y) (Fin n)}
    {a b : Y} (h : sq.Independent T a b) (w : Fin n → R) :
    sq.interaction (fun x ↦ harmony T.violations w (x, a) - harmony T.violations w (x, b)) =
      0 := by
  convert h.interaction_sum_eq_zero (fun k v ↦ w k * v.2 - w k * v.1) using 2
  ext x
  simp only [harmony, dotProduct, Tableau.violations_apply, Finset.sum_sub_distrib]
  ring

end Interaction

/-- Under independence, the MaxEnt log-odds of the two variants have zero interaction, for every
weighting and every candidate set. -/
theorem Independent.interaction_logOdds_maxEnt [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {T : Tableau (X × Y) (Fin n)} {a b : Y}
    (h : sq.Independent T a b) (w : Fin n → ℝ) :
    sq.interaction (fun x ↦ log ((maxEnt (T.violations ∘ (x, ·)) w).real {a} /
      (maxEnt (T.violations ∘ (x, ·)) w).real {b})) = 0 := by
  simpa only [log_maxEnt_real_singleton_div, harmony_comp] using
    h.interaction_harmony_sub w

end Square

end HarmonicGrammar
