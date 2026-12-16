module

public import Mathlib.Algebra.Order.Group.Defs
public import Studies.Kennedy2007
public import Studies.Solt2011a
public import Linglib.Semantics.Degree.Modifier
public import Linglib.Data.Examples.Solt2012

/-!
# Solt (2012): Comparison to Arbitrary Standards

[solt-2012] relates the distribution of the low degree modifiers *slightly*, *a little* and *a bit*
to the standard of the positive form. *Slightly* holds of what exceeds the standard `s` by less than
a small amount `δ`, so that its denotation is the preimage of the interval `Set.Ioo s (s + δ)`. On a
scale with a maximum the interval has no degree of the scale when the standard is the maximum, and
has one at every other standard. *Slightly dirty* compares with the minimum of its scale, and
*slightly clean* would compare with the maximum.

The standard of *tall* is a norm of a comparison class, whose location is arbitrary. It is taken
here as a range of standards from `lo` to `hi`, as in Solt's earlier account of the comparison
class, and a modified adjective holds when it holds at every standard in the range. *Slightly tall*
then holds of the measures strictly between `hi` and `lo + δ`, and there is such a measure exactly
when the range is narrower than `δ`. *Very tall* holds of the measures above `hi + γ`, which exist
however wide the range is. A standard set by a purpose, the greatest degree some acceptable world
gives the object, is a single point, and what exceeds it is excessive.

Kennedy ties *slightly* to a minimum of the scale. The two conditions agree for the default standard
of every scale except a closed one, as that of *full* and *empty*. The judgments differ there too:
Kennedy accepts *slightly full*, and Solt finds it marginal.

The second half of the paper treats *exactly* with vague predicates, as in *not exactly healthy*.
*Exactly* picks out the strictest extension of the predicate, one included in every other. The
extensions of *healthy* need not have one, and those of *tall* have none when there is no tallest
thing. An object is still outside some extension, which is what the negated form requires.

## Implementation notes

The paper gives the argument from arbitrariness in prose. That a modified adjective holds when it
holds at every standard in the range is the rule of the positive form in the earlier paper.

The acceptability of a low degree modifier is predicted from the standard of the adjective's
entry. The paper also derives readings from standards other than the default, such as *slightly
closed* from the minimum, which the rows do not include.

## References

* [solt-2012]
* [solt-2011a]
* [kennedy-2007]
* [rotstein-winter-2004]
-/

@[expose] public section

namespace Solt2012

open Set

/-! ### *Slightly* and the standard (§2.3) -/

section Modifiers

variable {E W D : Type*} [AddCommGroup D] [LinearOrder D]
  {μ : E → D} {x : E} {C : Set E} {s lo hi δ γ : D}

/-- (15): *slightly* holds of `x` at a standard when the measure of `x` exceeds the standard by less
than `δ`. -/
def slightly (δ : D) (μ : E → D) (x : E) (s : D) : Prop := μ x ∈ Ioo s (s + δ)

/-- *Very* holds of `x` at a standard when the measure of `x` exceeds the standard by more than
`γ`. -/
def very (γ : D) (μ : E → D) (x : E) (s : D) : Prop := s + γ < μ x

-- (18): above the minimum, *slightly* needs only a degree other than the minimum
theorem slightly_iff_of_isLeast {S : Set D} (hμ : ∀ x, μ x ∈ S) (hs : IsLeast S s) :
    slightly δ μ x s ↔ μ x ≠ s ∧ μ x < s + δ :=
  and_congr_left' ((hs.2 (hμ x)).lt_iff_ne.trans ne_comm)

-- (19)
theorem not_slightly_of_isGreatest {S : Set D} (hμ : ∀ x, μ x ∈ S) (hs : IsGreatest S s) :
    ¬ slightly δ μ x s :=
  fun h ↦ (hs.2 (hμ x)).not_gt h.1

-- (16d), (20): above the greatest degree an acceptable world gives it, an object is not as any
-- acceptable world has it
theorem notMem_of_slightly_functional {μ : W → E → D} {Acc : Set W} {w : W}
    (hs : IsGreatest ((μ · x) '' Acc) s) (h : slightly δ (μ w) x s) : w ∉ Acc :=
  fun hw ↦ (hs.2 ⟨w, hw, rfl⟩).not_gt h.1

variable [IsOrderedAddMonoid D]

/-- On a scale with a maximum, some degree is slightly above a standard exactly when the standard
is not the maximum. -/
theorem exists_slightly_iff [DenselyOrdered D] (hδ : 0 < δ) (hs : s ∈ Icc lo hi) :
    (∃ d ∈ Icc lo hi, slightly δ id d s) ↔ s ≠ hi := by
  refine ⟨fun ⟨d, hd, h⟩ e ↦ (e ▸ hd.2).not_gt h.1, fun h ↦ ?_⟩
  obtain ⟨d, h₁, h₂⟩ := exists_between (lt_min (hs.2.lt_of_ne h) (lt_add_of_pos_right s hδ))
  exact ⟨d, ⟨hs.1.trans h₁.le, (h₂.trans_le (min_le_left _ _)).le⟩,
    h₁, h₂.trans_le (min_le_right _ _)⟩

/-! ### Arbitrary standards -/

theorem pos_slightly_eq_true_iff (h : lo ≤ hi) :
    Solt2011a.pos C (Icc lo hi) (slightly δ μ) x = .true ↔ x ∈ C ∧ μ x ∈ Ioo hi (lo + δ) := by
  rw [Solt2011a.pos_eq_true_iff]
  exact and_congr_right fun _ ↦ ⟨fun H ↦ ⟨(H hi ⟨h, le_rfl⟩).1, (H lo ⟨le_rfl, h⟩).2⟩,
    fun H s hs ↦ ⟨hs.2.trans_lt H.1, H.2.trans_le (add_le_add_left hs.1 δ)⟩⟩

theorem pos_very_eq_true_iff (h : lo ≤ hi) :
    Solt2011a.pos C (Icc lo hi) (very γ μ) x = .true ↔ x ∈ C ∧ hi + γ < μ x := by
  rw [Solt2011a.pos_eq_true_iff]
  exact and_congr_right fun _ ↦ ⟨fun H ↦ H hi ⟨h, le_rfl⟩,
    fun H s hs ↦ (add_le_add_left hs.2 γ).trans_lt H⟩

/-- Some degree is slightly above every standard of a range exactly when the range is narrower than
the amount *slightly* allows. -/
theorem exists_pos_slightly_iff [DenselyOrdered D] (h : lo ≤ hi) :
    (∃ d, Solt2011a.pos univ (Icc lo hi) (slightly δ id) d = .true) ↔ hi - lo < δ := by
  simp only [pos_slightly_eq_true_iff h, mem_univ, true_and, id, sub_lt_iff_lt_add']
  exact nonempty_Ioo

-- some degree is far above every standard of a range, however wide the range is
theorem exists_pos_very [NoMaxOrder D] (h : lo ≤ hi) :
    ∃ d, Solt2011a.pos univ (Icc lo hi) (very γ id) d = .true :=
  let ⟨d, hd⟩ := exists_gt (hi + γ)
  ⟨d, (pos_very_eq_true_iff h).2 ⟨mem_univ d, hd⟩⟩

end Modifiers

/-! ### The acceptability of low degree modifiers (§2.1–§2.2) -/

/-- Some degree of a scale exceeds every standard of its default kind exactly when the scale has a
minimum and no maximum. -/
theorem exists_exceeding_defaultStandard_iff (b : Boundedness) :
    (∃ d, ∀ U ∈ b.defaultStandard.standards b.DegreeShape, d ∈ U.exceeding) ↔
      b = .lowerClosed := by
  rw [PositiveStandard.exists_forall_mem_exceeding_iff b.admits_defaultStandard.nonempty]
  refine ⟨fun h ↦ ?_, ?_⟩
  · revert h; cases b <;> simp [Boundedness.defaultStandard]
  · rintro rfl
    exact ⟨rfl, ((0 : ℤ) : WithBot ℤ), ((1 : ℤ) : WithBot ℤ),
      fun h ↦ (h ⊥).not_gt (WithBot.bot_lt_coe _), by simp⟩

/-- The condition of Kennedy, a minimum on the scale, and that of the paper, a minimum standard,
agree for the default standard of a scale exactly when the scale is not closed. -/
theorem hasMin_iff_defaultStandard (b : Boundedness) :
    (b.HasMin ↔ b.defaultStandard = .minEndpoint) ↔ b ≠ .closed := by
  cases b <;> decide

/-- The adjective entry of a row. -/
def adjective? (e : Datum) : Option Adjective := (Kennedy2007.adjectives e).head?

/-- A low degree modifier is predicted acceptable with an adjective whose standard is the minimum of
its scale. -/
def predicted (a : Adjective) : Judgment.Band :=
  .ofProp (a.standard = some .minEndpoint)

/-- The judgments of (1)–(3) and (13) are those the standards of the entries predict. -/
theorem judgments_check : Datum.Checks adjective? predicted Examples.all 29 := by
  decide +kernel

-- (13): the condition on the scale differs from the judgments on *full* and *empty* alone
theorem filter_not_fits_licenses :
    Examples.all.filter (¬ ·.Fits (fun e ↦ (adjective? e).map (·, .slightly))
      Kennedy2007.predicted) = [Examples.ex_13_full, Examples.ex_13_empty] := by
  decide +kernel

/-- The adjective entry of a row of Kennedy's that tests *slightly*. -/
def kennedyAdjective? (e : Datum) : Option Adjective :=
  match Kennedy2007.test? e with
  | some (a, .slightly) => some a
  | _ => none

-- Kennedy's own judgments on *slightly* differ from the condition on the standard for the
-- adjectives of a closed scale with a maximum standard
theorem filter_not_fits_kennedy :
    Datum.ReadCount kennedyAdjective? Kennedy2007.Examples.all 19 ∧
      Kennedy2007.Examples.all.filter (¬ ·.Fits kennedyAdjective? predicted) =
        [Kennedy2007.Examples.ex_65a_slightly_full, Kennedy2007.Examples.ex_65b_slightly_empty,
          Kennedy2007.Examples.ex_65b_slightly_closed] := by
  decide +kernel

/-! ### *Exactly* with vague predicates (§3.3) -/

section Exactly

variable {E D : Type*} {𝓔 : Set (Set E)} {P : Set E} {x : E}

-- (42): the strictest extension, a proper subset of every other, is the least one
theorem isLeast_iff_ssubset : IsLeast 𝓔 P ↔ P ∈ 𝓔 ∧ ∀ Q ∈ 𝓔, P ≠ Q → P ⊂ Q :=
  and_congr_right fun _ ↦ ⟨fun h _ hQ hne ↦ (h hQ).ssubset_of_ne hne, fun h Q hQ ↦ by
    by_cases e : P = Q
    exacts [e.le, (h Q hQ e).subset]⟩

-- where there is a strictest extension, to be outside it is to be outside some extension
theorem notMem_iff_of_isLeast (h : IsLeast 𝓔 P) : x ∉ P ↔ ∃ Q ∈ 𝓔, x ∉ Q :=
  ⟨fun hx ↦ ⟨P, h.1, hx⟩, fun ⟨_, hQ, hx⟩ hP ↦ hx (h.2 hQ hP)⟩

/-- The extensions of *tall* have no strictest one when no measure is the greatest, and each object
is outside some extension. -/
theorem not_exactly_tall [LinearOrder D] {μ : E → D} (h : ¬ BddAbove (range μ)) :
    (¬ ∃ P, IsLeast (range fun θ ↦ μ ⁻¹' Ioi θ) P) ∧
      ∀ x, ∃ Q ∈ range fun θ ↦ μ ⁻¹' Ioi θ, x ∉ Q := by
  refine ⟨?_, fun x ↦ ⟨_, ⟨μ x, rfl⟩, lt_irrefl _⟩⟩
  rintro ⟨_, ⟨θ, rfl⟩, hP⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := not_bddAbove_iff.1 h θ
  exact lt_irrefl _ (hP ⟨μ y, rfl⟩ hy)

-- scalar *exactly*: the point is the strictest of the intervals around it
theorem isLeast_singleton_range_Icc [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D]
    (p : D) : IsLeast ((fun g ↦ Icc (p - g) (p + g)) '' Ici 0) {p} :=
  ⟨⟨0, self_mem_Ici, by simp⟩, by
    rintro _ ⟨g, hg, rfl⟩
    exact singleton_subset_iff.2 ⟨sub_le_self p hg, le_add_of_nonneg_right hg⟩⟩

/-- The foods of (38), and red wine. -/
inductive Food
  | tofu | salmon | spinach | brownRice | nuts | avocado | yogurt | redWine
  deriving DecidableEq, Fintype

open Food in
/-- (38): four extensions of *healthy*. -/
def healthy : Finset (Finset Food) :=
  {{tofu, salmon, spinach}, {tofu, salmon, spinach, brownRice}, {tofu, spinach, nuts},
    {tofu, salmon, spinach, brownRice, avocado, nuts, yogurt}}

-- *exactly healthy* is undefined, and red wine is not exactly healthy
theorem not_exactly_healthy :
    (¬ ∃ P ∈ healthy, ∀ Q ∈ healthy, P ⊆ Q) ∧ ∃ Q ∈ healthy, Food.redWine ∉ Q := by
  decide

end Exactly

end Solt2012
