module

public import Linglib.Core.Order.OrdConnected
public import Linglib.Morphology.Exponence.Select
public import Linglib.Morphology.Inflection.Paradigm.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Minimal
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Order.UpperLower.Basic

/-!
# Rules of exponence over a containment hierarchy

In a *containment hierarchy* the structure of each grade contains that of every lower grade, as the
superlative contains the comparative and the comparative the positive. A *span rule* realizes an
initial span of the hierarchy, optionally conditioned on a higher head, and applies from its
*threshold* up. Of the rules that apply at a grade, Elsewhere insertion selects the one of greatest
threshold.

In *good*, *better*, *best* one rule realizes the root in the positive and another from the
comparative up. If no two rules share an exponent, a form never recurs across a different one. If
in addition every threshold below that of a rule is the threshold of some rule, a form that fills
two grades fills every grade above them, which excludes the pattern AAB, in which only the
superlative is suppletive.

## Main definitions

* `Morphology.SpanRule`: rules of exponence over a hierarchy of `n` grades.
* `Morphology.SpanRule.realize`: the exponent selected at a grade.
* `Morphology.SpanRule.Markedness`, `Morphology.SpanRule.Adjacent`, `Morphology.SpanRule.Grounded`:
  conditions on rule sets.

## Main results

* `Morphology.SpanRule.isContiguous_realize`: a rule set without homophonous rules realizes
  contiguous patterns.
* `Morphology.SpanRule.threshold_le_of_realize_eq`: a grounded rule set that realizes two grades
  alike has no threshold above the lower.
* `Morphology.SpanRule.exists_realize_eq_iff`: markedness with adjacency allows exactly the
  paradigms in which each form fills a single grade or every grade from some grade up.

## References

* [bobaljik-2012]
* [halle-1997]
* [kiparsky-1973]
-/

@[expose] public section

namespace Morphology

variable {n : ℕ} {F : Type*}

/-- A rule of exponence ([bobaljik-2012]) over an `n`-grade containment hierarchy realizes the
initial span `[0, spans]`, the bare root when `spans = 0` and a portmanteau when `spans > 0`, and
applies only when its conditioning head `context`, if any, is present. In Latin `bon` is
`⟨bon, 0, none⟩`, `mel-` is `⟨mel, 0, some 1⟩` and the portmanteau `opt-` is `⟨opt, 1, some 2⟩`. -/
structure SpanRule (n : ℕ) (F : Type*) where
  /-- The exponent inserted for the span. -/
  exponent : F
  /-- The upper end of the exponed initial span `[0, spans]`. -/
  spans : Fin n
  /-- The head whose presence conditions the rule, if any. -/
  context : Option (Fin n)
  deriving DecidableEq, Repr

/-- The least grade at which the rule applies, the least containing both the exponed span and
the conditioning head. -/
def SpanRule.threshold (it : SpanRule n F) : Fin n :=
  max it.spans (it.context.getD it.spans)

/-- A rule applies at the grades from its threshold up. -/
instance : ExponenceRule (SpanRule n F) (Fin n) F :=
  ⟨SpanRule.exponent, fun it g ↦ it.threshold ≤ g⟩

instance : DecidableRel (Applies : SpanRule n F → Fin n → Prop) :=
  fun it g ↦ inferInstanceAs (Decidable (it.threshold ≤ g))

namespace SpanRule

variable {it jt : SpanRule n F} {g g' : Fin n} {φ : F}

@[simp] theorem applies_iff : Applies it g ↔ it.threshold ≤ g := Iff.rfl

@[simp] theorem exponent_eq : ExponenceRule.exponent it = it.exponent := rfl

/-- Over a linear hierarchy the applicability sets are nested, so specificity is the reverse of
threshold order and the Elsewhere ordering ([kiparsky-1973]) is total. -/
theorem applySet_subset_iff : applySet it ⊆ applySet jt ↔ jt.threshold ≤ it.threshold :=
  Set.Ici_subset_Ici

theorem applySet_ssubset_iff : applySet it ⊂ applySet jt ↔ jt.threshold < it.threshold :=
  Set.Ici_ssubset_Ici

/-! ### Conditions on rule sets -/

/-- Conditioning heads cover the exponed span, the adjacency condition on contextual allomorphy
that [bobaljik-2012] tentatively adopts. -/
def Adjacent (v : RuleSet (SpanRule n F)) : Prop :=
  ∀ it ∈ v, ∀ c : Fin n, it.context = some c → it.spans ⋖ c

instance (v : RuleSet (SpanRule n F)) : Decidable (Adjacent v) :=
  decidable_of_iff (∀ it ∈ v, ∀ c : Fin n, it.context = some c → (it.spans : ℕ) + 1 = c) <| by
    simp [Adjacent]

/-- [bobaljik-2012]'s markedness condition requires, for each context-sensitive rule involving a
node, a context-free rule involving that node. A rule involves the nodes `[0, k]` of its span,
context-sensitively below its threshold, and a context-free rule for `[0, k]` is one of
threshold `k`, so every threshold below a rule's and within its span is some rule's. -/
def Markedness (v : RuleSet (SpanRule n F)) : Prop :=
  ∀ it ∈ v, ∀ k : Fin n, k ≤ it.spans → k < it.threshold → ∃ jt ∈ v, jt.threshold = k

instance (v : RuleSet (SpanRule n F)) : Decidable (Markedness v) := by
  unfold Markedness; infer_instance

/-- A rule set is grounded when its thresholds form a lower set (the name is ours). This
strengthens the markedness condition to the thresholds between a rule's span and its context,
which adjacency leaves empty. -/
def Grounded (v : RuleSet (SpanRule n F)) : Prop :=
  IsLowerSet (threshold '' {it | it ∈ v})

theorem grounded_iff {v : RuleSet (SpanRule n F)} :
    Grounded v ↔ ∀ it ∈ v, ∀ k < it.threshold, ∃ jt ∈ v, jt.threshold = k := by
  simp only [Grounded, isLowerSet_iff_forall_lt, Set.mem_image]
  exact ⟨fun h it hit k hk ↦ h hk ⟨it, hit, rfl⟩, fun h _ k hk ⟨it, hit, he⟩ ↦ h it hit k (he ▸ hk)⟩

instance (v : RuleSet (SpanRule n F)) : Decidable (Grounded v) :=
  decidable_of_iff _ grounded_iff.symm

theorem Grounded.markedness {v : RuleSet (SpanRule n F)} (h : Grounded v) : Markedness v :=
  fun it hit k _ hk ↦ grounded_iff.1 h it hit k hk

/-- Under adjacency the markedness condition is grounding. -/
theorem markedness_iff_grounded {v : RuleSet (SpanRule n F)} (hA : Adjacent v) :
    Markedness v ↔ Grounded v := by
  refine ⟨fun hM ↦ grounded_iff.2 fun it hit k hk ↦ hM it hit k ?_ hk, Grounded.markedness⟩
  rcases hc : it.context with - | c
  · simp only [threshold, hc, Option.getD_none, max_self] at hk
    exact hk.le
  · rw [threshold, hc, Option.getD_some] at hk
    exact (lt_max_iff.mp hk).elim le_of_lt (hA it hit c hc).le_of_lt

/-! ### Elsewhere insertion -/

/-- Elsewhere insertion realizes at each grade the exponent of the applicable rule of greatest
threshold, the most specific, the first listed on ties, and `none` where no rule applies. -/
abbrev realize (v : RuleSet (SpanRule n F)) : Paradigm n (Option F) :=
  v.realize threshold

variable {v : RuleSet (SpanRule n F)}

/-- Elsewhere gaps propagate downward, since a rule applying at a grade applies at every higher
one; spellout gaps propagate the other way (`SupersetRule.realize_eq_none_of_le`). -/
theorem realize_eq_none_of_le (h : realize v g' = none) (hg : g ≤ g') : realize v g = none :=
  Option.map_eq_none_iff.mpr <| RuleSet.selectMinimal_eq_none_of_applies
    (fun _ _ hs ↦ le_trans hs hg) (Option.map_eq_none_iff.mp h)

/-- The rule selected at a grade is realized at every lower grade its threshold reaches, so
Elsewhere insertion plateaus between thresholds. -/
theorem realize_eq_of_threshold_le (h : v.selectBy threshold g' = some it)
    (hit : it.threshold ≤ g) (hg : g ≤ g') : realize v g = realize v g' :=
  congrArg (Option.map _) <|
    (RuleSet.selectBy_eq_some_of_applies (fun _ _ hs ↦ le_trans hs hg) h hit).trans h.symm

/-! ### *ABA and the plateau -/

/-- Elsewhere insertion over an antihomophonous rule set is contiguous ([bobaljik-2012]
§2.2). -/
theorem isContiguous_realize (hv : v.Antihomophonous) : IsContiguous (realize v) :=
  RuleSet.isContiguous_realize_of_monotone hv fun _ _ _ _ hg hs ↦ le_trans hs hg

theorem realize_const_of_cap {m : Fin n} (hcap : ∀ it ∈ v, it.threshold ≤ m) (hg : m ≤ g)
    (hg' : m ≤ g') : realize v g = realize v g' :=
  RuleSet.realizeMinimal_congr <| List.filter_congr fun it hit ↦ by
    simp [le_trans (hcap it hit) hg, le_trans (hcap it hit) hg']

/-! ### Grounded rule sets -/

/-- In a grounded rule set, the rule selected at a grade that some threshold reaches has that
grade as its threshold. -/
theorem exists_selectBy_threshold_eq (hG : Grounded v) (hit : it ∈ v) (hg : g ≤ it.threshold) :
    ∃ w, v.selectBy threshold g = some w ∧ w.threshold = g := by
  obtain ⟨jt, hjt, rfl⟩ := hG hg ⟨it, hit, rfl⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (RuleSet.selectMinimal_isSome_iff (key := OrderDual.toDual ∘ threshold).mpr ⟨jt, hjt, le_rfl⟩)
  exact ⟨w, hw, le_antisymm (RuleSet.selectMinimal_applies hw)
    (RuleSet.le_of_selectBy_eq_some hw hjt le_rfl)⟩

theorem realize_ne_of_grounded (hv : v.Antihomophonous) (hG : Grounded v) (hit : it ∈ v)
    (hg : g < g') (hg' : g' ≤ it.threshold) : realize v g ≠ realize v g' := by
  obtain ⟨w, hw, rfl⟩ := exists_selectBy_threshold_eq hG hit (hg.le.trans hg')
  obtain ⟨w', hw', rfl⟩ := exists_selectBy_threshold_eq hG hit hg'
  intro h
  simp only [RuleSet.realizeMinimal, hw, hw', Option.map_some, Option.some.injEq] at h
  exact hg.ne (congrArg _ (hv (RuleSet.selectMinimal_mem hw) (RuleSet.selectMinimal_mem hw') h))

/-- A grounded antihomophonous rule set that realizes two grades alike has no threshold above the
lower one. -/
theorem threshold_le_of_realize_eq (hv : v.Antihomophonous) (hG : Grounded v) (hg : g < g')
    (h : realize v g = realize v g') (hit : it ∈ v) : it.threshold ≤ g := by
  refine not_lt.mp fun hlt ↦ ?_
  rcases le_total g' it.threshold with h' | h'
  · exact realize_ne_of_grounded hv hG hit hg h' h
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      (RuleSet.selectMinimal_isSome_iff (key := OrderDual.toDual ∘ threshold).mpr ⟨it, hit, h'⟩)
    exact realize_ne_of_grounded hv hG (RuleSet.selectMinimal_mem hw)
      (hlt.trans_le (RuleSet.le_of_selectBy_eq_some hw hit h')) le_rfl
      (h.trans (realize_eq_of_threshold_le hw le_rfl (RuleSet.selectMinimal_applies hw)).symm)

/-- A grounded antihomophonous rule set that realizes two grades alike realizes every grade above
the lower one in the same way. -/
theorem realize_eq_of_grounded (hv : v.Antihomophonous) (hG : Grounded v) (hg : g < g')
    (h : realize v g = realize v g') {k : Fin n} (hk : g ≤ k) : realize v k = realize v g :=
  realize_const_of_cap (fun _ ↦ threshold_le_of_realize_eq hv hG hg h) hk le_rfl

/-- The rules that introduce each form of `p` at the first grade that has it. -/
private theorem exists_realize_eq {p : Fin n → F}
    (h : ∀ ⦃i j k⦄, i < j → p i = p j → i ≤ k → p k = p i) :
    ∃ v : RuleSet (SpanRule n F), v.Antihomophonous ∧ Adjacent v ∧ Markedness v ∧
      realize v = some ∘ p := by
  classical
  let v : RuleSet (SpanRule n F) :=
    ((List.finRange n).filter fun i ↦ ∀ j < i, p j ≠ p i).map fun i ↦ ⟨p i, i, none⟩
  have hmem (it) : it ∈ v ↔ ∃ i, (∀ j < i, p j ≠ p i) ∧ (⟨p i, i, none⟩ : SpanRule n F) = it := by
    simp [v]
  have hthr (i : Fin n) : (⟨p i, i, none⟩ : SpanRule n F).threshold = i := by simp [threshold]
  have hA : Adjacent v := fun it hit c hc ↦ by
    obtain ⟨i, -, rfl⟩ := (hmem _).1 hit
    simp at hc
  refine ⟨v, fun a ha b hb he ↦ ?_, hA, (markedness_iff_grounded hA).2 (grounded_iff.2
    fun it hit k hk ↦ ?_), funext fun g ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (hmem _).1 ha
    obtain ⟨j, hj, rfl⟩ := (hmem _).1 hb
    have he : p i = p j := he
    obtain rfl : i = j := le_antisymm (not_lt.1 fun hl ↦ hi j hl he.symm)
      (not_lt.1 fun hl ↦ hj i hl he)
    rfl
  · obtain ⟨i, hi, rfl⟩ := (hmem _).1 hit
    rw [hthr] at hk
    exact ⟨_, (hmem _).2 ⟨k, fun j hj he ↦
      hi j (hj.trans hk) (h hj he (hj.trans hk).le).symm, rfl⟩, hthr k⟩
  · obtain ⟨f, hf, hmin⟩ := wellFounded_lt.has_min {i | p i = p g} ⟨g, rfl⟩
    have hf : p f = p g := hf
    refine (RuleSet.realize_eq_of_forall_le (f := threshold)
      ((hmem _).2 ⟨f, fun j hj he ↦ hmin j (he.trans hf) hj, rfl⟩)
      ((hthr f).trans_le (not_lt.1 (hmin g rfl))) (fun s hs hsg ↦ ?_) fun s hs _ he ↦ ?_).trans
      (congrArg some hf)
    · obtain ⟨i, hi, rfl⟩ := (hmem _).1 hs
      rw [applies_iff, hthr] at hsg
      rw [hthr, hthr]
      exact not_lt.1 fun hl ↦ hi f hl (h (hl.trans_le hsg) hf hl.le).symm
    · obtain ⟨i, hi, rfl⟩ := (hmem _).1 hs
      rw [hthr, hthr] at he
      rw [he]

/-- The antihomophonous rule sets with adjacent contexts that meet the markedness condition realize
exactly the paradigms in which each form fills a single grade or every grade from some grade up. -/
theorem exists_realize_eq_iff {p : Fin n → F} :
    (∃ v : RuleSet (SpanRule n F), v.Antihomophonous ∧ Adjacent v ∧ Markedness v ∧
      realize v = some ∘ p) ↔ ∀ i, (p ⁻¹' {p i}).Subsingleton ∨ IsUpperSet (p ⁻¹' {p i}) := by
  refine ⟨fun ⟨v, hv, hA, hM, h⟩ i ↦ or_iff_not_imp_left.2 fun hs a b hab ha ↦ ?_,
    fun h ↦ exists_realize_eq fun i j k hij he hik ↦ ?_⟩
  · have key {x y k : Fin n} (hxy : x < y) (he : p x = p y) (hk : x ≤ k) : p k = p x := by
      have := realize_eq_of_grounded hv ((markedness_iff_grounded hA).1 hM) (g := x) (g' := y)
        (k := k) hxy
      rw [h] at this
      exact Option.some_injective _ (this (congrArg some he) hk)
    obtain ⟨x, y, hx, hy, hlt⟩ : ∃ x y, p x = p i ∧ p y = p i ∧ x < y := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.1 hs
      exact (lt_or_gt_of_ne hxy).elim (⟨x, y, hx, hy, ·⟩) (⟨y, x, hy, hx, ·⟩)
    have ha : p a = p i := ha
    change p b = p i
    obtain rfl | hab := hab.eq_or_lt
    · exact ha
    obtain hxb | hbx := le_or_gt x b
    · exact (key hlt (hx.trans hy.symm) hxb).trans hx
    · exact (key (hab.trans hbx) (ha.trans hx.symm) hab.le).trans ha
  · exact (h i).elim (fun hs ↦ absurd (hs rfl he.symm) hij.ne) fun hu ↦ hu hik rfl

end SpanRule

end Morphology
