module

public import Linglib.Logic.Nonmonotonic.Rational
public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Core.Order.Minimals
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Sum.Order

/-!
# The consequence relation of an ordering of worlds

A ranking of worlds by normality defines a consequence relation: `ψ` follows from `φ` when `ψ`
holds toward the bottom of the ranking on the `φ`-worlds, that is, when it is in the filter
`Filter.atBotOn`. This needs no Limit Assumption: following Burgess the relation is preferential
over every ranking, and it is rational over every total one.

## Main results

* `Nonmonotonic.isPreferential_atBotOn`: every ranking defines a preferential relation.
* `Nonmonotonic.isRational_atBotOn`: every total ranking defines a rational relation.
* `Nonmonotonic.isRational_atBotOn_inter_iff`: within a set a ranking defines a rational relation
  exactly when its strict order is negatively transitive there.
* `Nonmonotonic.exists_not_isRational_atBotOn`: a ranking that is not total can define a relation
  that is not rational.

## Implementation notes

The consequence relation is that of a ranking `f : W → β` into a preordered type, so that
ordering sources, ranking functions, and epistemic states each determine their own order on the
same worlds; a preorder on the worlds is the ranking `id` under that order.

## TODO

* Ranking functions: a ranking function assigns each world an ordinal degree of surprise, zero for
  some world, and each nonempty proposition the least degree of its worlds. Its consequence relation
  is that of the degrees as a ranking, so it is rational. Conditionalization of a ranking function.

## References

* [burgess-1981]
* [goldszmidt-pearl-1996]
* [kraus-lehmann-magidor-1990]
* [lewis-1981]
* [spohn-1988]
-/

@[expose] public section

namespace Nonmonotonic

open Filter

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-! ### The consequence relation of a ranking -/

/-- The consequence relation of a ranking, under which `ψ` follows from `φ` when it holds toward
the bottom of the ranking on the `φ`-worlds, is preferential, with no Limit Assumption
([burgess-1981]). -/
theorem isPreferential_atBotOn {β : Type*} [Preorder β] (f : W → β) :
    IsPreferential fun φ ψ ↦ ψ ∈ atBotOn f φ where
  refl _ := self_mem_atBotOn
  rightWeakening := mem_of_superset
  and := inter_mem
  or h h' := atBotOn_union_le (mem_sup.2 ⟨h, h'⟩)
  cautiousMonotonicity h h' := (atBotOn_inter_of_mem h).le h'

/-- The consequence relation of a total ranking is rational. -/
theorem isRational_atBotOn {β : Type*} [Preorder β] [Std.Total (α := β) (· ≤ ·)] (f : W → β) :
    IsRational fun φ ψ ↦ ψ ∈ atBotOn f φ where
  toIsPreferential := isPreferential_atBotOn f
  rationalMonotonicity h h' := (atBotOn_inter_of_frequently h').le (mem_inf_of_left h)

/-- The relation of a ranking restricted to a set is rational if and only if the strict ranking is
negatively transitive on the set. This is Lewis's comparability, on which points that are tied or
incomparable are interchangeable. -/
theorem isRational_atBotOn_inter_iff {β : Type*} [Preorder β] {f : W → β} {K : Set W} :
    (IsRational fun φ ψ ↦ ψ ∈ atBotOn f (K ∩ φ)) ↔
      ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, f a < f b → f a < f c ∨ f c < f b := by
  constructor
  · intro h a ha b hb c hc hab
    by_contra! ⟨hac, hcb⟩
    have hbc : ¬ f b < f c := fun hbc ↦ hac (hab.trans hbc)
    -- the premise `{a, b, c}` has the consequence `{a, c}`, and is compatible with `{b, c}`
    have h₁ : ({a, c} : Set W) ∈ atBotOn f (K ∩ {a, b, c}) := by
      rw [mem_atBotOn_iff_lt]
      rintro u ⟨-, rfl | rfl | rfl⟩
      · refine ⟨u, by simp [ha], .inl rfl, by simp, ?_⟩
        rintro w ⟨-, rfl | rfl | rfl⟩ hw
        exacts [by simp, absurd hw hab.not_gt, by simp]
      · refine ⟨a, by simp [ha], .inr hab, by simp, ?_⟩
        rintro w ⟨-, rfl | rfl | rfl⟩ hw
        exacts [by simp, absurd hw hab.not_gt, by simp]
      · refine ⟨u, by simp [hc], .inl rfl, by simp, ?_⟩
        rintro w ⟨-, rfl | rfl | rfl⟩ hw
        exacts [by simp, absurd hw hbc, by simp]
    have h₂ : ({b, c}ᶜ : Set W) ∉ atBotOn f (K ∩ {a, b, c}) := fun h ↦ by
      obtain ⟨v, ⟨-, hv⟩, hvc, hv', -⟩ := mem_atBotOn_iff_lt.1 h c (by simp [hc])
      rcases hv with rfl | rfl | rfl
      · exact hvc.elim (fun e ↦ hv' (.inr e)) hac
      · exact hv' (.inl rfl)
      · exact hv' (.inr rfl)
    have h₃ := h.rationalMonotonicity h₁ h₂
    rw [Set.inter_eq_right.2 (Set.subset_insert a {b, c})] at h₃
    obtain ⟨v, ⟨-, hv⟩, hvb, hv', -⟩ := mem_atBotOn_iff_lt.1 h₃ b (by simp [hb])
    have hbc' : b ≠ c := fun e ↦ hac (e ▸ hab)
    rcases hv with rfl | rfl
    · exact hv'.elim (fun e ↦ hab.ne (congrArg f e.symm)) hbc'
    · exact hvb.elim (fun e ↦ hbc' e.symm) hcb
  · intro h
    -- a total preorder with the same strict part on `K`, the points outside `K` on top
    let p : Preorder W := Preorder.ofLE (fun a b ↦ b ∈ K → a ∈ K ∧ ¬ f b < f a)
      (fun a ha ↦ ⟨ha, lt_irrefl _⟩) fun a b c hab hbc hc ↦
        have ⟨hb, hcb⟩ := hbc hc
        have ⟨ha, hba⟩ := hab hb
        ⟨ha, fun hca ↦ (h c hc a ha b hb hca).elim hcb hba⟩
    have hlt {a b : W} (ha : a ∈ K) (hb : b ∈ K) : p.lt a b ↔ f a < f b := by
      refine (p.lt_iff_le_not_ge a b).trans ⟨fun ⟨_, h'⟩ ↦ ?_, fun hab ↦ ⟨fun _ ↦ ⟨ha, hab.not_gt⟩,
        fun h' ↦ (h' ha).2 hab⟩⟩
      exact by_contra fun hab ↦ h' fun _ ↦ ⟨hb, hab⟩
    have : Std.Total p.le := ⟨fun a b ↦ by
      by_contra! ⟨h₁, h₂⟩
      obtain ⟨hb, h₁⟩ := Classical.not_imp.1 h₁
      obtain ⟨ha, h₂⟩ := Classical.not_imp.1 h₂
      exact (not_not.1 fun h' ↦ h₁ ⟨ha, h'⟩).not_gt (not_not.1 fun h' ↦ h₂ ⟨hb, h'⟩)⟩
    have key (φ ψ : Set W) : ψ ∈ atBotOn f (K ∩ φ) ↔ ψ ∈ atBotOn[p] (K ∩ φ) := by
      refine mem_atBotOn_iff_lt.trans (Iff.trans ?_ (@mem_atBotOn_iff_lt _ _ p id _ _).symm)
      refine forall₂_congr fun u hu ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
      exact and_congr (or_congr_right (hlt hv.1 hu.1).symm) <| and_congr_right fun _ ↦
        forall₂_congr fun w hw ↦ imp_congr_left (hlt hw.1 hv.1).symm
    simp only [key]
    exact (@isRational_atBotOn W W p this id).inter_left K

/-- Totality cannot be dropped. Let `0` be more normal than `2` and `1` comparable to
neither. Then normally `0` or `1` holds and it is not normal that `0` holds, yet given `1` or
`2` it is not normal that `0` or `1` holds, since `2` is then minimal. -/
theorem exists_not_isRational_atBotOn :
    ∃ p : Preorder (Fin 3), ¬ IsRational fun φ ψ ↦ ψ ∈ atBotOn[p] φ := by
  let p : Preorder (Fin 3) :=
    Preorder.ofLE (fun w v ↦ w = v ∨ w = 0 ∧ v = 2) (fun _ ↦ Or.inl rfl) (by decide)
  have hle : ∀ w v, p.le w v ↔ w = v ∨ w = 0 ∧ v = 2 := fun _ _ ↦ Iff.rfl
  refine ⟨p, fun h ↦ ?_⟩
  let := p
  simp only [atBotOn_eq_principal_of_wellFoundedLT, mem_principal, minimalFor_id] at h
  have h₁ : p.minimals Set.univ ⊆ {0, 1} := fun w hw ↦ by
    have := hw.2 (Set.mem_univ 0)
    simp only [hle] at this
    clear hw
    revert w; decide
  have h1 : (1 : Fin 3) ∈ p.minimals Set.univ :=
    ⟨trivial, fun v _ hv ↦ by revert hv; simp only [hle]; revert v; decide⟩
  have h2 : (2 : Fin 3) ∈ p.minimals (Set.univ ∩ {1, 2}) :=
    ⟨⟨trivial, by simp⟩, fun v hv hv2 ↦ by
      rcases hv.2 with rfl | rfl
      · revert hv2; simp only [hle]; decide
      · exact Or.inl rfl⟩
  have h₃ := h.rationalMonotonicity h₁ (fun h' ↦ absurd (h' h1) (by simp)) h2
  simp at h₃

end Nonmonotonic
