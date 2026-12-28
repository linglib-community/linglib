/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.ConventionalImplicature
public import Linglib.Semantics.Presupposition.Basic

/-!
# Two-dimensional presupposition

This file defines the filtering connectives on two-dimensional propositions. The at-issue content
of `p : TwoDim W (W → Prop)` is what `p` asserts and its not-at-issue content is what `p`
presupposes. Evaluating `p` as undefined where its presupposition fails gives a trivalent
proposition `p.toTrivalent`, and we compare the filtering connectives with the Middle Kleene and
Strong Kleene ones under this map.

The presuppositions of the two disjuncts of a filtering disjunction may be incompatible.

Examples [karttunen-1974-presupposition]: (28)

## Main definitions

* `TwoDim.toTrivalent p`: the trivalent proposition of `p`.
* `TwoDim.andFilter p q`, `TwoDim.impFilter p q`, `TwoDim.orFilter p q`: the filtering conjunction,
  conditional and disjunction.
* `TwoDim.factive att p`: the factive sentence with attitude `att` and complement `p`.

## Main results

* `TwoDim.toTrivalent_andFilter`, `TwoDim.toTrivalent_impFilter`: filtering conjunction and
  conditional are the Middle Kleene ones.
* `TwoDim.toTrivalent_orFilter_eq_sup_iff`: filtering disjunction is the Strong Kleene one except
  where both assertions hold and both presuppositions fail.

## Implementation notes

`andFilter`, `impFilter` and `factive` are binds of the writer monad. The presupposition of a bind
entails that of its first argument, so `orFilter` is defined directly.

## References

* [karttunen-peters-1979]
* [karttunen-1974-presupposition]
* [peters-1979]
* [yagi-2025]
-/

@[expose] public section

namespace ConventionalImplicature.TwoDim

universe u

variable {W : Type u}

section Trivalent

open Classical

variable (p q : TwoDim W (W → Prop)) {w : W}

/-- The trivalent proposition of `p`: undefined where the presupposition of `p` fails, and
otherwise the truth value of its assertion. -/
noncomputable def toTrivalent : W → Trivalent :=
  Trivalent.condEvent p.notAtIssue p.atIssue

@[simp] theorem toTrivalent_eq_true_iff :
    p.toTrivalent w = .true ↔ p.notAtIssue w ∧ p.atIssue w := by
  simp [toTrivalent]

@[simp] theorem toTrivalent_eq_false_iff :
    p.toTrivalent w = .false ↔ p.notAtIssue w ∧ ¬ p.atIssue w := by
  simp [toTrivalent]

@[simp] theorem toTrivalent_eq_undefined_iff : p.toTrivalent w = .undefined ↔ ¬ p.notAtIssue w := by
  simp [toTrivalent]

theorem toTrivalent_neg : p.neg.toTrivalent = p.toTrivalentᶜ :=
  funext fun _ ↦ Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

theorem toTrivalent_and : (p.and q).toTrivalent w = (p.toTrivalent w).meetWeak (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp [imp_iff_not_or])
    (by simp [and_and_and_comm])

theorem toTrivalent_or : (p.or q).toTrivalent w = (p.toTrivalent w).joinWeak (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff
    (by simp [Trivalent.joinWeak_eq_undefined_iff, imp_iff_not_or])
    (by simp [Trivalent.joinWeak_eq_true_iff]; tauto)

theorem toTrivalent_imp :
    (p.imp q).toTrivalent w = ((p.toTrivalent w)ᶜ).joinWeak (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff
    (by simp [Trivalent.joinWeak_eq_undefined_iff, imp_iff_not_or])
    (by simp [Trivalent.joinWeak_eq_true_iff, himp_eq]; tauto)

/-! ### Filtering connectives -/

/-- The filtering conjunction of [karttunen-peters-1979]. It presupposes that `p` is defined and
that `q` is defined if the assertion of `p` holds. -/
def andFilter : TwoDim W (W → Prop) := p >>= fun a ↦ .mk (a ⊓ q.atIssue) (a ⇨ q.notAtIssue)

@[simp] theorem atIssue_andFilter : (p.andFilter q).atIssue = p.atIssue ⊓ q.atIssue := rfl

@[simp] theorem notAtIssue_andFilter :
    (p.andFilter q).notAtIssue = p.notAtIssue ⊓ (p.atIssue ⇨ q.notAtIssue) := rfl

/-- The filtering conjunction is the Middle Kleene conjunction. -/
theorem toTrivalent_andFilter :
    (p.andFilter q).toTrivalent w = (p.toTrivalent w).meetMiddle (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp [himp_eq]; tauto)
    (by simp [himp_eq]; tauto)

/-- The filtering conditional of [karttunen-peters-1979]. It has the presupposition of
`p.andFilter q`. -/
def impFilter : TwoDim W (W → Prop) := p >>= fun a ↦ .mk (a ⇨ q.atIssue) (a ⇨ q.notAtIssue)

@[simp] theorem atIssue_impFilter : (p.impFilter q).atIssue = p.atIssue ⇨ q.atIssue := rfl

@[simp] theorem notAtIssue_impFilter :
    (p.impFilter q).notAtIssue = p.notAtIssue ⊓ (p.atIssue ⇨ q.notAtIssue) := rfl

/-- The filtering conditional is the Middle Kleene conditional. -/
theorem toTrivalent_impFilter :
    (p.impFilter q).toTrivalent w = ((p.toTrivalent w)ᶜ).joinMiddle (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp [himp_eq]; tauto)
    (by simp [himp_eq]; tauto)

theorem exists_seq_notAtIssue_ne_impFilter [Nonempty W] :
    ∃ p q : TwoDim W (W → Prop), ∀ f : (W → Prop) → (W → Prop) → W → Prop,
      (f <$> p <*> q).notAtIssue ≠ (p.impFilter q).notAtIssue := by
  refine ⟨.mk ⊥ ⊤, .mk ⊥ ⊥, fun f h ↦ ?_⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa using congrFun h w

/-- The filtering disjunction of [karttunen-peters-1979]. It presupposes that each disjunct is
defined if the assertion of the other fails. -/
def orFilter : TwoDim W (W → Prop) :=
  .mk (p.atIssue ⊔ q.atIssue) ((p.notAtIssue ⊔ q.atIssue) ⊓ (p.atIssue ⊔ q.notAtIssue))

@[simp] theorem atIssue_orFilter : (p.orFilter q).atIssue = p.atIssue ⊔ q.atIssue := rfl

@[simp] theorem notAtIssue_orFilter :
    (p.orFilter q).notAtIssue = (p.notAtIssue ⊔ q.atIssue) ⊓ (p.atIssue ⊔ q.notAtIssue) := rfl

theorem orFilter_comm : p.orFilter q = q.orFilter p :=
  TwoDim.ext (sup_comm ..) (by simp [inf_comm, sup_comm])

/-- A context `C` entails the presupposition of `p.orFilter q` if and only if `C`, updated with the
negation of either disjunct, entails the presupposition of the other. -/
theorem le_notAtIssue_orFilter_iff {C : W → Prop} :
    C ≤ (p.orFilter q).notAtIssue ↔
      C ⊓ p.atIssueᶜ ≤ q.notAtIssue ∧ C ⊓ q.atIssueᶜ ≤ p.notAtIssue := by
  rw [notAtIssue_orFilter, le_inf_iff, ← sdiff_eq, ← sdiff_eq, sdiff_le_iff, sdiff_le_iff,
    sup_comm p.notAtIssue, and_comm]

theorem le_notAtIssue_orFilter {C : W → Prop} (h : C ≤ p.notAtIssue ⊔ q.notAtIssue)
    (hp : C ⊓ p.notAtIssue ≤ p.atIssue) (hq : C ⊓ q.notAtIssue ≤ q.atIssue) :
    C ≤ (p.orFilter q).notAtIssue := fun w hw ↦
  (h w hw).elim (fun h ↦ ⟨.inl h, .inl (hp w ⟨hw, h⟩)⟩) fun h ↦ ⟨.inr (hq w ⟨hw, h⟩), .inr h⟩

theorem toTrivalent_orFilter_eq_true_iff :
    (p.orFilter q).toTrivalent w = .true ↔
      p.toTrivalent w = .true ∨ q.toTrivalent w = .true ∨ p.atIssue w ∧ q.atIssue w := by
  simp
  tauto

/-- The filtering disjunction agrees with the Strong Kleene disjunction except where both
assertions hold and both presuppositions fail. -/
theorem toTrivalent_orFilter_eq_sup_iff :
    (p.orFilter q).toTrivalent w = p.toTrivalent w ⊔ q.toTrivalent w ↔
      (p.atIssue w ∧ q.atIssue w → p.notAtIssue w ∨ q.notAtIssue w) := by
  refine ⟨fun h ha ↦ ?_, fun h ↦ Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_⟩
  · have := h.symm.trans ((toTrivalent_orFilter_eq_true_iff p q).2 (.inr (.inr ha)))
    simp at this
    tauto
  · simp
    tauto
  · simp
    tauto

/-- The filtering disjunction is not induced by an operation on truth values. -/
theorem orFilter_not_trivalent (w : W) :
    ¬ ∃ f : Trivalent → Trivalent → Trivalent, ∀ p q : TwoDim W (W → Prop),
      (p.orFilter q).toTrivalent w = f (p.toTrivalent w) (q.toTrivalent w) := by
  rintro ⟨f, hf⟩
  have hu (a : W → Prop) : (TwoDim.mk a ⊥).toTrivalent w = .undefined := by simp
  have h₁ := hf (.mk ⊤ ⊥) (.mk ⊤ ⊥)
  have h₂ := hf (.mk ⊥ ⊥) (.mk ⊥ ⊥)
  rw [hu, (toTrivalent_orFilter_eq_true_iff ..).2 (by simp)] at h₁
  rw [hu, ← h₁] at h₂
  simp at h₂

/-- If at most one disjunct is defined, then a filtering disjunction is true where it is defined
([yagi-2025]). -/
theorem atIssue_orFilter_of_conflict (h : ¬ (p.notAtIssue w ∧ q.notAtIssue w))
    (hpq : (p.orFilter q).notAtIssue w) : (p.orFilter q).atIssue w := by
  simp at hpq ⊢
  tauto

/-! ### Factive predicates -/

/-- The factive sentence with attitude `att` and complement `p`. It asserts `att` of the assertion
of `p`, and presupposes both contents of `p`. -/
def factive (att : (W → Prop) → W → Prop) (p : TwoDim W (W → Prop)) : TwoDim W (W → Prop) :=
  p >>= fun a ↦ .mk (att a) a

variable (att : (W → Prop) → W → Prop)

@[simp] theorem atIssue_factive : (factive att p).atIssue = att p.atIssue := rfl

@[simp] theorem notAtIssue_factive : (factive att p).notAtIssue = p.notAtIssue ⊓ p.atIssue := rfl

theorem toTrivalent_factive_pure (a : W → Prop) :
    (factive att (pure a)).toTrivalent = Presupposition.factive att a :=
  congrArg (Trivalent.condEvent · (att a)) (top_inf_eq a)

end Trivalent

end ConventionalImplicature.TwoDim
