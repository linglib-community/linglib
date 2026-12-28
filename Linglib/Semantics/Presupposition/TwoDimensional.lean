module

public import Linglib.Semantics.ConventionalImplicature
public import Linglib.Semantics.Presupposition.Basic

/-!
# Two-dimensional presupposition

A two-dimensional account of presupposition computes what a sentence asserts and what it
presupposes as separate propositions. A sentence denotes a `TwoDim W (W → Prop)`, whose at-issue
content is the assertion and whose not-at-issue content is the presupposition. Forgetting the
assertion where the presupposition fails leaves a trivalent proposition.

Under the connectives that combine assertions pointwise, a compound presupposes whatever its parts
do. The filtering connectives of Karttunen and Peters weaken this. A conjunction or a conditional
presupposes what its first part does, and what its second part does wherever the first part's
assertion holds. A disjunction treats its two parts alike, and the presupposition of each is
required only where the assertion of the other fails.

The filtering conjunction and conditional are the Middle Kleene connectives in two dimensions. The
filtering disjunction is close to the Strong Kleene one, but it reads an assertion where its
presupposition has failed. If both assertions hold and both presuppositions fail, then it is true
and the Strong Kleene disjunction is undefined.

A context entails the presupposition of a filtering disjunction when, updated with the negation of
either disjunct, it entails the presupposition of the other. The presuppositions of the disjuncts
may then conflict. The example is admitted in a context which entails that Slobovia is a monarchy
or a republic, that Bill has met the King if it is a monarchy, and that he has met the President
if it is a republic.

Examples [karttunen-1974-presupposition]: (28)

## Main definitions

* `TwoDim.toTrivalent`: the trivalent proposition of a two-dimensional one.
* `TwoDim.andFilter`, `TwoDim.impFilter`, `TwoDim.orFilter`: the filtering connectives.
* `TwoDim.factive`: the sentence of a factive predicate over any attitude.

## Main results

* `TwoDim.toTrivalent_andFilter`, `TwoDim.toTrivalent_impFilter`: the filtering conjunction and
  conditional evaluate to the Middle Kleene ones.
* `TwoDim.toTrivalent_orFilter_eq_sup_iff`: where the filtering disjunction evaluates to the Strong
  Kleene one.
* `TwoDim.le_notAtIssue_orFilter_iff`: the contexts that admit the filtering disjunction.
* `TwoDim.orFilter_not_trivalent`: the filtering disjunction is not an operation on truth values.
* `TwoDim.exists_seq_notAtIssue_ne_impFilter`: filtering is not applicative.

## Implementation notes

* The filtering conjunction and conditional are binds of the writer monad, since the assertion of
  the first part decides what the second contributes to the presupposition. A bind always passes on
  the presupposition of the part it runs first, so the filtering disjunction is given directly.
* Karttunen and Peters add to the conditional the implicature that its antecedent is not known to
  be false. It is left out here.

## References

* [karttunen-peters-1979]
* [karttunen-1974-presupposition]
* [peters-1979]
* [yagi-2025]
* [kalomoiros-schwarz-2021]
* [heim-1992]
* [van-der-sandt-1992]
* [delpinal-bassi-sauerland-2024]
-/

@[expose] public section

namespace ConventionalImplicature.TwoDim

universe u

variable {W : Type u}

section Trivalent

open Classical

variable (p q : TwoDim W (W → Prop)) {w : W}

/-- A two-dimensional proposition evaluates to the trivalent proposition undefined where its
not-at-issue content fails and the classical value of its at-issue content elsewhere. -/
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

/-- The filtering conjunction ([karttunen-peters-1979]) asserts both conjuncts. It presupposes what
the first conjunct does, and what the second does wherever the first conjunct's assertion holds:
*Bill indulges in booze and John drinks too* presupposes only that if Bill indulges in booze then
someone other than John drinks. -/
def andFilter : TwoDim W (W → Prop) := p >>= fun a ↦ .mk (a ⊓ q.atIssue) (a ⇨ q.notAtIssue)

@[simp] theorem atIssue_andFilter : (p.andFilter q).atIssue = p.atIssue ⊓ q.atIssue := rfl

@[simp] theorem notAtIssue_andFilter :
    (p.andFilter q).notAtIssue = p.notAtIssue ⊓ (p.atIssue ⇨ q.notAtIssue) := rfl

/-- The filtering conjunction evaluates to the Middle Kleene conjunction of [peters-1979]. -/
theorem toTrivalent_andFilter :
    (p.andFilter q).toTrivalent w = (p.toTrivalent w).meetMiddle (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp [himp_eq]; tauto)
    (by simp [himp_eq]; tauto)

/-- The filtering conditional ([karttunen-peters-1979]) asserts the material conditional and has
the presupposition of the filtering conjunction. The contexts that entail this presupposition are
those that admit the conditional in the sense of [karttunen-1974-presupposition]. -/
def impFilter : TwoDim W (W → Prop) := p >>= fun a ↦ .mk (a ⇨ q.atIssue) (a ⇨ q.notAtIssue)

@[simp] theorem atIssue_impFilter : (p.impFilter q).atIssue = p.atIssue ⇨ q.atIssue := rfl

@[simp] theorem notAtIssue_impFilter :
    (p.impFilter q).notAtIssue = p.notAtIssue ⊓ (p.atIssue ⇨ q.notAtIssue) := rfl

/-- The filtering conditional evaluates to the Middle Kleene conditional of [peters-1979]. -/
theorem toTrivalent_impFilter :
    (p.impFilter q).toTrivalent w = ((p.toTrivalent w)ᶜ).joinMiddle (q.toTrivalent w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp [himp_eq]; tauto)
    (by simp [himp_eq]; tauto)

/-- Filtering is not applicative: an operation on the assertions of two meanings presupposes the
same whatever they assert, so none presupposes what the filtering conditional does. -/
theorem exists_seq_notAtIssue_ne_impFilter [Nonempty W] :
    ∃ p q : TwoDim W (W → Prop), ∀ f : (W → Prop) → (W → Prop) → W → Prop,
      (f <$> p <*> q).notAtIssue ≠ (p.impFilter q).notAtIssue := by
  refine ⟨.mk ⊥ ⊤, .mk ⊥ ⊥, fun f h ↦ ?_⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa using congrFun h w

/-- The filtering disjunction ([karttunen-peters-1979]) asserts the disjunction. The presupposition
of each disjunct is required wherever the other disjunct's assertion fails, so *either John drinks
too or Bill doesn't use any liquor* presupposes only that if Bill uses liquor then someone other
than John drinks. [kalomoiros-schwarz-2021] give experimental support for the symmetry. -/
def orFilter : TwoDim W (W → Prop) :=
  .mk (p.atIssue ⊔ q.atIssue) ((p.notAtIssue ⊔ q.atIssue) ⊓ (p.atIssue ⊔ q.notAtIssue))

@[simp] theorem atIssue_orFilter : (p.orFilter q).atIssue = p.atIssue ⊔ q.atIssue := rfl

@[simp] theorem notAtIssue_orFilter :
    (p.orFilter q).notAtIssue = (p.notAtIssue ⊔ q.atIssue) ⊓ (p.atIssue ⊔ q.notAtIssue) := rfl

theorem orFilter_comm : p.orFilter q = q.orFilter p :=
  TwoDim.ext (sup_comm ..) (by simp [inf_comm, sup_comm])

/-- A context admits the filtering disjunction exactly when, updated with the negation of either
disjunct, it admits the other. This is the symmetric condition that
[karttunen-1974-presupposition] considers for *or*. -/
theorem le_notAtIssue_orFilter_iff {C : W → Prop} :
    C ≤ (p.orFilter q).notAtIssue ↔
      C ⊓ p.atIssueᶜ ≤ q.notAtIssue ∧ C ⊓ q.atIssueᶜ ≤ p.notAtIssue := by
  rw [notAtIssue_orFilter, le_inf_iff, ← sdiff_eq, ← sdiff_eq, sdiff_le_iff, sdiff_le_iff,
    sup_comm p.notAtIssue, and_comm]

/-- A context admits a filtering disjunction if it entails that one of the two presuppositions
holds and that each disjunct is true if its own presupposition is. -/
theorem le_notAtIssue_orFilter {C : W → Prop} (h : C ≤ p.notAtIssue ⊔ q.notAtIssue)
    (hp : C ⊓ p.notAtIssue ≤ p.atIssue) (hq : C ⊓ q.notAtIssue ≤ q.atIssue) :
    C ≤ (p.orFilter q).notAtIssue := fun w hw ↦
  (h w hw).elim (fun h ↦ ⟨.inl h, .inl (hp w ⟨hw, h⟩)⟩) fun h ↦ ⟨.inr (hq w ⟨hw, h⟩), .inr h⟩

theorem toTrivalent_orFilter_eq_true_iff :
    (p.orFilter q).toTrivalent w = .true ↔
      p.toTrivalent w = .true ∨ q.toTrivalent w = .true ∨ p.atIssue w ∧ q.atIssue w := by
  simp
  tauto

/-- The filtering disjunction evaluates to the Strong Kleene disjunction except where both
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

/-- No operation on truth values is the filtering disjunction, since it reads the assertion of an
undefined disjunct. -/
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

/-- Where the presuppositions of its disjuncts conflict, a filtering disjunction is true if it is
defined. [yagi-2025] objects that *Suzan either met the king or the president of Bessarabia* can
be false. -/
theorem atIssue_orFilter_of_conflict (h : ¬ (p.notAtIssue w ∧ q.notAtIssue w))
    (hpq : (p.orFilter q).notAtIssue w) : (p.orFilter q).atIssue w := by
  simp at hpq ⊢
  tauto

/-! ### Factive predicates -/

/-- The sentence of a factive predicate asserts the attitude `att` toward what its complement
asserts, and presupposes that the complement is true, its own presupposition included. The
complement's presupposition thereby projects to the world of evaluation, the rule
[delpinal-bassi-sauerland-2024] take from [van-der-sandt-1992], and not into the attitude, the rule
they take from [heim-1992]. -/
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
