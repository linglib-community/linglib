module

public import Linglib.Semantics.Negation.Strength.Basic
public import Linglib.Semantics.Presupposition.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.PrimeSeparator
public import Mathlib.Order.SupClosed

/-!
# Strawson properties of operators

An operator `f : α → W → Trivalent` into trivalent propositions has a property `P` of predicates
*in the Strawson sense*, `Strawson P f`, if at each world it agrees, wherever it is defined, with
a predicate `a : α → Prop` that has `P`: `a` holds where `f` is true and fails where `f` is false.
Such an `a` at every world is a *completion* of `f`, an assertion `a : α → W → Prop` with
`f x w ≤ₖ ofProp (a x w)` in the knowledge order.

Taking `P` to be `Antitone` gives von Fintel's Strawson downward entailingness, which keeps the
Fauconnier–Ladusaw theory of negative polarity licensing for operators that are not downward
entailing: `p ≤ q` makes `f q` Strawson-entail `f p`, the presupposition of the conclusion being
a premise. Taking `Monotone` gives Strawson upward entailingness, and taking the preservation of
meets gives Sbardolini's Strawson upward monotonicity, which is Strawson upward entailingness for
any finite number of premises. Taking a strength of negation gives its Strawson form. At the
antimorphic strength the predicate is membership in a prime ideal, and an operator has the
property exactly when no finite meet of arguments it is false of lies below a finite join of
arguments it is true of.

Gajewski's Strawson anti-additivity, the mutual Strawson entailment of `f (p ⊔ q)` and the
conjunction of `f p` and `f q`, is not of this form. It follows from the Strawson form of
anti-additivity and is strictly weaker, since it constrains a join of two arguments only where
the operator is defined there.

## Main definitions

* `Presupposition.StrawsonEntails`: von Fintel's entailment, with the conclusion's presupposition
  as a premise.
* `Presupposition.Strawson`: an operator has a property in the Strawson sense.
* `Presupposition.StrawsonAntitone`, `Presupposition.StrawsonMonotone`: Strawson downward and
  upward entailing operators.
* `Presupposition.StrawsonMultiplicative`: Strawson upward monotone operators.
* `Presupposition.StrawsonAntiAdditive`: Gajewski's Strawson anti-additive operators.

## Main results

* `Presupposition.strawsonEntails_iff_disjoint`: Strawson entailment is the disjointness of the
  premise's truth and the conclusion's falsity.
* `Presupposition.strawsonEntails_not_trans`: Strawson entailment is not transitive.
* `Presupposition.strawson_iff_exists_kLE`: an operator has a property in the Strawson sense
  exactly when it has a completion with the property at each world.
* `Presupposition.strawson_ofProp_iff`: without presuppositions a Strawson property is the
  classical one.
* `Presupposition.Strawson.of_eq_true`: an operator whose truth has a property, its
  presupposition counted in, has the property in the Strawson sense.
* `Presupposition.strawsonAntitone_iff`, `Presupposition.strawsonMonotone_iff`: an operator is
  Strawson downward or upward entailing exactly when it is false of no argument below or above
  one it is true of.
* `Presupposition.strawsonMultiplicative_iff`: an operator is Strawson upward monotone exactly
  when it is false of no argument above a finite meet of arguments it is true of.
* `Presupposition.strawson_hasStrength_antimorphic_iff`: the Strawson form of antimorphy, by the
  prime ideal theorem.
* `Presupposition.strawsonAntiAdditive_iff`: Strawson anti-additivity is Strawson downward
  entailingness together with the condition that two truths never join to a falsity.
* `Presupposition.StrawsonAntiAdditive.of_strawson`,
  `Presupposition.strawsonAntiAdditive_not_strawson`: Strawson anti-additivity follows from the
  Strawson form of anti-additivity, and not conversely.
* `Presupposition.strawsonMonotone_and_strawsonAntitone_iff`: an operator is Strawson upward and
  downward entailing exactly when it takes the same value at comparable arguments wherever both
  values are defined.

## Implementation notes

The property `P` is a predicate on `α → Prop` and is read at each world, so that `Monotone`,
`Antitone` and `Negation.HasStrength` are arguments as they stand. The alternative, monotonicity
for an order on trivalent propositions, is not available: Strawson entailment is not transitive.

Strawson entailment takes the presuppositions of premise and conclusion alike as premises, as in
von Fintel's Strawson validity and Gajewski's own proofs, rather than the literal clause of
Gajewski's cross-categorial definition at type `t`.

Strawson upward monotonicity takes at least one premise, the preservation of binary meets saying
nothing of a top element.

## References

* [strawson-1952]
* [von-fintel-1999]
* [gajewski-2005]
* [gajewski-2011]
* [sbardolini-2026]
* [zwarts-1998]
* [atlas-1996]
-/

@[expose] public section

namespace Presupposition

open Trivalent Bilattice Negation

variable {α β W : Type*}

/-! ### Strawson entailment -/

/-- Strawson entailment ([von-fintel-1999]) requires `q` to be true wherever `p` is true and `q`
is defined, the conclusion's presupposition being a premise added to the entailment rather than
something the entailment delivers. -/
def StrawsonEntails (p q : W → Trivalent) : Prop :=
  ∀ w, p w = .true → q w ≠ .undefined → q w = .true

theorem strawsonEntails_iff {p q : W → Trivalent} :
    StrawsonEntails p q ↔ ∀ w, p w = .true → q w ≠ .false :=
  forall_congr' fun w ↦ imp_congr_right fun _ ↦ by cases q w <;> simp

/-- Strawson entailment is the disjointness of the premise's truth and the conclusion's falsity. -/
theorem strawsonEntails_iff_disjoint {p q : W → Trivalent} :
    StrawsonEntails p q ↔ Disjoint (Trivalent.posExt p) (Trivalent.negExt q) :=
  strawsonEntails_iff.trans
    ⟨fun h ↦ Set.disjoint_left.2 fun w hp ↦ h w hp, fun h _ hp ↦ Set.disjoint_left.1 h hp⟩

/-- Strawson entailment is not transitive, since an undefined middle term discharges both premises
vacuously, so it supports no `Preorder`. -/
theorem strawsonEntails_not_trans :
    ¬ ∀ p q r : Unit → Trivalent,
      StrawsonEntails p q → StrawsonEntails q r → StrawsonEntails p r := by
  intro h
  have := h (fun _ ↦ .true) (fun _ ↦ .undefined) (fun _ ↦ .false) (fun _ _ h ↦ absurd rfl h)
    (fun _ h ↦ by simp at h) () rfl (by simp)
  simp at this

/-! ### Strawson properties -/

section Strawson

variable {P Q : (α → Prop) → Prop} {f : α → W → Trivalent}

/-- An operator into trivalent propositions has the property `P` in the Strawson sense if at each
world it agrees, wherever it is defined, with a predicate that has `P`. -/
def Strawson (P : (α → Prop) → Prop) (f : α → W → Trivalent) : Prop :=
  ∀ w, ∃ a : α → Prop, P a ∧ (∀ x, f x w = .true → a x) ∧ ∀ x, f x w = .false → ¬ a x

theorem Strawson.mono (h : ∀ a, P a → Q a) (hf : Strawson P f) : Strawson Q f :=
  fun w ↦ (hf w).imp fun _ ha ↦ ⟨h _ ha.1, ha.2⟩

/-- An operator whose truth has `P`, its presupposition counted in, has `P` in the Strawson
sense. -/
theorem Strawson.of_eq_true (h : ∀ w, P fun x ↦ f x w = .true) : Strawson P f :=
  fun w ↦ ⟨_, h w, fun _ ↦ id, fun _ hn ht ↦ absurd (ht.symm.trans hn) (by decide)⟩

/-- An operator with a completion that has `P` at each world has `P` in the Strawson sense,
whatever the presupposition. -/
theorem Strawson.of_kLE {a : α → W → Prop} [∀ x w, Decidable (a x w)] (h : ∀ w, P (a · w))
    (hf : ∀ x w, f x w ≤ₖ ofProp (a x w)) : Strawson P f :=
  fun w ↦ ⟨(a · w), h w, fun x ht ↦ (kLE_ofProp_iff.1 (hf x w) (by simp [ht])).1 ht,
    fun x hn ha ↦ by simpa [hn] using (kLE_ofProp_iff.1 (hf x w) (by simp [hn])).2 ha⟩

open Classical in
/-- An operator has `P` in the Strawson sense exactly when it has a completion with `P` at each
world: where it is undefined, it can be given values that make it have `P`. -/
theorem strawson_iff_exists_kLE :
    Strawson P f ↔
      ∃ a : α → W → Prop, (∀ w, P (a · w)) ∧ ∀ x w, f x w ≤ₖ ofProp (a x w) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, ha, hf⟩ ↦ .of_kLE ha hf⟩
  choose a ha ht hn using h
  refine ⟨fun x w ↦ a w x, ha, fun x w ↦ kLE_ofProp_iff.2 fun hd ↦ ⟨ht w x, fun hx ↦ ?_⟩⟩
  have := hn w x
  cases hfx : f x w <;> simp_all

open Classical in
/-- Without presuppositions, a Strawson property is the classical one. -/
theorem strawson_ofProp_iff {g : α → W → Prop} :
    Strawson P (fun x w ↦ ofProp (g x w)) ↔ ∀ w, P (g · w) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ .of_kLE h fun _ _ ↦ kLE_refl _⟩
  obtain ⟨a, ha, ht, hn⟩ := h w
  have : a = (g · w) := funext fun x ↦ propext
    ⟨fun hx ↦ by_contra fun hg ↦ hn x (by simp [hg]) hx, fun hg ↦ ht x (by simp [hg])⟩
  exact this ▸ ha

theorem Strawson.comp {Q : (β → Prop) → Prop} {g : β → α} (h : ∀ a, P a → Q (a ∘ g))
    (hf : Strawson P f) : Strawson Q (f ∘ g) :=
  fun w ↦ let ⟨a, ha, ht, hn⟩ := hf w; ⟨a ∘ g, h a ha, fun x ↦ ht (g x), fun x ↦ hn (g x)⟩

end Strawson

/-! ### Strawson monotonicity -/

section Preorder

variable [Preorder α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson downward entailing if it agrees, wherever
it is defined, with an antitone assertion. By `strawsonAntitone_iff_strawsonEntails` this is
[von-fintel-1999]'s (14): `p ≤ q` makes `f q` Strawson-entail `f p`. -/
abbrev StrawsonAntitone (f : α → W → Trivalent) : Prop := Strawson Antitone f

/-- An operator into trivalent propositions is Strawson upward entailing if it agrees, wherever
it is defined, with a monotone assertion. -/
abbrev StrawsonMonotone (f : α → W → Trivalent) : Prop := Strawson Monotone f

/-- An operator is Strawson downward entailing exactly when it is false of no argument below one
it is true of. -/
theorem strawsonAntitone_iff :
    StrawsonAntitone f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w, f q w = .true → f p w ≠ .false :=
  ⟨fun h p q hpq w hq hp ↦ let ⟨_, ha, ht, hn⟩ := h w; hn p hp (ha hpq (ht q hq)),
    fun h w ↦ ⟨fun x ↦ ∃ q, x ≤ q ∧ f q w = .true, fun _ _ hxy ⟨q, hq, ht⟩ ↦ ⟨q, hxy.trans hq, ht⟩,
      fun x hx ↦ ⟨x, le_rfl, hx⟩, fun _ hn ⟨_, hq, ht⟩ ↦ h hq w ht hn⟩⟩

/-- An operator is Strawson upward entailing exactly when it is false of no argument above one
it is true of. -/
theorem strawsonMonotone_iff :
    StrawsonMonotone f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w, f p w = .true → f q w ≠ .false :=
  ⟨fun h p q hpq w hp hq ↦ let ⟨_, ha, ht, hn⟩ := h w; hn q hq (ha hpq (ht p hp)),
    fun h w ↦ ⟨fun x ↦ ∃ p, p ≤ x ∧ f p w = .true, fun _ _ hxy ⟨p, hp, ht⟩ ↦ ⟨p, hp.trans hxy, ht⟩,
      fun x hx ↦ ⟨x, le_rfl, hx⟩, fun _ hn ⟨_, hp, ht⟩ ↦ h hp w ht hn⟩⟩

theorem strawsonAntitone_iff_strawsonEntails :
    StrawsonAntitone f ↔ ∀ ⦃p q⦄, p ≤ q → StrawsonEntails (f q) (f p) :=
  strawsonAntitone_iff.trans <|
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ strawsonEntails_iff.symm

theorem strawsonMonotone_iff_strawsonEntails :
    StrawsonMonotone f ↔ ∀ ⦃p q⦄, p ≤ q → StrawsonEntails (f p) (f q) :=
  strawsonMonotone_iff.trans <|
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ strawsonEntails_iff.symm

theorem not_strawsonMonotone {p q : α} {w : W} (hpq : p ≤ q) (hp : f p w = .true)
    (hq : f q w = .false) : ¬ StrawsonMonotone f :=
  fun h ↦ strawsonMonotone_iff.1 h hpq w hp hq

theorem StrawsonAntitone.of_antitone {a : α → W → Prop} [∀ p w, Decidable (a p w)]
    (h : Antitone a) (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) : StrawsonAntitone f :=
  .of_kLE (fun w _ _ hpq ↦ h hpq w) hf

theorem StrawsonMonotone.of_monotone {a : α → W → Prop} [∀ p w, Decidable (a p w)]
    (h : Monotone a) (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) : StrawsonMonotone f :=
  .of_kLE (fun w _ _ hpq ↦ h hpq w) hf

theorem StrawsonAntitone.comp_monotone {β : Type*} [Preorder β] {g : β → α}
    (hf : StrawsonAntitone f) (hg : Monotone g) : StrawsonAntitone (f ∘ g) :=
  hf.comp fun _ ha ↦ ha.comp_monotone hg

theorem StrawsonMonotone.comp_monotone {β : Type*} [Preorder β] {g : β → α}
    (hf : StrawsonMonotone f) (hg : Monotone g) : StrawsonMonotone (f ∘ g) :=
  hf.comp fun _ ha ↦ ha.comp hg

theorem StrawsonAntitone.of_antitone_posExt (h : Antitone fun p ↦ Trivalent.posExt (f p)) :
    StrawsonAntitone f :=
  .of_eq_true fun _ _ _ hpq hq ↦ h hpq hq

theorem not_antitone_posExt {p q : α} {w : W} (hpq : p ≤ q) (hq : f q w = .true)
    (hp : f p w = .undefined) :
    ¬ Antitone fun p ↦ Trivalent.posExt (f p) :=
  fun h ↦ by simpa [hp] using h hpq hq

open Classical in
/-- Without presuppositions, Strawson downward entailingness is antitonicity. -/
theorem strawsonAntitone_ofProp_iff {g : α → W → Prop} :
    StrawsonAntitone (fun p w ↦ Trivalent.ofProp (g p w)) ↔ Antitone g :=
  strawson_ofProp_iff.trans ⟨fun h _ _ hpq w ↦ h w hpq, fun h w _ _ hpq ↦ h hpq w⟩

open Classical in
theorem strawsonMonotone_ofProp_iff {g : α → W → Prop} :
    StrawsonMonotone (fun p w ↦ Trivalent.ofProp (g p w)) ↔ Monotone g :=
  strawson_ofProp_iff.trans ⟨fun h _ _ hpq w ↦ h w hpq, fun h w _ _ hpq ↦ h hpq w⟩

/-- An operator is Strawson upward and downward entailing exactly when it takes the same value at
comparable arguments wherever both values are defined. -/
theorem strawsonMonotone_and_strawsonAntitone_iff :
    StrawsonMonotone f ∧ StrawsonAntitone f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w,
      f p w ≠ .undefined → f q w ≠ .undefined → f p w = f q w := by
  simp only [strawsonMonotone_iff, strawsonAntitone_iff]
  refine ⟨fun ⟨hu, hd⟩ p q hpq w _ _ ↦ ?_, fun h ↦
    ⟨fun p q hpq w hp hq ↦ ?_, fun p q hpq w hq hp ↦ ?_⟩⟩
  · have := hu hpq w
    have := hd hpq w
    cases hfp : f p w <;> cases hfq : f q w <;> simp_all
  · simpa [hp, hq] using h hpq w (by simp [hp]) (by simp [hq])
  · simpa [hp, hq] using h hpq w (by simp [hp]) (by simp [hq])

end Preorder

/-! ### Strawson upward monotonicity -/

section SemilatticeInf

variable [SemilatticeInf α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson upward monotone if it agrees, wherever it
is defined, with an assertion that sends meets to meets. By `strawsonMultiplicative_iff` this is
[sbardolini-2026]'s condition: `x₁ ⊓ … ⊓ xₙ ≤ y` makes `f x₁`, …, `f xₙ` together Strawson-entail
`f y`. -/
abbrev StrawsonMultiplicative (f : α → W → Trivalent) : Prop :=
  Strawson (fun a ↦ ∀ x y, a (x ⊓ y) = (a x ⊓ a y)) f

/-- An operator is Strawson upward monotone exactly when it is false of no argument above a
finite meet of arguments it is true of. -/
theorem strawsonMultiplicative_iff :
    StrawsonMultiplicative f ↔ ∀ (s : Finset α) (hs : s.Nonempty) (y : α), s.inf' hs id ≤ y →
      ∀ w, (∀ x ∈ s, f x w = .true) → f y w ≠ .false := by
  refine ⟨fun h s hs y hy w hall hn ↦ ?_, fun h w ↦
    ⟨fun y ↦ ∃ x ∈ infClosure {x | f x w = .true}, x ≤ y, fun x y ↦ propext
      ⟨fun ⟨z, hz, hle⟩ ↦ ⟨⟨z, hz, hle.trans inf_le_left⟩, z, hz, hle.trans inf_le_right⟩,
        fun ⟨⟨z, hz, hzx⟩, z', hz', hzy⟩ ↦
          ⟨z ⊓ z', infClosed_infClosure hz hz', inf_le_inf hzx hzy⟩⟩,
      fun x hx ↦ ⟨x, subset_infClosure hx, le_rfl⟩, ?_⟩⟩
  · obtain ⟨a, ha, ht, hnf⟩ := h w
    have hm : a (s.inf' hs id) := Finset.inf'_induction hs id (p := a)
      (fun x hx z hz ↦ (ha x z).mpr ⟨hx, hz⟩) fun x hx ↦ ht x (hall x hx)
    rw [← inf_eq_left.2 hy] at hm
    exact hnf y hn ((ha _ _).mp hm).2
  · rintro y hn ⟨_, ⟨s, hs, hsub, rfl⟩, hle⟩
    exact h s hs y hle w (fun x hx ↦ hsub hx) hn

theorem StrawsonMultiplicative.strawsonMonotone (h : StrawsonMultiplicative f) :
    StrawsonMonotone f :=
  h.mono fun a ha x y hxy hx ↦ ((ha x y).mp (by rwa [inf_eq_left.2 hxy])).2

theorem StrawsonMultiplicative.of_posExt
    (h : ∀ x y, posExt (f (x ⊓ y)) = posExt (f x) ∩ posExt (f y)) : StrawsonMultiplicative f :=
  .of_eq_true fun w x y ↦ congrArg (w ∈ ·) (h x y)

open Classical in
/-- Without presuppositions, Strawson upward monotonicity is the preservation of meets. -/
theorem strawsonMultiplicative_ofProp_iff {g : α → W → Prop} :
    StrawsonMultiplicative (fun x w ↦ Trivalent.ofProp (g x w)) ↔
      ∀ x y, g (x ⊓ y) = g x ⊓ g y :=
  strawson_ofProp_iff.trans
    ⟨fun h x y ↦ funext fun w ↦ h w x y, fun h w x y ↦ congrFun (h x y) w⟩

end SemilatticeInf

/-! ### Strawson anti-additivity -/

section SemilatticeSup

variable [SemilatticeSup α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson anti-additive if `f (p ⊔ q)` is Strawson
equivalent to `f p` conjoined with `f q` ([gajewski-2011]'s (36)), the conjunction being the
classical one, defined where both conjuncts are. -/
def StrawsonAntiAdditive (f : α → W → Trivalent) : Prop :=
  ∀ p q, StrawsonEntails (f (p ⊔ q)) (fun w ↦ (f p w).meetWeak (f q w)) ∧
    StrawsonEntails (fun w ↦ (f p w).meetWeak (f q w)) (f (p ⊔ q))

theorem StrawsonAntiAdditive.strawsonAntitone (h : StrawsonAntiAdditive f) :
    StrawsonAntitone f :=
  strawsonAntitone_iff_strawsonEntails.2 fun p q hpq w hq hp ↦ by
    rw [← sup_eq_right.2 hpq] at hq
    have := (h p q).1 w hq
    by_cases hq' : f q w = .undefined
    · simp_all
    · simp_all

/-- Strawson anti-additivity is Strawson downward entailingness together with the Strawson form
of [atlas-1996]'s pseudo-anti-additivity, which [von-fintel-1999] states as (25): an operator true
of two arguments is not false of their join ([gajewski-2011], Appendix 1). -/
theorem strawsonAntiAdditive_iff :
    StrawsonAntiAdditive f ↔ StrawsonAntitone f ∧
      ∀ p q w, f p w = .true → f q w = .true → f (p ⊔ q) w ≠ .false := by
  refine ⟨fun h ↦ ⟨h.strawsonAntitone, fun p q w hp hq ↦
      strawsonEntails_iff.1 (h p q).2 w (by simp [hp, hq])⟩,
    fun ⟨h, h'⟩ p q ↦ ⟨fun w hs hpq ↦ ?_, strawsonEntails_iff.2 fun w hpq ↦ ?_⟩⟩
  · have h := strawsonAntitone_iff_strawsonEntails.1 h
    simp only [ne_eq, Trivalent.meetWeak_eq_undefined_iff, not_or] at hpq
    simp [h le_sup_left w hs hpq.1, h le_sup_right w hs hpq.2]
  · simp only [Trivalent.meetWeak_eq_true_iff] at hpq
    exact h' p q w hpq.1 hpq.2

/-- An operator that agrees, wherever it is defined, with an anti-additive assertion is Strawson
anti-additive. -/
theorem StrawsonAntiAdditive.of_strawson
    (h : Strawson (fun a ↦ ∀ p q, a (p ⊔ q) = (a p ⊓ a q)) f) : StrawsonAntiAdditive f :=
  strawsonAntiAdditive_iff.2
    ⟨h.mono fun a ha p q hpq hq ↦ ((ha p q).mp (by rwa [sup_eq_right.2 hpq])).1,
      fun p q w hp hq hn ↦ let ⟨_, ha, ht, hnf⟩ := h w
        hnf _ hn ((ha p q).mpr ⟨ht p hp, ht q hq⟩)⟩

/-- An operator with an anti-additive completion is Strawson anti-additive, whatever the
presupposition. -/
theorem StrawsonAntiAdditive.of_map_sup {a : α → W → Prop} [∀ p w, Decidable (a p w)]
    (h : ∀ p q, a (p ⊔ q) = a p ⊓ a q) (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) :
    StrawsonAntiAdditive f :=
  .of_strawson (.of_kLE (fun w p q ↦ congrFun (h p q) w) hf)

/-- An operator whose truth sets send joins to meets, anti-additive with its presupposition
counted in, is Strawson anti-additive. -/
theorem StrawsonAntiAdditive.of_posExt
    (h : ∀ p q, Trivalent.posExt (f (p ⊔ q)) = Trivalent.posExt (f p) ∩ Trivalent.posExt (f q)) :
    StrawsonAntiAdditive f :=
  .of_strawson (.of_eq_true fun w p q ↦ congrArg (w ∈ ·) (h p q))

/-- A Strawson anti-additive operator need not agree, where it is defined, with an anti-additive
assertion: where it is true of two arguments and undefined of their join, nothing constrains it
below the join. -/
theorem strawsonAntiAdditive_not_strawson :
    ¬ ∀ f : Fin 2 × Fin 2 × Fin 2 → Unit → Trivalent, StrawsonAntiAdditive f →
      Strawson (fun a ↦ ∀ p q, a (p ⊔ q) = (a p ⊓ a q)) f := fun h ↦ by
  -- true of `{0, 1}` and of `{1, 2}`, false of `{0, 2}`, undefined elsewhere
  obtain ⟨a, ha, ht, hn⟩ := h
    (fun x _ ↦ if x = (1, 1, 0) ∨ x = (0, 1, 1) then .true
      else if x = (1, 0, 1) then .false else .undefined)
    (by unfold StrawsonAntiAdditive StrawsonEntails; decide +kernel) ()
  have hj : a ((1, 1, 0) ⊔ (0, 1, 1)) := (ha _ _).mpr ⟨ht _ (by decide), ht _ (by decide)⟩
  exact hn (1, 0, 1) (by decide) ((ha (1, 0, 1) ((1, 1, 0) ⊔ (0, 1, 1))).mp hj).1

open Classical in
/-- Without presuppositions, Strawson anti-additivity is anti-additivity. -/
theorem strawsonAntiAdditive_ofProp_iff {g : α → W → Prop} :
    StrawsonAntiAdditive (fun p w ↦ Trivalent.ofProp (g p w)) ↔
      ∀ p q, g (p ⊔ q) = g p ⊓ g q := by
  refine forall₂_congr fun p q ↦ ?_
  simp only [StrawsonEntails, Trivalent.ofProp_eq_true_iff, ne_eq, Trivalent.ofProp_ne_undefined,
      not_false_eq_true, forall_const, Trivalent.meetWeak_eq_true_iff,
      Trivalent.meetWeak_eq_undefined_iff, or_self, funext_iff, Pi.inf_apply, inf_Prop_eq]
  exact ⟨fun h w ↦ propext ⟨h.1 w, h.2 w⟩, fun h ↦ ⟨fun w ↦ (h w).mp, fun w ↦ (h w).mpr⟩⟩

end SemilatticeSup

/-! ### Strawson strengths of negation -/

section BooleanAlgebra

variable [BooleanAlgebra α] {f : α → W → Trivalent} {s t : Strength}

/-- An operator with a strength of negation in the Strawson sense has every weaker one. -/
theorem Strawson.hasStrength_of_le (h : Strawson (HasStrength · t) f) (hst : s ≤ t) :
    Strawson (HasStrength · s) f :=
  h.mono fun _ ha ↦ ha.of_le hst

open Order in
/-- An operator agrees, wherever it is defined, with an antimorphic assertion exactly when no
finite meet of arguments it is false of lies below a finite join of arguments it is true of. The
assertion is membership in a prime ideal that separates the two, which the prime ideal theorem
provides. -/
theorem strawson_hasStrength_antimorphic_iff :
    Strawson (HasStrength · .antimorphic) f ↔ ∀ w (s t : Finset α),
      (∀ x ∈ s, f x w = .true) → (∀ y ∈ t, f y w = .false) → ¬ t.inf id ≤ s.sup id := by
  classical
  refine ⟨fun h w s t hs ht hle ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨a, ⟨hsup, hcompl⟩, hT, hN⟩ := h w
    have hanti : Antitone a :=
      HasStrength.of_le (s := .monotoneDecreasing) (t := .antimorphic) ⟨hsup, hcompl⟩ bot_le
    have htop : ¬ a ⊤ := fun ha ↦ (compl_top (α := α) ▸ hcompl ⊤).mp (hanti bot_le ha) ha
    have hS : a (s.sup id) := Finset.sup_induction (p := a)
      ((compl_top (α := α) ▸ hcompl ⊤).mpr htop) (fun x hx y hy ↦ (hsup x y).mpr ⟨hx, hy⟩)
      fun x hx ↦ hT x (hs x hx)
    have hI : ¬ a (t.inf id) := Finset.inf_induction (p := fun x ↦ ¬ a x) htop
      (fun x hx y hy hxy ↦ by
        rw [show x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ by simp] at hxy
        exact (hcompl _).mp hxy ((hsup _ _).mpr ⟨(hcompl x).mpr hx, (hcompl y).mpr hy⟩))
      fun y hy ↦ hN y (ht y hy)
    exact hI (hanti hle hS)
  · let I : Ideal α := IsIdeal.toIdeal (I := {x | ∃ s : Finset α, (∀ y ∈ s, f y w = .true) ∧
        x ≤ s.sup id})
      ⟨fun _ _ hxy ⟨s, hs, hx⟩ ↦ ⟨s, hs, hxy.trans hx⟩, ⟨⊥, ∅, by simp, bot_le⟩,
        fun x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ ↦ ⟨x ⊔ y, ⟨s ∪ t, fun z hz ↦
          (Finset.mem_union.1 hz).elim (hs z) (ht z), by
            rw [Finset.sup_union]; exact sup_le_sup hx hy⟩, le_sup_left, le_sup_right⟩⟩
    let F : PFilter α := IsPFilter.toPFilter (F := {x | ∃ t : Finset α,
        (∀ y ∈ t, f y w = .false) ∧ t.inf id ≤ x}) <| .of_def ⟨⊤, ∅, by simp, le_top⟩
      (fun x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ ↦ ⟨x ⊓ y, ⟨s ∪ t, fun z hz ↦
        (Finset.mem_union.1 hz).elim (hs z) (ht z), by
          rw [Finset.inf_union]; exact inf_le_inf hx hy⟩, inf_le_left, inf_le_right⟩)
      fun hxy ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.trans hxy⟩
    obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal (F := F)
      (I := I) (Set.disjoint_left.2 fun x ⟨t, ht, htx⟩ ⟨s, hs, hxs⟩ ↦ h w s t hs ht (htx.trans hxs))
    refine ⟨(· ∈ J), ⟨fun x y ↦ propext Ideal.sup_mem_iff, fun x ↦ propext
        ⟨fun hx hx' ↦ hJ.top_notMem (sup_compl_eq_top (x := x) ▸ J.sup_mem hx' hx),
          fun hx ↦ hJ.mem_or_compl_mem.resolve_left hx⟩⟩,
      fun x hx ↦ hIJ ⟨{x}, by simpa using hx, by simp⟩,
      fun x hx hxJ ↦ Set.disjoint_left.1 hFJ ⟨{x}, by simpa using hx, by simp⟩ hxJ⟩

end BooleanAlgebra

end Presupposition
