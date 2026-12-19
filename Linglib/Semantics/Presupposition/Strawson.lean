module

public import Linglib.Semantics.Presupposition.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.SupClosed

/-!
# Strawson monotonicity

We define monotonicity under Strawson entailment for operators `f : α → W → Trivalent` into
trivalent propositions. Strawson entailment takes the presupposition of the conclusion as a
premise, so `f` is Strawson downward entailing when `p ≤ q` leaves `f p` not false wherever `f q`
is true, and Strawson upward entailing when it leaves `f q` not false wherever `f p` is true.
Von Fintel introduces the first notion to keep the Fauconnier–Ladusaw theory of negative polarity
licensing for operators that are not downward entailing. Gajewski adds Strawson anti-additivity,
the mutual Strawson entailment of `f (p ⊔ q)` and the conjunction of `f p` and `f q`, and
Sbardolini adds Strawson upward monotonicity, which is Strawson upward entailingness for any
finite number of premises.

A *completion* of `f` is an assertion `a : α → W → Prop` that agrees with `f` wherever `f` is
defined, `f p w ≤ₖ ofProp (a p w)` in the knowledge order. An operator with a monotone, antitone,
meet-preserving or anti-additive completion has the corresponding Strawson property, whatever its
presupposition. For the first three the converse holds as well. For Strawson anti-additivity it
fails: the operators with an anti-additive completion are those that are Strawson upward monotone
on the dual order, and Strawson anti-additivity is strictly weaker, since it constrains a join
of two arguments only where the operator is defined there.

## Main definitions

* `Presupposition.StrawsonAntitone`, `Presupposition.StrawsonMonotone`: Strawson downward and upward
  entailing operators.
* `Presupposition.StrawsonMultiplicative`: Strawson upward entailingness for finitely many
  premises.
* `Presupposition.StrawsonAntiAdditive`: Strawson anti-additive operators.

## Main results

* `Presupposition.strawsonAntitone_iff_exists_antitone`,
  `Presupposition.strawsonMonotone_iff_exists_monotone`: an operator is Strawson downward or upward
  entailing exactly when it has an antitone or a monotone completion.
* `Presupposition.strawsonMultiplicative_iff_exists_map_inf`: an operator is Strawson upward
  monotone exactly when it has a completion that sends meets to meets.
* `Presupposition.strawsonMultiplicative_comp_ofDual_iff_exists_map_sup`: an operator has an
  anti-additive completion exactly when it is Strawson upward monotone on the dual order.
* `Presupposition.strawsonAntiAdditive_iff`: Strawson anti-additivity is Strawson downward
  entailingness together with the condition that two truths never join to a falsity.
* `Presupposition.strawsonAntiAdditive_not_exists_map_sup`: a Strawson anti-additive operator
  need not have an anti-additive completion.
* `Presupposition.strawsonMonotone_and_strawsonAntitone_iff`: an operator is Strawson upward and
  downward entailing exactly when it takes the same value at comparable arguments wherever both
  values are defined.
* `Presupposition.strawsonAntitone_ofProp_iff`, `Presupposition.strawsonMonotone_ofProp_iff`,
  `Presupposition.strawsonMultiplicative_ofProp_iff`,
  `Presupposition.strawsonAntiAdditive_ofProp_iff`: without presuppositions each Strawson
  property is the classical one.

## Implementation notes

Strawson entailment takes the presuppositions of premise and conclusion alike as premises, as in
von Fintel's Strawson validity and Gajewski's own proofs, rather than the literal clause of
Gajewski's cross-categorial definition at type `t`.

The properties are predicates on a bare function, as `Monotone` and `Antitone` are, and not
monotonicity for an order on trivalent propositions: Strawson entailment is not transitive.

Strawson upward monotonicity takes at least one premise. With none, an operator that is nowhere
true would fail it.

## References

* [strawson-1952]
* [von-fintel-1999]
* [gajewski-2005]
* [gajewski-2011]
* [sbardolini-2026]
* [atlas-1996]
-/

@[expose] public section

namespace Presupposition

open Trivalent Bilattice

variable {α W : Type*}

/-! ### Strawson monotonicity -/

section Preorder

variable [Preorder α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson downward entailing if `p ≤ q` makes `f q`
Strawson-entail `f p` ([von-fintel-1999]'s (14)). -/
def StrawsonAntitone (f : α → W → Trivalent) : Prop :=
  ∀ ⦃p q⦄, p ≤ q → StrawsonEntails (f q) (f p)

/-- An operator into trivalent propositions is Strawson upward entailing if `p ≤ q` makes `f p`
Strawson-entail `f q`. -/
def StrawsonMonotone (f : α → W → Trivalent) : Prop :=
  ∀ ⦃p q⦄, p ≤ q → StrawsonEntails (f p) (f q)

/-- An operator is Strawson downward entailing exactly when it is false of no argument below one
it is true of. -/
theorem strawsonAntitone_iff :
    StrawsonAntitone f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w, f q w = .true → f p w ≠ .false :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ strawsonEntails_iff

/-- An operator is Strawson upward entailing exactly when it is false of no argument above one
it is true of. -/
theorem strawsonMonotone_iff :
    StrawsonMonotone f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w, f p w = .true → f q w ≠ .false :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ strawsonEntails_iff

theorem not_strawsonMonotone {p q : α} {w : W} (hpq : p ≤ q) (hp : f p w = .true)
    (hq : f q w = .false) : ¬ StrawsonMonotone f :=
  fun h ↦ strawsonMonotone_iff.1 h hpq w hp hq

/-- An operator with an antitone completion is Strawson downward entailing, whatever the
presupposition. -/
theorem StrawsonAntitone.of_antitone {a : α → W → Prop} [∀ p w, Decidable (a p w)] (h : Antitone a)
    (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) : StrawsonAntitone f :=
  fun _ _ hpq w hq hp ↦ (kLE_ofProp_iff.1 (hf _ w) hp).2
    (h hpq w ((kLE_ofProp_iff.1 (hf _ w) (by simp [hq])).1 hq))

/-- An operator with a monotone completion is Strawson upward entailing, whatever the
presupposition. -/
theorem StrawsonMonotone.of_monotone {a : α → W → Prop} [∀ p w, Decidable (a p w)] (h : Monotone a)
    (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) : StrawsonMonotone f :=
  fun _ _ hpq w hp hq ↦ (kLE_ofProp_iff.1 (hf _ w) hq).2
    (h hpq w ((kLE_ofProp_iff.1 (hf _ w) (by simp [hp])).1 hp))

open Classical in
/-- An operator is Strawson downward entailing exactly when it has an antitone completion: where
it is undefined, it can be given values that make it downward entailing. -/
theorem strawsonAntitone_iff_exists_antitone :
    StrawsonAntitone f ↔ ∃ a : α → W → Prop, Antitone a ∧ ∀ p w, f p w ≤ₖ ofProp (a p w) := by
  refine ⟨fun h ↦ ⟨fun p w ↦ ∃ q, p ≤ q ∧ f q w = .true,
    fun _ _ hpp' _ ⟨q, hq, hf⟩ ↦ ⟨q, hpp'.trans hq, hf⟩, fun p w ↦ kLE_ofProp_iff.2 fun hd ↦
      ⟨fun ht ↦ ⟨p, le_rfl, ht⟩, fun ⟨_, hq, hf⟩ ↦ h hq w hf hd⟩⟩,
    fun ⟨_, ha, hf⟩ ↦ .of_antitone ha hf⟩

open Classical in
/-- An operator is Strawson upward entailing exactly when it has a monotone completion. -/
theorem strawsonMonotone_iff_exists_monotone :
    StrawsonMonotone f ↔ ∃ a : α → W → Prop, Monotone a ∧ ∀ p w, f p w ≤ₖ ofProp (a p w) := by
  refine ⟨fun h ↦ ⟨fun p w ↦ ∃ q, q ≤ p ∧ f q w = .true,
    fun _ _ hpp' _ ⟨q, hq, hf⟩ ↦ ⟨q, hq.trans hpp', hf⟩, fun p w ↦ kLE_ofProp_iff.2 fun hd ↦
      ⟨fun ht ↦ ⟨p, le_rfl, ht⟩, fun ⟨_, hq, hf⟩ ↦ h hq w hf hd⟩⟩,
    fun ⟨_, ha, hf⟩ ↦ .of_monotone ha hf⟩

theorem StrawsonAntitone.comp_monotone {β : Type*} [Preorder β] {g : β → α}
    (hf : StrawsonAntitone f) (hg : Monotone g) : StrawsonAntitone (f ∘ g) :=
  fun _ _ h ↦ hf (hg h)

theorem StrawsonMonotone.comp_monotone {β : Type*} [Preorder β] {g : β → α}
    (hf : StrawsonMonotone f) (hg : Monotone g) : StrawsonMonotone (f ∘ g) :=
  fun _ _ h ↦ hf (hg h)

/-- An operator whose truth sets are antitone, downward entailing with its presupposition counted
in, is Strawson downward entailing. -/
theorem StrawsonAntitone.of_antitone_posExt (h : Antitone fun p ↦ Trivalent.posExt (f p)) :
    StrawsonAntitone f :=
  fun _ _ hpq _ hq _ ↦ h hpq hq

theorem not_antitone_posExt {p q : α} {w : W} (hpq : p ≤ q) (hq : f q w = .true)
    (hp : f p w = .undefined) :
    ¬ Antitone fun p ↦ Trivalent.posExt (f p) :=
  fun h ↦ by simpa [hp] using h hpq hq

open Classical in
/-- Without presuppositions, Strawson downward entailingness is antitonicity. -/
theorem strawsonAntitone_ofProp_iff {g : α → W → Prop} :
    StrawsonAntitone (fun p w ↦ Trivalent.ofProp (g p w)) ↔ Antitone g :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by simp [StrawsonEntails, Pi.le_def]

open Classical in
theorem strawsonMonotone_ofProp_iff {g : α → W → Prop} :
    StrawsonMonotone (fun p w ↦ Trivalent.ofProp (g p w)) ↔ Monotone g :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by simp [StrawsonEntails, Pi.le_def]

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

/-- An operator into trivalent propositions is Strawson upward monotone when `x₁ ⊓ … ⊓ xₙ ≤ y`
makes `f x₁`, …, `f xₙ` together Strawson-entail `f y` ([sbardolini-2026]). With one premise this
is Strawson upward entailingness. -/
def StrawsonMultiplicative (f : α → W → Trivalent) : Prop :=
  ∀ (s : Finset α) (hs : s.Nonempty) (y : α), s.inf' hs id ≤ y →
    ∀ w, (∀ x ∈ s, f x w = .true) → f y w ≠ .undefined → f y w = .true

theorem StrawsonMultiplicative.strawsonMonotone (h : StrawsonMultiplicative f) :
    StrawsonMonotone f :=
  fun p q hpq w hp hq ↦
    h {p} (Finset.singleton_nonempty p) q (by simpa using hpq) w (by simpa using hp) hq

open Classical in
/-- An operator is Strawson upward monotone exactly when it has a completion that sends meets to
meets: where it is undefined, it can be given values that make it upward monotone for any number
of premises. -/
theorem strawsonMultiplicative_iff_exists_map_inf :
    StrawsonMultiplicative f ↔ ∃ a : α → W → Prop, (∀ x y, a (x ⊓ y) = a x ⊓ a y) ∧
      ∀ x w, f x w ≤ₖ ofProp (a x w) := by
  refine ⟨fun h ↦ ⟨fun y w ↦ ∃ x ∈ infClosure {x | f x w = .true}, x ≤ y, fun x y ↦ ?_,
    fun y w ↦ kLE_ofProp_iff.2 fun hd ↦ ⟨fun ht ↦ ⟨y, subset_infClosure ht, le_rfl⟩, ?_⟩⟩, ?_⟩
  · exact funext fun w ↦ propext
      ⟨fun ⟨z, hz, hle⟩ ↦ ⟨⟨z, hz, hle.trans inf_le_left⟩, z, hz, hle.trans inf_le_right⟩,
        fun ⟨⟨z, hz, hzx⟩, z', hz', hzy⟩ ↦
          ⟨z ⊓ z', infClosed_infClosure hz hz', inf_le_inf hzx hzy⟩⟩
  · rintro ⟨_, ⟨s, hs, hsub, rfl⟩, hle⟩
    exact h s hs y hle w (fun x hx ↦ hsub hx) hd
  · rintro ⟨a, ha, hf⟩ s hs y hy w hall hd
    have hm : a (s.inf' hs id) w := Finset.inf'_induction hs id (p := (a · w))
      (fun x hx z hz ↦ by rw [ha]; exact ⟨hx, hz⟩)
      fun x hx ↦ (kLE_ofProp_iff.1 (hf x w) (by simp [hall x hx])).1 (hall x hx)
    rw [← inf_eq_left.2 hy, ha] at hm
    exact (kLE_ofProp_iff.1 (hf y w) hd).2 hm.2

open Classical in
/-- An operator whose truth sets send meets to meets is Strawson upward monotone. -/
theorem StrawsonMultiplicative.of_posExt
    (h : ∀ x y, posExt (f (x ⊓ y)) = posExt (f x) ∩ posExt (f y)) : StrawsonMultiplicative f :=
  strawsonMultiplicative_iff_exists_map_inf.2 ⟨fun x w ↦ w ∈ posExt (f x), fun x y ↦
    funext fun w ↦ congrArg (w ∈ ·) (h x y),
    fun _ _ ↦ (@kLE_ofProp_iff _ _ (propDecidable _)).2 fun _ ↦ .rfl⟩

open Classical in
/-- Without presuppositions, Strawson upward monotonicity is the preservation of meets. -/
theorem strawsonMultiplicative_ofProp_iff {g : α → W → Prop} :
    StrawsonMultiplicative (fun x w ↦ Trivalent.ofProp (g x w)) ↔
      ∀ x y, g (x ⊓ y) = g x ⊓ g y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ .of_posExt fun x y ↦ by ext w; simp [h x y]⟩
  have hm := strawsonMonotone_ofProp_iff.1 h.strawsonMonotone
  refine le_antisymm (le_inf (hm inf_le_left) (hm inf_le_right)) fun w hw ↦ ?_
  simpa using h {x, y} (by simp) (x ⊓ y) (by simp [Finset.inf'_insert]) w
    (by simp [hw.1, hw.2]) (by simp)

end SemilatticeInf

/-! ### Strawson anti-additivity -/

section SemilatticeSup

open OrderDual

variable [SemilatticeSup α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson anti-additive if `f (p ⊔ q)` is Strawson
equivalent to `f p` conjoined with `f q` ([gajewski-2011]'s (36)), the conjunction being the
classical one, defined where both conjuncts are. -/
def StrawsonAntiAdditive (f : α → W → Trivalent) : Prop :=
  ∀ p q, StrawsonEntails (f (p ⊔ q)) (fun w ↦ (f p w).meetWeak (f q w)) ∧
    StrawsonEntails (fun w ↦ (f p w).meetWeak (f q w)) (f (p ⊔ q))

theorem StrawsonAntiAdditive.strawsonAntitone (h : StrawsonAntiAdditive f) : StrawsonAntitone f :=
  fun p q hpq w hq hp ↦ by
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
  · simp only [ne_eq, Trivalent.meetWeak_eq_undefined_iff, not_or] at hpq
    simp [h le_sup_left w hs hpq.1, h le_sup_right w hs hpq.2]
  · simp only [Trivalent.meetWeak_eq_true_iff] at hpq
    exact h' p q w hpq.1 hpq.2

/-- An operator has an anti-additive completion exactly when it is Strawson upward monotone on the
dual order: `y ≤ x₁ ⊔ … ⊔ xₙ` makes `f x₁`, …, `f xₙ` together Strawson-entail `f y`. -/
theorem strawsonMultiplicative_comp_ofDual_iff_exists_map_sup :
    StrawsonMultiplicative (f ∘ ofDual) ↔ ∃ a : α → W → Prop,
      (∀ p q, a (p ⊔ q) = a p ⊓ a q) ∧ ∀ p w, f p w ≤ₖ @ofProp (a p w) (Classical.dec _) :=
  strawsonMultiplicative_iff_exists_map_inf (α := αᵒᵈ)

/-- An operator that is Strawson upward monotone on the dual order is Strawson anti-additive. -/
theorem StrawsonAntiAdditive.of_comp_ofDual (h : StrawsonMultiplicative (f ∘ ofDual)) :
    StrawsonAntiAdditive f :=
  strawsonAntiAdditive_iff.2 ⟨fun _ _ hpq ↦ h.strawsonMonotone (toDual_le_toDual.2 hpq),
    fun p q w hp hq hpq ↦ by
      classical
      simpa [hpq] using h {toDual p, toDual q} (by simp) (toDual (p ⊔ q))
        (by simp [Finset.inf'_insert]) w (by simp [hp, hq]) (by simp [hpq])⟩

/-- An operator with an anti-additive completion is Strawson anti-additive, whatever the
presupposition. -/
theorem StrawsonAntiAdditive.of_map_sup {a : α → W → Prop} [∀ p w, Decidable (a p w)]
    (h : ∀ p q, a (p ⊔ q) = a p ⊓ a q) (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) :
    StrawsonAntiAdditive f :=
  .of_comp_ofDual <| strawsonMultiplicative_comp_ofDual_iff_exists_map_sup.2
    ⟨a, h, fun p w ↦ (@kLE_ofProp_iff _ _ (Classical.dec _)).2 (kLE_ofProp_iff.1 (hf p w))⟩

/-- An operator whose truth sets send joins to meets, anti-additive with its presupposition
counted in, is Strawson anti-additive. -/
theorem StrawsonAntiAdditive.of_posExt
    (h : ∀ p q, Trivalent.posExt (f (p ⊔ q)) = Trivalent.posExt (f p) ∩ Trivalent.posExt (f q)) :
    StrawsonAntiAdditive f :=
  .of_map_sup (a := fun p w ↦ f p w = .true)
    (fun p q ↦ funext fun w ↦ congrArg (w ∈ ·) (h p q)) fun _ _ ↦ kLE_ofProp_eq_true _

open Classical in
/-- A Strawson anti-additive operator need not have an anti-additive completion, and so need not
be Strawson upward monotone on the dual order: where it is true of two arguments and undefined of
their join, nothing constrains it below the join. -/
theorem strawsonAntiAdditive_not_exists_map_sup :
    ¬ ∀ f : Fin 2 × Fin 2 × Fin 2 → Unit → Trivalent, StrawsonAntiAdditive f →
      ∃ a : Fin 2 × Fin 2 × Fin 2 → Unit → Prop, (∀ p q, a (p ⊔ q) = a p ⊓ a q) ∧
        ∀ p w, f p w ≤ₖ ofProp (a p w) := fun h ↦ by
  -- true of `{0, 1}` and of `{1, 2}`, false of `{0, 2}`, undefined elsewhere
  obtain ⟨a, ha, hf⟩ := h
    (fun x _ ↦ if x = (1, 1, 0) ∨ x = (0, 1, 1) then .true
      else if x = (1, 0, 1) then .false else .undefined)
    (by unfold StrawsonAntiAdditive StrawsonEntails; decide +kernel)
  have h₁ := (kLE_ofProp_iff.1 (hf (1, 1, 0) ()) (by decide)).1 (by decide)
  have h₂ := (kLE_ofProp_iff.1 (hf (0, 1, 1) ()) (by decide)).1 (by decide)
  have hj : a (1, 1, 1) () :=
    (congrFun (ha (1, 1, 0) (0, 1, 1)) ()).mpr ⟨h₁, h₂⟩
  have hp : a (1, 0, 1) () :=
    ((congrFun (ha (1, 0, 1) (1, 1, 1)) ()).mp hj).1
  exact absurd ((kLE_ofProp_iff.1 (hf (1, 0, 1) ()) (by decide)).2 hp) (by decide)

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

end Presupposition
