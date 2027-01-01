/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Nilsen2003
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Defs.Unbundled

/-!
# Nilsen (2003): Eliminating positions

One expression precedes another, in Nilsen's sense, if it can occur before it. If adverbs are the
specifiers of a sequence of functional heads, this relation is a linear order. In Norwegian it is
not: *alltid* 'always' precedes *muligens* 'possibly' and *muligens* precedes *ikke* 'not', but
*alltid* does not precede *ikke*. No assignment of positions to the three adverbs gives this
pattern, so Nilsen derives the order of adverbs from their meanings instead.

*Possibly* and the other speaker-oriented adverbs are positive polarity items, which cannot occur
directly under a downward-entailing expression. Nilsen derives this by extending Chierchia's account
of *any*, in which the domain of an existential is widened and the result has to be stronger. The
adjective *possible* says that the proposition is true at some world whose implausibility is at most
a high degree, and the adverb *possibly* shrinks this domain to the worlds below some lower degree,
for every shrinkage the context allows. Shrinking strengthens an unembedded sentence. It weakens
one under a downward-entailing operator, and a shrinkage that only weakens is excluded. Under *not
always* the implicature that the proposition is sometimes true keeps the sentence without shrinkage
from entailing the one with it, so that *always* rescues *possibly*.

## Implementation notes

* An information state is a ranking of worlds by implausibility. Nilsen takes the ranking from van
  Rooy, who computes it from a belief state; here it is arbitrary. The domain of *possible* then
  varies with the state, so Chierchia's closure operator is restated for a sentence that depends on
  a degree.
* *Certainly* is stated by the condition on epistemic entrenchment that Nilsen derives for it: every
  world at which the proposition is false is highly implausible.
* Nilsen first requires shrinkage to strengthen, as widening does for *any*, and replaces this by
  the requirement that it not weaken in order to derive the intervention of *always*. Both are
  stated.
* *Alltid* does not precede *ikke* because universal quantifiers do not take scope over negation, a
  generalization Nilsen takes from Beghelli and Stowell. It is not formalized.
* Nilsen calls *often* upward entailing and *rarely* and *few* downward entailing. The first is
  given here as the dual of the other two. *Already* and *not yet* are given their truth conditions
  without the presupposition.
* The examples with *probably* under *no longer*, which are contrastive, with two epistemic adverbs,
  and with non-monotone quantifiers, and the double licensing of positive polarity items, are not
  formalized.

## References

* [nilsen-2003]
* [cinque-1999]
* [chierchia-2001]
-/

@[expose] public section

namespace Nilsen2003

open Examples (Expression Example)

/-- An example is accepted if it is unmarked. -/
def Examples.Example.Accepted (e : Example) : Prop := e.datum.judgment = .acceptable

instance : DecidablePred Example.Accepted := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-! ### A counterexample to transitivity -/

/-- One expression precedes another if it can occur right before it. -/
def Precedes (a b : Expression) : Prop := ∃ e : Example, e.Accepted ∧ [a, b] <:+: e.expressions

instance : DecidableRel Precedes := fun a b ↦
  inferInstanceAs (Decidable (∃ e : Example, e.Accepted ∧ [a, b] <:+: e.expressions))

theorem precedes_possibly_negation : Precedes .possibly .negation :=
  ⟨.ex_4a, by decide, by decide⟩

theorem precedes_negation_always : Precedes .negation .always := ⟨.ex_5a, by decide, by decide⟩

theorem precedes_always_possibly : Precedes .always .possibly := ⟨.ex_7a, by decide, by decide⟩

theorem not_precedes_always_negation : ¬ Precedes .always .negation := by decide +kernel

/-- *Always* precedes *possibly* and *possibly* precedes *not*, but *always* does not precede
*not*. -/
theorem not_isTrans_precedes : ¬ IsTrans Expression Precedes := fun h ↦
  not_precedes_always_negation (h.trans _ _ _ precedes_always_possibly precedes_possibly_negation)

/-- No assignment of positions in a linear sequence to the adverbs gives the order in which they
occur. -/
theorem not_exists_position {α : Type*} [LinearOrder α] :
    ¬ ∃ f : Expression → α, ∀ a b, Precedes a b ↔ f a < f b := by
  rintro ⟨f, hf⟩
  refine not_precedes_always_negation ((hf _ _).2 ?_)
  exact ((hf _ _).1 precedes_always_possibly).trans ((hf _ _).1 precedes_possibly_negation)

/-! ### Speaker-oriented adverbs are positive polarity items -/

/-- The speaker-oriented adverbs of the examples. -/
def SpeakerOriented (a : Expression) : Prop := a = .possibly ∨ a = .allegedly

instance : DecidablePred SpeakerOriented := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

section Operator

variable {α : Type*} (C : Set α) (n : ℕ) (x : α)

/-- The meaning of an expression that takes scope over an adverb, as a property of the set of cases
in which its scope is true. The quantifiers range over the contextually given cases `C` and count
them against `n`, and the others are about the case `x`. -/
def operator : Expression → Option (Set α → Prop)
  | .negation | .notYet => some fun S ↦ x ∉ S
  | .already => some fun S ↦ x ∈ S
  | .always => some fun S ↦ C ⊆ S
  | .never => some fun S ↦ Disjoint C S
  | .often => some fun S ↦ n ≤ (C ∩ S).ncard
  | .rarely | .few => some fun S ↦ (C ∩ S).ncard < n
  | .possibly | .allegedly => none

/-- An expression is downward entailing if it is an operator that reverses entailment. -/
def DownwardEntailing (a : Expression) : Prop := ∃ f ∈ operator C n x a, Antitone f

variable {C n x}

theorem downwardEntailing_iff (hC : C.Finite) (hn : 0 < n) (hnC : n ≤ C.ncard)
    (a : Expression) : DownwardEntailing C n x a ↔
      a ∈ [.negation, .notYet, .never, .rarely, .few] := by
  have hne : C.Nonempty := (Set.ncard_pos hC).1 (hn.trans_le hnC)
  cases a <;> simp only [DownwardEntailing, operator, Option.mem_def, Option.some.injEq,
    exists_eq_left', reduceCtorEq, false_and, exists_false, List.mem_cons, List.not_mem_nil,
    or_false, or_true, or_self, iff_true, iff_false]
  case negation => exact fun _ _ h hx hx' ↦ hx (h hx')
  case notYet => exact fun _ _ h hx hx' ↦ hx (h hx')
  case never => exact fun _ _ h hd ↦ hd.mono_right h
  case rarely => exact fun _ _ h ↦ (Set.ncard_le_ncard (Set.inter_subset_inter_right C h)
    (hC.subset Set.inter_subset_left)).trans_lt
  case few => exact fun _ _ h ↦ (Set.ncard_le_ncard (Set.inter_subset_inter_right C h)
    (hC.subset Set.inter_subset_left)).trans_lt
  case already => exact fun h ↦ h (Set.empty_subset {x}) rfl
  case always =>
    exact fun h ↦ hne.ne_empty (Set.subset_empty_iff.1 (h (Set.empty_subset C) subset_rfl))
  case often =>
    intro h
    have := h (Set.empty_subset C) (show n ≤ (C ∩ C).ncard by rwa [Set.inter_self])
    simp only [Set.inter_empty, Set.ncard_empty] at this
    omega

/-- An example with a speaker-oriented adverb is accepted iff no downward-entailing expression is
right above the adverb. -/
theorem accepted_iff_not_downwardEntailing (hC : C.Finite) (hn : 0 < n) (hnC : n ≤ C.ncard)
    (e : Example) {a : Expression} (ha : SpeakerOriented a) (hae : a ∈ e.expressions) :
    e.Accepted ↔ ∀ b, [b, a] <:+: e.expressions → ¬ DownwardEntailing C n x b := by
  simp_rw [downwardEntailing_iff hC hn hnC]
  revert e a
  decide +kernel

end Operator

/-! ### *Possibly* shrinks its domain -/

section Shrinkage

variable {V E : Type*} {N : Set ℕ} {high : ℕ} {φ : ℕ → Set (V → ℕ)}

/-- The information states, each a ranking of the worlds by implausibility, at which `p` is true at
some world of implausibility at most `n`. -/
def atMost (p : Set V) (n : ℕ) : Set (V → ℕ) := {κ | ∃ v ∈ p, κ v ≤ n}

theorem monotone_atMost (p : Set V) : Monotone (atMost p) :=
  fun _ _ h _ ⟨v, hv, hn⟩ ↦ ⟨v, hv, hn.trans h⟩

/-- The adjective *possible* leaves the domain as it is, up to the high degree. -/
def possible (high : ℕ) (p : Set V) : Set (V → ℕ) := atMost p high

/-- The universal closure of a sentence over the degrees `N` to which its domain can be shrunk. -/
def closure (N : Set ℕ) (φ : ℕ → Set (V → ℕ)) : Set (V → ℕ) := ⋂ n ∈ N, φ n

/-- The adverb *possibly* is *possible* with a shrunk domain, whatever the shrinkage. -/
def possibly (N : Set ℕ) (p : Set V) : Set (V → ℕ) := closure N (atMost p)

/-- *Certainly* says that every world at which `p` is false is highly implausible. -/
def certainly (high : ℕ) (p : Set V) : Set (V → ℕ) := {κ | ∀ v ∉ p, high ≤ κ v}

theorem const_mem_atMost {p : Set V} (hp : p.Nonempty) {m n : ℕ} :
    (fun _ ↦ m) ∈ atMost p n ↔ m ≤ n :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ hp.imp fun _ hv ↦ ⟨hv, h⟩⟩

/-- *It is possible that Le Pen will win, even though he certainly won't* is consistent. -/
theorem possible_inter_certainly_compl_nonempty {p : Set V} (hp : p.Nonempty) :
    (possible high p ∩ certainly high pᶜ).Nonempty :=
  ⟨fun _ ↦ high, (const_mem_atMost hp).2 le_rfl, fun _ _ ↦ le_rfl⟩

/-- *Le Pen will possibly win, even though he certainly won't* is inconsistent. -/
theorem possibly_inter_certainly_compl_eq_empty (hN : N.Nonempty) (hlt : ∀ n ∈ N, n < high)
    (p : Set V) : possibly N p ∩ certainly high pᶜ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun _ ⟨h, hc⟩ ↦ ?_
  obtain ⟨n, hn⟩ := hN
  obtain ⟨v, hv, hvn⟩ := Set.mem_iInter₂.1 h n hn
  exact absurd (hc v (not_not.2 hv)) (by have := hlt n hn; omega)

/-- Shrinkage strengthens if the closed sentence entails the sentence without shrinkage. -/
def Strengthens (N : Set ℕ) (high : ℕ) (φ : ℕ → Set (V → ℕ)) : Prop := closure N φ ⊆ φ high

/-- Shrinkage weakens if the sentence without shrinkage entails the closed sentence. -/
def Weakens (N : Set ℕ) (high : ℕ) (φ : ℕ → Set (V → ℕ)) : Prop := φ high ⊆ closure N φ

theorem strengthens_of_monotone (hN : N.Nonempty) (hlt : ∀ n ∈ N, n < high) (h : Monotone φ) :
    Strengthens N high φ :=
  let ⟨n, hn⟩ := hN
  (Set.biInter_subset_of_mem hn).trans (h (hlt n hn).le)

theorem weakens_of_antitone (hlt : ∀ n ∈ N, n < high) (h : Antitone φ) : Weakens N high φ :=
  Set.subset_iInter₂ fun n hn ↦ h (hlt n hn).le

/-- *Possibly* p strengthens *possible* p. -/
theorem possibly_subset_possible (hN : N.Nonempty) (hlt : ∀ n ∈ N, n < high) (p : Set V) :
    possibly N p ⊆ possible high p :=
  strengthens_of_monotone hN hlt (monotone_atMost p)

/-- Shrinkage does not weaken an unembedded sentence with *possibly*. -/
theorem not_weakens_possibly (hN : N.Nonempty) (hlt : ∀ n ∈ N, n < high) {p : Set V}
    (hp : p.Nonempty) : ¬ Weakens N high (atMost p) := fun h ↦ by
  obtain ⟨n, hn⟩ := hN
  have := (const_mem_atMost hp).1 (Set.mem_iInter₂.1 (h ((const_mem_atMost hp).2 le_rfl)) n hn)
  exact absurd (hlt n hn) (by omega)

/-- Shrinkage does not strengthen *not possibly* p. -/
theorem not_strengthens_compl (hlt : ∀ n ∈ N, n < high) {p : Set V} (hp : p.Nonempty) :
    ¬ Strengthens N high fun n ↦ (atMost p n)ᶜ := fun h ↦
  h (Set.mem_iInter₂.2 fun n hn hc ↦ absurd ((const_mem_atMost hp).1 hc) (by
    have := hlt n hn; omega)) ((const_mem_atMost hp).2 le_rfl)

/-- Under a downward-entailing operator shrinkage weakens, which excludes *possibly*. -/
theorem weakens_of_downwardEntailing (hlt : ∀ n ∈ N, n < high) {F : Set E → Prop}
    (hF : Antitone F) (p : E → Set V) :
    Weakens N high fun n ↦ {κ | F {e | κ ∈ atMost (p e) n}} :=
  weakens_of_antitone hlt fun _ _ h _ ↦ hF fun e he ↦ monotone_atMost (p e) h he

/-- Under *not always*, with the implicature that the proposition is sometimes true, shrinkage does
not weaken, if the proposition differs between two of the cases. -/
theorem not_weakens_not_always {C : Set E} (hN : N.Nonempty) (hlt : ∀ n ∈ N, n < high)
    {p : E → Set V} {e₁ e₂ : E} (h₁ : e₁ ∈ C) (h₂ : e₂ ∈ C) (hp : ¬ p e₁ ⊆ p e₂) :
    ¬ Weakens N high fun n ↦
      {κ | ¬ C ⊆ {e | κ ∈ atMost (p e) n} ∧ (C ∩ {e | κ ∈ atMost (p e) n}).Nonempty} := by
  classical
  obtain ⟨v, hv₁, hv₂⟩ := Set.not_subset.1 hp
  obtain ⟨n, hn⟩ := hN
  intro h
  let κ : V → ℕ := fun u ↦ if u ∈ p e₂ then high + 1 else high
  have hκ : ∀ u, high ≤ κ u := fun u ↦ by simp only [κ]; split_ifs <;> omega
  have hmem := h (a := κ) ⟨fun hC ↦ ?_, e₁, h₁, v, hv₁, by simp [κ, hv₂]⟩
  · obtain ⟨-, e, -, u, -, hu⟩ := Set.mem_iInter₂.1 hmem n hn
    exact absurd (hκ u) (by have := hlt n hn; omega)
  · obtain ⟨u, hu, hle⟩ := hC h₂
    simp [κ, hu] at hle

end Shrinkage

end Nilsen2003
