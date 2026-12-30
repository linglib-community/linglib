/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Inquisitive.Declarative
public import Linglib.Semantics.Conditionals.Counterfactual.Alternatives
public import Linglib.Semantics.Questions.Inquisitive.Polar

/-!
# Ciardelli (2016): Lifting Conditionals to Inquisitive Semantics

Many accounts of conditionals define an operation `imp` that sends two sets of worlds `p` and `r` to
the set of worlds `imp p r` at which the conditional is true. In inquisitive semantics the
antecedent and the consequent express inquisitive propositions `P` and `Q`, each with a set of
alternatives. The *lifted* conditional is supported by a state `s` if for every alternative `a` of
`P` there is an alternative `b` of `Q` such that `s ⊆ imp a b`.

If neither `P` nor `Q` is inquisitive, then the lifted conditional is the conditional it lifts. A
disjunctive antecedent has one alternative for each disjunct, and so does the interrogative
antecedent of an unconditional, such as *whether they play Bach or not*. The conditional is then the
conjunction of the conditionals from the alternatives. Disjunctive antecedents can therefore be
simplified, even if the antecedents of `imp` cannot be strengthened. Over sets of worlds the two
principles are equivalent. A conditional with an interrogative consequent, such as *if they play
Bach, will Alice go?*, is a question whose alternatives are conditionals.

An unconditional has the support conditions of the corresponding *if*-conditional, and presupposes
that one of the alternatives of its antecedent is true. If speakers maximize presupposition, then
the unconditional is used in the contexts that these alternatives cover, and the *if*-conditional in
all others. This is Zaefferer's rule. The alternatives of *they play Bach or they don't* cover every
context, so this clause is never used as the antecedent of an *if*-conditional.

## Implementation notes

The lifted conditional is defined as a meet of joins in the lattice of inquisitive propositions. It
has the support condition above if `Q` has an alternative, as the proposition expressed by a
sentence always does.

Presuppositions are sets of sentences, compared by inclusion. The presupposition of *whether they
play Bach or not* is a tautology, so a comparison of the sets of worlds at which the presuppositions
are true would not distinguish the unconditional from the *if*-conditional.

## References

* [ciardelli-2016]
* [alonso-ovalle-2009]
-/

@[expose] public section

namespace Ciardelli2016

open Set Inquisitive Inquisitive.Proposition Conditional

variable {W Atom : Type*} (imp : Set W → Set W → Set W) {P Q R : Proposition (Set W)}
  {p q r s c : Set W}

/-! ### The lifted conditional -/

/-- The lifted conditional is supported by a state if for every alternative `a` of the antecedent
the state is included in `imp a b` for some alternative `b` of the consequent. -/
def lift (P Q : Proposition (Set W)) : Proposition (Set W) :=
  ⨅ a ∈ P.alt, generate (imp a '' Q.alt)

variable {imp}

theorem mem_lift (hQ : Q.alt.Nonempty) :
    s ∈ lift imp P Q ↔ ∀ a ∈ P.alt, ∃ b ∈ Q.alt, s ⊆ imp a b := by
  simp only [mem_iff_ofSet_le, lift, le_iInf₂_iff]
  refine forall₂_congr fun a _ ↦ ?_
  rw [← mem_iff_ofSet_le, mem_generate, exists_mem_image]
  exact or_iff_right_of_imp fun h ↦ hQ.imp fun _ hb ↦ ⟨hb, h ▸ empty_subset _⟩

theorem lift_ofSet_left : lift imp (ofSet p) Q = generate (imp p '' Q.alt) := by
  simp [lift]

theorem lift_ofSet_right : lift imp P (ofSet r) = ofSet (⋂ a ∈ P.alt, imp a r) := by
  simp [lift, ofSet_iInf]

-- (5a)
theorem lift_ofSet_ofSet : lift imp (ofSet p) (ofSet r) = ofSet (imp p r) := by
  simp [lift]

theorem fg_lift (hP : P.FG) (hQ : Q.FG) : (lift imp P Q).FG :=
  .biInf hP.finite_alt fun _ _ ↦ ⟨_, hQ.finite_alt.image _, rfl⟩

/-! ### Disjunctive antecedents and unconditionals -/

/-- A conditional whose antecedent is a disjunction, neither disjunct entailing the other, is the
conjunction of the conditionals from the disjuncts. -/
theorem lift_sup (hpq : ¬ p ⊆ q) (hqp : ¬ q ⊆ p) :
    lift imp (ofSet p ⊔ ofSet q) R = lift imp (ofSet p) R ⊓ lift imp (ofSet q) R := by
  simp only [lift, alt_ofSet_sup_ofSet hpq hqp, alt_ofSet, iInf_pair, iInf_singleton]

-- (5c), (7)
theorem lift_polar (h₀ : p ≠ ∅) (h₁ : p ≠ univ) :
    lift imp (polar p) R = lift imp (ofSet p) R ⊓ lift imp (ofSet pᶜ) R :=
  lift_sup (fun h ↦ h₀ (le_compl_self.1 h)) fun h ↦ h₁ (compl_le_self.1 h)

-- the account of [alonso-ovalle-2009], over the alternatives of the antecedent
theorem lift_closestImp (ord : W → Preorder W) :
    lift (closestImp ord) P (ofSet r) = ofSet (distributiveImp ord P.alt r) :=
  lift_ofSet_right

/-- For a conditional on sets of worlds, the simplification of disjunctive antecedents is equivalent
to the strengthening of antecedents. -/
theorem forall_imp_union_subset_iff_antitone :
    (∀ p q r, imp (p ∪ q) r ⊆ imp p r) ↔ ∀ r, Antitone (imp · r) :=
  ⟨fun h r p q hpq ↦ by simpa [union_eq_right.2 hpq] using h p q r,
    fun h _ _ r ↦ h r subset_union_left⟩

-- the lifted conditional strengthens antecedents only if `imp` does
theorem forall_lift_ofSet_le_iff_antitone :
    (∀ p q r, p ⊆ q → lift imp (ofSet q) (ofSet r) ≤ lift imp (ofSet p) (ofSet r)) ↔
      ∀ r, Antitone (imp · r) := by
  simp only [lift_ofSet_ofSet, ← mem_iff_ofSet_le, mem_ofSet]
  exact ⟨fun h r p q ↦ h p q r, fun h p q r hpq ↦ h r hpq⟩

-- the closest-worlds conditional does not strengthen antecedents
theorem not_antitone_closestImp :
    ¬ ∀ r, Antitone (closestImp (fun _ : Bool ↦ inferInstance) · r) := fun h ↦ by
  have h₁ : false ∈ closestImp (fun _ : Bool ↦ inferInstance) univ {false} :=
    fun b hb ↦ le_bot_iff.1 (hb.2 (mem_univ false) (Bool.false_le b))
  exact Bool.noConfusion (h {false} (subset_univ {true}) h₁
    (show true ∈ _ from ⟨rfl, fun _ hb _ ↦ (mem_singleton_iff.1 hb).ge⟩))

-- footnote 11
theorem lift_sup_ofSet_left (hpq : ¬ p ⊆ q) (hqp : ¬ q ⊆ p) (h : imp p p = univ) :
    lift imp (ofSet p ⊔ ofSet q) (ofSet p) = lift imp (ofSet q) (ofSet p) := by
  rw [lift_sup hpq hqp, lift_ofSet_ofSet, h, ofSet_univ, top_inf_eq]

/-! ### Conditional questions -/

theorem alt_lift_ofSet_left (hQ : Q.alt.Nonempty) (h : IsAntichain (· ⊆ ·) (imp p '' Q.alt)) :
    (lift imp (ofSet p) Q).alt = imp p '' Q.alt := by
  rw [lift_ofSet_left, alt_generate_of_isAntichain (hQ.image _) h]

/-- The alternatives of a conditional polar question are the conditional and the conditional with
the opposite consequent, if neither entails the other. -/
theorem alt_lift_polar (h₀ : r ≠ ∅) (h₁ : r ≠ univ) (h : ¬ imp p r ⊆ imp p rᶜ)
    (h' : ¬ imp p rᶜ ⊆ imp p r) :
    (lift imp (ofSet p) (polar r)).alt = {imp p r, imp p rᶜ} := by
  rw [lift_ofSet_left, alt_polar_of_nontrivial h₀ h₁, image_pair, generate_pair,
    alt_ofSet_sup_ofSet h h']

/-! ### Sentences and their presuppositions -/

/-- The language of propositional logic with a conditional, and with an operator that adds a
presupposition to a sentence. -/
inductive Sentence (Atom : Type*) where
  | atom (p : Atom)
  | conj (φ ψ : Sentence Atom)
  | disj (φ ψ : Sentence Atom)
  | neg (φ : Sentence Atom)
  /-- The conditional and the unconditional construction. -/
  | cond (φ ψ : Sentence Atom)
  /-- The sentence `φ` with the added presupposition `ψ`. -/
  | presup (φ ψ : Sentence Atom)

namespace Sentence

/-- The projection `!φ`, whose only alternative is the truth set of `φ`. -/
abbrev bang (φ : Sentence Atom) : Sentence Atom := φ.neg.neg

/-- The interrogative clause *whether φ* presupposes that an alternative of `φ` is true. -/
abbrev whether (φ : Sentence Atom) : Sentence Atom := φ.presup φ.bang

/-- The proposition expressed by a sentence. -/
def interp (imp : Set W → Set W → Set W) (v : Atom → Set W) :
    Sentence Atom → Proposition (Set W)
  | atom p => ofSet (v p)
  | conj φ ψ => φ.interp imp v ⊓ ψ.interp imp v
  | disj φ ψ => φ.interp imp v ⊔ ψ.interp imp v
  | neg φ => (φ.interp imp v)ᶜ
  | cond φ ψ => lift imp (φ.interp imp v) (ψ.interp imp v)
  | presup φ _ => φ.interp imp v

/-- The presuppositions of a sentence. A conditional inherits those of its antecedent. -/
def presuppositions : Sentence Atom → Set (Sentence Atom)
  | atom _ => ∅
  | conj φ ψ => φ.presuppositions ∪ (fun χ ↦ (φ.conj χ.neg).neg) '' ψ.presuppositions
  | disj φ ψ => φ.presuppositions ∪ (fun χ ↦ (φ.neg.conj χ.neg).neg) '' ψ.presuppositions
  | neg φ => φ.presuppositions
  | cond φ ψ => φ.presuppositions ∪ φ.cond '' ψ.presuppositions
  | presup φ ψ => φ.presuppositions ∪ ψ.presuppositions ∪ {ψ}

variable {v : Atom → Set W} {φ ψ : Sentence Atom}

theorem fg_interp : ∀ φ : Sentence Atom, (φ.interp imp v).FG
  | atom p => fg_ofSet (v p)
  | conj φ ψ => (fg_interp φ).inf (fg_interp ψ)
  | disj φ ψ => (fg_interp φ).sup (fg_interp ψ)
  | neg φ => by rw [interp, compl_eq]; exact fg_ofSet _
  | cond φ ψ => fg_lift (fg_interp φ) (fg_interp ψ)
  | presup φ _ => fg_interp φ

-- the support clause of the conditional
theorem mem_interp_cond : s ∈ (φ.cond ψ).interp imp v ↔
    ∀ a ∈ (φ.interp imp v).alt, ∃ b ∈ (ψ.interp imp v).alt, s ⊆ imp a b :=
  mem_lift (fg_interp ψ).isNormal.alt_nonempty

-- Fact 1
theorem info_interp : (φ.interp imp v).info = ⋃₀ (φ.interp imp v).alt :=
  (fg_interp φ).isNormal.info_eq_sUnion_alt

theorem interp_bang : φ.bang.interp imp v = ofSet (⋃₀ (φ.interp imp v).alt) := by
  rw [← info_interp]; exact compl_compl_eq _

/-! ### The choice between conditionals and unconditionals -/

/-- (16): the presuppositions of `φ` are supported by the context `c`. -/
def IsSatisfied (imp : Set W → Set W → Set W) (v : Atom → Set W) (c : Set W)
    (φ : Sentence Atom) : Prop :=
  ∀ χ ∈ φ.presuppositions, c ∈ χ.interp imp v

/-- (17): Maximize Presupposition requires `ψ` to be chosen over its competitor `φ` in the context
`c`. -/
structure IsPreferred (imp : Set W → Set W → Set W) (v : Atom → Set W) (c : Set W)
    (ψ φ : Sentence Atom) : Prop where
  /-- The two sentences are supported by the same substates of the context. -/
  mem_iff : ∀ s ⊆ c, s ∈ φ.interp imp v ↔ s ∈ ψ.interp imp v
  /-- The preferred sentence presupposes more. -/
  ssubset : φ.presuppositions ⊂ ψ.presuppositions
  /-- The presuppositions of the preferred sentence are supported by the context. -/
  isSatisfied : ψ.IsSatisfied imp v c

/-- A sentence `φ` with the competitor `ψ` is felicitous in a context that supports its
presuppositions and in which `ψ` is not preferred. -/
def IsFelicitous (imp : Set W → Set W → Set W) (v : Atom → Set W) (c : Set W)
    (φ ψ : Sentence Atom) : Prop :=
  φ.IsSatisfied imp v c ∧ ¬ ψ.IsPreferred imp v c φ

theorem isSatisfied_whether_cond (hφ : φ.presuppositions = ∅) (hψ : ψ.presuppositions = ∅) :
    (φ.whether.cond ψ).IsSatisfied imp v c ↔ c ⊆ ⋃₀ (φ.interp imp v).alt := by
  simp only [IsSatisfied, presuppositions, hφ, hψ, image_empty, union_empty, empty_union,
    mem_singleton_iff, forall_eq]
  exact (show c ∈ φ.bang.interp imp v ↔ _ by rw [interp_bang, mem_ofSet])

/-- By **Zaefferer's rule**, an unconditional is felicitous in the contexts covered by the
alternatives of its antecedent. -/
theorem isFelicitous_whether_cond (hφ : φ.presuppositions = ∅) (hψ : ψ.presuppositions = ∅) :
    (φ.whether.cond ψ).IsFelicitous imp v c (φ.cond ψ) ↔ c ⊆ ⋃₀ (φ.interp imp v).alt := by
  refine (and_iff_left fun h ↦ ?_).trans (isSatisfied_whether_cond hφ hψ)
  simpa [presuppositions, hφ, hψ] using h.ssubset.subset

/-- By **Zaefferer's rule**, an *if*-conditional is felicitous in the contexts not covered by the
alternatives of its antecedent. -/
theorem isFelicitous_cond (hφ : φ.presuppositions = ∅) (hψ : ψ.presuppositions = ∅) :
    (φ.cond ψ).IsFelicitous imp v c (φ.whether.cond ψ) ↔ ¬ c ⊆ ⋃₀ (φ.interp imp v).alt := by
  rw [← isSatisfied_whether_cond hφ hψ]
  refine (and_iff_right (by simp [IsSatisfied, presuppositions, hφ, hψ])).trans
    (not_congr ⟨fun h ↦ h.isSatisfied, fun h ↦ ⟨fun _ _ ↦ Iff.rfl, ?_, h⟩⟩)
  simp [presuppositions, hφ, hψ, ssubset_iff_subset_ne]

-- (18a)
theorem not_isFelicitous_disj_neg_cond (hφ : φ.presuppositions = ∅) (hψ : ψ.presuppositions = ∅) :
    ¬ ((φ.disj φ.neg).cond ψ).IsFelicitous imp v c ((φ.disj φ.neg).whether.cond ψ) := by
  rw [isFelicitous_cond (by simp [presuppositions, hφ]) hψ, not_not, ← info_interp]
  simp [interp]

end Sentence

end Ciardelli2016
