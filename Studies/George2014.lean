/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott, Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.UniversalInference
public import Linglib.Semantics.Dynamic.Update.Trivalent
public import Linglib.Semantics.Quantifier.Counting
public import Mathlib.ModelTheory.Substructures
public import Studies.George2008

import Linglib.Semantics.Quantifier.Restriction
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# George (2014): Some remarks on certain trivalent accounts of presupposition projection

George compares two accounts of presupposition projection, Peters' trivalent connectives and Heim's
updates of contexts, and extends the first to quantifiers.

Heim's connectives and Beaver's disjunction are built from five operations on updates: the null
update, sequencing, difference, union and intersection. We take these as the function symbols of a
first-order language, the toolbox, which is interpreted on updates and also on the three truth
values, where sequencing is Peters' conjunction and the other operations are Weak Kleene. The map
from a trivalent proposition to its update is an embedding of structures. A connective built with
the toolbox, that is, a term of the language, is therefore computed on updates world by world, from
the truth values of its arguments. The conjunction that is defined only when its conjuncts have the
same presuppositions is not of this kind. Terms are moreover sequential: where a term is undefined,
one of its undefined arguments has to be given a value before the term has one. It follows that
the toolbox contains exactly three conjunctions, which are Peters', its mirror image and that of
Weak Kleene.

Peters' connectives are the deployments of the classical ones, and a quantifier is deployed in the
same way. *Everybody has stopped smoking* then entails that everybody has smoked, but presupposes it
only of a domain with at most one member. In general the deployment of `Q` has a universal
entailment when `Q` is true of no two consecutive numbers, and a universal anti-entailment when it
is false of no two. An increasing quantifier with a universal entailment is *every* or trivially
false, and any quantifier with a universal presupposition is *an even number of* or *an odd number
of*.

George's 2008 repairs differ from deployment on both sides. With concern for disappointment, *every*
has a universal presupposition and *exactly n* has no universal entailment.

## Implementation notes

George states the results on universal inferences twice, for quantifiers of one argument and for the
nuclear scope of conservative determiners. Both are quantifiers `Q` that live on a set `R`, the
universe in the first case and the restrictor in the second, and the monotonicity and parity results
are stated once for such a `Q`. A determiner `d` deployed with a two-valued restrictor `R` is the
deployment of the quantifier `d R`, and the results are stated for the latter.

George assumes a finite universe and quantifiers invariant under permutations. The monotonicity
results need neither. The parity result needs `R` to be finite, and for a permutation-invariant
determiner this follows from the universal presupposition.

Strong Kleene conjunction is extensional and is not among the three conjunctions of the toolbox, so
sequentiality constrains the toolbox beyond the extensionality that George isolates.

## TODO

* George's comparison with Chemla's experiment, where *exactly three* patterns with the existentials
  although its deployment has a universal entailment.

## References

* [george-2014]
* [george-2008]
* [heim-1983]
* [beaver-2001]
* [peters-1979]
* [chemla-2009a]
-/

@[expose] public section

namespace George2014

open Trivalent

/-! ### The toolbox: Definition 7 -/

section Toolbox

open Bilattice DynamicSemantics ContextChange.Partial FirstOrder Language

variable {ι W : Type*}

/-- The function symbols of the toolbox. -/
inductive ToolboxFunc : ℕ → Type
  | null : ToolboxFunc 0
  | seq : ToolboxFunc 2
  | diff : ToolboxFunc 2
  | union : ToolboxFunc 2
  | inter : ToolboxFunc 2

/-- Definition 7: The language of the operations from which Heim's and Beaver's connectives are
built, the null update, sequencing, difference, union and intersection. -/
def toolbox : Language := ⟨ToolboxFunc, fun _ ↦ Empty⟩
  deriving IsAlgebraic

/-- Definition 7: The toolbox on updates of contexts. -/
instance : toolbox.Structure (ContextChange.Partial W) where
  funMap
    | .null, _ => PFun.id (Set W)
    | .seq, u => (u 0).seq (u 1)
    | .diff, u => (u 0).diff (u 1)
    | .union, u => (u 0).union (u 1)
    | .inter, u => (u 0).inter (u 1)

/-- Table 2: The toolbox on truth values. -/
instance : toolbox.Structure Trivalent where
  funMap
    | .null, _ => .true
    | .seq, a => (a 0).meetMiddle (a 1)
    | .diff, a => meetWeak (a 0) (a 1)ᶜ
    | .union, a => joinWeak (a 0) (a 1)
    | .inter, a => meetWeak (a 0) (a 1)

/-- The toolbox on trivalent propositions, world by world. -/
instance : toolbox.Structure (W → Trivalent) where
  funMap f p w := Structure.funMap f fun i ↦ p i w

/-- The truth value of a proposition at a world, as a homomorphism. -/
def evalHom (w : W) : (W → Trivalent) →[toolbox] Trivalent where
  toFun p := p w
  map_rel' r := isEmptyElim r

@[simp] theorem evalHom_apply (w : W) (p : W → Trivalent) : evalHom w p = p w := rfl

/-- The map from a trivalent proposition to its update is an embedding of the trivalent propositions
in the updates, so an isomorphism onto its range, the substructure of the trivalentisable updates
(Proposition 1). -/
def updateFor : (W → Trivalent) ↪[toolbox] ContextChange.Partial W where
  toFun := ofTrivalent
  inj' := ofTrivalent_injective
  map_fun' f p := by
    cases f with
    | null => exact ofTrivalent_true
    | seq => exact ofTrivalent_meetMiddle (p 0) (p 1)
    | diff => exact ofTrivalent_diff (p 0) (p 1)
    | union => exact ofTrivalent_joinWeak (p 0) (p 1)
    | inter => exact ofTrivalent_meetWeak (p 0) (p 1)
  map_rel' r := isEmptyElim r

@[simp] theorem coe_updateFor : ⇑(updateFor (W := W)) = ofTrivalent := rfl

/-- A connective built with the toolbox takes the updates of trivalent propositions to the update of
the proposition computed world by world from their truth values (Proposition 2). -/
theorem realize_ofTrivalent (t : toolbox.Term ι) (p : ι → W → Trivalent) :
    t.realize (fun i ↦ ofTrivalent (p i)) = ofTrivalent fun w ↦ t.realize fun i ↦ p i w :=
  (HomClass.realize_term (updateFor (W := W)) (v := p)).trans <|
    congrArg ofTrivalent <| funext fun w ↦ (HomClass.realize_term (evalHom w) (v := p)).symm

/-- (7c): The conjunction that is Heim's when its conjuncts have the same presuppositions, and is
undefined otherwise. -/
def andDagger (u u' : ContextChange.Partial W) : ContextChange.Partial W := fun C ↦
  ⟨(∀ D, u.Admits D ↔ u'.Admits D) ∧ (u.seq u').Admits C, fun h ↦ (u.seq u' C).get h.2⟩

theorem not_exists_realize_eq_andDagger [Nontrivial W] :
    ¬ ∃ t : toolbox.Term (Fin 2), ∀ u u' : ContextChange.Partial W,
      t.realize ![u, u'] = andDagger u u' := by
  classical
  rintro ⟨t, ht⟩
  obtain ⟨w, w', hw⟩ := exists_pair_ne W
  let p : W → Trivalent := fun _ ↦ .true
  let q : W → Trivalent := fun v ↦ if v = w then .true else .undefined
  have key (r : W → Trivalent) : andDagger (ofTrivalent p) (ofTrivalent r) =
      ofTrivalent fun v ↦ t.realize fun i ↦ ![p, r] i v := by
    rw [← ht, ← realize_ofTrivalent]
    exact congrArg (t.realize ·) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have h : (andDagger (ofTrivalent p) (ofTrivalent p) {w}).Dom :=
    ⟨fun _ ↦ Iff.rfl, (admits_seq_ofTrivalent p p {w}).2 (by simp [p])⟩
  have hpq : ofTrivalent (fun v ↦ t.realize fun i ↦ ![p, p] i v) {w} =
      ofTrivalent (fun v ↦ t.realize fun i ↦ ![p, q] i v) {w} :=
    ofTrivalent_congr fun v hv ↦ congrArg (t.realize ·) <|
      funext (Fin.forall_fin_two.2 ⟨rfl, by simp [p, q, Set.mem_singleton_iff.1 hv]⟩)
  rw [key, hpq, ← key] at h
  have h' : (ofTrivalent q).Admits {w'} := (h.1 {w'}).1 ((admits_ofTrivalent p _).2 (by simp [p]))
  simp [admits_ofTrivalent, q, hw.symm] at h'

/-! ### Sequentiality -/

theorem isRegular_realize (t : toolbox.Term ι) :
    IsRegular fun v : ι → Trivalent ↦ t.realize v := by
  intro v v' h
  induction t with
  | var i => exact h i
  | func f ts ih =>
    have mono {g : Trivalent → Trivalent → Trivalent} (hg : ∀ a a' b b', a ≤ₖ a' → b ≤ₖ b' →
        g a b ≤ₖ g a' b') (i j) :
        g ((ts i).realize v) ((ts j).realize v) ≤ₖ g ((ts i).realize v') ((ts j).realize v') :=
      hg _ _ _ _ (ih i) (ih j)
    cases f with
    | null => exact le_rfl
    | seq => exact mono (g := meetMiddle) (by decide) 0 1
    | diff => exact mono (g := fun a b ↦ meetWeak a bᶜ) (by decide) 0 1
    | union => exact mono (g := joinWeak) (by decide) 0 1
    | inter => exact mono (g := meetWeak) (by decide) 0 1

-- Where a connective of the toolbox is undefined, it stays undefined until a particular one of its
-- undefined arguments is given a value.
theorem exists_forall_realize_eq_undefined (t : toolbox.Term ι) {v : ι → Trivalent}
    (h : t.realize v = .undefined) : ∃ i, v i = .undefined ∧
      ∀ v' : ι → Trivalent, v ≤ₖ v' → v' i = .undefined → t.realize v' = .undefined := by
  induction t with
  | var i => exact ⟨i, h, fun _ _ h' ↦ h'⟩
  | func f ts ih =>
    have weak {g : Trivalent → Trivalent → Trivalent}
        (hg : ∀ a b, g a b = .undefined ↔ a = .undefined ∨ b = .undefined) (j k)
        (h : g ((ts j).realize v) ((ts k).realize v) = .undefined) : ∃ i, v i = .undefined ∧
          ∀ v' : ι → Trivalent, v ≤ₖ v' → v' i = .undefined →
            g ((ts j).realize v') ((ts k).realize v') = .undefined := by
      obtain h | h := (hg _ _).1 h
      · obtain ⟨i, hi, H⟩ := ih j h
        exact ⟨i, hi, fun v' hv hv' ↦ (hg _ _).2 (.inl (H v' hv hv'))⟩
      · obtain ⟨i, hi, H⟩ := ih k h
        exact ⟨i, hi, fun v' hv hv' ↦ (hg _ _).2 (.inr (H v' hv hv'))⟩
    cases f with
    | null => exact absurd h (by decide : Trivalent.true ≠ .undefined)
    | seq =>
      obtain h | ⟨h₀, h⟩ := meetMiddle_eq_undefined_iff.1 h
      · obtain ⟨i, hi, H⟩ := ih 0 h
        exact ⟨i, hi, fun v' hv hv' ↦ meetMiddle_eq_undefined_iff.2 (.inl (H v' hv hv'))⟩
      · obtain ⟨i, hi, H⟩ := ih 1 h
        refine ⟨i, hi, fun v' hv hv' ↦ meetMiddle_eq_undefined_iff.2 (.inr ⟨?_, H v' hv hv'⟩)⟩
        have := (kLE_iff.1 (isRegular_realize (ts 0) hv)).resolve_left (by simp [h₀])
        exact this ▸ h₀
    | diff => exact weak (g := fun a b ↦ meetWeak a bᶜ) (by decide) 0 1 h
    | union => exact weak (g := joinWeak) (by decide) 0 1 h
    | inter => exact weak (g := meetWeak) (by decide) 0 1 h

/-- The connectives of the toolbox that agree with classical conjunction on the two classical values
are Peters' conjunction, its mirror image, and the conjunction of Weak Kleene. -/
theorem exists_realize_eq_and_iff (f : Trivalent → Trivalent → Trivalent) :
    ((∃ t : toolbox.Term (Fin 2), ∀ a b, t.realize ![a, b] = f a b) ∧
      ∀ a b, a ≠ .undefined → b ≠ .undefined → f a b = a ⊓ b) ↔
      f = meetMiddle ∨ f = flip meetMiddle ∨ f = meetWeak := by
  constructor
  · rintro ⟨⟨t, ht⟩, hf⟩
    have mono {a a' b b' : Trivalent} (ha : a ≤ₖ a') (hb : b ≤ₖ b') : f a b ≤ₖ f a' b' := by
      rw [← ht, ← ht]
      exact isRegular_realize t (pi_kLE_iff.2 (Fin.forall_fin_two.2 ⟨ha, hb⟩))
    have h00 : f .false .false = .false := hf _ _ (by decide) (by decide)
    have h01 : f .false .true = .false := hf _ _ (by decide) (by decide)
    have h10 : f .true .false = .false := hf _ _ (by decide) (by decide)
    have h11 : f .true .true = .true := hf _ _ (by decide) (by decide)
    have between {a b a₀ b₀ a₁ b₁ : Trivalent} (h₀ : f a b ≤ₖ f a₀ b₀) (h₁ : f a b ≤ₖ f a₁ b₁)
        (e₀ : f a₀ b₀ = .false) (e₁ : f a₁ b₁ = .true) : f a b = .undefined := by
      rw [e₀] at h₀; rw [e₁] at h₁
      revert h₀ h₁; cases f a b <;> decide
    have refl (a : Trivalent) : a ≤ₖ a := le_rfl
    have h1u : f .true .undefined = .undefined :=
      between (mono (refl _) (undefined_kLE _)) (mono (refl _) (undefined_kLE _)) h10 h11
    have hu1 : f .undefined .true = .undefined :=
      between (mono (undefined_kLE _) (refl _)) (mono (undefined_kLE _) (refl _)) h01 h11
    have huu : f .undefined .undefined = .undefined :=
      between (mono (undefined_kLE _) (undefined_kLE _))
        (mono (undefined_kLE _) (undefined_kLE _)) h00 h11
    have h0u := kLE_iff.1 (mono (refl .false) (undefined_kLE .false))
    have hu0 := kLE_iff.1 (mono (undefined_kLE .false) (refl .false))
    rw [h00] at h0u hu0
    have hle (a b : Trivalent) : ![Trivalent.undefined, .undefined] ≤ₖ ![a, b] :=
      pi_kLE_iff.2 (Fin.forall_fin_two.2 ⟨undefined_kLE _, undefined_kLE _⟩)
    have hseq : f .undefined .false = .undefined ∨ f .false .undefined = .undefined := by
      obtain ⟨i, -, H⟩ := exists_forall_realize_eq_undefined t ((ht _ _).trans huu)
      match i, H with
      | 0, H => exact .inl ((ht _ _).symm.trans (H _ (hle _ _) rfl))
      | 1, H => exact .inr ((ht _ _).symm.trans (H _ (hle _ _) rfl))
    rcases h0u with h0u | h0u <;> rcases hu0 with hu0 | hu0
    · exact .inr (.inr (funext₂ fun a b ↦ by cases a <;> cases b <;> simp_all <;> rfl))
    · exact .inr (.inl (funext₂ fun a b ↦ by cases a <;> cases b <;> simp_all [flip]))
    · exact .inl (funext₂ fun a b ↦ by cases a <;> cases b <;> simp_all)
    · simp_all
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨.func ToolboxFunc.seq ![.var 0, .var 1], fun _ _ ↦ rfl⟩, by decide⟩
    · exact ⟨⟨.func ToolboxFunc.seq ![.var 1, .var 0], fun _ _ ↦ rfl⟩, by decide⟩
    · exact ⟨⟨.func ToolboxFunc.inter ![.var 0, .var 1], fun _ _ ↦ rfl⟩, by decide⟩

theorem not_exists_realize_eq_inf :
    ¬ ∃ t : toolbox.Term (Fin 2), ∀ a b : Trivalent, t.realize ![a, b] = a ⊓ b := fun h ↦ by
  have := (exists_realize_eq_and_iff (· ⊓ ·)).1 ⟨h, fun _ _ _ _ ↦ rfl⟩
  simp only [funext_iff] at this
  revert this
  decide

end Toolbox

/-! ### Counting: Propositions 4–7 -/

open Quantifier Quantifier.Det

variable {α : Type*} {Q : Quantifier α} {d : Det α} {R : Set α}

/-- Definition 23: A quantifier is true of `n` when it holds of some set of `n` elements. A
permutation-invariant quantifier on a finite universe then holds of every such set. -/
def TrueOf (Q : Quantifier α) (n : ℕ) : Prop := ∃ B : Set α, B.ncard = n ∧ Q B

theorem trueOf_ncard_iff [Finite α] (hQ : Q.QuantityInvariant) (B : Set α) :
    TrueOf Q B.ncard ↔ Q B :=
  ⟨fun ⟨_, hB, h⟩ ↦ (hQ.iff_of_ncard_eq hB).1 h, fun h ↦ ⟨B, rfl, h⟩⟩

theorem toDet_cardinal_trueOf [Finite α] (hQ : Q.QuantityInvariant) :
    (NumberTree.cardinal {n | TrueOf Q n}).toDet Set.univ = Q :=
  funext fun B ↦ propext <| by simpa [NumberTree.toDet_apply] using trueOf_ncard_iff hQ B

/-- A permutation-invariant quantifier on a finite universe has a universal entailment exactly when
it is true of no two consecutive numbers (Proposition 4). -/
theorem universalEntailment_iff_trueOf [Finite α] (hQ : Q.QuantityInvariant) :
    UniversalEntailment Set.univ (deployQuantifier Q) ↔
      ∀ n < Nat.card α, ¬ (TrueOf Q n ∧ TrueOf Q (n + 1)) := by
  conv_lhs => rw [← toDet_cardinal_trueOf hQ]
  rw [universalEntailment_deployQuantifier_toDet_iff Set.finite_univ, Set.ncard_univ]
  exact ⟨fun h n hn ↦ h (Nat.card α - n - 1) n (by omega), fun h _ n hn ↦ h n (by omega)⟩

-- Proposition 6
theorem universalAntiEntailment_iff_trueOf [Finite α] (hQ : Q.QuantityInvariant) :
    UniversalAntiEntailment Set.univ (deployQuantifier Q) ↔
      ∀ n < Nat.card α, ¬ (¬ TrueOf Q n ∧ ¬ TrueOf Q (n + 1)) := by
  conv_lhs => rw [← toDet_cardinal_trueOf hQ]
  rw [universalAntiEntailment_deployQuantifier_toDet_iff Set.finite_univ, Set.ncard_univ]
  exact ⟨fun h n hn ↦ h (Nat.card α - n - 1) n (by omega), fun h _ n hn ↦ h n (by omega)⟩

private theorem forall_ncard_iff [Finite α] {P : ℕ → ℕ → Prop} :
    (∀ R : Set α, ∀ m n, m + n + 1 = R.ncard → P m n) ↔
      ∀ m n, m + n + 1 ≤ Nat.card α → P m n := by
  refine ⟨fun h m n hmn ↦ ?_, fun h R m n hmn ↦ h m n (hmn ▸ Set.ncard_le_card R)⟩
  obtain ⟨R, -, hR⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set α)) (n := m + n + 1)
    (by rwa [Set.ncard_univ])
  exact h R m n hR.symm

-- Proposition 5
open NumberTree in
theorem universalEntailment_iff_ofDet [Finite α] (hC : d.Conservative)
    (hQ : d.QuantityInvariant) :
    (∀ R, UniversalEntailment R (deployQuantifier (d R))) ↔
      ∀ m n, m + n + 1 ≤ Nat.card α → ¬ (ofDet d (m + 1) n ∧ ofDet d m (n + 1)) := by
  conv_lhs => rw [← toDet_ofDet hC hQ]
  simp only [universalEntailment_deployQuantifier_toDet_iff (Set.toFinite _), forall_ncard_iff]

-- Proposition 7
open NumberTree in
theorem universalAntiEntailment_iff_ofDet [Finite α] (hC : d.Conservative)
    (hQ : d.QuantityInvariant) :
    (∀ R, UniversalAntiEntailment R (deployQuantifier (d R))) ↔
      ∀ m n, m + n + 1 ≤ Nat.card α → ¬ (¬ ofDet d (m + 1) n ∧ ¬ ofDet d m (n + 1)) := by
  conv_lhs => rw [← toDet_ofDet hC hQ]
  simp only [universalAntiEntailment_deployQuantifier_toDet_iff (Set.toFinite _), forall_ncard_iff]

/-! ### Monotone quantifiers: Remarks 13–20 -/

/-- A monotone quantifier that lives on `R` has a universal entailment over `R` exactly when it is
trivially false or *every `R`* (Remarks 13 and 14). -/
theorem universalEntailment_iff_of_monotone (hQ : Set.DependsOn Q R) (hm : Monotone Q) :
    UniversalEntailment R (deployQuantifier Q) ↔ Q = ⊥ ∨ Q = every R := by
  rw [universalEntailment_deployQuantifier_iff_le_every hm]
  exact ⟨fun h ↦ or_iff_not_imp_left.2 fun hne ↦ h.antisymm ((isLeast_every R).2 ⟨hm, hQ, hne⟩),
    by rintro (rfl | rfl); exacts [bot_le, le_rfl]⟩

-- Remarks 15 and 16
theorem universalEntailment_iff_of_antitone (hQ : Set.DependsOn Q R) (hm : Antitone Q) :
    UniversalEntailment R (deployQuantifier Q) ↔ Q = ⊥ ∨ Q = no R := by
  rw [universalEntailment_deployQuantifier_iff_le_no hm]
  exact ⟨fun h ↦ or_iff_not_imp_left.2 fun hne ↦ h.antisymm ((isLeast_no R).2 ⟨hm, hQ, hne⟩),
    by rintro (rfl | rfl); exacts [bot_le, le_rfl]⟩

-- Remarks 17 and 18
theorem universalAntiEntailment_iff_of_monotone (hQ : Set.DependsOn Q R) (hm : Monotone Q) :
    UniversalAntiEntailment R (deployQuantifier Q) ↔ Q = ⊤ ∨ Q = Det.some R := by
  rw [universalAntiEntailment_deployQuantifier_iff_some_le hm]
  exact ⟨fun h ↦ or_iff_not_imp_left.2 fun hne ↦
    ((isGreatest_some R).2 ⟨hm, hQ, hne⟩).antisymm h,
    by rintro (rfl | rfl); exacts [le_top, le_rfl]⟩

-- Remarks 19 and 20
theorem universalAntiEntailment_iff_of_antitone (hQ : Set.DependsOn Q R) (hm : Antitone Q) :
    UniversalAntiEntailment R (deployQuantifier Q) ↔ Q = ⊤ ∨ Q = (every R)ᶜ := by
  rw [universalAntiEntailment_deployQuantifier_iff_compl_every_le hm]
  exact ⟨fun h ↦ or_iff_not_imp_left.2 fun hne ↦
    ((isGreatest_compl_every R).2 ⟨hm, hQ, hne⟩).antisymm h,
    by rintro (rfl | rfl); exacts [le_top, le_rfl]⟩

/-! ### Parity: Remarks 21 and 22 -/

/-- A quantifier that lives on a finite set `R` has a universal presupposition over `R` exactly when
it is *an even number of `R`* or *an odd number of `R`* (Remarks 21 and 22). -/
theorem universalPresupposition_iff_even_or_odd (hR : R.Finite) (hQ : Set.DependsOn Q R) :
    UniversalPresupposition R (deployQuantifier Q) ↔
      Q = (NumberTree.cardinal {n | Even n}).toDet R ∨
        Q = (NumberTree.cardinal {n | Odd n}).toDet R := by
  rw [universalPresupposition_deployQuantifier_iff_even hR hQ]
  constructor
  · intro h
    by_cases h₀ : Q ∅
    · exact .inl (funext fun B ↦ propext ((h B).trans (iff_true_left h₀)))
    · refine .inr (funext fun B ↦ propext ((h B).trans ?_))
      rw [iff_false_left h₀, Nat.not_even_iff_odd]; rfl
  · rintro (rfl | rfl) B <;> simp [NumberTree.toDet_apply]

-- The restrictor of a permutation-invariant determiner with a universal presupposition is finite
theorem finite_of_universalPresupposition (hd : d.QuantityInvariant)
    (h : UniversalPresupposition R (deployQuantifier (d R))) : R.Finite := by
  by_contra hR
  have := Set.infinite_coe_iff.2 hR
  let ι : ℤ ↪ α :=
    (Equiv.intEquivNat.toEmbedding.trans (Infinite.natEmbedding R)).trans (.subtype _)
  have hι (n : ℤ) : ι n ∈ R := Subtype.property _
  let σ : Equiv.Perm α := (Equiv.addRight (1 : ℤ)).viaEmbedding ι
  have hσ (n : ℤ) : σ (ι n) = ι (n + 1) := Equiv.Perm.viaEmbedding_apply _ ι n
  have hσ' {x : α} (hx : x ∉ Set.range ι) : σ x = x :=
    Equiv.Perm.viaEmbedding_apply_of_notMem _ ι x hx
  have hσR : σ ⁻¹' R = R := Set.ext fun x ↦ by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨n, rfl⟩ := hx
      simp only [Set.mem_preimage, hσ, hι]
    · rw [Set.mem_preimage, hσ' hx]
  have hσB : σ ⁻¹' (ι '' Set.Ici 1) = insert (ι 0) (ι '' Set.Ici 1) := Set.ext fun x ↦ by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨n, rfl⟩ := hx
      simp only [Set.mem_preimage, hσ, Set.mem_insert_iff, ι.injective.mem_set_image,
        ι.injective.eq_iff, Set.mem_Ici]
      omega
    · rw [Set.mem_preimage, hσ' hx, Set.mem_insert_iff, or_iff_right]
      rintro rfl
      exact hx ⟨0, rfl⟩
  have hstep := universalPresupposition_deployQuantifier_iff.1 h (ι '' Set.Ici 1) (ι 0) (hι 0)
    (by simp)
  have hinv := hd σ R (ι '' Set.Ici 1)
  rw [hσR, hσB] at hinv
  tauto

/-! ### *Every*, *some*, *no* and *exactly n* -/

theorem universalEntailment_every (R : Set α) :
    UniversalEntailment R (deployQuantifier (every R)) :=
  (universalEntailment_iff_of_monotone (conservative_every.dependsOn R) (monotone_every R)).2
    (.inr rfl)

theorem universalEntailment_no (R : Set α) : UniversalEntailment R (deployQuantifier (no R)) :=
  (universalEntailment_iff_of_antitone (conservative_no.dependsOn R) (antitone_no R)).2 (.inr rfl)

-- *Every student has stopped smoking* presupposes (15) only when there is at most one student
theorem universalPresupposition_every_iff :
    UniversalPresupposition R (deployQuantifier (every R)) ↔ R.Subsingleton := by
  rw [← some_le_every_iff,
    ← universalAntiEntailment_deployQuantifier_iff_some_le (monotone_every R)]
  exact ⟨fun h ↦ h.antiEntailment, fun h ↦ ⟨universalEntailment_every R, h⟩⟩

theorem universalEntailment_some_iff :
    UniversalEntailment R (deployQuantifier (Det.some R)) ↔ R.Subsingleton := by
  rw [universalEntailment_deployQuantifier_iff_le_every (monotone_some R), some_le_every_iff]

-- Note 26 has *exactly three*
theorem universalEntailment_exactly (hR : R.Finite) (n : ℕ) :
    UniversalEntailment R (deployQuantifier (exactly n R)) :=
  (universalEntailment_deployQuantifier_toDet_iff hR _).2 fun _ k _ ⟨h₁, h₂⟩ ↦
    k.succ_ne_self (h₂.trans h₁.symm)

/-! ### The repairs of George (2008) -/

section George2008

variable [Finite α]

theorem universalPresupposition_deployWithConcern_all (R : Set α) :
    UniversalPresupposition R (George2008.deployWithConcern (NumberTree.all.toDet R)) := by
  refine ⟨fun A h a ha hu ↦ ?_, fun A h a ha hu ↦ ?_⟩ <;>
    simp [George2008.deployWithConcern_all_eq_undefined_iff.2 ⟨a, ha, hu⟩] at h

theorem not_universalEntailment_deployWithConcern_exactly {n : ℕ} (hn : 1 ≤ n)
    (hnR : n < R.ncard) :
    ¬ UniversalEntailment R (George2008.deployWithConcern (exactly n R)) := by
  classical
  obtain ⟨T, hT, hTn⟩ := Set.exists_subset_card_eq hnR.le
  obtain ⟨a, haR, haT⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hTn ▸ hnR)
  refine fun h ↦ h (fun x ↦ if x ∈ T then .true else .undefined) ?_ a haR (by simp [haT])
  refine (George2008.deployWithConcern_cardinal_eq_true_iff hn).2 ?_
  rw [← hTn]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, mem_posExt]
  exact ⟨fun ⟨_, hx⟩ ↦ by_contra fun hxT ↦ by simp [hxT] at hx, fun hx ↦ ⟨hT hx, by simp [hx]⟩⟩

end George2008

end George2014
