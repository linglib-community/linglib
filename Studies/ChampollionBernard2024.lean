module

public import Studies.Fine2017a
public import Studies.PlebaniRosellaSaitta2022

/-!
# Champollion and Bernard (2024): Negation and modality in unilateral truthmaker semantics

Events form a complete lattice with a primitive exclusion relation. Two events *conflict* if a part
of one excludes a part of the other. An event is *possible* if it does not conflict with itself, and
a *world* is a maximal possible event. An event verifies the negation of a proposition $φ$ if it is
a fusion $\bigsqcup_{f \in φ} h(f)$ in which each $h(f)$ excludes a part of $f$. A conjunction is
verified by the fusions of verifiers of its conjuncts and a disjunction by the verifiers of its
disjuncts. A formula is true at a world that contains one of its verifiers.

An *E-frame* is a symmetric exclusion relation with three properties. *Cosmopolitanism* says that
every possible event is part of a world, *Harmony* that every event that does not conflict with some
world is possible, and *Rashōmon* that two possible events that do not conflict have a possible
fusion. In the canonical frame a literal excludes its mirror image, and the worlds are the
valuations.

Under Harmony and Rashōmon a world conflicts with every event it does not contain, so it contains a
verifier of the negation of a formula exactly when it contains no verifier of the formula. Truth at
a world then follows the classical truth tables.

Fine takes the possible states as given and calls exclusion *classical* over them under three
conditions. Over the events possible under exclusion, given Upward Exclusion and Cosmopolitanism,
the three together amount to Harmony and Rashōmon.

An *emergent excluder* of a set excludes the fusion of the set without lying in the regular closure
of the excluders of its members, as the third egg's being in a basket with room for two does. Fine's
Downward Exclusion says there are none.

## Main results

* `ChampollionBernard2024.forall_realize_iff`: a formula is classically valid if and only if it is
  true at every world of every E-frame.
* `ChampollionBernard2024.classicalExclusion_possible_iff`: Fine's conditions amount to Harmony and
  Rashōmon.
* `ChampollionBernard2024.downwardExclusion_iff`: Downward Exclusion says that there are no emergent
  excluders.

## Implementation notes

The paper takes events to form a complete distributive lattice with a designated world. No proof
here uses distributivity, and the designated world is an argument, so occurrence is parthood in it.
Negation, worlds, and E-frames are those of `Logic/Truthmaker/Negation.lean`, with the canonical
frame in `Logic/Truthmaker/Canonical.lean`. `IsEFrame` is stated over complete lattices. The
canonical frame is a powerset, so `forall_realize_iff` and `exists_realize_iff` hold equally with
the frames restricted to distributive or Boolean ones (`forall_realize_iff_canonical`). Symmetry of
exclusion is needed only for Plenitude, which the paper states with the event before the world while
Harmony puts the world first, and for the comparison with worlds that are maximal with respect to
compatibility. Formulas are those of `Truthmaker.Formula`, with its classical
`Truthmaker.Formula.Realize`.

## TODO

Necessity of events and propositions, loose verification, and the exact, inexact, and analytic
consequence relations are not formalized.

## References

* [L. Champollion and T. Bernard, *Negation and modality in unilateral truthmaker semantics*
  (2024)][champollion-bernard-2024]
* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [M. Plebani, G. Rosella and V. Saitta, *Truthmakers, Incompatibility, and Modality*
  (2022)][plebani-rosella-saitta-2022]
* [I. Ciardelli, L. Zhang and L. Champollion, *Two switches in the theory of counterfactuals: A
  study of truth conditionality and minimal change* (2018)][ciardelli-zhang-champollion-2018]
-/

@[expose] public section

open SetFamily Truthmaker Fine2017a PlebaniRosellaSaitta2022
open scoped Bilattice

universe u

namespace ChampollionBernard2024

variable {E A : Type*} [CompleteLattice E] {excl : E → E → Prop}

/-! ### Formulas -/

variable (excl) in
/-- (26), (27), (29): The proposition a formula expresses when `I` assigns verifiers to the
atoms. -/
def denote (I : A → Set E) (φ : Formula A) : Set E :=
  φ.eval ⟨neg excl, nofun, fun | .conj => (· ⊻ ·) | .disj => (· ∪ ·)⟩ I

/-- Under Harmony and Rashōmon, a formula is true at a world exactly when it is realized by the
valuation making an atom true when the world contains one of its verifiers. -/
theorem mem_upperClosure_denote_iff (hH : Harmony excl) (hR : PossibleFusion excl) {w : E}
    (hw : Maximal (· ∈ possible excl) w) (I : A → Set E) (φ : Formula A) :
    w ∈ upperClosure (denote excl I φ) ↔ φ.Realize fun a ↦ w ∈ upperClosure (I a) :=
  iff_of_eq (Propositional.Interpretation.IsHom.map_eval (J := .lattice Prop)
    (h := (w ∈ upperClosure ·)) ⟨fun _ ↦ propext (mem_upperClosure_neg_iff hH hR hw),
      nofun, fun b _ _ ↦ by
        cases b <;> simp [Propositional.Interpretation.lattice, upperClosure_sups]⟩
    I φ)

/-! ### Emergent exclusion and de Morgan's law -/

variable (excl) in
/-- (13): An emergent excluder of `P` excludes the fusion of `P` without lying in the regular
closure of the excluders of members of `P`. -/
def IsEmergentExcluder (s : E) (P : Set E) : Prop :=
  excl s (sSup P) ∧ s ∉ regularClosure {r | ∃ p ∈ P, excl r p}

theorem downwardExclusion_iff :
    DownwardExclusion excl ↔ ∀ s P, ¬ IsEmergentExcluder excl s P :=
  ⟨fun h _ _ hs ↦ hs.2 (h hs.1), fun h _ _ hs ↦ by_contra fun hn ↦ h _ _ ⟨hs, hn⟩⟩

theorem not_mem_regularClosure_excluders {P : Set E} {s : E}
    (hc : ∀ p ∈ P, ¬ Conflict excl s p) : s ∉ regularClosure {r | ∃ p ∈ P, excl r p} :=
  fun ⟨hs, _⟩ ↦
    let ⟨r, ⟨p, hp, hx⟩, hrs⟩ := mem_upperClosure.1 hs
    hc p hp ⟨r, hrs, p, le_rfl, hx⟩

theorem IsEmergentExcluder.of_forall_not_conflict {P : Set E} {s : E} (hs : excl s (sSup P))
    (hc : ∀ p ∈ P, ¬ Conflict excl s p) : IsEmergentExcluder excl s P :=
  ⟨hs, not_mem_regularClosure_excluders hc⟩

/-- An event excluding `p ⊔ q` that conflicts with neither `p` nor `q` verifies `¬(P ∧ Q)` but not
`¬P ∨ ¬Q`. -/
theorem mem_neg_sups_diff {p q s : E} (hs : excl s (p ⊔ q)) (hp : ¬ Conflict excl s p)
    (hq : ¬ Conflict excl s q) : s ∈ neg excl ({p} ⊻ {q}) \ (neg excl {p} ∪ neg excl {q}) := by
  rw [Set.singleton_sups_singleton, neg_singleton, neg_singleton, neg_singleton]
  refine ⟨⟨p ⊔ q, le_rfl, hs⟩, ?_⟩
  rintro (⟨g, hg, hx⟩ | ⟨g, hg, hx⟩)
  · exact hp ⟨s, le_rfl, g, hg, hx⟩
  · exact hq ⟨s, le_rfl, g, hg, hx⟩

/-! ### Comparison with Fine's unilateral semantics -/

theorem upperClosure_neg_eq (hU : UpwardExclusion excl) (φ : Set E) :
    upperClosure (neg excl φ) = upperClosure (exclusiveNeg excl φ) :=
  SetLike.coe_injective ((coe_upperClosure_neg φ).trans (coe_upperClosure_exclusiveNeg hU φ).symm)

theorem neg_subset_exclusiveNeg (hU : UpwardExclusion excl) (φ : Set E) :
    neg excl φ ⊆ exclusiveNeg excl φ := by
  intro _ he
  obtain ⟨h, hh, rfl⟩ := mem_neg.1 he
  exact sSup_image_mem_exclusiveNeg fun f hf ↦
    let ⟨_, hgf, hx⟩ := hh f hf
    hU hx hgf

/- Fine's exclusive negation also admits the fusion of two excluders of one verifier. -/
example : ∃ excl : Set (Fin 3) → Set (Fin 3) → Prop, UpwardExclusion excl ∧
    ({0, 1} : Set (Fin 3)) ∈ exclusiveNeg excl {{2}} \ neg excl {{2}} := by
  refine ⟨fun a b ↦ (a = {0} ∨ a = {1}) ∧ 2 ∈ b, fun _ _ _ ⟨ha, hb⟩ hle ↦ ⟨ha, hle hb⟩,
    ⟨{{0}, {1}}, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨{2}, rfl, .inl rfl, rfl⟩
    · exact ⟨{2}, rfl, .inr rfl, rfl⟩
  · rintro _ rfl
    exact ⟨{0}, .inl rfl, .inl rfl, rfl⟩
  · rw [sSup_pair]
    ext x
    simp [or_comm]
  · rw [neg_singleton]
    rintro ⟨g, _, h | h, _⟩
    · have := Set.ext_iff.1 h 1
      simp at this
    · have := Set.ext_iff.1 h 0
      simp at this

-- fn. 21: under Upward Exclusion, Rashōmon is Fine's second condition on classical exclusion
theorem possibleFusion_iff_exists_le_excl (hU : UpwardExclusion excl) :
    PossibleFusion excl ↔ ∀ ⦃s t : E⦄, s ∈ possible excl → t ∈ possible excl →
      s ⊔ t ∉ possible excl → ∃ s' ≤ s, excl s' t := by
  refine ⟨fun hR s t hs ht hst ↦ hU.conflict_iff.1 ?_, fun h s hs t ht hc ↦ ?_⟩
  · by_contra hc
    exact hst (hR hs ht hc)
  · by_contra hst
    obtain ⟨s', hs', hx⟩ := h hs ht hst
    exact hc ⟨s', hs', t, le_rfl, hx⟩

/-- Under Upward Exclusion and Cosmopolitanism, exclusion is classical over the events that are
possible under it exactly when Harmony and Rashōmon hold. -/
theorem classicalExclusion_possible_iff (hU : UpwardExclusion excl) (hC : Cosmopolitan excl) :
    ClassicalExclusion excl (possible excl) ↔ Harmony excl ∧ PossibleFusion excl := by
  refine ⟨fun h ↦ ⟨fun w e hw hc ↦ by_contra fun he ↦ ?_,
    (possibleFusion_iff_exists_le_excl hU).2 h.exists_le_excl⟩, fun ⟨hH, hR⟩ ↦
    ⟨le_incompatible_iff.2 le_rfl, (possibleFusion_iff_exists_le_excl hU).1 hR, fun t ht s hs ↦ ?_⟩⟩
  · obtain ⟨t, hx, ht⟩ := h.exists_excl he w hw.prop
    exact hc (hU.conflict_iff.2 ⟨t, le_sup_right.trans (hw.le_of_ge ht le_sup_left), hx⟩)
  · obtain ⟨w, hsw, hw⟩ := cosmopolitan_iff.1 hC s hs
    obtain ⟨w', hw', hx⟩ := hU.conflict_iff.1 (by_contra fun hc ↦ ht (hH hw hc))
    exact ⟨w', hx, (possible excl).lower (sup_le hsw hw') hw.prop⟩

theorem le_possible_of_classicalExclusion {P : LowerSet E} (h : ClassicalExclusion excl P) :
    P ≤ possible excl :=
  le_incompatible_iff.1 h.sup_not_mem

/-- An exclusion relation can satisfy all of Fine's conditions over a lower set of possible events
and leave possible an event outside that set. -/
theorem exists_classicalExclusion_ne_possible :
    ∃ (excl : Set (Fin 2) → Set (Fin 2) → Prop) (P : LowerSet (Set (Fin 2))), Std.Symm excl ∧
      UpwardExclusion excl ∧ DownwardExclusion excl ∧ NullExclusion excl ∧
      ClassicalExclusion excl P ∧ possible excl ≠ P := by
  refine ⟨fun s t ↦ 0 ∈ s ∧ 1 ∈ t ∨ 1 ∈ s ∧ 0 ∈ t, ⟨{s | 0 ∉ s}, fun _ _ h hs h0 ↦ hs (h h0)⟩,
    ⟨fun _ _ h ↦ by tauto⟩, fun _ _ _ hx h ↦ hx.imp (.imp_right (h ·)) (.imp_right (h ·)),
    fun Q q hq ↦ regularClosure.le_closure _ ?_, ⟨fun s ↦ by simp, fun s hs ↦ ?_⟩,
    ⟨?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · rcases hq with ⟨hq, p, hp, h⟩ | ⟨hq, p, hp, h⟩
    exacts [⟨p, hp, .inl ⟨hq, h⟩⟩, ⟨p, hp, .inr ⟨hq, h⟩⟩]
  · obtain ⟨i, hi⟩ := Set.ne_empty_iff_nonempty.1 hs
    fin_cases i
    exacts [⟨⟨{1}, .inl ⟨hi, rfl⟩⟩, {1}, .inr ⟨rfl, hi⟩⟩,
      ⟨⟨{0}, .inr ⟨hi, rfl⟩⟩, {0}, .inl ⟨rfl, hi⟩⟩]
  · rintro s t (⟨h, -⟩ | ⟨-, h⟩) hP
    exacts [hP (.inl h), hP (.inr h)]
  · exact fun s t hs ht hst ↦ (hst fun h ↦ h.elim hs ht).elim
  · exact fun t ht s hs ↦ ⟨{1}, .inr ⟨rfl, not_not.1 ht⟩, fun h ↦ h.elim hs (by simp)⟩
  · have h0 : ({0} : Set (Fin 2)) ∈ possible fun s t : Set (Fin 2) ↦
        0 ∈ s ∧ 1 ∈ t ∨ 1 ∈ s ∧ 0 ∈ t := by
      rintro ⟨a, ha, b, hb, ⟨-, h⟩ | ⟨h, -⟩⟩
      exacts [absurd (hb h) (by simp), absurd (ha h) (by simp)]
    rw [h] at h0
    exact h0 rfl

/-! ### The basket with room for two eggs -/

/-- In a basket with room for two of the eggs `0`, `1`, and `2`, the event of egg `i`'s being in
the basket excludes the event of the other two eggs' being in it, and conversely. -/
def eggsExcl (s t : Set (Fin 3)) : Prop :=
  ∃ i, s = {i} ∧ t = {i}ᶜ ∨ s = {i}ᶜ ∧ t = {i}

private theorem compl_singleton_not_subset_singleton (i j : Fin 3) :
    ¬ ({i}ᶜ : Set (Fin 3)) ⊆ {j} := by
  simp only [Set.subset_def, Set.mem_compl_iff, Set.mem_singleton_iff]
  revert i j
  decide

theorem not_conflict_eggsExcl (i j : Fin 3) : ¬ Conflict eggsExcl {i} {j} := by
  rintro ⟨_, h₁, _, h₂, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact compl_singleton_not_subset_singleton k j h₂
  · exact compl_singleton_not_subset_singleton k i h₁

private theorem eggsExcl_two : eggsExcl {2} ({0} ⊔ {1}) :=
  ⟨2, .inl ⟨rfl, by ext x; fin_cases x <;> simp⟩⟩

-- §7: the third egg's being in the basket verifies *egg 1 and egg 2 are not both in the basket*
-- but not the disjunction of the negations
theorem eggs_mem_neg_sups_diff :
    ({2} : Set (Fin 3)) ∈
      neg eggsExcl ({{0}} ⊻ {{1}}) \ (neg eggsExcl {{0}} ∪ neg eggsExcl {{1}}) :=
  mem_neg_sups_diff eggsExcl_two (not_conflict_eggsExcl 2 0) (not_conflict_eggsExcl 2 1)

theorem isEmergentExcluder_eggs : IsEmergentExcluder eggsExcl {2} {{0}, {1}} :=
  .of_forall_not_conflict (by rw [sSup_pair]; exact eggsExcl_two) <| by
    rintro _ (rfl | rfl)
    exacts [not_conflict_eggsExcl 2 0, not_conflict_eggsExcl 2 1]

/-! ### The canonical frame -/

section Canonical

open Truthmaker.Canonical

variable {α : Type*}

-- §9: in the canonical frame the negation of a conjunction of two atoms is verified exactly by
-- its falsifiers
theorem neg_pro_conj_atom (a b : α) :
    neg Canonical.excl (conj (atom a) (atom b)).pro = (conj (atom a) (atom b)).con := by
  rw [pro_conj, con_conj, pro_atom, pro_atom, con_atom, con_atom,
    Set.singleton_sups_singleton, neg_singleton]
  ext e
  constructor
  · rintro ⟨_, hg, x, rfl, rfl⟩
    rcases Set.singleton_subset_iff.1 hg with h | h
    · obtain rfl : x = (a, false) := by
        simpa using congrArg mirror (Set.mem_singleton_iff.1 h)
      exact .inl rfl
    · obtain rfl : x = (b, false) := by
        simpa using congrArg mirror (Set.mem_singleton_iff.1 h)
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨{(a, true)}, Set.singleton_subset_iff.2 (.inl rfl), (a, false), rfl, rfl⟩
    · exact ⟨{(b, true)}, Set.singleton_subset_iff.2 (.inr rfl), (b, false), rfl, rfl⟩

/- Fine's classicality of the canonical atoms follows from the exclusion axioms. -/
example (a : α) : Exclusive (Incompatible Canonical.possible) (atom a) :=
  possible_excl ▸ mk_neg_pro_atom a ▸ exclusive_mk_neg _

example (a : α) : Exhaustive Canonical.possible (atom a) :=
  possible_excl ▸ mk_neg_pro_atom a ▸
    exhaustive_mk_neg cosmopolitan_excl harmony_excl
      possibleFusion_excl _

theorem mem_upperClosure_denote_worldEquiv (v : α → Prop) (φ : Formula α) :
    (worldEquiv v).1 ∈ upperClosure (denote Canonical.excl (fun a ↦ (atom a).pro) φ) ↔
      φ.Realize v := by
  rw [mem_upperClosure_denote_iff harmony_excl possibleFusion_excl
    (by rw [possible_excl]; exact (worldEquiv v).2)]
  exact iff_of_eq (congrArg φ.Realize (funext fun a ↦ propext (by simp [mem_worldEquiv])))

theorem forall_realize_iff_canonical (φ : Formula α) :
    (∀ v, φ.Realize v) ↔ ∀ w, Maximal (· ∈ Canonical.possible) w →
      w ∈ upperClosure (denote Canonical.excl (fun a ↦ (atom a).pro) φ) := by
  refine ⟨fun h w hw ↦ ?_,
    fun h v ↦ (mem_upperClosure_denote_worldEquiv v φ).1 (h _ (worldEquiv v).2)⟩
  obtain ⟨v, hv⟩ := worldEquiv.surjective ⟨w, hw⟩
  obtain rfl : (worldEquiv v).1 = w := congrArg Subtype.val hv
  exact (mem_upperClosure_denote_worldEquiv v φ).2 (h v)

end Canonical

/-! ### Classical validity and satisfiability -/

/-- A formula is realized by every valuation exactly when it is true at every world of every
E-frame under every interpretation. -/
theorem forall_realize_iff {A : Type u} (φ : Formula A) :
    (∀ v, φ.Realize v) ↔ ∀ (E : Type u) [CompleteLattice E] (excl : E → E → Prop)
      (I : A → Set E) (w : E), IsEFrame excl → Maximal (· ∈ possible excl) w →
        w ∈ upperClosure (denote excl I φ) :=
  ⟨fun h _ _ _ I _ hE hw ↦
      (mem_upperClosure_denote_iff hE.harmony hE.possibleFusion hw I φ).2 (h _),
    fun h ↦ (forall_realize_iff_canonical φ).2 fun w hw ↦
      h _ _ _ w Canonical.isEFrame_excl (by rwa [Canonical.possible_excl])⟩

-- Theorem 9.8
theorem exists_realize_iff {A : Type u} (φ : Formula A) :
    (∃ v, φ.Realize v) ↔ ∃ (E : Type u) (_ : CompleteLattice E) (excl : E → E → Prop)
      (I : A → Set E) (w : E), IsEFrame excl ∧ Maximal (· ∈ possible excl) w ∧
        w ∈ upperClosure (denote excl I φ) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨_, inferInstance, _, _, _, Canonical.isEFrame_excl,
      by rw [Canonical.possible_excl]; exact (Canonical.worldEquiv v).2,
      (mem_upperClosure_denote_worldEquiv v φ).2 hv⟩,
    fun ⟨_, _, _, I, _, hE, hw, h⟩ ↦
      ⟨_, (mem_upperClosure_denote_iff hE.harmony hE.possibleFusion hw I φ).1 h⟩⟩

end ChampollionBernard2024
