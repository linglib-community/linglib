/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Bisimulation
public import Linglib.Phonology.Autosegmental.Hierarchy.Realization

/-!
# The Kripke model of a representation along a tree of tiers

A representation along a tree of tiers is a Kripke model, `AR.toKripkeModel`: its worlds are
the positions on the tiers, a position sees its children, and the atom `⟨j, b⟩` is true at the
positions of tier `j` labelled `b`. A slot bears `b` on tier `j` when a position it reaches makes
that atom true (`mem_melody_iff_exists_val`). Representations whose models are related by a
bisimulation therefore bear the same labels at related slots
(`IsBisimulation.mem_melody_iff`). Material that no slot dominates, such as an autosegment left
floating by delinking, plays no part.

A relation between positions of the same tier is a bisimulation when related positions carry
the same label and each child of one is related to a child of the other
(`isBisimulation_toKripkeModel`). When each token of two representations has at most one line
to each lower tier, the converse holds: two slots that bear the same labels are bisimilar
(`exists_isBisimulation_iff_mem_melody`), so a slot is bisimilar to the slot of a symbol in a
realization exactly when it bears the labels that the primitive of that symbol bears
(`exists_isBisimulation_prod_map_iff`). The condition is needed: a slot with two tokens on the
tier below, one of them childless, bears the labels of a slot with one and is not bisimilar to it
(`exists_mem_melody_iff_and_not_isBisimulation`).

A phonological frame of [bird-blackburn-1991] has precedence, overlap and dominance between its
nodes, with a modality for each and the labels of nodes as propositional variables;
`toKripkeModel` is the dominance part of such a frame, and [potts-pullum-2002] state the content
of constraints in a modal language over structures of this kind. Modal formulas are preserved
under bisimulation ([blackburn-derijke-venema-2001]), so none of them tells a token that two
positions share from two copies of it. Attribute-value structures are Kripke models in the
same way, and there [blackburn-1992] states structure sharing with nominals, symbols true at
exactly one node, as [bird-blackburn-1991] do to state that two syllables share no mora; in
the automata of [kasper-rounds-1990] two paths lead to the same token exactly when they lead to
the same state.

## Implementation notes

Kripke models and their bisimulations are defined in `Logic/Modal/Bisimulation.lean`, which knows
nothing of phonology. The map from representations into them is phonological content and lives
here, as do the theorems about spreading and the collapse in the files beside this one. The map
into prosodic structures is instead in `Phonology/Prosody/Structure/Autosegmental.lean`, since
`Prosody.Structure` is the object the accounts of prosodic structure are compared in and
collects the map from each.

## References

* [bird-blackburn-1991]
* [blackburn-1992]
* [blackburn-derijke-venema-2001]
* [kasper-rounds-1990]
* [potts-pullum-2002]
-/

@[expose] public section

open ModalLogic SetRel

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [PartialOrder ι] [Fintype ι] [DecidableEq ι]
  [DecidableRel ((· ⋖ ·) : ι → ι → Prop)] {X Y Z : AR τ}

/-- The Kripke model of a representation along a tree of tiers: a position sees its children,
and the atom `⟨j, b⟩` is true at the positions of tier `j` labelled `b`. -/
def toKripkeModel (X : AR τ) : KripkeModel Unit (ι × ℕ) (Σ j, τ j) where
  rel _ := {p | p.2 ∈ X.children p.1}
  val a := fun (i, q) ↦ (X.word i)[q]?.map (Sigma.mk i) = some a

@[simp] theorem rel_toKripkeModel {v w : ι × ℕ} :
    v ~[X.toKripkeModel.rel ()] w ↔ w ∈ X.children v := .rfl

theorem toKripkeModel_val_self {j : ι} {q : ℕ} {b : τ j} :
    (X.toKripkeModel).val ⟨j, b⟩ (j, q) ↔ (X.word j)[q]? = some b :=
  Option.map_eq_some_iff.trans
    ⟨fun ⟨_, ha, he⟩ ↦ by cases he; exact ha, fun h ↦ ⟨b, h, rfl⟩⟩

/-- What a token reaches in the model is what it dominates. -/
theorem reflTransGen_rel_toKripkeModel :
    Relation.ReflTransGen (· ~[X.toKripkeModel.rel ()] ·) = X.Dom (· ⋖ ·) :=
  congrArg _ (funext₂ fun _ _ ↦ propext down_covBy_iff.symm)

/-- A slot bears a label on a tier when a position it reaches makes the atom true. -/
theorem mem_melody_iff_exists_val [OrderBot ι] {k : ℕ} {j : ι} {b : τ j} :
    b ∈ X.melody k j ↔
      ∃ v, X.Dom (· ⋖ ·) (⊥, k) v ∧ (X.toKripkeModel).val ⟨j, b⟩ v := by
  rw [mem_melody_iff_exists_dom]
  constructor
  · rintro ⟨q, hq, hb⟩
    exact ⟨(j, q), hq, toKripkeModel_val_self.mpr hb⟩
  · rintro ⟨⟨i, q⟩, hv, hval⟩
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hval
    cases he
    exact ⟨q, hv, ha⟩

/-- Representations whose Kripke models are related by a bisimulation bear the same labels at
related slots. -/
theorem _root_.ModalLogic.KripkeModel.IsBisimulation.mem_melody_iff [OrderBot ι]
    {r : SetRel (ι × ℕ) (ι × ℕ)}
    (h : (Y.toKripkeModel).IsBisimulation (Z.toKripkeModel) r) {k k' : ℕ}
    (hr : (⊥, k) ~[r] (⊥, k')) {j : ι} {b : τ j} :
    b ∈ Y.melody k j ↔ b ∈ Z.melody k' j := by
  simp only [mem_melody_iff_exists_val, ← reflTransGen_rel_toKripkeModel]
  constructor
  · rintro ⟨v, hv, hval⟩
    obtain ⟨v', hv', hrv⟩ := h.exists_reflTransGen hr hv
    exact ⟨v', hv', (h.val_iff hrv _).mp hval⟩
  · rintro ⟨v', hv', hval⟩
    obtain ⟨v, hv, hrv⟩ := h.symm.exists_reflTransGen hr hv'
    exact ⟨v, hv, (h.val_iff hrv _).mpr hval⟩

/-- A relation between positions of the same tier is a bisimulation when related positions
carry the same label and each child of one is related to a child of the other. -/
theorem isBisimulation_toKripkeModel {R : ι → ℕ → ℕ → Prop}
    (label : ∀ ⦃j q q'⦄, R j q q' → (Y.word j)[q]? = (Z.word j)[q']?)
    (forth : ∀ ⦃i p p' j q⦄, R i p p' → (j, q) ∈ Y.children (i, p) →
      ∃ q', (j, q') ∈ Z.children (i, p') ∧ R j q q')
    (back : ∀ ⦃i p p' j q'⦄, R i p p' → (j, q') ∈ Z.children (i, p') →
      ∃ q, (j, q) ∈ Y.children (i, p) ∧ R j q q') :
    (Y.toKripkeModel).IsBisimulation (Z.toKripkeModel)
      {p | ∃ j q q', p.1 = (j, q) ∧ p.2 = (j, q') ∧ R j q q'} where
  val_iff := by
    rintro _ _ ⟨j, q, q', rfl, rfl, hR⟩ a
    show (Y.word j)[q]?.map (Sigma.mk j) = some a ↔ (Z.word j)[q']?.map (Sigma.mk j) = some a
    rw [label hR]
  forth := by
    rintro _ _ _ ⟨j, q⟩ ⟨i, p, p', rfl, rfl, hR⟩ hc
    obtain ⟨q', hc', hR'⟩ := forth hR hc
    exact ⟨(j, q'), hc', j, q, q', rfl, rfl, hR'⟩
  back := by
    rintro _ _ _ ⟨j, q'⟩ ⟨i, p, p', rfl, rfl, hR⟩ hc
    obtain ⟨q, hc', hR'⟩ := back hR hc
    exact ⟨(j, q), hc', j, q, q', rfl, rfl, hR'⟩

/-! ### The labels a slot bears as a complete invariant -/

section Invariant

variable [OrderBot ι] [PredOrder ι]

private theorem forth_of_mem_melody (hY : Y.IsFunctional) {k k' : ℕ}
    (h : ∀ (j : ι) (b : τ j), b ∈ X.melody k j → b ∈ Y.melody k' j) {i j : ι} {p p' q : ℕ}
    (hp : X.Dom (· ⋖ ·) (⊥, k) (i, p)) (hp' : Y.Dom (· ⋖ ·) (⊥, k') (i, p'))
    (hc : (j, q) ∈ X.children (i, p)) :
    ∃ q', (j, q') ∈ Y.children (i, p') ∧ X.Dom (· ⋖ ·) (⊥, k) (j, q) ∧
      Y.Dom (· ⋖ ·) (⊥, k') (j, q') := by
  obtain ⟨hcov, hl⟩ := mem_children.1 hc
  have hq : X.Dom (· ⋖ ·) (⊥, k) (j, q) := hp.tail (down_covBy_iff.2 hc)
  obtain ⟨q', hq', -⟩ := mem_melody_iff_exists_dom.1
    (h j _ (mem_melody_iff_exists_dom.2 ⟨q, hq, List.getElem?_eq_getElem hl.lt_right⟩))
  refine ⟨q', ?_, hq, hq'⟩
  rcases Relation.ReflTransGen.cases_tail hq' with he | ⟨u, hu, hc'⟩
  · exact absurd (congrArg Prod.fst he) hcov.lt.ne_bot
  · obtain rfl : u = (i, p') := hY.eq_of_dom hu hp' (hc'.1.pred_eq.symm.trans hcov.pred_eq)
    exact down_covBy_iff.1 hc'

private theorem label_of_mem_melody (hY : Y.IsFunctional) {k k' : ℕ}
    (h : ∀ (j : ι) (b : τ j), b ∈ X.melody k j → b ∈ Y.melody k' j) {j : ι} {q q' : ℕ}
    (hq : X.Dom (· ⋖ ·) (⊥, k) (j, q))
    (hq' : Y.Dom (· ⋖ ·) (⊥, k') (j, q')) {b : τ j}
    (hb : (X.word j)[q]? = some b) : (Y.word j)[q']? = some b := by
  obtain ⟨q₁, hd, hb'⟩ := mem_melody_iff_exists_dom.1
    (h j b (mem_melody_iff_exists_dom.2 ⟨q, hq, hb⟩))
  obtain ⟨-, rfl⟩ := Prod.mk.inj (hY.eq_of_dom hd hq' rfl)
  exact hb'

/-- When each token of two representations has at most one line to each lower tier, two slots
are bisimilar exactly when they bear the same labels. -/
theorem exists_isBisimulation_iff_mem_melody (hX : X.IsFunctional) (hY : Y.IsFunctional)
    {k k' : ℕ} :
    (∃ r, (X.toKripkeModel).IsBisimulation (Y.toKripkeModel) r ∧
        (⊥, k) ~[r] (⊥, k')) ↔
      ∀ (j : ι) (b : τ j), b ∈ X.melody k j ↔ b ∈ Y.melody k' j := by
  constructor
  · rintro ⟨r, hB, hr⟩ j b
    exact hB.mem_melody_iff hr
  · intro h
    refine ⟨_, isBisimulation_toKripkeModel (R := fun j q q' ↦
      X.Dom (· ⋖ ·) (⊥, k) (j, q) ∧ Y.Dom (· ⋖ ·) (⊥, k') (j, q')) ?_ ?_ ?_,
      ⊥, k, k', rfl, rfl, .refl, .refl⟩
    · rintro j q q' ⟨hq, hq'⟩
      exact Option.ext fun b ↦ ⟨label_of_mem_melody hY (fun j b ↦ (h j b).1) hq hq',
        label_of_mem_melody hX (fun j b ↦ (h j b).2) hq' hq⟩
    · rintro i p p' j q ⟨hp, hp'⟩ hc
      obtain ⟨q', hc', hq, hq'⟩ := forth_of_mem_melody hY (fun j b ↦ (h j b).1) hp hp' hc
      exact ⟨q', hc', hq, hq'⟩
    · rintro i p p' j q' ⟨hp, hp'⟩ hc
      obtain ⟨q, hc', hq', hq⟩ := forth_of_mem_melody hX (fun j b ↦ (h j b).2) hp' hp hc
      exact ⟨q, hc', hq, hq'⟩

/-- A slot of a functional representation is bisimilar to the slot of a symbol in a realization
exactly when it bears the labels that the primitive of that symbol bears. -/
theorem exists_isBisimulation_prod_map_iff {S : Type*} (g₀ : S → AR τ) {w : List S}
    (hX : X.IsFunctional) (h1 : ∀ s t, ((g₀ s).word t).length ≤ 1)
    (hroot : ∀ s, ((g₀ s).word ⊥).length = 1) {k k' : ℕ} (hk' : k' < w.length) :
    (∃ r, (X.toKripkeModel).IsBisimulation ((w.map g₀).prod.toKripkeModel) r ∧
        (⊥, k) ~[r] (⊥, k')) ↔
      ∀ (j : ι) (b : τ j), b ∈ X.melody k j ↔ b ∈ (g₀ w[k']).melody 0 j :=
  (exists_isBisimulation_iff_mem_melody hX (isFunctional_prod_map h1)).trans <|
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ iff_congr Iff.rfl
      ((mem_melody_prod_map g₀ hroot).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk', h⟩⟩)

end Invariant

/-! ### Slots that bear the same labels and are not bisimilar -/

/-- A slot with two tokens on the middle tier, the first of them with a token below it. -/
private def forked : AR fun _ : Fin 3 ↦ Unit :=
  fromRel (fun i ↦ if i = 1 then [(), ()] else [()])
    fun i j p _ ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2 ∧ p = 0)

/-- A slot with one token on each tier below it. -/
private def straight : AR fun _ : Fin 3 ↦ Unit :=
  fromRel (fun _ ↦ [()]) fun i j _ _ ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Slots that bear the same labels need not be bisimilar when a token has two lines to one
tier: a slot with two tokens on the tier below, one of them childless, bears the labels of a
slot with one. -/
theorem exists_mem_melody_iff_and_not_isBisimulation :
    ∃ (X Y : AR fun _ : Fin 3 ↦ Unit), Y.IsFunctional ∧
      (∀ j b, b ∈ X.melody 0 j ↔ b ∈ Y.melody 0 j) ∧
      ¬ ∃ r, (X.toKripkeModel).IsBisimulation (Y.toKripkeModel) r ∧
        (⊥, 0) ~[r] (⊥, 0) := by
  refine ⟨forked, straight, fun i j p q q' _ hl hl' ↦ ?_, by decide, ?_⟩
  · have h := hl.lt_right
    have h' := hl'.lt_right
    have hlen : (straight.word j).length = 1 := rfl
    omega
  · rintro ⟨r, hB, hr⟩
    obtain ⟨v, hv, hrv⟩ := hB.forth (i := ()) (v := (1, 1)) hr
      (show (1, 1) ∈ forked.children (0, 0) by decide)
    have hv' : v ∈ straight.children (0, 0) := hv
    obtain rfl : v = (1, 0) := by
      rw [show straight.children (0, 0) = {(1, 0)} by decide] at hv'
      exact Finset.mem_singleton.1 hv'
    obtain ⟨u, hu, -⟩ :=
      hB.back (i := ()) (v' := (2, 0)) hrv (show (2, 0) ∈ straight.children (1, 0) by decide)
    have hu' : u ∈ forked.children (1, 1) := hu
    rw [show forked.children (1, 1) = ∅ by decide] at hu'
    exact absurd hu' (Finset.notMem_empty u)

end Autosegmental.AR
