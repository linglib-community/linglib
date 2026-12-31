module

public import Linglib.Semantics.Modality.ConversationalBackground.Basic
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Embedding.Preference.Conditional
public import Linglib.Semantics.Polarity.Strawson

/-!
# Best-worlds desire semantics

On the *best-worlds* semantics *a wants p* is true if the best worlds of a domain, ranked by the
subject's preferences, are `p`-worlds. Von Fintel takes the domain to be the worlds compatible with
what the subject believes regardless of what the subject chooses to do.

The entries for *want*, *glad*, and *sorry* form a family. *Want* presupposes that the domain
contains both `p`-worlds and non-`p`-worlds. *Glad* presupposes in addition that the subject
believes `p` and that the domain contains the subject's belief worlds. *Sorry* has the
presupposition of *glad*, and asserts that the subject wants `p` to be false.

## Main definitions

* `Desire.BestWorlds.Want`: the best worlds of a domain under an ordering source are `p`-worlds.
* `Desire.BestWorlds.want`, `Desire.BestWorlds.glad`, `Desire.BestWorlds.regret`: von Fintel's
  entries as trivalent propositions.

## Main results

* `Desire.BestWorlds.want_accessibleWorlds_iff`: wanting over the accessible worlds of a modal base
  is truth at Kratzer's best worlds.
* `Desire.BestWorlds.want_inter_iff`: wanting a conjunction is wanting each conjunct.
* `Desire.BestWorlds.strawsonMonotone_want`: *want* is Strawson upward entailing.
* `Desire.BestWorlds.strawsonAntiAdditive_regret`: *sorry* is Strawson anti-additive.

## Implementation notes

The domain is a parameter. Von Fintel's is a superset of the belief worlds, and Phillips-Brown's
rendering takes the belief worlds themselves. Von Fintel's condition on the domain of *want* does
not mention the complement and is left to the caller. The presupposition that `p` be contingent in
the domain is Heim's (`Desire.IsContingent`). The subject is fixed, so the domain and the ordering
source are indexed by worlds alone.

The entry for *glad* is von Fintel's (50), which (52) replaces by a comparison of the belief worlds
with the non-`p` worlds. The replacement is `VonFintel1999.gladBetter`.

## References

* [von-fintel-1999]
* [heim-1992]
* [kratzer-1981]
* [villalta-2008]
* [phillips-brown-2025]
-/

@[expose] public section

open scoped Preorder

namespace Desire.BestWorlds


variable {W : Type*}

/-! ### Wanting over a domain -/

section Want

/-- `Want A dom p` holds if every best world of `dom` under the ordering source `A` is a
`p`-world. -/
def Want (A : Set (Set W)) (dom p : Set W) : Prop := (≤[A]).minimals dom ⊆ p

variable {A : Set (Set W)} {dom p q : Set W}

theorem want_iff : Want A dom p ↔ ∀ w ∈ dom, (∀ z ∈ dom, (z ≤[A] w) → (w ≤[A] z)) → w ∈ p :=
  ⟨fun h _ hw hb ↦ h ⟨hw, hb⟩, fun h w hw ↦ h w hw.1 hw.2⟩

instance [Fintype W] [DecidableRel (≤[A]).le] [DecidablePred (· ∈ dom)]
    [DecidablePred (· ∈ p)] : Decidable (Want A dom p) :=
  decidable_of_iff _ want_iff.symm

/-- Wanting a conjunction is wanting each conjunct. -/
theorem want_inter_iff : Want A dom (p ∩ q) ↔ Want A dom p ∧ Want A dom q :=
  Set.subset_inter_iff

theorem Want.mono_on (hpq : ∀ w ∈ dom, w ∈ p → w ∈ q) (h : Want A dom p) : Want A dom q :=
  fun w hw ↦ hpq w hw.1 (h hw)

theorem Want.mono (hpq : p ⊆ q) (h : Want A dom p) : Want A dom q := h.trans hpq

/-- A proposition and its negation are both wanted exactly when the domain has no best worlds. -/
theorem want_and_want_compl_iff :
    Want A dom p ∧ Want A dom pᶜ ↔ (≤[A]).minimals dom = ∅ := by
  rw [← want_inter_iff, Set.inter_compl_self, Want, Set.subset_empty_iff]

theorem Want.not_compl [Finite W] (h : dom.Nonempty) (hp : Want A dom p) : ¬ Want A dom pᶜ :=
  fun hnp ↦ (Preorder.minimals_nonempty (≤[A]) h).ne_empty
    (want_and_want_compl_iff.1 ⟨hp, hnp⟩)

/-- Wanting over the accessible worlds of a modal base is truth at Kratzer's best worlds. -/
theorem want_accessibleWorlds_iff {f g : ConversationalBackground W W} {w : W} :
    Want (g w) (f.accessibleWorlds w) p ↔ f.bestWorlds g w ⊆ p :=
  Iff.rfl

end Want

/-! ### *Want*, *glad*, and *sorry* -/

section Entries

variable (dox base : W → Set W) (g : W → Set (Set W)) (p : Set W)

open Classical in
/-- *a wants p* presupposes that the domain `base` contains both `p`-worlds and non-`p`-worlds. It
asserts that the best worlds of the domain under the ordering source `g` are `p`-worlds
([von-fintel-1999]'s (45)). -/
noncomputable def want : W → Trivalent :=
  Trivalent.condEvent (fun w ↦ IsContingent (base w) p) (fun w ↦ Want (g w) (base w) p)

open Classical in
/-- *a is glad that p* has the presupposition of *want*, and presupposes that `a` believes `p` and
that the domain contains the belief worlds of `a`. It asserts that `a` wants `p`
([von-fintel-1999]'s (50)). -/
noncomputable def glad : W → Trivalent :=
  Trivalent.restrict (fun w ↦ dox w ⊆ p ∧ dox w ⊆ base w) (want base g p)

open Classical in
/-- *a regrets that p* has the presupposition of *glad* and asserts that `a` wants `p` to be false
([von-fintel-1999]'s (53)). -/
noncomputable def regret : W → Trivalent :=
  Trivalent.restrict (fun w ↦ dox w ⊆ p ∧ dox w ⊆ base w) (want base g pᶜ)

variable {dox base g p} {w : W}

@[simp] theorem want_eq_undefined_iff :
    want base g p w = .undefined ↔ ¬ IsContingent (base w) p := by
  simp [want]

@[simp] theorem want_eq_true_iff :
    want base g p w = .true ↔ IsContingent (base w) p ∧ Want (g w) (base w) p := by
  simp [want]

@[simp] theorem want_eq_false_iff :
    want base g p w = .false ↔ IsContingent (base w) p ∧ ¬ Want (g w) (base w) p := by
  simp [want]

variable (dox base g p) in
/-- *Sorry* has the presupposition of *glad*. -/
theorem dom_regret :
    Trivalent.dom (regret dox base g p) = Trivalent.dom (glad dox base g p) := by
  ext; simp [regret, glad, isContingent_compl]

/-- If *glad* is defined, its domain properly contains the belief worlds ([von-fintel-1999], p.
123). -/
theorem ssubset_of_glad_ne_undefined (h : glad dox base g p w ≠ .undefined) : dox w ⊂ base w := by
  obtain ⟨hp, hb, -, v, hv⟩ : dox w ⊆ p ∧ dox w ⊆ base w ∧ IsContingent (base w) p := by
    simpa [glad, and_assoc] using h
  exact hb.ssubset_of_not_superset fun h ↦ hv.2 (hp (h hv.1))

end Entries

end Desire.BestWorlds

/-! ### Strawson monotonicity

The presupposition of *glad* that the domain contains non-`p`-worlds can fail at a larger argument,
so *glad* is upward entailing only in the Strawson sense. With suitable ordering sources *sorry*
also covers *regret*, *amazed*, and *surprised*. -/

namespace Desire.BestWorlds

open Presupposition Trivalent

variable {W : Type*} (dox base : W → Set W) (g : W → Set (Set W))

open Classical in
/-- *Want* is Strawson upward entailing in its complement ([von-fintel-1999], §3.2). -/
theorem strawsonMonotone_want : StrawsonMonotone (want base g) :=
  .condEvent (a := fun p w ↦ Want (g w) (base w) p) fun _ _ h _ hw ↦ hw.trans h

open Classical in
theorem strawsonMonotone_glad : StrawsonMonotone (glad dox base g) :=
  (strawsonMonotone_want base g).restrict

/-- *Glad* is not Strawson downward entailing ([von-fintel-1999], §3.3). -/
theorem not_strawsonAntitone_glad :
    ¬ StrawsonAntitone (glad (fun _ : Fin 3 ↦ {0}) (fun _ ↦ .univ) (fun _ ↦ {{1}})) := by
  have hb : (≤[{{(1 : Fin 3)}}]).minimals (Set.univ : Set (Fin 3)) = {1} := by
    rw [Preorder.minimals_ofLowerSets_eq ⟨1, Set.mem_univ _, by simp⟩]
    ext
    simp
  intro h
  have := strawsonAntitone_iff_strawsonEntails.1 h (p := {0}) (q := {0, 1}) (by simp) 0
  simp [glad, Want, IsContingent, hb] at this
  exact this ⟨2, by simp⟩ ⟨1, by simp⟩

open Classical in
/-- *Sorry* is Strawson anti-additive in its complement. -/
theorem strawsonAntiAdditive_regret : StrawsonAntiAdditive (regret dox base g) :=
  .of_strawson <| .restrict <| .condEvent (a := fun p w ↦ Want (g w) (base w) pᶜ)
    fun w p q ↦ propext <| by
      show Want (g w) (base w) (p ∪ q)ᶜ ↔ Want (g w) (base w) pᶜ ∧ Want (g w) (base w) qᶜ
      rw [Set.compl_union]
      exact want_inter_iff

/-- *Sorry that Robin bought a car* does not classically entail *sorry that Robin bought a Honda
Civic* ([von-fintel-1999]'s (30)). -/
theorem not_antitone_posExt_regret :
    ¬ Antitone fun p : Set Bool ↦
      Trivalent.posExt
        (regret (fun _ ↦ {Bool.true}) (fun _ ↦ .univ) (fun _ ↦ {{Bool.false}}) p) := by
  have hb : (≤[{{Bool.false}}]).minimals ({Bool.false, Bool.true} : Set Bool) =
      {Bool.false} := by
    rw [Preorder.minimals_ofLowerSets_eq ⟨Bool.false, by simp, by simp⟩]
    ext
    simp
  exact not_antitone_posExt (p := ∅) (q := {Bool.true}) (w := Bool.true) (Set.empty_subset _)
    (by simp [regret, Want, IsContingent, hb]) (by simp [regret])

/-- *Sorry that Robin bought a Civic* does not Strawson-entail *sorry that Robin bought a Civic or a
Golf*, which is defined and false if the subject prefers the Golf. -/
theorem not_strawsonMonotone_regret :
    ¬ StrawsonMonotone (regret (fun _ : Fin 3 ↦ {0}) (fun _ ↦ .univ) (fun _ ↦ {{1}})) := by
  have hb : (≤[{{(1 : Fin 3)}}]).minimals (Set.univ : Set (Fin 3)) = {1} := by
    rw [Preorder.minimals_ofLowerSets_eq ⟨1, Set.mem_univ _, by simp⟩]
    ext
    simp
  exact not_strawsonMonotone (p := {0}) (q := {0, 1}) (w := 0) (by simp)
    (by simp [regret, Want, IsContingent, hb])
    (by simp [regret, Want, IsContingent, hb]; exact ⟨2, by simp⟩)

/-! ### Strength of negation -/

open Negation

/-- The doxastic state, the domain, and the ordering source of an adversative attitude. -/
structure Attitude where
  /-- The worlds. -/
  W : Type
  /-- The doxastic state. -/
  dox : W → Set W
  /-- The domain. -/
  base : W → Set W
  /-- The ordering source. -/
  g : W → Set (Set W)

/-- An adversative predicate, as a function of its complement. -/
noncomputable abbrev adversative (p : Attitude) : Set p.W → p.W → Trivalent :=
  regret p.dox p.base p.g

theorem not_strawsonMonotone_adversative : ¬ ∀ p, StrawsonMonotone (adversative p) :=
  not_forall.2 ⟨⟨Fin 3, fun _ ↦ {0}, fun _ ↦ .univ, fun _ ↦ {{1}}⟩,
    not_strawsonMonotone_regret⟩

/-- An adversative predicate is anti-additive if its presupposition is granted. -/
theorem strawsonAntiAdditive_adversative : ∀ p, StrawsonAntiAdditive (adversative p) :=
  fun p ↦ strawsonAntiAdditive_regret p.dox p.base p.g

theorem strawsonAntitone_adversative : ∀ p, StrawsonAntitone (adversative p) :=
  fun p ↦ (strawsonAntiAdditive_adversative p).strawsonAntitone

/-- An adversative predicate is not monotone decreasing if its presupposition is counted. -/
theorem not_hasStrength_adversative :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (adversative p x)) .monotoneDecreasing := fun h ↦
  have h' := h ⟨Bool, fun _ ↦ {Bool.true}, fun _ ↦ .univ, fun _ ↦ {({Bool.false} : Set Bool)}⟩
  not_antitone_posExt_regret h'

end Desire.BestWorlds
