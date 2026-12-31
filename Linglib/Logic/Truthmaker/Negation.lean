module

public import Linglib.Core.Order.UpperLower.Heyting
public import Linglib.Logic.Truthmaker.Exclusion
public import Mathlib.Order.Bounds.Defs

/-!
# Negation by exclusion

Over a state space with an exclusion relation, a state verifies the negation of a proposition `φ` if
it is a fusion of states, one for each verifier `f` of `φ`, that each exclude a part of `f`. The
states that contain a verifier of the negation are those that conflict with every verifier of `φ`.

A *world* is a maximal possible state. No possible state contains both a verifier of `φ` and a
verifier of its negation. An exclusion relation is an *E-frame* if it is symmetric, every possible
state is part of a world, every state that does not conflict with some world is possible, and two
possible states that do not conflict have a possible fusion. In an E-frame every world contains a
verifier of `φ` or of its negation, so negation is classical at the worlds. At smaller states it
is not, and a state can contain neither. The possible states that contain a verifier of `φ` form an
element of a Heyting algebra, and if the verifiers of `φ` are possible, then the element for the
negation of `φ` is the pseudo-complement of the element for `φ`.

## Main definitions

* `Truthmaker.Cosmopolitan`: every possible state is part of a world.
* `Truthmaker.Harmony`: every state that does not conflict with some world is possible.
* `Truthmaker.IsEFrame`: symmetry, Cosmopolitanism, Harmony, and Possible Fusion.
* `Truthmaker.neg`: the negation of a proposition.
* `Truthmaker.inexactContent`: the possible states that contain a verifier of a proposition.

## Main results

* `Truthmaker.coe_upperClosure_neg`: the states that contain a verifier of the negation of `φ` are
  those that conflict with every verifier of `φ`.
* `Truthmaker.not_mem_upperClosure_neg`: no possible state contains both a verifier of `φ` and one
  of its negation.
* `Truthmaker.mem_upperClosure_neg_iff`: a world contains a verifier of the negation of `φ` exactly
  when it contains no verifier of `φ`.
* `Truthmaker.neg_union`: if exclusion is cumulative, the negation of a disjunction is the
  conjunction of the negations.
* `Truthmaker.inexactContent_neg`: negation by exclusion is the pseudo-complement of inexact
  contents.

## Implementation notes

The results take the conditions of an E-frame that they use as separate hypotheses, since most need
only Harmony and Possible Fusion. Possible Fusion is Champollion and Bernard's *Rashōmon*. Fine's
exclusive negation, which also admits fusions of several excluders of one verifier, is in
`Studies/Fine2017a.lean`.

Inexact contents are lower sets of the dual order, which are ordered by inclusion, while mathlib
orders upper sets by reverse inclusion. With an impossible verifier the pseudo-complement can be
strictly larger than the content of the negation, since a possible state need not conflict with an
impossible one.

## References

* [L. Champollion and T. Bernard, *Negation and modality in unilateral truthmaker semantics*
  (2024)][champollion-bernard-2024]
* [W. H. Holliday and M. Mandelkern, *The orthologic of epistemic modals*
  (2024)][holliday-mandelkern-2024]: negation from compatibility, classical when compatible
  possibilities have a common refinement
-/

@[expose] public section

open SetFamily
open scoped Bilattice

namespace Truthmaker

variable {E : Type*} [CompleteLattice E] {excl : E → E → Prop}

/-! ### Worlds -/

variable (excl) in
/-- Cosmopolitanism holds when every possible state is part of a world, a maximal possible
state. -/
def Cosmopolitan : Prop :=
  IsCofinal {w : possible excl | IsMax w}

theorem cosmopolitan_iff :
    Cosmopolitan excl ↔ ∀ e ∈ possible excl, ∃ w, e ≤ w ∧ Maximal (· ∈ possible excl) w :=
  ⟨fun h e he ↦ let ⟨w, hw, hle⟩ := h ⟨e, he⟩; ⟨w, hle, w.2, fun v hv hwv ↦ hw (b := ⟨v, hv⟩) hwv⟩,
    fun h e ↦ let ⟨w, hle, hw⟩ := h e e.2; ⟨⟨w, hw.1⟩, fun v hv ↦ hw.2 v.2 hv, hle⟩⟩

variable (excl) in
/-- Harmony holds when every state that does not conflict with some world is possible. -/
def Harmony : Prop :=
  ∀ ⦃w e : E⦄, Maximal (· ∈ possible excl) w → ¬ Conflict excl w e → e ∈ possible excl

variable (excl) in
/-- An exclusion relation is an E-frame when it is symmetric and satisfies Cosmopolitanism,
Harmony, and Rashōmon. -/
@[mk_iff]
structure IsEFrame : Prop where
  /-- A state excludes the states that exclude it. -/
  symm : Std.Symm excl
  /-- Every possible state is part of a world. -/
  cosmopolitan : Cosmopolitan excl
  /-- Every state that does not conflict with some world is possible. -/
  harmony : Harmony excl
  /-- Two possible states that do not conflict have a possible fusion. -/
  possibleFusion : PossibleFusion excl

/-- A state is possible exactly when it does not conflict with some world. -/
theorem mem_possible_iff_exists_world [Std.Symm excl] (hC : Cosmopolitan excl)
    (hH : Harmony excl) {e : E} :
    e ∈ possible excl ↔ ∃ w, ¬ Conflict excl e w ∧ Maximal (· ∈ possible excl) w := by
  refine ⟨fun he ↦ ?_, fun ⟨w, hc, hw⟩ ↦ hH hw fun h ↦ hc h.symm⟩
  obtain ⟨w, hew, hw⟩ := cosmopolitan_iff.1 hC e he
  exact ⟨w, fun hc ↦ hw.prop (hc.mono hew le_rfl), hw⟩

/-- A world conflicts with every state that is not part of it. -/
theorem conflict_of_not_le (hH : Harmony excl) (hR : PossibleFusion excl) {w e : E}
    (hw : Maximal (· ∈ possible excl) w) (he : ¬ e ≤ w) : Conflict excl w e := by
  by_contra hc
  exact he (le_sup_right.trans (hw.le_of_ge (hR hw.prop (hH hw hc) hc) le_sup_left))

theorem mem_possible_of_maximalCompat [Std.Symm excl] {w e : E} (hw : w ∈ possible excl)
    (h : MaximalCompat excl w) (hc : ¬ Conflict excl w e) : e ∈ possible excl :=
  (possible excl).lower (h fun h' ↦ hc h'.symm) hw

theorem conflict_of_not_le_of_maximalCompat [Std.Symm excl] {w e : E}
    (h : MaximalCompat excl w) (he : ¬ e ≤ w) : Conflict excl w e :=
  by_contra fun hc ↦ he (h fun h' ↦ hc h'.symm)

/-- Under Rashōmon, Harmony says that every world is maximal with respect to compatibility. -/
theorem harmony_iff_forall_maximalCompat [Std.Symm excl] (hR : PossibleFusion excl) :
    Harmony excl ↔ ∀ ⦃w : E⦄, Maximal (· ∈ possible excl) w → MaximalCompat excl w :=
  ⟨fun hH _ hw _ hu ↦ by_contra fun hle ↦ hu (conflict_of_not_le hH hR hw hle).symm,
    fun h _ _ hw hc ↦ mem_possible_of_maximalCompat hw.prop (h hw) hc⟩

/-! ### Negation -/

variable (excl) in
/-- A state verifies the negation of `φ` when it is the fusion of the values of a function that
sends each verifier of `φ` to a state that excludes some part of it. -/
def neg (φ : Set E) : Set E :=
  Set.iSups fun f : φ ↦ {e | ∃ g ≤ (f : E), excl e g}

theorem mem_neg {φ : Set E} {e : E} :
    e ∈ neg excl φ ↔ ∃ h : E → E, (∀ f ∈ φ, ∃ g ≤ f, excl (h f) g) ∧ sSup (h '' φ) = e := by
  classical
  refine Set.mem_iSups.trans ⟨fun ⟨h, hh, he⟩ ↦
    ⟨fun f ↦ if hf : f ∈ φ then h ⟨f, hf⟩ else ⊥, fun f hf ↦ ?_, ?_⟩,
    fun ⟨h, hh, he⟩ ↦ ⟨fun f ↦ h f, fun f ↦ hh f f.2, by rw [← he, sSup_image']⟩⟩
  · simpa [hf] using hh ⟨f, hf⟩
  · rw [← he, sSup_image']
    simp

theorem neg_singleton (f : E) : neg excl {f} = {e | ∃ g ≤ f, excl e g} := by
  ext e
  rw [mem_neg]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [Set.image_singleton, sSup_singleton]
    exact hh f rfl
  · intro hg
    exact ⟨fun _ ↦ e, fun f' hf' ↦ Set.mem_singleton_iff.1 hf' ▸ hg, by simp⟩

theorem mem_upperClosure_neg {φ : Set E} {x : E} :
    x ∈ upperClosure (neg excl φ) ↔ ∀ f ∈ φ, Conflict excl x f := by
  simp only [neg, Set.upperClosure_iSups, UpperSet.mem_iSup_iff, Subtype.forall]
  exact forall₂_congr fun _ _ ↦
    ⟨fun ⟨e, ⟨g, hg, hx⟩, he⟩ ↦ ⟨e, he, g, hg, hx⟩, fun ⟨e, he, g, hg, hx⟩ ↦ ⟨e, ⟨g, hg, hx⟩, he⟩⟩

/-- The states that contain a verifier of the negation of `φ` are those that conflict with every
verifier of `φ`. -/
theorem coe_upperClosure_neg (φ : Set E) :
    (upperClosure (neg excl φ) : Set E) = lowerPolar (Conflict excl) φ :=
  Set.ext fun _ ↦ mem_upperClosure_neg

/-- The states that contain a verifier of the double negation of `φ` are those that conflict with
every state that every verifier of `φ` conflicts with. -/
theorem coe_upperClosure_neg_neg [Std.Symm excl] (φ : Set E) :
    (upperClosure (neg excl (neg excl φ)) : Set E) = extentClosure (Conflict excl) φ := by
  rw [coe_upperClosure_neg]
  ext x
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ h fun f hf ↦ ?_⟩
  · obtain ⟨g, hg, hge⟩ := mem_upperClosure.1
      (mem_upperClosure_neg.2 fun f hf ↦ (he hf).symm : e ∈ upperClosure (neg excl φ))
    exact (h hg).mono le_rfl hge
  · exact (mem_upperClosure_neg.1 (subset_upperClosure he) f hf).symm

/-- A triple negation is true at the same states as a single one. -/
theorem upperClosure_neg_neg_neg [Std.Symm excl] (φ : Set E) :
    upperClosure (neg excl (neg excl (neg excl φ))) = upperClosure (neg excl φ) := by
  ext x
  refine ⟨fun h ↦ mem_upperClosure_neg.2 fun f hf ↦ ?_,
    fun h ↦ mem_upperClosure_neg.2 fun e he ↦ ?_⟩
  · have hf' : f ∈ (upperClosure (neg excl (neg excl φ)) : Set E) :=
      (coe_upperClosure_neg_neg (excl := excl) φ).ge
        ((extentClosure (Conflict excl)).le_closure φ hf)
    obtain ⟨e, he, hef⟩ := mem_upperClosure.1 hf'
    exact (mem_upperClosure_neg.1 h e he).mono le_rfl hef
  · obtain ⟨g, hg, hgx⟩ := mem_upperClosure.1 h
    exact ((mem_upperClosure_neg.1 (subset_upperClosure he) g hg).mono le_rfl hgx).symm

/-- No possible state contains both a verifier of `φ` and one of its negation. -/
theorem not_mem_upperClosure_neg {φ : Set E} {s : E} (hs : s ∈ possible excl)
    (hφ : s ∈ upperClosure φ) : s ∉ upperClosure (neg excl φ) := fun hn ↦
  let ⟨f, hf, hfs⟩ := mem_upperClosure.1 hφ
  hs ((mem_upperClosure_neg.1 hn f hf).mono le_rfl hfs)

/-- A world contains a verifier of `φ` or one of its negation. -/
theorem mem_upperClosure_or_neg (hH : Harmony excl) (hR : PossibleFusion excl) {w : E}
    (hw : Maximal (· ∈ possible excl) w) (φ : Set E) :
    w ∈ upperClosure φ ∨ w ∈ upperClosure (neg excl φ) :=
  or_iff_not_imp_left.2 fun hφ ↦ mem_upperClosure_neg.2 fun f hf ↦
    conflict_of_not_le hH hR hw fun hfw ↦ hφ (mem_upperClosure.2 ⟨f, hf, hfw⟩)

/-- Under Harmony and Rashōmon, a world contains a verifier of the negation of `φ` exactly when it
contains no verifier of `φ`. -/
theorem mem_upperClosure_neg_iff (hH : Harmony excl) (hR : PossibleFusion excl) {w : E}
    (hw : Maximal (· ∈ possible excl) w) {φ : Set E} :
    w ∈ upperClosure (neg excl φ) ↔ w ∉ upperClosure φ :=
  ⟨fun hn hφ ↦ not_mem_upperClosure_neg hw.prop hφ hn,
    (mem_upperClosure_or_neg hH hR hw φ).resolve_left⟩

theorem exclusive_mk_neg (φ : Set E) :
    Exclusive (Incompatible (possible excl)) (.mk φ (neg excl φ)) :=
  exclusive_iff.2 fun _ hs hφ ↦ not_mem_upperClosure_neg hs hφ

theorem exhaustive_mk_neg (hC : Cosmopolitan excl) (hH : Harmony excl) (hR : PossibleFusion excl)
    (φ : Set E) : Exhaustive (possible excl) (.mk φ (neg excl φ)) :=
  (exhaustive_iff (cosmopolitan_iff.1 hC)).2 fun _ hw ↦ mem_upperClosure_or_neg hH hR hw φ

theorem neg_union_subset (φ ψ : Set E) : neg excl (φ ∪ ψ) ⊆ neg excl φ ⊻ neg excl ψ := by
  intro _ he
  obtain ⟨h, hh, rfl⟩ := mem_neg.1 he
  exact ⟨_, mem_neg.2 ⟨h, fun f hf ↦ hh f (.inl hf), rfl⟩,
    _, mem_neg.2 ⟨h, fun f hf ↦ hh f (.inr hf), rfl⟩,
    by rw [Set.image_union, sSup_union]⟩

theorem neg_union
    (hCum : ∀ ⦃e e' f f' : E⦄, excl e e' → excl f f' → excl (e ⊔ f) (e' ⊔ f')) (φ ψ : Set E) :
    neg excl (φ ∪ ψ) = neg excl φ ⊻ neg excl ψ := by
  classical
  refine (neg_union_subset φ ψ).antisymm ?_
  rintro _ ⟨_, he₁, _, he₂, rfl⟩
  obtain ⟨h₁, hh₁, rfl⟩ := mem_neg.1 he₁
  obtain ⟨h₂, hh₂, rfl⟩ := mem_neg.1 he₂
  refine mem_neg.2 ⟨fun f ↦ if f ∈ φ then if f ∈ ψ then h₁ f ⊔ h₂ f else h₁ f else h₂ f,
    fun f hf ↦ ?_,
    le_antisymm (sSup_le ?_) (sup_le (sSup_le ?_) (sSup_le ?_))⟩
  · by_cases h1 : f ∈ φ <;> by_cases h2 : f ∈ ψ
    · obtain ⟨g₁, hg₁, hx₁⟩ := hh₁ f h1
      obtain ⟨g₂, hg₂, hx₂⟩ := hh₂ f h2
      simpa [h1, h2] using ⟨g₁ ⊔ g₂, sup_le hg₁ hg₂, hCum hx₁ hx₂⟩
    · simpa [h1, h2] using hh₁ f h1
    · simpa [h1, h2] using hh₂ f h2
    · exact absurd hf (by simp [h1, h2])
  · rintro _ ⟨f, hf, rfl⟩
    by_cases h1 : f ∈ φ <;> by_cases h2 : f ∈ ψ <;> simp only [h1, h2, ↓reduceIte]
    · exact sup_le_sup (le_sSup ⟨f, h1, rfl⟩) (le_sSup ⟨f, h2, rfl⟩)
    · exact le_sup_of_le_left (le_sSup ⟨f, h1, rfl⟩)
    · exact le_sup_of_le_right (le_sSup ⟨f, h2, rfl⟩)
    · exact absurd hf (by simp [h1, h2])
  · rintro _ ⟨f, hf, rfl⟩
    refine le_trans ?_ (le_sSup ⟨f, .inl hf, rfl⟩)
    by_cases h2 : f ∈ ψ <;> simp [hf, h2]
  · rintro _ ⟨f, hf, rfl⟩
    refine le_trans ?_ (le_sSup ⟨f, .inr hf, rfl⟩)
    by_cases h1 : f ∈ φ <;> simp [hf, h1]

/-- The two sides of de Morgan's law `¬(φ ∧ ψ) ⇔ ¬φ ∨ ¬ψ` are true at the same worlds. -/
theorem mem_upperClosure_neg_sups_iff (hH : Harmony excl) (hR : PossibleFusion excl) {w : E}
    (hw : Maximal (· ∈ possible excl) w) (φ ψ : Set E) :
    w ∈ upperClosure (neg excl (φ ⊻ ψ)) ↔ w ∈ upperClosure (neg excl φ ∪ neg excl ψ) := by
  rw [upperClosure_union, UpperSet.mem_inf_iff, mem_upperClosure_neg_iff hH hR hw,
    mem_upperClosure_neg_iff hH hR hw, mem_upperClosure_neg_iff hH hR hw, upperClosure_sups,
    UpperSet.mem_sup_iff, not_and_or]

theorem neg_sups_neg_subset
    (hCum : ∀ ⦃e e' f f' : E⦄, excl e e' → excl f f' → excl (e ⊔ f) (e' ⊔ f')) (p q : E) :
    neg excl {p} ⊻ neg excl {q} ⊆ neg excl ({p} ⊻ {q}) := by
  rw [Set.singleton_sups_singleton, neg_singleton, neg_singleton, neg_singleton]
  rintro _ ⟨e, ⟨g, hgp, he⟩, f, ⟨g', hgq, hf⟩, rfl⟩
  exact ⟨g ⊔ g', sup_le_sup hgp hgq, hCum he hf⟩

/-! ### Negation as a pseudo-complement -/

variable (excl) in
/-- The inexact content of `φ`: the possible states that contain a verifier of `φ`, as a lower set
of the dual order. -/
def inexactContent (φ : Set E) : LowerSet (possible excl)ᵒᵈ :=
  ⟨{e | ((OrderDual.ofDual e : possible excl) : E) ∈ upperClosure φ},
    fun _ _ h he ↦ (upperClosure φ).upper h he⟩

theorem mem_inexactContent {φ : Set E} {e : possible excl} :
    OrderDual.toDual e ∈ inexactContent excl φ ↔ (e : E) ∈ upperClosure φ := Iff.rfl

theorem inexactContent_union (φ ψ : Set E) :
    inexactContent excl (φ ∪ ψ) = inexactContent excl φ ⊔ inexactContent excl ψ :=
  LowerSet.ext <| Set.ext fun e ↦ by
    change ((OrderDual.ofDual e : possible excl) : E) ∈ upperClosure (φ ∪ ψ) ↔ _
    rw [upperClosure_union, UpperSet.mem_inf_iff]
    rfl

theorem inexactContent_sups (φ ψ : Set E) :
    inexactContent excl (φ ⊻ ψ) = inexactContent excl φ ⊓ inexactContent excl ψ :=
  LowerSet.ext <| Set.ext fun e ↦ by
    change ((OrderDual.ofDual e : possible excl) : E) ∈ upperClosure (φ ⊻ ψ) ↔ _
    rw [upperClosure_sups, UpperSet.mem_sup_iff]
    rfl

theorem inexactContent_neg_le (φ : Set E) :
    inexactContent excl (neg excl φ) ≤ (inexactContent excl φ)ᶜ :=
  fun _ he ↦ LowerSet.mem_compl_iff_forall.2 fun t het ht ↦
    not_mem_upperClosure_neg (OrderDual.ofDual t).2 ht ((upperClosure _).upper het he)

/-- Under Possible Fusion, the inexact content of the negation of a proposition with only possible
verifiers is the pseudo-complement of its inexact content. -/
theorem inexactContent_neg (hR : PossibleFusion excl) {φ : Set E} (hφ : φ ⊆ possible excl) :
    inexactContent excl (neg excl φ) = (inexactContent excl φ)ᶜ :=
  (inexactContent_neg_le φ).antisymm fun e he ↦ mem_upperClosure_neg.2 fun f hf ↦ by_contra fun hc ↦
    LowerSet.mem_compl_iff_forall.1 he
      (OrderDual.toDual ⟨_, hR (OrderDual.ofDual e).2 (hφ hf) hc⟩) le_sup_left
      ⟨f, hf, le_sup_right⟩

end Truthmaker
