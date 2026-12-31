module

public import Linglib.Core.Order.Chain
public import Linglib.Semantics.Degree.Comparative
public import Linglib.Semantics.Degree.Quantifier
public import Linglib.Semantics.Polarity.Strawson
import Mathlib.Order.Interval.Set.Monotone

/-!
# Superlatives

The superlative morpheme *-est* takes a comparison class `C` and for each `x` the set `P x` of
degrees to which a gradable predicate holds of `x`. It holds of `x` if the predicate holds of `x`
to some degree to which it holds of no other member of `C`. When a measure `μ` gives the sets of
degrees `Set.Iic (μ x)`, this says that `x` measures above every other member of `C`. The sets of
degrees need not come from a measure of the individuals compared. In *John climbed the highest
mountain* they can be the sets of degrees `d` such that `y` climbed a mountain `d` high.

Sets of degrees are *nested* if of any two one includes the other, as lower sets on a linear scale
do.

The noun of a superlative description, such as *girl* in *the tallest girl*, may restrict the sets
of degrees, which makes being a girl part of what is said. It may instead restrict the comparison
class, and then `x` is presupposed to be in the class and *-est* is a trivalent operator on classes.

## Main definitions

* `Superlative`: the superlative of a family of sets of degrees over a comparison class.
* `trivalentSuperlative`: the superlative that presupposes membership in the class.

## Main results

* `superlative_iff_ssubset`: the superlative over nested sets of degrees as proper inclusion.
* `superlative_union`: over nested sets of degrees the superlative is anti-additive in the class.
* `strawsonAntitone_trivalentSuperlative`: the presuppositional superlative is Strawson downward
  entailing.
* `strawsonMonotone_trivalentSuperlative_iff`: when it is Strawson upward entailing.

## Implementation notes

Nestedness is the hypothesis that the sets of degrees form a chain under inclusion. It needs no
order on the degrees, and on a linear scale it follows from downward closure. It is equivalent to
the same condition on the sets of things that have the property to each degree.

## References

* [heim-1999]
* [sharvit-stateva-2002]
* [von-fintel-1999]
-/

@[expose] public section

open Set Quantifier Quantifier.Det

variable {α β D W : Type*}

/-! ### The superlative -/

section Superlative
variable {P : α → Set D} {C C' N : Set α} {x y : α}

/-- The **superlative** of the sets of degrees `P` over the comparison class `C` holds of `x` if `x`
has the property to some degree to which no other member of `C` has it ([heim-1999]'s (10)). -/
def Superlative (P : α → Set D) (C : Set α) (x : α) : Prop :=
  ∃ d ∈ P x, ∀ y ∈ C, y ≠ x → d ∉ P y

/-- The superlative holds of `x` iff the degrees of `x` are not covered by the degrees to which
something else in the class has the property. -/
theorem superlative_iff_not_subset :
    Superlative P C x ↔ ¬ P x ⊆ scopeDegrees (Det.some (C \ {x})) P := by
  simp [Superlative, scopeDegrees_some, not_subset]

/-- The superlative holds of a member of the class iff at some degree it is the only member to have
the property ([sharvit-stateva-2002]'s (11)). -/
theorem superlative_iff_exists_eq_singleton (hx : x ∈ C) :
    Superlative P C x ↔ ∃ d, {y ∈ C | d ∈ P y} = {x} := by
  simp only [eq_singleton_iff_unique_mem, mem_ofPred_eq, hx, true_and, and_imp]
  exact exists_congr fun d ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ not_imp_comm.trans (by rw [not_not])

theorem superlative_anti (P : α → Set D) (x : α) : Antitone (Superlative P · x) :=
  fun _ _ hC ⟨d, hd, h⟩ ↦ ⟨d, hd, fun y hy ↦ h y (hC hy)⟩

@[simp] theorem superlative_singleton : Superlative P {x} x ↔ (P x).Nonempty := by
  simp [Superlative, Set.Nonempty]

theorem superlative_image {f : β → α} {C : Set β} {x : β} (hf : ∀ y ∈ C, f y = f x → y = x) :
    Superlative P (f '' C) (f x) ↔ Superlative (P ∘ f) C x :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_mem_image.trans <|
    forall₂_congr fun y hy ↦ imp_congr_left (not_congr ⟨hf y hy, congrArg f⟩)

/-- A noun that restricts the sets of degrees restricts the comparison class and is asserted of `x`.
-/
theorem superlative_restrict :
    Superlative (fun y ↦ {d ∈ P y | y ∈ N}) C x ↔ x ∈ N ∧ Superlative P (C ∩ N) x := by
  simp only [Superlative, mem_ofPred_eq, mem_inter_iff]
  grind

section Nested
variable (hP : IsChain (· ⊆ ·) (range P))
include hP

/-- Over nested sets of degrees, the superlative holds of `x` iff the degrees to which something
else in the class has the property are properly included in those of `x`. -/
theorem superlative_iff_ssubset :
    Superlative P C x ↔ scopeDegrees (Det.some (C \ {x})) P ⊂ P x := by
  rw [isChain_range_iff] at hP
  rw [superlative_iff_not_subset, ssubset_iff_subset_not_subset, iff_and_self, scopeDegrees_some]
  exact fun h ↦ iUnion₂_subset fun y hy ↦
    (hP y x).resolve_right fun hxy ↦ h (hxy.trans (subset_biUnion_of_mem hy))

/-- Over nested sets of degrees, the superlative is anti-additive in the comparison class. -/
theorem superlative_union :
    Superlative P (C ∪ C') x ↔ Superlative P C x ∧ Superlative P C' x := by
  rw [isChain_range_iff] at hP
  refine ⟨fun h ↦ ⟨superlative_anti P x subset_union_left h,
    superlative_anti P x subset_union_right h⟩, fun ⟨⟨d, hd, h⟩, ⟨e, he, h'⟩⟩ ↦ ?_⟩
  by_contra hn
  simp only [Superlative, not_exists, not_and, not_forall, not_not] at hn
  obtain ⟨y, hy, hyx, hdy⟩ := hn d hd
  obtain ⟨z, hz, hzx, hez⟩ := hn e he
  have hyC := hy.resolve_left fun hy ↦ h y hy hyx hdy
  have hzC := hz.resolve_right fun hz ↦ h' z hz hzx hez
  exact (hP y z).elim (fun hyz ↦ h z hzC hzx (hyz hdy)) fun hzy ↦ h' y hyC hyx (hzy hez)

/-- Over nested sets of degrees, a class has at most one superlative member. -/
theorem Superlative.unique (hxC : x ∈ C) (hyC : y ∈ C) (hx : Superlative P C x)
    (hy : Superlative P C y) : x = y := by
  rw [isChain_range_iff] at hP
  by_contra hne
  obtain ⟨d, hd, h⟩ := hx
  obtain ⟨e, he, h'⟩ := hy
  exact (hP x y).elim (fun hxy ↦ h y hyC (Ne.symm hne) (hxy hd)) fun hyx ↦ h' x hxC hne (hyx he)

end Nested

/-- Over arbitrary sets of degrees the superlative is not anti-additive, since one degree may set
`x` apart from `y` and another set it apart from `z`. -/
theorem not_forall_superlative_union :
    ¬ ∀ (P : Fin 3 → Set (Fin 3)) (C C' : Set (Fin 3)) (x : Fin 3),
      Superlative P C x ∧ Superlative P C' x → Superlative P (C ∪ C') x := fun h ↦ by
  simpa [Superlative] using h (fun y ↦ {y}ᶜ) {1} {2} 0 (by simp [Superlative])

end Superlative

section Measure
variable [LinearOrder D] {P : α → Set D} {μ : α → D} {C : Set α} {x : α}

/-- The superlative of a measure holds of `x` iff `x` measures above everything else in the class.
-/
@[simp] theorem superlative_Iic :
    Superlative (Iic ∘ μ) C x ↔ ∀ y ∈ C, y ≠ x → μ y < μ x :=
  ⟨fun ⟨_, hd, h⟩ y hy hne ↦ (not_le.1 (h y hy hne)).trans_le hd,
    fun h ↦ ⟨μ x, le_rfl, fun y hy hne ↦ (h y hy hne).not_ge⟩⟩

/-- The superlative of the polar opposite, *least*, holds of `x` iff `x` measures below everything
else in the class. -/
@[simp] theorem superlative_Ici {μ : α → D} :
    Superlative (Ici ∘ μ) C x ↔ ∀ y ∈ C, y ≠ x → μ x < μ y :=
  superlative_Iic (D := Dᵒᵈ) (μ := OrderDual.toDual ∘ μ)

theorem superlative_iff_of_isGreatest (hP : ∀ y, IsLowerSet (P y))
    (h : ∀ y, IsGreatest (P y) (μ y)) :
    Superlative P C x ↔ ∀ y ∈ C, y ≠ x → μ y < μ x := by
  have : P = Iic ∘ μ := funext fun y ↦ Subset.antisymm (h y).2 ((hP y).Iic_subset (h y).1)
  rw [this, superlative_Iic]

end Measure

/-! ### The presuppositional superlative -/

section Presupposition
open Presupposition Trivalent Classical

/-- The **presuppositional superlative**, *x is the P-est C*, presupposes that `x` is in the
comparison class and asserts that the superlative holds of it ([von-fintel-1999]'s (79)). -/
noncomputable def trivalentSuperlative (P : W → α → Set D) (C : W → Set α) (x : α) :
    W → Trivalent :=
  condEvent (fun w ↦ x ∈ C w) fun w ↦ Superlative (P w) (C w) x

variable {P : W → α → Set D} {C : W → Set α} {x : α} {w : W}

@[simp] theorem trivalentSuperlative_eq_undefined_iff :
    trivalentSuperlative P C x w = .undefined ↔ x ∉ C w := by
  simp [trivalentSuperlative]

@[simp] theorem trivalentSuperlative_eq_true_iff :
    trivalentSuperlative P C x w = .true ↔ x ∈ C w ∧ Superlative (P w) (C w) x := by
  simp [trivalentSuperlative]

variable (P x)

/-- The superlative is Strawson downward entailing in its comparison class. -/
theorem strawsonAntitone_trivalentSuperlative : StrawsonAntitone (trivalentSuperlative P · x) :=
  .condEvent fun _ _ h w ↦ superlative_anti (P w) x (h w)

/-- Over nested sets of degrees, the superlative is Strawson anti-additive in its comparison class.
-/
theorem strawsonAntiAdditive_trivalentSuperlative (hP : ∀ w, IsChain (· ⊆ ·) (range (P w))) :
    StrawsonAntiAdditive (trivalentSuperlative P · x) :=
  .condEvent fun _ _ ↦ funext fun w ↦ propext (superlative_union (hP w))

variable {P x}

/-- The superlative is not classically downward entailing in its comparison class. *Emma is the
tallest girl in her class* does not entail its restriction to girls who have learned the alphabet
([von-fintel-1999]'s (76)). -/
theorem not_antitone_posExt_trivalentSuperlative (hx : (P w x).Nonempty) :
    ¬ Antitone fun C : W → Set α ↦ posExt (trivalentSuperlative P C x) :=
  not_antitone_posExt (p := ⊥) (q := fun _ ↦ {x}) (w := w) bot_le (by simpa using hx) (by simp)

/-- The superlative is Strawson upward entailing in its comparison class iff, wherever `x` has the
property to some degree, it is superlative among all individuals. -/
theorem strawsonMonotone_trivalentSuperlative_iff :
    StrawsonMonotone (trivalentSuperlative P · x) ↔
      ∀ w, (P w x).Nonempty → Superlative (P w) univ x := by
  refine ⟨fun h w hx ↦ ?_, fun h ↦
    strawsonMonotone_iff_strawsonEntails.2 fun C C' hC w hw hw' ↦ ?_⟩
  · have := strawsonMonotone_iff_strawsonEntails.1 h (p := fun _ ↦ {x}) (q := ⊤) le_top w
      (by simpa using hx) (by simp)
    simpa using this
  · obtain ⟨hxC, d, hd, -⟩ := trivalentSuperlative_eq_true_iff.1 hw
    exact trivalentSuperlative_eq_true_iff.2
      ⟨hC w hxC, superlative_anti _ _ (subset_univ _) (h w ⟨d, hd⟩)⟩

end Presupposition

/-! ### Strength of negation -/

namespace Degree

open Negation Presupposition

/-- A measure, the individual described, and the worlds at which a comparison class is given. -/
structure MeasuredInWorlds extends Measured where
  /-- The worlds. -/
  W : Type

/-- A superlative, as a function of its comparison class. -/
noncomputable abbrev superlative (p : MeasuredInWorlds) : (p.W → Set p.E) → p.W → Trivalent :=
  fun C ↦ trivalentSuperlative (fun _ ↦ Set.Iic ∘ p.μ) C p.x

theorem not_strawsonMonotone_superlative : ¬ ∀ p, StrawsonMonotone (superlative p) := fun h ↦ by
  simpa using strawsonMonotone_trivalentSuperlative_iff.1 (h ⟨⟨Bool, ℕ, fun _ ↦ 0, true⟩, Unit⟩) ()

/-- A superlative is anti-additive in its comparison class if its presupposition is granted. -/
theorem strawsonAntiAdditive_superlative : ∀ p, StrawsonAntiAdditive (superlative p) :=
  fun p ↦ strawsonAntiAdditive_trivalentSuperlative _ p.x fun _ ↦
    .mono (Set.range_comp_subset_range p.μ Set.Iic) monotone_Iic.isChain_range

theorem strawsonAntitone_superlative : ∀ p, StrawsonAntitone (superlative p) :=
  fun p ↦ strawsonAntitone_trivalentSuperlative _ p.x

/-- A superlative is not monotone decreasing if its presupposition is counted. -/
theorem not_hasStrength_superlative :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (superlative p x)) .monotoneDecreasing := fun h ↦
  not_antitone_posExt_trivalentSuperlative (w := ()) ⟨(0 : ℕ), le_refl (0 : ℕ)⟩
    (h ⟨⟨Unit, ℕ, fun _ ↦ 0, ()⟩, Unit⟩)

end Degree
