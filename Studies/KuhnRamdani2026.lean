module

public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Linglib.Data.ForceFlavor.Akan
public import Linglib.Data.ForceFlavor.Basque
public import Linglib.Data.ForceFlavor.Cantonese
public import Linglib.Data.ForceFlavor.Dutch
public import Linglib.Data.ForceFlavor.Farsi
public import Linglib.Data.ForceFlavor.Greek
public import Linglib.Data.ForceFlavor.Hausa
public import Linglib.Data.ForceFlavor.Hebrew
public import Linglib.Data.ForceFlavor.Hindi
public import Linglib.Data.ForceFlavor.Hungarian
public import Linglib.Data.ForceFlavor.Igbo
public import Linglib.Data.ForceFlavor.Japanese
public import Linglib.Data.ForceFlavor.Khmer
public import Linglib.Data.ForceFlavor.Kiitharaka
public import Linglib.Data.ForceFlavor.Korean
public import Linglib.Data.ForceFlavor.Mandarin
public import Linglib.Data.ForceFlavor.Mapudungun
public import Linglib.Data.ForceFlavor.Russian
public import Linglib.Data.ForceFlavor.Spanish
public import Linglib.Data.ForceFlavor.Tagalog
public import Linglib.Data.ForceFlavor.Telugu
public import Linglib.Data.ForceFlavor.Thai
public import Linglib.Data.ForceFlavor.Turkish
public import Linglib.Data.ForceFlavor.Vietnamese
public import Linglib.Semantics.Modality.Claim
public import Linglib.Semantics.Modality.ConversationalBackground.Necessity
public import Linglib.Semantics.Modality.Dataset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Part
public import Mathlib.Order.Concept

/-!
# Kuhn and Ramdani (2026): the natural classes of modal flavors

Kuhn and Ramdani ask which sets of modal flavors modal items express together, and what the
answer says about the structure of the space of flavors. They count the flavor profiles of the
items of Uegaki and colleagues' dataset and compare three kinds of structure by the natural
classes each makes available: linear orders, semantic maps and features. We compute the counts
from the dataset and prove the comparison.

On a semantic map a natural class is a connected set, so a class of three flavors comes with a
class of two. The frequent profile of the three root flavors, deontic, teleological and
circumstantial, then brings a pair with circumstantial modality, and those pairs are rare. In a
feature system a natural class is the set of all flavors with some feature values, which brings
no such pair but is closed under intersection. The model with deontic and teleological modality
and the three root flavors as its classes, beside single flavors and the set of all four, fits the
counts better than any other, so every semantic map fits worse. Two features yield its classes but
for deontic and teleological modality alone, which no value tells apart.

With bouletic modality closure under intersection tells against the model the paper finds to fit
best. It has the class of the root flavors but bouletic modality and that of the root flavors but
deontic modality, and lacks their intersection, so no feature system on the five flavors has
exactly its classes. The paper's own space of three features has the intersection, and fits worse.

## Main definitions

* `observed`, `expected`: the observed count of a flavor profile, and the count expected if
  flavors were expressed independently.
* `fit`, `modelFit`: the cosine similarity of the observed counts with those a model expects.
* `mapClasses`: the natural classes of a semantic map.
* `Region.HasValue`: the semantic space of the five flavors, with `denote`, the meaning of a modal
  that presupposes feature values of its modal base and ordering source.

## Main results

* `modelFit_lt_bestFour`: the best model of the four flavors without bouletic modality is better
  than every other model with the trivial classes.
* `modelFit_mapClasses_lt`: every semantic map fits worse than it.
* `not_exists_isExtent_iff_mem_bestFive`: no feature system has exactly the natural classes of the
  best model of the five flavors.
* `fit_lt_fit_insert`: a class whose ratio of observed to expected count is at least half that of
  the model improves the model.

## Implementation notes

A combination the dataset leaves undetermined is counted as one the item does not express, the
paper's assumption. The counts are those of release 1.1.0 of the dataset, which leaves Hebrew
*tzarikh* 'need' undetermined for epistemic necessity; the paper's counts are those with *tzarikh*
epistemic, 2 items for epistemic with teleological modality and 8 for teleological modality alone.

The paper finds its best models by adding one class at a time. Here the model without bouletic
modality is compared with all 1,024 sets of classes that include the trivial ones. The model with
bouletic modality is taken from the paper and compared with the semantic space alone.

The nine classes of the semantic space are those of the paper's figure. Deontic, teleological and
circumstantial modality alone are not among them, and are classes only by the assumption that
single flavors are.

## References

* [kuhn-ramdani-2026]
* [uegaki-etal-2025]
* [haspelmath-2003]
-/

@[expose] public section

namespace KuhnRamdani2026

open Order SimpleGraph Data.ForceFlavor

instance {α β : Type*} [Fintype α] [Fintype β] (r : α → β → Prop) [∀ a b, Decidable (r a b)]
    (s : Set α) [DecidablePred (· ∈ s)] : Decidable (IsExtent r s) :=
  decidable_of_iff (∀ a, (∀ b, (∀ a' ∈ s, r a' b) → r a b) → a ∈ s) <|
    (isExtent_iff.trans ⟨Eq.subset, fun h ↦ h.antisymm (subset_lowerPolar_upperPolar r s)⟩).symm

/-! ### Flavor profiles -/

/-- The expressions of the 24 languages of the dataset. -/
def expressions : List Expression :=
  Akan.expressions ++ Basque.expressions ++ Cantonese.expressions ++ Dutch.expressions ++
    Farsi.expressions ++ Greek.expressions ++ Hausa.expressions ++ Hebrew.expressions ++
    Hindi.expressions ++ Hungarian.expressions ++ Igbo.expressions ++ Japanese.expressions ++
    Khmer.expressions ++ Kiitharaka.expressions ++ Korean.expressions ++ Mandarin.expressions
    ++ Mapudungun.expressions ++ Russian.expressions ++ Spanish.expressions ++
    Tagalog.expressions ++ Telugu.expressions ++ Thai.expressions ++ Turkish.expressions ++
    Vietnamese.expressions

/-- The modal items of the dataset, with what they express in positive contexts. -/
def items : List ModalItem := expressions.map .ofExpression

/-- The four flavors of the main analyses, which leave out bouletic modality. -/
def four : Finset ModalFlavor := {.epistemic, .deontic, .teleological, .circumstantial}

/-- The flavor profiles over a set of flavors: its nonempty subsets. -/
def profiles (A : Finset ModalFlavor) : Finset (Finset ModalFlavor) := A.powerset.erase ∅

/-- The number of items whose flavors among `A` are exactly those of `s`. -/
def observed (A s : Finset ModalFlavor) : ℕ := items.countP fun m ↦ m.flavors ∩ A = s

/-- The number of items that express a flavor of `A`. -/
def total (A : Finset ModalFlavor) : ℕ := items.countP fun m ↦ m.flavors ∩ A ≠ ∅

/-- The number of items that express a flavor. -/
def marginal (f : ModalFlavor) : ℕ := items.countP fun m ↦ f ∈ m.flavors

/-- The profiles of the items of the dataset without bouletic modality, a flavor counted for an
item when some force with it is marked as accepted. -/
theorem observed_four :
    ∀ p ∈ [({.epistemic}, 58), ({.deontic}, 21), ({.teleological}, 9), ({.circumstantial}, 16),
      ({.epistemic, .deontic}, 3), ({.epistemic, .teleological}, 1),
      ({.epistemic, .circumstantial}, 7), ({.deontic, .teleological}, 27),
      ({.deontic, .circumstantial}, 4), ({.teleological, .circumstantial}, 7),
      ({.epistemic, .deontic, .teleological}, 5), ({.epistemic, .deontic, .circumstantial}, 2),
      ({.epistemic, .teleological, .circumstantial}, 2),
      ({.deontic, .teleological, .circumstantial}, 17), (four, 38)],
      observed four p.1 = p.2 := by
  decide +kernel

theorem total_four : total four = 217 := by decide +kernel

theorem total_univ : total Finset.univ = 227 := by decide +kernel

/-! ### Natural classes from features

A feature system is a relation between flavors and feature values, and a natural class is the
set of all flavors that have some set of values, an extent of the relation. -/

/-- The values of the two features of the analysis without bouletic modality: the modal base is
epistemic or circumstantial, and the ordering source has a certain property or lacks it. -/
inductive Value where
  | epistemicBase
  | circumstantialBase
  | order (has : Bool)
  deriving DecidableEq, Fintype

/-- The values of the four flavors. Bouletic modality is left out, and has none. -/
def HasValue : ModalFlavor → Value → Prop
  | .epistemic, .epistemicBase => True
  | .deontic, .circumstantialBase | .deontic, .order true => True
  | .teleological, .circumstantialBase | .teleological, .order true => True
  | .circumstantial, .circumstantialBase | .circumstantial, .order false => True
  | _, _ => False

instance (f : ModalFlavor) (v : Value) : Decidable (HasValue f v) := by
  cases f <;> rcases v with _ | _ | _ | _ <;> unfold HasValue <;> infer_instance

/-- The natural classes of one or of all flavors, which the paper assumes of every model. -/
def trivialClasses (A : Finset ModalFlavor) : Finset (Finset ModalFlavor) :=
  insert A (A.image fun f ↦ {f})

/-- The best model without bouletic modality: beside the trivial classes, deontic with
teleological modality and the three root flavors. -/
def bestFour : Finset (Finset ModalFlavor) :=
  trivialClasses four ∪ {{.deontic, .teleological}, {.deontic, .teleological, .circumstantial}}

/-- The two features make natural classes of the classes of the best model, deontic and
teleological modality alone apart: no value tells those two flavors from each other. -/
theorem isExtent_hasValue_iff : ∀ s ∈ profiles four,
    (∃ e : Finset ModalFlavor, IsExtent HasValue (e : Set ModalFlavor) ∧ e ∩ four = s) ↔
      s ∈ bestFour \ {{.deontic}, {.teleological}} := by
  decide +kernel

/-- If the root flavors without bouletic modality and those without deontic modality are natural
classes of a feature system, so are teleological and circumstantial modality together. -/
theorem isExtent_teleological_circumstantial {V : Type*} {R : ModalFlavor → V → Prop}
    (h : IsExtent R {.deontic, .teleological, .circumstantial})
    (h' : IsExtent R {.teleological, .circumstantial, .bouletic}) :
    IsExtent R {.teleological, .circumstantial} := by
  convert h.inter h' using 1
  ext f
  cases f <;> simp

/-! ### Features of modal domains -/

/-- The regions of the semantic space of the five flavors. Teleological modality has an external
or an internal ordering source. -/
inductive Region where
  | epistemic
  | deontic
  | teleologicalExternal
  | teleologicalInternal
  | circumstantial
  | bouletic
  deriving DecidableEq, Fintype

/-- The flavor of a region. -/
def Region.flavor : Region → ModalFlavor
  | .epistemic => .epistemic
  | .deontic => .deontic
  | .teleologicalExternal | .teleologicalInternal => .teleological
  | .circumstantial => .circumstantial
  | .bouletic => .bouletic

/-- The values of the three features of the space: the modal base, the ordering source of a
circumstantial base, and whether the modality is bouletic. -/
inductive RegionValue where
  | epistemicBase
  | circumstantialBase
  | externalOrder
  | internalOrder
  | bouletic (is : Bool)
  deriving DecidableEq, Fintype

/-- The values of a region. -/
def Region.HasValue (r : Region) : RegionValue → Prop
  | .epistemicBase => r = .epistemic
  | .circumstantialBase => r ≠ .epistemic
  | .externalOrder => r = .deontic ∨ r = .teleologicalExternal
  | .internalOrder => r = .teleologicalInternal ∨ r = .circumstantial ∨ r = .bouletic
  | .bouletic is => is = true ↔ r = .bouletic

instance (r : Region) (v : RegionValue) : Decidable (r.HasValue v) := by
  cases v <;> unfold Region.HasValue <;> infer_instance

/-- The flavor profiles the space makes available: the flavors of the regions of a natural
class. -/
def IsRegionClass (s : Finset ModalFlavor) : Prop :=
  ∃ e : Finset Region, IsExtent Region.HasValue (e : Set Region) ∧ e.image Region.flavor = s

instance (s : Finset ModalFlavor) : Decidable (IsRegionClass s) :=
  inferInstanceAs (Decidable (∃ _ : Finset Region, _ ∧ _))

/-- The space has nine natural classes. -/
theorem isRegionClass_iff : ∀ s ∈ profiles Finset.univ, IsRegionClass s ↔
    s ∈ ({Finset.univ, {.epistemic}, Finset.univ.erase .epistemic,
      {.deontic, .teleological}, {.teleological, .circumstantial, .bouletic}, four,
      {.deontic, .teleological, .circumstantial}, {.teleological, .circumstantial},
      {.bouletic}} : Finset (Finset ModalFlavor)) := by
  decide +kernel

section Presupposition

variable {W : Type*} (region : (ConversationalBackground W W × ConversationalBackground W W) → Region)

/-- A modal specified for the feature values `S` presupposes that the modal base and the ordering
source a context supplies have those values, and then makes the claim of its force. -/
def denote (S : Set RegionValue) (q : QuantificationalForce)
    (c : ConversationalBackground W W × ConversationalBackground W W) (p : Set W) : Part (Set W) :=
  ⟨region c ∈ lowerPolar Region.HasValue S, fun _ ↦ q.claim (c.1.necessity c.2) p⟩

variable {region}

/-- The regions in which a modal has a meaning are the natural class of its specification. -/
theorem region_image_dom_denote (hr : Function.Surjective region) (S : Set RegionValue)
    (q : QuantificationalForce) (p : Set W) :
    region '' {c | (denote region S q c p).Dom} = lowerPolar Region.HasValue S :=
  Set.image_preimage_eq _ hr

end Presupposition

/-! ### Natural classes from semantic maps -/

/-- In a semantic map, every flavor of a profile with more than one makes a connected pair with
another flavor of the profile. -/
theorem exists_connected_pair {α : Type*} {G : SimpleGraph α} {s : Set α}
    (hs : (G.induce s).Connected) (hs' : s.Nontrivial) {a : α} (ha : a ∈ s) :
    ∃ b ∈ s, b ≠ a ∧ (G.induce {a, b}).Connected := by
  obtain ⟨b, hb, hab⟩ := exists_adj_mem_of_induce_preconnected hs.preconnected hs' ha
  exact ⟨b, hb, hab.ne', induce_pair_connected_of_adj hab⟩

/-- Each pair of the four flavors is the profile of some item, so a semantic map on which the
profile of every item is connected links every two flavors. -/
theorem adj_of_forall_connected {G : SimpleGraph ModalFlavor}
    (h : ∀ m ∈ items, (m.flavors ∩ four).Nonempty → (G.induce ↑(m.flavors ∩ four)).Connected)
    {a b : ModalFlavor} (ha : a ∈ four) (hb : b ∈ four) (hab : a ≠ b) : G.Adj a b := by
  have key : ∀ a ∈ four, ∀ b ∈ four, a ≠ b → ∃ m ∈ items, m.flavors ∩ four = {a, b} := by
    decide +kernel
  obtain ⟨m, hm, hp⟩ := key a ha b hb hab
  have := h m hm (hp ▸ Finset.insert_nonempty _ _)
  rw [hp, Finset.coe_pair] at this
  exact (induce_pair_connected_iff hab).1 this

open Classical in
/-- The natural classes of a semantic map: the profiles that are connected on it. -/
noncomputable def mapClasses (G : SimpleGraph ModalFlavor) (A : Finset ModalFlavor) :
    Finset (Finset ModalFlavor) :=
  (profiles A).filter fun s ↦ (G.induce (s : Set ModalFlavor)).Connected

@[simp] theorem mem_mapClasses {G : SimpleGraph ModalFlavor} {A s : Finset ModalFlavor} :
    s ∈ mapClasses G A ↔ s ∈ profiles A ∧ (G.induce (s : Set ModalFlavor)).Connected := by
  simp [mapClasses]

theorem trivialClasses_subset_mapClasses {G : SimpleGraph ModalFlavor} {A : Finset ModalFlavor}
    (hA : (G.induce (A : Set ModalFlavor)).Connected) :
    trivialClasses A ⊆ mapClasses G A := by
  have hne : A ≠ ∅ := by rintro rfl; simpa using hA.nonempty
  simp only [trivialClasses, mapClasses, profiles, Finset.insert_subset_iff, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_powerset, Finset.subset_iff (s₁ := A.image _), Finset.mem_image]
  refine ⟨⟨⟨hne, subset_rfl⟩, hA⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨⟨Finset.singleton_ne_empty f, by simpa using hf⟩, ?_⟩
  rw [Finset.coe_singleton]
  exact { preconnected := .of_subsingleton, nonempty := ⟨⟨f, rfl⟩⟩ }

/-- No semantic map has the natural classes of the best model. -/
theorem mapClasses_ne_bestFour (G : SimpleGraph ModalFlavor) : mapClasses G four ≠ bestFour := by
  intro h
  have hr : ({.deontic, .teleological, .circumstantial} : Finset ModalFlavor) ∈
      mapClasses G four := h ▸ by decide
  obtain ⟨b, hb, hne, hc⟩ := exists_connected_pair (a := .circumstantial)
    (mem_mapClasses.1 hr).2 ⟨.deontic, by simp, .teleological, by simp, by decide⟩ (by simp)
  have hm : ({.circumstantial, b} : Finset ModalFlavor) ∈ mapClasses G four := by
    rw [mem_mapClasses, Finset.coe_pair]
    refine ⟨?_, hc⟩
    cases b <;> first | decide | simp at hb
  rw [h] at hm
  cases b <;> first | exact hne rfl | exact absurd hm (by decide)

/-! ### Model fit -/

section Fit

variable {ι : Type*} {O E : ι → ℚ} {P M N : Finset ι}

/-- The fit of a model with the natural classes `M` to the counts `O` of the profiles `P`: the
cosine similarity between `O` and the counts the model expects, those of `E` on the profiles in
`M` and zero on the others. -/
noncomputable def fit (O E : ι → ℚ) (P M : Finset ι) : ℝ :=
  (∑ s ∈ M, O s * E s : ℚ) / (√(∑ s ∈ P, O s ^ 2 : ℚ) * √(∑ s ∈ M, E s ^ 2 : ℚ))

theorem fit_lt_fit_iff (hO : 0 < ∑ s ∈ P, O s ^ 2) (hM : 0 < ∑ s ∈ M, E s ^ 2)
    (hN : 0 < ∑ s ∈ N, E s ^ 2) (hM' : 0 ≤ ∑ s ∈ M, O s * E s) (hN' : 0 ≤ ∑ s ∈ N, O s * E s) :
    fit O E P M < fit O E P N ↔ (∑ s ∈ M, O s * E s) ^ 2 * ∑ s ∈ N, E s ^ 2 <
      (∑ s ∈ N, O s * E s) ^ 2 * ∑ s ∈ M, E s ^ 2 := by
  unfold fit
  generalize ∑ s ∈ P, O s ^ 2 = o at *
  generalize ∑ s ∈ M, E s ^ 2 = b at *
  generalize ∑ s ∈ N, E s ^ 2 = b' at *
  generalize ∑ s ∈ M, O s * E s = a at *
  generalize ∑ s ∈ N, O s * E s = a' at *
  have ho : (0 : ℝ) < √(o : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hO)
  have hb : (0 : ℝ) < b := by exact_mod_cast hM
  have hb' : (0 : ℝ) < b' := by exact_mod_cast hN
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast hM'
  have ha' : (0 : ℝ) ≤ a' := by exact_mod_cast hN'
  rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_left_comm, mul_left_comm (a' : ℝ),
    mul_lt_mul_iff_right₀ ho, ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    mul_pow, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hb'.le]
  exact_mod_cast Iff.rfl

/-- Adding a profile to a model improves its fit when the ratio of the observed to the expected
count of the profile is at least half that of the model, the sum of `O * E` over the sum of
`E ^ 2`. -/
theorem fit_lt_fit_insert [DecidableEq ι] {s : ι} (hs : s ∉ M) (hO : 0 < ∑ s ∈ P, O s ^ 2)
    (hM : 0 < ∑ s ∈ M, O s * E s) (hM' : 0 < ∑ s ∈ M, E s ^ 2) (hE : 0 < E s)
    (h : (∑ s ∈ M, O s * E s) / (∑ s ∈ M, E s ^ 2) / 2 ≤ O s / E s) :
    fit O E P M < fit O E P (insert s M) := by
  have h' : (∑ s ∈ M, O s * E s) * E s ≤ 2 * O s * ∑ s ∈ M, E s ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) hE] at h
    linarith
  have hOs : 0 < O s := by
    by_contra hn
    nlinarith [mul_pos hM hE, mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hM'.le]
  rw [fit_lt_fit_iff hO hM' (by rw [Finset.sum_insert hs]; positivity) hM.le
    (by rw [Finset.sum_insert hs]; positivity), Finset.sum_insert hs, Finset.sum_insert hs]
  generalize ∑ s ∈ M, O s * E s = a at *
  generalize ∑ s ∈ M, E s ^ 2 = b at *
  have h₁ := mul_le_mul_of_nonneg_left h' (mul_pos hM hE).le
  have h₂ : 0 < (O s * E s) ^ 2 * b := by positivity
  nlinarith

end Fit

/-- The expected count of a profile if each flavor of `A` were expressed independently with its
overall frequency. -/
def expected (A s : Finset ModalFlavor) : ℚ :=
  (∏ f ∈ s, (marginal f / total A : ℚ)) * (∏ f ∈ A \ s, (1 - marginal f / total A : ℚ)) * total A

/-- The fit of a model to the dataset. -/
noncomputable def modelFit (A : Finset ModalFlavor) (M : Finset (Finset ModalFlavor)) : ℝ :=
  fit (fun s ↦ (observed A s : ℚ)) (expected A) (profiles A) M

/-- The marginal counts of the four flavors. -/
theorem marginal_four : marginal .epistemic = 116 ∧ marginal .deontic = 117 ∧
    marginal .teleological = 106 ∧ marginal .circumstantial = 93 := by
  decide +kernel

/-- The observed and the expected count of a profile of the four flavors, the expected one
multiplied by `217 ^ 3`. -/
private def counts (s : Finset ModalFlavor) : ℕ × ℕ :=
  (([({.epistemic}, 58), ({.deontic}, 21), ({.teleological}, 9), ({.circumstantial}, 16),
    ({.epistemic, .deontic}, 3), ({.epistemic, .teleological}, 1),
    ({.epistemic, .circumstantial}, 7), ({.deontic, .teleological}, 27),
    ({.deontic, .circumstantial}, 4), ({.teleological, .circumstantial}, 7),
    ({.epistemic, .deontic, .teleological}, 5), ({.epistemic, .deontic, .circumstantial}, 2),
    ({.epistemic, .teleological, .circumstantial}, 2),
    ({.deontic, .teleological, .circumstantial}, 17), (four, 38)] :
      List (Finset ModalFlavor × ℕ)).lookup s |>.getD 0,
    (if .epistemic ∈ s then 116 else 101) * (if .deontic ∈ s then 117 else 100) *
      (if .teleological ∈ s then 106 else 111) * (if .circumstantial ∈ s then 93 else 124))

private theorem counts_eq : ∀ s ∈ profiles four, observed four s = (counts s).1 ∧
    expected four s = (counts s).2 / 217 ^ 3 := by
  decide +kernel

private theorem sum_counts {M : Finset (Finset ModalFlavor)} (hM : M ⊆ profiles four) :
    ∑ s ∈ M, (observed four s : ℚ) * expected four s =
        (∑ s ∈ M, (counts s).1 * (counts s).2 : ℕ) / 217 ^ 3 ∧
      ∑ s ∈ M, expected four s ^ 2 = (∑ s ∈ M, (counts s).2 ^ 2 : ℕ) / (217 ^ 3) ^ 2 := by
  constructor <;> push_cast <;> rw [Finset.sum_div] <;>
    refine Finset.sum_congr rfl fun s hs ↦ ?_
  · rw [(counts_eq s (hM hs)).1, (counts_eq s (hM hs)).2, mul_div_assoc]
  · rw [(counts_eq s (hM hs)).2, div_pow]

/-- The nontrivial profiles of the four flavors. -/
private def nontrivial : List (Finset ModalFlavor) :=
  [{.epistemic, .deontic}, {.epistemic, .teleological}, {.epistemic, .circumstantial},
    {.deontic, .teleological}, {.deontic, .circumstantial}, {.teleological, .circumstantial},
    {.epistemic, .deontic, .teleological}, {.epistemic, .deontic, .circumstantial},
    {.epistemic, .teleological, .circumstantial}, {.deontic, .teleological, .circumstantial}]

/-- The comparison of a model with the best one, as a test on the list of its nontrivial
classes with their counts. -/
private def worse (l : List (Finset ModalFlavor × ℕ × ℕ)) : Bool :=
  decide (((l.map fun p ↦ p.2.1 * p.2.2).sum +
        ∑ s ∈ trivialClasses four, (counts s).1 * (counts s).2) ^ 2 *
      ∑ s ∈ bestFour, (counts s).2 ^ 2 <
    (∑ s ∈ bestFour, (counts s).1 * (counts s).2) ^ 2 *
      ((l.map fun p ↦ p.2.2 ^ 2).sum + ∑ s ∈ trivialClasses four, (counts s).2 ^ 2)) ||
    decide (l.map Prod.fst = [{.deontic, .teleological}, {.deontic, .teleological, .circumstantial}])

private theorem all_worse :
    (nontrivial.map fun s ↦ (s, counts s)).sublists.all worse = true := by
  decide +kernel

private theorem sum_counts_lt {N : Finset (Finset ModalFlavor)}
    (hN : N ⊆ profiles four \ trivialClasses four) (hne : N ≠ bestFour \ trivialClasses four) :
    (∑ s ∈ N, (counts s).1 * (counts s).2 +
          ∑ s ∈ trivialClasses four, (counts s).1 * (counts s).2) ^ 2 *
        ∑ s ∈ bestFour, (counts s).2 ^ 2 <
      (∑ s ∈ bestFour, (counts s).1 * (counts s).2) ^ 2 *
        (∑ s ∈ N, (counts s).2 ^ 2 + ∑ s ∈ trivialClasses four, (counts s).2 ^ 2) := by
  set l := nontrivial.filter (· ∈ N) with hl
  have hd : l.Nodup := List.Nodup.filter _ (by decide)
  have hlN : l.toFinset = N := by
    have : profiles four \ trivialClasses four = nontrivial.toFinset := by decide
    ext s
    simp only [hl, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨List.mem_toFinset.1 (this ▸ hN h), h⟩⟩
  have h := List.all_eq_true.1 all_worse (l.map fun s ↦ (s, counts s))
    (List.mem_sublists.2 (List.filter_sublist.map _))
  simp only [worse, List.map_map, Bool.or_eq_true, decide_eq_true_eq, Function.comp_def,
    List.map_id'] at h
  rw [← hlN, List.sum_toFinset _ hd, List.sum_toFinset _ hd]
  refine h.resolve_right fun h ↦ hne ?_
  rw [← hlN, h]
  decide

/-- Without bouletic modality, the model with deontic and teleological modality and the three
root flavors as its natural classes beside the trivial ones fits better than every other model
with the trivial classes. -/
theorem modelFit_lt_bestFour {M : Finset (Finset ModalFlavor)} (hM : trivialClasses four ⊆ M)
    (hM' : M ⊆ profiles four) (hne : M ≠ bestFour) :
    modelFit four M < modelFit four bestFour := by
  have hb : bestFour ⊆ profiles four := by decide
  have pos {N : Finset (Finset ModalFlavor)} (hN : trivialClasses four ⊆ N) :
      0 < ∑ s ∈ N, (counts s).2 ^ 2 :=
    Finset.sum_pos (fun s _ ↦ by unfold counts; positivity) ⟨four, hN (by decide)⟩
  have key := sum_counts_lt (N := M \ trivialClasses four)
    (Finset.sdiff_subset_sdiff hM' subset_rfl) fun h ↦ hne <| by
      rw [← Finset.sdiff_union_of_subset hM, h, Finset.sdiff_union_of_subset (by decide)]
  rw [Finset.sum_sdiff hM, Finset.sum_sdiff hM] at key
  have h₁ := pos hM
  have h₂ := pos (N := bestFour) (by decide)
  refine (fit_lt_fit_iff (by decide +kernel) ?_ ?_ ?_ ?_).2 ?_
  all_goals simp only [(sum_counts hM').1, (sum_counts hM').2, (sum_counts hb).1, (sum_counts hb).2]
  · positivity
  · positivity
  · positivity
  · positivity
  · rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm]
    exact div_lt_div_of_pos_right (by exact_mod_cast key) (by positivity)

/-- Every semantic map of the four flavors, the linear orders among them, fits worse than the
best model. -/
theorem modelFit_mapClasses_lt {G : SimpleGraph ModalFlavor}
    (hG : (G.induce (four : Set ModalFlavor)).Connected) :
    modelFit four (mapClasses G four) < modelFit four bestFour :=
  modelFit_lt_bestFour (trivialClasses_subset_mapClasses hG)
    (fun _ h ↦ (mem_mapClasses.1 h).1) (mapClasses_ne_bestFour G)

/-! ### Bouletic modality -/

/-- The best model with bouletic modality. -/
def bestFive : Finset (Finset ModalFlavor) :=
  trivialClasses Finset.univ ∪ {{.deontic, .teleological}, four,
    {.deontic, .teleological, .circumstantial}, Finset.univ.erase .epistemic,
    {.teleological, .circumstantial, .bouletic}}

/-- No feature system on the five flavors has exactly the natural classes of the best model with
bouletic modality. -/
theorem not_exists_isExtent_iff_mem_bestFive {V : Type*} {R : ModalFlavor → V → Prop} :
    ¬ ∀ s ∈ profiles Finset.univ, IsExtent R (s : Set ModalFlavor) ↔ s ∈ bestFive := by
  intro h
  have h₁ := (h {.deontic, .teleological, .circumstantial} (by decide)).2 (by decide)
  have h₂ := (h {.teleological, .circumstantial, .bouletic} (by decide)).2 (by decide)
  have h₃ := (h {.teleological, .circumstantial} (by decide)).1 (by
    simpa using isExtent_teleological_circumstantial (by simpa using h₁) (by simpa using h₂))
  exact absurd h₃ (by decide)

/-- With the trivial classes, the classes of the semantic space are those of the best model and
that of teleological and circumstantial modality. -/
theorem isRegionClass_or_mem_trivialClasses_iff : ∀ s ∈ profiles Finset.univ,
    IsRegionClass s ∨ s ∈ trivialClasses Finset.univ ↔
      s ∈ insert {.teleological, .circumstantial} bestFive := by
  decide +kernel

/-- Adding that class to the best model makes its fit worse. -/
theorem modelFit_insert_lt_bestFive :
    modelFit Finset.univ (insert {.teleological, .circumstantial} bestFive) <
      modelFit Finset.univ bestFive :=
  (fit_lt_fit_iff (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)

end KuhnRamdani2026
