/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Morph.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.FixedPoints
public import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Distributional definitions of the word and its parts

Haspelmath defines the word and its parts for comparing languages by the distribution of morphs over
a language's free forms, the forms that can be used on their own. A morph is *bound* if it is not a
free form, and a *root* is a morph that denotes an action, an object, or a property. A morph occurs
on a root when it is next to the root or next to an affix that occurs on the root, and an *affix* is
a bound morph that is not a root and always occurs on roots of one class. A *clitic* is a bound
morph that is neither a root nor an affix, and a *word* is a free morph, a clitic, or a root with
its affixes.

The definitions take the free forms `F`, a list of sequences of morphs, and a function `cls` giving
the class of each root. The definition of an affix refers to the affixes. For a set `A` of morphs,
the step of `A` is the set of bound morphs that are not roots and have a root class such that each
of their occurrences is next, through the morphs of `A`, to a root of that class. The step is
monotone, and the affixes are its greatest fixed point, the largest set of morphs each of which is
an affix given that the others are.

## Main definitions

* `Morphology.Distributional.RootClass`: the classes of roots denoting actions, objects, and
  properties.
* `Morphology.Distributional.Form`: a morph with the class of what it denotes.
* `Morphology.Distributional.IsRoot`, `Morphology.Distributional.rootClass`: the contentful morphs
  that occur without another contentful morph, and their classes.
* `Morphology.Distributional.OccursOn`: a morph is next to another through a set of morphs.
* `Morphology.Distributional.Selects`: a morph selects a root class when each of its occurrences
  occurs on a root of that class.
* `Morphology.Distributional.AffixStep`, `Morphology.Distributional.affixStep`: one step of the
  definition of an affix, and the step as a monotone map on sets of morphs.
* `Morphology.Distributional.affixes`: the affixes, the greatest fixed point of the step.
* `Morphology.Distributional.affixList`: the affixes computed by discarding, round after round, the
  morphs that fail the step.
* `Morphology.Distributional.IsClitic`: a bound morph that is neither a root nor an affix.
* `Morphology.Distributional.sideAffixes`: the prefixes, which always precede a root of their class
  or a prefix that does, and the suffixes, which always follow one.
* `Morphology.Distributional.Settled`: every affix is a prefix or a suffix and none is both.
* `Morphology.Distributional.affixesAt`, `Morphology.Distributional.affixSets`: the affixes that
  augment a morph of a free form, and the sets of affixes that augment a root in the free forms.
* `Morphology.Distributional.IsRequiredAffix`: a member of a minimal set of affixes a root occurs
  with.
* `Morphology.Distributional.words`: the division of a free form into its maximal runs of joined
  morphs.
* `Morphology.Distributional.IsWord`: a free morph, a clitic, or a root with its affixes.

## Main results

* `Morphology.Distributional.mem_affixes_iff`: an affix is a bound morph that is not a root and
  selects a root class through the affixes.
* `Morphology.Distributional.isGreatest_affixes`: the affixes are the greatest set of morphs each of
  which passes the step taken through the set.
* `Morphology.Distributional.mem_affixList`: the computation yields the affixes.
* `Morphology.Distributional.mem_affixes_of_subset`: an affix on some free forms is an affix on each
  part of them in which it occurs, so a morph that is not an affix on some free forms is not an
  affix on more.
* `Morphology.Distributional.notMem_affixes_of_not_affixStep`: a morph that fails the step even when
  every morph that is not a root is taken to be an affix is not an affix.
* `Morphology.Distributional.isWord_singleton_iff`: a root on its own is a word exactly when it has
  no required affix.
* `Morphology.Distributional.Settled.isWord_of_mem_words`,
  `Morphology.Distributional.IsWord.exists_mem_words`: when the sides are settled, the longest words
  of a free form divide it without gap or overlap.
* `Morphology.Distributional.wordsAt_map_eq_map_words`: this division is the one the spelling marks
  when the affixes are spelled as such and no other morph is.

## Implementation notes

* The free forms are a finite sample, and boundness and affixhood are relative to it. A morph that
  can be used on its own counts as bound unless the sample lists it as a free form.
* One function `cls` says which morphs are roots and of what class, in any type of classes;
  `RootClass` and `Form` are the classes and morphs of the papers' examples. A root is a morph that
  denotes an action, an object, or a property in [haspelmath-2021c], where `cls` is the class a
  morph denotes, and such a morph that occurs without another in [haspelmath-2023], where `cls` is
  `rootClass`.
* The definition is printed as two conditions, that an affix must occur on a root and that it cannot
  occur on roots of different classes. `Selects` asks for one root class with a root of that class
  at each occurrence, so an occurrence between roots of two classes counts for either. If every root
  next to an occurrence had to be of the one class, enlarging `A` could both add morphs to the step
  and remove them, and the definition could have several incomparable solutions.
* The least fixed point of the step would leave out two suffixes that follow a root in either order,
  each of which occurs on the root only through the other in one of the two forms.
* Occurrence on a root is neutral as to side, so in German *Kim-s Ring* the suffix occurs on both
  roots. A word needs the root an affix belongs to, and we take it from the side of the affix: a
  suffix augments the root it follows and not the root it precedes. Where the free forms do not
  settle the side, the affix may augment either root.
* An affix is required when it must be present unless another affix replaces it. We read this as
  minimality among the sets of affixes the root occurs with, which needs no paradigm slots: German
  *aus-* is not required by *geh*, since *geh-en* does without it and has nothing in its place.
* Compounds are not covered.

## References

* [haspelmath-2021c]
* [haspelmath-2023]
-/

@[expose] public section

namespace Morphology.Distributional

/-- The class of a root says whether it denotes an action, an object, or a property. -/
inductive RootClass where
  /-- The root denotes an action, as a verb root does. -/
  | action
  /-- The root denotes an object, as a noun root does. -/
  | object
  /-- The root denotes a property, as an adjective root does. -/
  | property
  deriving DecidableEq, Fintype, Repr

/-- A form pairs a morph, its shape, with the class of what it denotes, if it denotes an action,
an object, or a property. -/
structure Form where
  /-- The morph. -/
  shape : Morph
  /-- The class of what the form denotes, if any. -/
  meaning : Option RootClass
  deriving DecidableEq, Repr

variable {M : Type*}

/-! ### Occurrence on a root -/

/-- Read outward from a position, the morphs `v` reach `y` through the morphs of `A` when `y` is
next, or the next morph is in `A` and the rest reach `y`. -/
def Reaches (A : Set M) : List M → M → Prop
  | [], _ => False
  | z :: v, y => z = y ∨ z ∈ A ∧ Reaches A v y

instance decReaches [DecidableEq M] (A : Set M) [DecidablePred (· ∈ A)] :
    ∀ v y, Decidable (Reaches A v y)
  | [], _ => .isFalse id
  | z :: v, y =>
    have := decReaches A v y
    inferInstanceAs (Decidable (z = y ∨ z ∈ A ∧ Reaches A v y))

@[simp] theorem reaches_nil (A : Set M) (y : M) : ¬ Reaches A [] y := id

@[simp] theorem reaches_cons {A : Set M} {z y : M} {v : List M} :
    Reaches A (z :: v) y ↔ z = y ∨ z ∈ A ∧ Reaches A v y := Iff.rfl

/-- In the free form `w`, the morph at `i` stands on the side `s` of `y` through the morphs of
`A`, before it or after it, with only morphs of `A` between them. -/
def OccursAt (A : Set M) (w : List M) (i : ℕ) : Morph.Side → M → Prop
  | .before => Reaches A (w.drop (i + 1))
  | .after => Reaches A (w.take i).reverse

instance [DecidableEq M] (A : Set M) [DecidablePred (· ∈ A)] (w : List M) (i : ℕ) :
    ∀ s y, Decidable (OccursAt A w i s y)
  | .before, _ => decReaches ..
  | .after, _ => decReaches ..

/-- In the free form `w`, the morph at `i` occurs on `y` through the morphs of `A` when it is next
to `y`, or next to a morph of `A` that occurs on `y`. -/
def OccursOn (A : Set M) (w : List M) (i : ℕ) (y : M) : Prop :=
  OccursAt A w i .before y ∨ OccursAt A w i .after y

instance [DecidableEq M] (A : Set M) [DecidablePred (· ∈ A)] (w : List M) (i : ℕ) (y : M) :
    Decidable (OccursOn A w i y) := inferInstanceAs (Decidable (_ ∨ _))

section
variable {A B : Set M} {v w : List M} {i : ℕ} {y : M}

theorem Reaches.mono (h : A ⊆ B) (hv : Reaches A v y) : Reaches B v y := by
  induction v with
  | nil => exact hv
  | cons z v ih => exact hv.imp_right fun hz ↦ ⟨h hz.1, ih hz.2⟩

theorem Reaches.mem (hv : Reaches A v y) : y ∈ v := by
  induction v with
  | nil => exact hv.elim
  | cons z v ih => rcases hv with rfl | hv; exacts [List.mem_cons_self, .tail _ (ih hv.2)]

/-- The morphs through which `v` reaches `y` are morphs of `v`. -/
theorem Reaches.inter_mem (hv : Reaches A v y) : Reaches (A ∩ {z | z ∈ v}) v y := by
  induction v with
  | nil => exact hv
  | cons z v ih =>
    exact hv.imp_right fun hz ↦ ⟨⟨hz.1, List.mem_cons_self⟩,
      (ih hz.2).mono (Set.inter_subset_inter_right _ fun _ h ↦ List.mem_cons_of_mem _ h)⟩

theorem OccursAt.mono (h : A ⊆ B) {s : Morph.Side} (ho : OccursAt A w i s y) :
    OccursAt B w i s y := by
  cases s <;> exact Reaches.mono h ho

theorem OccursAt.occursOn {s : Morph.Side} (ho : OccursAt A w i s y) : OccursOn A w i y := by
  cases s; exacts [.inl ho, .inr ho]

theorem OccursOn.mono (h : A ⊆ B) (ho : OccursOn A w i y) : OccursOn B w i y :=
  ho.imp (Reaches.mono h) (Reaches.mono h)

theorem OccursOn.mem (ho : OccursOn A w i y) : y ∈ w :=
  ho.elim (fun h ↦ List.mem_of_mem_drop h.mem)
    fun h ↦ List.mem_of_mem_take (List.mem_reverse.1 h.mem)

/-- The morphs through which a morph occurs on another are morphs of the free form. -/
theorem OccursOn.inter_mem (ho : OccursOn A w i y) : OccursOn (A ∩ {z | z ∈ w}) w i y :=
  ho.imp
    (fun h ↦ h.inter_mem.mono
      (Set.inter_subset_inter_right _ fun _ hz ↦ List.mem_of_mem_drop hz))
    fun h ↦ h.inter_mem.mono
      (Set.inter_subset_inter_right _ fun _ hz ↦ List.mem_of_mem_take (List.mem_reverse.1 hz))

end

variable {C : Type*} (F : List (List M)) (cls : M → Option C)

/-! ### Roots -/

/-- A contentful morph is a root when it occurs in a free form with no other contentful morph,
`cls` being the class a morph denotes. -/
def IsRoot (x : M) : Prop := cls x ≠ none ∧ ∃ w ∈ F, x ∈ w ∧ ∀ y ∈ w, y ≠ x → cls y = none

instance [DecidableEq M] (x : M) : Decidable (IsRoot F cls x) :=
  inferInstanceAs (Decidable (_ ∧ ∃ w ∈ F, _))

/-- The class of a morph if it is a root, `cls` being the class a morph denotes. -/
def rootClass [DecidableEq M] (x : M) : Option C := if IsRoot F cls x then cls x else none

/-! ### The step of the definition -/

section Step

/-- The morph `x` selects the root class `c` through `A` when each occurrence of `x` in a free
form occurs on a root of class `c` through the morphs of `A`. -/
def Selects (A : Set M) (x : M) (c : C) : Prop :=
  ∀ w ∈ F, ∀ i, w[i]? = some x → ∃ y, OccursOn A w i y ∧ cls y = some c

instance [DecidableEq M] [DecidableEq C] (A : Set M) [DecidablePred (· ∈ A)] (x : M) (c : C) :
    Decidable (Selects F cls A x c) :=
  decidable_of_iff (∀ w ∈ F, ∀ i < w.length, w[i]? = some x →
      ∃ y ∈ w, OccursOn A w i y ∧ cls y = some c)
    ⟨fun h w hw i hx ↦
      let ⟨y, _, hy⟩ := h w hw i (List.getElem?_eq_some_iff.1 hx).1 hx
      ⟨y, hy⟩,
    fun h w hw i _ hx ↦ let ⟨y, hy⟩ := h w hw i hx; ⟨y, hy.1.mem, hy⟩⟩

/-- `AffixStep F cls A x` is one step of the definition of an affix: given that the morphs of `A`
are affixes, `x` is an affix. -/
@[mk_iff]
structure AffixStep (A : Set M) (x : M) : Prop where
  /-- An affix is bound: it is not a free form. -/
  notMem : [x] ∉ F
  /-- An affix is not a root. -/
  cls_eq_none : cls x = none
  /-- An affix occurs in a free form. -/
  mem_flatten : x ∈ F.flatten
  /-- An affix always occurs on roots of one class. -/
  selects : ∃ c, Selects F cls A x c

instance [DecidableEq M] [Fintype C] [DecidableEq C] (A : Set M) [DecidablePred (· ∈ A)] (x : M) :
    Decidable (AffixStep F cls A x) :=
  decidable_of_iff' _ (affixStep_iff F cls A x)

variable {F cls} {A B : Set M} {x : M}

theorem Selects.mono (h : A ⊆ B) {c : C} (hs : Selects F cls A x c) :
    Selects F cls B x c :=
  fun w hw i hx ↦ (hs w hw i hx).imp fun _ hy ↦ ⟨hy.1.mono h, hy.2⟩

theorem AffixStep.mono (h : A ⊆ B) (hx : AffixStep F cls A x) : AffixStep F cls B x :=
  ⟨hx.notMem, hx.cls_eq_none, hx.mem_flatten, hx.selects.imp fun _ hc ↦ hc.mono h⟩

variable (F cls)

/-- The step of the definition of an affix is a monotone map on sets of morphs. -/
def affixStep : Set M →o Set M where
  toFun A := {x | AffixStep F cls A x}
  monotone' _ _ h _ hx := hx.mono h

/-- The affixes are the greatest fixed point of the step. -/
def affixes : Set M := (affixStep F cls).gfp

variable {F cls}

@[simp] theorem mem_affixStep : x ∈ affixStep F cls A ↔ AffixStep F cls A x := Iff.rfl

@[simp] theorem affixStep_affixes : affixStep F cls (affixes F cls) = affixes F cls :=
  (affixStep F cls).map_gfp

/-- An affix is a bound morph that is not a root and selects a root class through the affixes. -/
theorem mem_affixes_iff : x ∈ affixes F cls ↔ AffixStep F cls (affixes F cls) x := by
  rw [← mem_affixStep, affixStep_affixes]

theorem subset_affixes (h : A ⊆ affixStep F cls A) : A ⊆ affixes F cls :=
  (affixStep F cls).le_gfp h

theorem isGreatest_affixes : IsGreatest {A | A ⊆ affixStep F cls A} (affixes F cls) :=
  (affixStep F cls).isGreatest_gfp_le

theorem affixes_subset : affixes F cls ⊆ {z | cls z = none} :=
  fun _ hz ↦ (mem_affixes_iff.1 hz).cls_eq_none

/-- A morph that fails the step even when every morph that is not a root is taken to be an affix
is not an affix. -/
theorem notMem_affixes_of_not_affixStep (h : ¬ AffixStep F cls {z | cls z = none} x) :
    x ∉ affixes F cls :=
  fun hx ↦ h ((mem_affixes_iff.1 hx).mono affixes_subset)

/-- An affix on some free forms is an affix on each part of them in which it occurs. -/
theorem mem_affixes_of_subset {F' : List (List M)} (hF : F ⊆ F') (hx : x ∈ F.flatten)
    (h : x ∈ affixes F' cls) : x ∈ affixes F cls := by
  refine subset_affixes (A := affixes F' cls ∩ {z | z ∈ F.flatten}) (fun z hz ↦ ?_) ⟨h, hx⟩
  obtain ⟨hb, hr, -, c, hc⟩ := mem_affixes_iff.1 hz.1
  refine mem_affixStep.2 ⟨fun hzF ↦ hb (hF hzF), hr, hz.2, c, fun w hw i hi ↦ ?_⟩
  obtain ⟨y, hy, hyc⟩ := hc w (hF hw) i hi
  exact ⟨y, hy.inter_mem.mono
    (Set.inter_subset_inter_right _ fun _ h ↦ List.mem_flatten.2 ⟨w, hw, h⟩), hyc⟩

end Step

/-! ### Computing the affixes -/

section Compute

private theorem iterate_fixed_of_sublist {α : Type*} {g : List α → List α}
    (hg : ∀ S, (g S).Sublist S) :
    ∀ (m : ℕ) (S : List α), S.length ≤ m → g (g^[m] S) = g^[m] S
  | 0, S, h => by
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    simpa using hg []
  | m + 1, S, h => by
    rw [Function.iterate_succ_apply]
    by_cases hS : g S = S
    · rw [hS, Function.iterate_fixed hS, hS]
    · refine iterate_fixed_of_sublist hg m (g S) ?_
      have := (hg S).length_le
      have : (g S).length ≠ S.length := fun e ↦ hS ((hg S).eq_of_length e)
      omega

/-- The greatest fixed point of a step on sets of morphs, computed from a list `l` by discarding,
in as many rounds as `l` is long, the morphs that fail the step. -/
def gfpList (step : List M → M → Prop) [∀ S, DecidablePred (step S)] (l : List M) : List M :=
  (fun S ↦ S.filter fun x ↦ step S x)^[l.length] l

/-- The computation yields the greatest fixed point when `l` contains it. -/
theorem mem_gfpList {step : List M → M → Prop} [∀ S, DecidablePred (step S)] {l : List M}
    {f : Set M →o Set M} (hf : ∀ S x, step S x ↔ x ∈ f {z | z ∈ S}) (hl : ∀ x ∈ f.gfp, x ∈ l)
    {x : M} : x ∈ gfpList step l ↔ x ∈ f.gfp := by
  constructor
  · refine fun hx ↦ f.le_gfp (a := {z | z ∈ gfpList step l}) (fun z hz ↦ ?_) hx
    have hz' : z ∈ (gfpList step l).filter fun x ↦ step (gfpList step l) x := by
      rw [gfpList, iterate_fixed_of_sublist (g := fun S ↦ S.filter fun x ↦ step S x)
        (fun _ ↦ List.filter_sublist) _ _ le_rfl]
      exact hz
    exact (hf _ _).1 (of_decide_eq_true (List.mem_filter.1 hz').2)
  · suffices ∀ k, ∀ x ∈ f.gfp, x ∈ (fun S ↦ S.filter fun x ↦ step S x)^[k] l from this _ x
    intro k
    induction k with
    | zero => exact hl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact List.mem_filter.2 ⟨ih x hx, decide_eq_true ((hf _ _).2
        (f.monotone (fun z hz ↦ ih z hz) (by rwa [f.map_gfp])))⟩

variable [DecidableEq M] [Fintype C] [DecidableEq C]

/-- The affixes, computed from the morphs of the free forms. -/
def affixList : List M :=
  gfpList (fun S ↦ AffixStep F cls {z | z ∈ S}) F.flatten.dedup

variable {F cls} {x : M}

/-- The computation yields the affixes. -/
theorem mem_affixList : x ∈ affixList F cls ↔ x ∈ affixes F cls :=
  mem_gfpList (step := fun S ↦ AffixStep F cls {z | z ∈ S}) (fun _ _ ↦ Iff.rfl) fun _ hx ↦
    List.mem_dedup.2 (mem_affixes_iff.1 hx).mem_flatten

instance (x : M) : Decidable (x ∈ affixes F cls) := decidable_of_iff _ mem_affixList

end Compute

/-! ### Clitics -/

section Clitic

/-- A clitic is a bound morph that is neither a root nor an affix. -/
@[mk_iff]
structure IsClitic (x : M) : Prop where
  /-- A clitic is bound: it is not a free form. -/
  notMem : [x] ∉ F
  /-- A clitic is not a root. -/
  cls_eq_none : cls x = none
  /-- A clitic is not an affix. -/
  notMem_affixes : x ∉ affixes F cls
  /-- A clitic occurs in a free form. -/
  mem_flatten : x ∈ F.flatten

end Clitic

/-! ### Prefixes, suffixes, and words -/

section Word

/-- One step of the definition of a prefix or a suffix: given that the morphs of `A` are affixes on
the side `s`, `x` is one when it is an affix and each of its occurrences stands on the side `s` of
a root of one class through the morphs of `A`. -/
def SideStep (s : Morph.Side) (A : Set M) (x : M) : Prop :=
  x ∈ affixes F cls ∧ ∃ c, ∀ w ∈ F, ∀ i < w.length, w[i]? = some x →
    ∃ y ∈ w, OccursAt A w i s y ∧ cls y = some c

/-- The prefixes, for the side `.before`, always directly precede a root of one class or another
prefix that does, and the suffixes, for the side `.after`, always directly follow one. -/
def sideAffixes (s : Morph.Side) : Set M :=
  OrderHom.gfp
    { toFun := fun A ↦ {x | SideStep F cls s A x}
      monotone' := fun _ _ h _ hx ↦ ⟨hx.1, hx.2.imp fun _ hc w hw i hi hwi ↦
        (hc w hw i hi hwi).imp fun _ hy ↦ ⟨hy.1, hy.2.1.mono h, hy.2.2⟩⟩ }

theorem mem_sideAffixes_iff {s : Morph.Side} {x : M} :
    x ∈ sideAffixes F cls s ↔ SideStep F cls s (sideAffixes F cls s) x :=
  (Set.ext_iff.1 (OrderHom.map_gfp _) x).symm

/-- An affix attaches on the side `s` of a root unless it is an affix on the other side only. An
affix found on both sides of its root attaches on either. -/
def AttachesAt (s : Morph.Side) (x : M) : Prop :=
  x ∈ affixes F cls ∧ ∀ s', x ∈ sideAffixes F cls s' → x ∈ sideAffixes F cls s

/-- The sides are settled when every affix is a prefix or a suffix and none is both. -/
def Settled : Prop := ∀ x ∈ affixes F cls, ∃! s, x ∈ sideAffixes F cls s

/-- Adjacent morphs are joined when the first attaches before a root or the second after one. -/
def Joins (x y : M) : Prop := AttachesAt F cls .before x ∨ AttachesAt F cls .after y

variable [DecidableEq M] [Fintype C] [DecidableEq C]

instance (s : Morph.Side) (A : Set M) [DecidablePred (· ∈ A)] :
    DecidablePred (SideStep F cls s A) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ ∃ _, ∀ w ∈ F, _))

instance (s : Morph.Side) (x : M) : Decidable (x ∈ sideAffixes F cls s) :=
  decidable_of_iff (x ∈ gfpList (fun S ↦ SideStep F cls s {z | z ∈ S}) (affixList F cls))
    (mem_gfpList (step := fun S ↦ SideStep F cls s {z | z ∈ S}) (fun _ _ ↦ Iff.rfl) fun _ hx ↦
      mem_affixList.2 ((mem_sideAffixes_iff F cls).1 hx).1)

instance (s : Morph.Side) (x : M) : Decidable (AttachesAt F cls s x) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _, _ → _))

instance : Decidable (Settled F cls) :=
  decidable_of_iff (∀ x ∈ affixList F cls, ∃ s, x ∈ sideAffixes F cls s ∧
      ∀ s', x ∈ sideAffixes F cls s' → s' = s)
    (forall_congr' fun _ ↦ imp_congr_left mem_affixList)

instance : DecidableRel (Joins F cls) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The affixes that augment the morph at `i` in `w` are the unbroken run of affixes before it
that attach before a root, and the unbroken run after it that attach after one. -/
def affixesAt (w : List M) (i : ℕ) : List M :=
  (w.take i).reverse.takeWhile (fun x ↦ AttachesAt F cls .before x) ++
    (w.drop (i + 1)).takeWhile fun x ↦ AttachesAt F cls .after x

/-- The sets of affixes that augment a root `r`, one for each occurrence of `r` in a free
form. -/
def affixSets (r : M) : Finset (Finset M) :=
  (F.flatMap fun w ↦ ((List.range w.length).filter fun i ↦ w[i]? = some r).map fun i ↦
    (affixesAt F cls w i).toFinset).toFinset

/-- A required affix of a root is a member of a minimal set of affixes the root occurs with. It
cannot be left out of that set unless another affix replaces it. -/
def IsRequiredAffix (x r : M) : Prop :=
  cls r ≠ none ∧ ∃ S, Minimal (· ∈ affixSets F cls r) S ∧ x ∈ S

/-- A word is a form of the language that is a free morph, a clitic, or a root augmented by
affixes, among them all the affixes of some occurrence of the root in a free form. -/
def IsWord (w : List M) : Prop :=
  (∃ f ∈ F, w <:+: f) ∧
    ((∃ x ∈ w, w = [x] ∧ ([x] ∈ F ∨ IsClitic F cls x)) ∨
      ∃ i < w.length, ∃ r ∈ w, w[i]? = some r ∧ cls r ≠ none ∧
        (affixesAt F cls w i).length + 1 = w.length ∧
        ∃ S ∈ affixSets F cls r, S ⊆ (affixesAt F cls w i).toFinset)

instance (x : M) : Decidable (IsClitic F cls x) := decidable_of_iff' _ (isClitic_iff F cls x)

instance (x r : M) : Decidable (IsRequiredAffix F cls x r) :=
  decidable_of_iff (cls r ≠ none ∧ ∃ S ∈ affixSets F cls r,
      (∀ T ∈ affixSets F cls r, T ⊆ S → S ⊆ T) ∧ x ∈ S)
    (and_congr_right fun _ ↦ exists_congr fun _ ↦
      ⟨fun ⟨h, hm, hx⟩ ↦ ⟨⟨h, fun _ hT ↦ hm _ hT⟩, hx⟩,
        fun ⟨hm, hx⟩ ↦ ⟨hm.1, fun _ hT ↦ hm.2 hT, hx⟩⟩)

instance (w : List M) : Decidable (IsWord F cls w) :=
  inferInstanceAs (Decidable ((∃ f ∈ F, _) ∧ _))

variable {F cls} {x r : M}

theorem mem_affixSets {S : Finset M} : S ∈ affixSets F cls r ↔
    ∃ w ∈ F, ∃ i, w[i]? = some r ∧ (affixesAt F cls w i).toFinset = S := by
  simp only [affixSets, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦ exists_congr fun i ↦
    ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(List.getElem?_eq_some_iff.1 h.1).1, h.1⟩, h.2⟩⟩

theorem affixSets_nonempty (h : r ∈ F.flatten) : (affixSets F cls r).Nonempty := by
  obtain ⟨w, hw, hr⟩ := List.mem_flatten.1 h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  exact ⟨_, mem_affixSets.2 ⟨w, hw, i, hi, rfl⟩⟩

/-- A root has no required affix exactly when it occurs in a free form without affixes. -/
theorem forall_not_isRequiredAffix_iff (hr : cls r ≠ none) (h : r ∈ F.flatten) :
    (∀ x, ¬ IsRequiredAffix F cls x r) ↔ ∅ ∈ affixSets F cls r := by
  refine ⟨fun hx ↦ ?_, fun h0 x ⟨_, S, hS, hxS⟩ ↦
    Finset.notMem_empty x (hS.2 h0 (Finset.empty_subset S) hxS)⟩
  obtain ⟨S, hS⟩ := (affixSets F cls r).exists_minimal (affixSets_nonempty h)
  exact Finset.eq_empty_of_forall_notMem (fun x hxS ↦ hx x ⟨hr, S, hS, hxS⟩) ▸ hS.1

/-- A root on its own is a word exactly when it has no required affix. -/
theorem isWord_singleton_iff (hr : cls r ≠ none) (h : r ∈ F.flatten) :
    IsWord F cls [r] ↔ ∀ x, ¬ IsRequiredAffix F cls x r := by
  rw [forall_not_isRequiredAffix_iff hr h]
  constructor
  · rintro ⟨-, ⟨x, -, e, hx⟩ | ⟨i, hi, r', hr', -, -, -, S, hS, hSe⟩⟩
    · obtain rfl := List.singleton_inj.1 e
      refine mem_affixSets.2 ⟨[r], hx.resolve_right fun hc ↦ hr hc.cls_eq_none, 0, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 hr'
      obtain rfl : i = 0 := by simpa using hi
      rwa [← Finset.subset_empty.1 hSe]
  · intro h0
    obtain ⟨w, hw, hrw⟩ := List.mem_flatten.1 h
    exact ⟨⟨w, hw, (List.singleton_infix_iff _ _).2 hrw⟩,
      .inr ⟨0, Nat.one_pos, r, List.mem_singleton_self r, rfl, hr, rfl, ∅, h0,
        Finset.empty_subset _⟩⟩

end Word

/-! ### Division into words

The words of a free form are its maximal runs of joined morphs. Every word is a run of joined
morphs, and when the sides are settled every maximal run is a word. -/

section Words

private theorem drop_length_succ (l t : List M) (x : M) :
    (l ++ x :: t).drop (l.length + 1) = t := by
  rw [← List.drop_drop, List.drop_left]; rfl

private theorem exists_append_of_mem_splitBy {r : M → M → Bool} {w u : List M}
    (hu : u ∈ w.splitBy r) : ∃ L R, w = L ++ u ++ R ∧
      (∀ a ∈ L.getLast?, ∀ b ∈ u.head?, r a b = false) ∧
      ∀ a ∈ u.getLast?, ∀ b ∈ R.head?, r a b = false := by
  obtain ⟨P, Q, e⟩ := List.append_of_mem hu
  have hn := List.nil_notMem_splitBy r w
  have hc := List.isChain_getLast_head_splitBy r w
  have hw := List.flatten_splitBy r w
  rw [e] at hn hc hw
  rw [List.isChain_append] at hc
  refine ⟨P.flatten, Q.flatten, by simp [← hw], fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · rcases List.eq_nil_or_concat P with rfl | ⟨P', p, rfl⟩
    · simp at ha
    · obtain ⟨_, _, h⟩ := hc.2.2 p (by simp) u (by simp)
      have hp : p ≠ [] := by rintro rfl; simp at hn
      rw [List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        List.getLast?_append_of_ne_nil _ hp] at ha
      rwa [List.getLast_of_mem_getLast? ha, List.head_of_mem_head? hb] at h
  · cases Q with
    | nil => simp at hb
    | cons q Q =>
      obtain ⟨_, _, h⟩ := (List.isChain_cons_cons.1 hc.2.1).1
      have hq : q ≠ [] := by rintro rfl; simp at hn
      rw [List.flatten_cons, List.head?_append_of_ne_nil _ hq] at hb
      rwa [List.getLast_of_mem_getLast? ha, List.head_of_mem_head? hb] at h

private theorem exists_mem_splitBy_of_infix {r : M → M → Bool} {w v : List M} (hv : v ≠ [])
    (hc : v.IsChain fun x y ↦ r x y) (h : v <:+: w) : ∃ u ∈ w.splitBy r, v <:+: u := by
  have hn := List.nil_notMem_splitBy r w
  have hj := List.isChain_getLast_head_splitBy r w
  rw [← List.flatten_splitBy r w] at h
  generalize w.splitBy r = ps at *
  induction ps with
  | nil => exact absurd (List.infix_nil.1 h) hv
  | cons p ps ih =>
    have ih' (h : v <:+: ps.flatten) : ∃ u ∈ p :: ps, v <:+: u := by
      obtain ⟨u, hu, hvu⟩ := ih h (fun h ↦ hn (.tail _ h)) hj.tail
      exact ⟨u, .tail _ hu, hvu⟩
    rw [List.flatten_cons, List.infix_append_iff] at h
    rcases h with h | h | ⟨l₁, l₂, rfl, h₁, h₂⟩
    · exact ⟨p, List.mem_cons_self, h⟩
    · exact ih' h
    · rcases eq_or_ne l₁ [] with rfl | hl₁
      · exact ih' h₂.isInfix
      rcases eq_or_ne l₂ [] with rfl | hl₂
      · exact ⟨p, List.mem_cons_self, by simpa using h₁.isInfix⟩
      exfalso
      have hr := (List.isChain_append.1 hc).2.2 _ (List.getLast_mem_getLast? hl₁) _
        (List.head_mem_head? hl₂)
      cases ps with
      | nil => exact hl₂ (List.prefix_nil.1 h₂)
      | cons q ps =>
        obtain ⟨hp, hq, hf⟩ := (List.isChain_cons_cons.1 hj).1
        obtain ⟨t, rfl⟩ := h₁
        obtain ⟨t', ht'⟩ := h₂
        have hh : l₂.head hl₂ = q.head hq := by
          have := congrArg List.head? ht'
          simpa [List.head?_append_of_ne_nil _ hl₂, List.head?_append_of_ne_nil _ hq,
            List.head?_eq_some_head hl₂, List.head?_eq_some_head hq] using this
        rw [List.getLast_append_of_ne_nil _ hl₁, ← hh] at hf
        simp [hf] at hr

/-- A morph of `A` that reaches `y` within `v ++ R` reaches it within `v` when the last morph
before `R` is not in `A`. -/
private theorem mem_of_reaches_append {A : Set M} {v R : List M} {x y : M} (hx : x ∈ A)
    (hj : ∀ a ∈ (x :: v).getLast?, ∀ b ∈ R.head?, a ∉ A) (h : Reaches A (v ++ R) y) :
    y ∈ v := by
  induction v generalizing x with
  | nil =>
    cases R with
    | nil => exact h.elim
    | cons b R => exact absurd hx (hj x (by simp) b (by simp))
  | cons z v ih =>
    rcases h with rfl | ⟨hz, h⟩
    · exact List.mem_cons_self
    · exact .tail _ (ih hz (fun a ha ↦ hj a (by simpa [List.getLast?_cons_cons] using ha)) h)

variable {F : List (List M)} {cls : M → Option C}

theorem Settled.attachesAt_iff (h : Settled F cls) {s : Morph.Side} {x : M} :
    AttachesAt F cls s x ↔ x ∈ sideAffixes F cls s := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨((mem_sideAffixes_iff F cls).1 hx).1, fun s' hs' ↦ ?_⟩⟩
  · obtain ⟨s', hs', -⟩ := h x hx.1
    exact hx.2 s' hs'
  · rwa [(h x ((mem_sideAffixes_iff F cls).1 hx).1).unique hx hs']

theorem AttachesAt.cls_eq_none {s : Morph.Side} {x : M} (h : AttachesAt F cls s x) :
    cls x = none := affixes_subset h.1

/-- A property that passes along a chain from its first member holds of the rest. -/
private theorem forall_of_isChain {r : M → M → Prop} {p : M → Prop} {x : M} {l : List M}
    (hc : (x :: l).IsChain r) (h0 : ∀ y, r x y → p y) (hs : ∀ y z, p y → r y z → p z) :
    ∀ y ∈ l, p y := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h, hc⟩ := List.isChain_cons_cons.1 hc
    exact List.forall_mem_cons.2 ⟨h0 y h, ih hc fun z ↦ hs y z (h0 y h)⟩

variable [DecidableEq M] [Fintype C] [DecidableEq C] {w u v : List M}

variable (F cls) in
/-- The division of `w` into its maximal runs of joined morphs. -/
def words (w : List M) : List (List M) := w.splitBy fun x y ↦ Joins F cls x y

@[simp] theorem flatten_words : (words F cls w).flatten = w := List.flatten_splitBy _ _

private theorem affixesAt_append {L a b R : List M} {r : M} :
    affixesAt F cls (L ++ (a ++ r :: b) ++ R) (L.length + a.length) =
      (a.reverse ++ L.reverse).takeWhile (fun x ↦ AttachesAt F cls .before x) ++
        (b ++ R).takeWhile fun x ↦ AttachesAt F cls .after x := by
  have e : L ++ (a ++ r :: b) ++ R = (L ++ a) ++ r :: (b ++ R) := by simp
  rw [affixesAt, e, ← List.length_append, List.take_left, List.reverse_append,
    drop_length_succ]

private theorem affixesAt_append_eq {L a b R : List M} {r : M}
    (ha : ∀ x ∈ a, AttachesAt F cls .before x) (hb : ∀ x ∈ b, AttachesAt F cls .after x)
    (hL : ∀ x ∈ L.getLast?, ¬ AttachesAt F cls .before x)
    (hR : ∀ x ∈ R.head?, ¬ AttachesAt F cls .after x) :
    affixesAt F cls (L ++ (a ++ r :: b) ++ R) (L.length + a.length) = a.reverse ++ b := by
  have h0 {p : M → Prop} [DecidablePred p] {l : List M} (h : ∀ x ∈ l.head?, ¬ p x) :
      l.takeWhile (fun x ↦ p x) = [] := by
    cases l with
    | nil => rfl
    | cons x l => simp [h x (by simp)]
  rw [affixesAt_append, List.takeWhile_append_of_pos (by simpa using ha),
    List.takeWhile_append_of_pos (by simpa using hb), h0 hR, h0 (by simpa using hL)]
  simp

private theorem forall_attachesAt_of_length {a b : List M} {r : M}
    (h : (affixesAt F cls (a ++ r :: b) a.length).length + 1 = (a ++ r :: b).length) :
    (∀ x ∈ a, AttachesAt F cls .before x) ∧ ∀ x ∈ b, AttachesAt F cls .after x := by
  have e := affixesAt_append (F := F) (cls := cls) (L := []) (a := a) (b := b) (R := []) (r := r)
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
    List.reverse_nil] at e
  rw [e, List.length_append] at h
  have h₁ := List.takeWhile_prefix (l := a.reverse) fun x ↦ decide (AttachesAt F cls .before x)
  have h₂ := List.takeWhile_prefix (l := b) fun x ↦ decide (AttachesAt F cls .after x)
  have l₁ := h₁.length_le
  have l₂ := h₂.length_le
  simp only [List.length_append, List.length_cons, List.length_reverse] at h l₁
  have e₁ := h₁.eq_of_length (by rw [List.length_reverse]; omega)
  have e₂ := h₂.eq_of_length (by omega)
  rw [List.takeWhile_eq_self_iff] at e₁ e₂
  exact ⟨fun x hx ↦ of_decide_eq_true (e₁ x (List.mem_reverse.2 hx)),
    fun x hx ↦ of_decide_eq_true (e₂ x hx)⟩

/-- A word is a run of joined morphs. -/
theorem IsWord.isChain (h : IsWord F cls v) : v.IsChain (Joins F cls) := by
  obtain ⟨-, ⟨x, -, rfl, -⟩ | ⟨i, hi, r, -, hr, -, hl, -⟩⟩ := h
  · exact .singleton x
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hr
  obtain ⟨a, b, hv, rfl⟩ : ∃ a b, v = a ++ v[i] :: b ∧ a.length = i :=
    ⟨v.take i, v.drop (i + 1), by simp, by simp [hi.le]⟩
  generalize v[a.length] = r at hv
  subst hv
  obtain ⟨ha, hb⟩ := forall_attachesAt_of_length hl
  clear hl hr hi hi'
  induction a with
  | nil =>
    clear ha
    rw [List.nil_append]
    induction b generalizing r with
    | nil => exact .singleton r
    | cons y b ih =>
      exact List.isChain_cons_cons.2 ⟨.inr (hb y (by simp)), ih y fun x hx ↦ hb x (.tail _ hx)⟩
  | cons x a ih =>
    exact List.isChain_cons.2 ⟨fun _ _ ↦ .inl (ha x (by simp)),
      ih fun y hy ↦ ha y (.tail _ hy)⟩

/-- Every word of `w` lies within one part of the division of `w`. -/
theorem IsWord.exists_mem_words (hv : IsWord F cls v) (h : v <:+: w) :
    ∃ u ∈ words F cls w, v <:+: u := by
  refine exists_mem_splitBy_of_infix ?_ (hv.isChain.imp fun _ _ ↦ decide_eq_true) h
  rintro rfl
  obtain ⟨-, ⟨_, h, -⟩ | ⟨_, h, -⟩⟩ := hv <;> simp at h

/-- When the sides are settled, the division of a free form consists of words, the longest words
of the free form. -/
theorem Settled.isWord_of_mem_words (hS : Settled F cls) (hw : w ∈ F)
    (hu : u ∈ words F cls w) : IsWord F cls u := by
  have hne : u ≠ [] := List.ne_nil_of_mem_splitBy hu
  have hc : u.IsChain (Joins F cls) :=
    (List.isChain_of_mem_splitBy hu).imp fun _ _ ↦ of_decide_eq_true
  obtain ⟨L, R, rfl, hL, hR⟩ := exists_append_of_mem_splitBy hu
  replace hL : ∀ a ∈ L.getLast?, ∀ b ∈ u.head?, ¬ Joins F cls a b :=
    fun a ha b hb ↦ of_decide_eq_false (hL a ha b hb)
  replace hR : ∀ a ∈ u.getLast?, ∀ b ∈ R.head?, ¬ Joins F cls a b :=
    fun a ha b hb ↦ of_decide_eq_false (hR a ha b hb)
  have hx' : ∀ {x}, AttachesAt F cls .before x → ¬ AttachesAt F cls .after x := fun h h' ↦ by
    cases (hS _ h.1).unique (hS.attachesAt_iff.1 h) (hS.attachesAt_iff.1 h')
  refine ⟨⟨_, hw, L, R, rfl⟩, ?_⟩
  by_cases hroot : ∃ r ∈ u, cls r ≠ none
  · obtain ⟨r, hr, hcr⟩ := hroot
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hr
    have hrn (s) : ¬ AttachesAt F cls s r := fun h ↦ hcr h.cls_eq_none
    obtain ⟨-, hcb, -⟩ := List.isChain_append.1 hc
    have hca : (r :: a.reverse).IsChain fun x y ↦ Joins F cls y x := by
      rw [← List.isChain_reverse] at hc
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
        List.singleton_append] at hc
      exact (List.isChain_append.1 hc).2.1
    have hb : ∀ x ∈ b, AttachesAt F cls .after x :=
      forall_of_isChain hcb (fun _ h ↦ h.resolve_left (hrn _))
        fun _ _ hy h ↦ h.resolve_left fun h ↦ hx' h hy
    have ha : ∀ x ∈ a, AttachesAt F cls .before x := fun x hx ↦
      forall_of_isChain hca (fun _ h ↦ h.resolve_right (hrn _))
        (fun _ _ hy h ↦ h.resolve_right (hx' hy)) x (List.mem_reverse.2 hx)
    have hw' := affixesAt_append_eq (r := r) ha hb
      (fun x hx h ↦ hL x hx _ (List.head_mem_head? hne) (.inl h))
      (fun x hx h ↦ hR _ (List.getLast_mem_getLast? hne) x hx (.inr h))
    have hu' := affixesAt_append_eq (L := []) (R := []) (r := r) ha hb (by simp) (by simp)
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hu'
    refine .inr ⟨a.length, by simp, r, hr, by simp, hcr, ?_, (a.reverse ++ b).toFinset,
      mem_affixSets.2 ⟨_, hw, L.length + a.length, ?_, by rw [hw']⟩, by rw [hu']⟩
    · simp [hu']; omega
    · simp
  · push Not at hroot
    have hna : ∀ x ∈ u, x ∉ affixes F cls := by
      intro x hx hxa
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
      obtain ⟨s, hs, -⟩ := hS x hxa
      obtain ⟨-, c, hc'⟩ := (mem_sideAffixes_iff F cls).1 hs
      have e : L ++ (a ++ x :: b) ++ R = (L ++ a) ++ x :: (b ++ R) := by simp
      rw [e] at hw
      obtain ⟨y, -, hy, hyc⟩ := hc' _ hw (L ++ a).length (by simp) (by simp)
      suffices y ∈ a ++ x :: b by simp [hroot y this] at hyc
      cases s with
      | before =>
        have hy : Reaches (sideAffixes F cls .before) (b ++ R) y := by
          simpa only [OccursAt, drop_length_succ] using hy
        refine List.mem_append_right _ (.tail _ (mem_of_reaches_append hs ?_ hy))
        exact fun z hz z' hz' h ↦ hR z (by simpa [List.getLast?_append] using hz) z' hz'
          (.inl (hS.attachesAt_iff.2 h))
      | after =>
        have hy : Reaches (sideAffixes F cls .after) (a.reverse ++ L.reverse) y := by
          simpa only [OccursAt, List.take_left, List.reverse_append] using hy
        refine List.mem_append_left _ (List.mem_reverse.1 (mem_of_reaches_append hs ?_ hy))
        refine fun z hz z' hz' h ↦ hL z' (by simpa using hz') z ?_
          (.inr (hS.attachesAt_iff.2 h))
        rw [← List.reverse_concat, List.getLast?_reverse] at hz
        cases a <;> simpa using hz
    cases u with
    | nil => exact absurd rfl hne
    | cons x u =>
      cases u with
      | nil =>
        refine .inl ⟨x, by simp, rfl, or_iff_not_imp_left.2 fun hf ↦
          ⟨hf, hroot x (by simp), hna x (by simp), List.mem_flatten.2 ⟨_, hw, by simp⟩⟩⟩
      | cons y u =>
        rcases (List.isChain_cons_cons.1 hc).1 with h | h
        exacts [absurd h.1 (hna x (by simp)), absurd h.1 (hna y (by simp))]

omit [DecidableEq M] in
/-- The parts of a list mapped along `f` are the images of its parts, when `f` carries one
relation to the other on the list. -/
private theorem splitBy_map_of_mem {N : Type*} {r : M → M → Bool} {r' : N → N → Bool} {f : M → N}
    {w : List M} (h : ∀ x ∈ w, ∀ y ∈ w, r x y = r' (f x) (f y)) :
    (w.map f).splitBy r' = (w.splitBy r).map (List.map f) := by
  have hm : ∀ u ∈ w.splitBy r, ∀ x ∈ u, x ∈ w := fun u hu x hx ↦ by
    rw [← List.flatten_splitBy r w]; exact List.mem_flatten.2 ⟨u, hu, hx⟩
  rw [List.splitBy_eq_iff]
  refine ⟨by rw [← List.map_flatten, List.flatten_splitBy], by simp, ?_, ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro u hu
    rw [List.isChain_map]
    exact (List.isChain_of_mem_splitBy hu).imp_of_mem_imp fun x y hx hy hxy ↦ by
      rwa [← h x (hm u hu x hx) y (hm u hu y hy)]
  · rw [List.isChain_map]
    refine (List.isChain_getLast_head_splitBy r w).imp_of_mem_imp fun a b ha hb ↦ ?_
    rintro ⟨ha', hb', hab⟩
    refine ⟨by simpa using ha', by simpa using hb', ?_⟩
    rwa [List.getLast_map, List.head_map, ← h _ (hm a ha _ (List.getLast_mem _)) _
      (hm b hb _ (List.head_mem _))]

/-- The division into words is the one the spelling marks at `.affix` when the morphs spelled as
prefixes are those that attach before a root, and the morphs spelled as suffixes or infixes are
those that attach after one. -/
theorem wordsAt_map_eq_map_words {shape : M → Morph}
    (h₁ : ∀ x ∈ w, AttachesAt F cls .before x ↔ (shape x).kind = .bound .before .affix)
    (h₂ : ∀ x ∈ w, AttachesAt F cls .after x ↔
      ∃ p ≠ .before, (shape x).kind = .bound p .affix) :
    Morph.wordsAt .affix (w.map shape) = (words F cls w).map (List.map shape) := by
  have ha : ∀ a : Morph.Attachment, a ≤ .affix ↔ a = .affix := by decide
  refine splitBy_map_of_mem fun x hx y hy ↦ decide_eq_decide.2 ?_
  simp only [Joins, h₁ x hx, h₂ y hy, Morph.JoinsAt, Morph.Kind.JoinsAt, ha, exists_eq_left]

end Words

end Morphology.Distributional
