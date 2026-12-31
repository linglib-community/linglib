module

public import Linglib.Semantics.Alternatives.WithAlternatives
public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Semantics.Quantifier.NegationStrength

/-!
# Krifka (1995): The Semantics and Pragmatics of Polarity Items

A polarity item introduces alternatives, and its distribution follows from how the proposition it
yields is ordered with respect to the alternative propositions, together with the kind of assertion
made. A sentence with a polarity item therefore has a meaning with alternatives, and an operator on
the sentence applies to the proposition and to each alternative. A monotone operator keeps the order
between the proposition and its alternatives, and an antitone one reverses it.

The item *anything* denotes the most general property, that of being a thing, and its alternatives
are all the stronger properties. The alternatives of its stressed variant leave out the properties
that hold of minor things.

A *scalar assertion* in a common ground keeps the worlds at which the proposition holds and no
strictly stronger alternative does. It adds nothing to the proposition if the proposition entails
its alternatives, as in *Mary didn't see anything*. It is empty if and only if the alternatives that
are strictly stronger cover the proposition. For *Mary saw anything* it is empty unless there is
exactly one world in the common ground at which Mary saw a thing.

An *emphatic assertion* is defined if the proposition is less likely than each alternative
proposition and less likely than their conjunction. The second condition implies the first if a
proposition is at least as likely as those that entail it. The assertion is undefined where an
alternative entails the proposition, as in a positive sentence with a polarity item. Under negation
it is defined if and only if the alternatives do not cover the proposition in the common ground.

An item is *exhaustive* if its alternatives together make up its meaning, as those of *anything* do,
and weak items are exhaustive. Under negation or *no girl* an exhaustive item has no emphatic
assertion, because the proposition is then the conjunction of its alternatives. Under *fewer than
two girls* it can have one. If one girl ate meat and another ate vegetables, then fewer than two ate
meat and fewer than two ate vegetables, but two ate something. A decreasing operator excludes every
exhaustive item with finitely many alternatives if and only if it is anti-additive, that is, turns
disjunctions into conjunctions. Anti-additivity is Zwarts's condition on the contexts of strong
items.

## Main results

* `Krifka1995.scalAssert_eq_exh_inter_Iio`: scalar assertion is exhaustification against the
  strictly stronger alternatives.
* `Krifka1995.scalAssert_anything_eq_empty_iff`: the scalar assertion of a positive sentence with
  *anything* is empty unless the sentence holds at exactly one world of the common ground.
* `Krifka1995.emphAssertable_iff`: an emphatic assertion is defined where the proposition is less
  likely than the conjunction of its alternatives.
* `Krifka1995.emphAssertable_compl_iff`: under negation an emphatic assertion is defined where the
  alternatives do not cover the proposition.
* `Krifka1995.forall_not_emphAssertable_iff_antiAdditive`: a decreasing operator excludes every
  exhaustive item with finitely many alternatives from emphatic assertion if and only if it is
  anti-additive.

## Implementation notes

* The source works with triples of a background, a foreground, and a set of alternatives to the
  foreground. Here the foreground and its alternatives are a `WithAlternatives`, and the background
  is a function applied by the functorial map. The two rules of the source, for applying an operator
  to a triple and a triple to an argument, compose the background with a function, so they are
  further maps. Both kinds of assertion depend on the background only through the proposition and
  the alternative propositions.
* An expression that modifies the foreground, such as *at all* in *any present at all*, has to be
  composed with it before the background is applied, since the map does not keep the two apart.
* The source requires that the foreground not be among the alternatives and remarks that nothing of
  theoretical importance hinges on it; the requirement is not imposed here.
* A property is a function from worlds to sets of entities, and strength is the pointwise order.
* Likelihood in a common ground is a map `μ` from propositions to a preorder, and the common ground
  enters by intersection. With `μ` the identity, less likely means strictly stronger, which is the
  form the source gives the conditions where the propositions are ordered by strength.
* Strength is relative to the common ground, as in the definition of scalar assertion. An
  alternative that the common ground makes equivalent to the proposition is not strictly stronger
  there, so covering the proposition does not by itself make scalar assertion empty.
* The source excludes weak items from emphatic assertions without a condition on the operator, and
  its earlier version does so for every decreasing one. The equivalence with anti-additivity is
  about the definitions of the source and is not stated there. For items with any number of
  alternatives the condition is that arbitrary disjunctions become conjunctions.
* The exclusion depends on which alternatives there are. If they are all the stronger properties,
  they include that of being one of the things that the girls ate, and *anything* then has no
  emphatic assertion under any quantified subject, provided that something was not eaten. The
  example with *fewer than two girls* has two alternatives, the meat and the vegetables.
* The equivalence concerns the weak items. The source connects the restriction of strong items to
  anti-additive contexts with a tendency of emphatic assertions to be emphatic throughout, which is
  not formalized.

## TODO

* The examples and their judgments, and the items of the later sections (expressions of minimal or
  maximal quantity, positive polarity items, questions), are not treated.

## References

* [krifka-1995a]
* [krifka-1994]
* [zwarts-1998]
-/

@[expose] public section

namespace Krifka1995

open Exhaustification Set

universe u

/-! ### Scalar assertion -/

section ScalAssert

variable {W : Type*} {m : WithAlternatives (Set W)} {c : Set W}

/-- (31b): The scalar assertion of a proposition with alternatives restricts the common ground to
the worlds of the proposition at which no alternative that is strictly stronger in the common ground
holds. -/
def scalAssert (m : WithAlternatives (Set W)) (c : Set W) : Set W :=
  {i | i ∈ c ∧ i ∈ m.ordinary ∧ ¬ ∃ q ∈ m.alternatives, c ∩ q ⊂ c ∩ m.ordinary ∧ i ∈ q}

/-- Scalar assertion is the exhaustification of the proposition in the common ground against the
strictly stronger alternatives. -/
theorem scalAssert_eq_exh_inter_Iio (m : WithAlternatives (Set W)) (c : Set W) : scalAssert m c =
    exh ((c ∩ ·) '' m.alternatives ∩ Iio (c ∩ m.ordinary)) (c ∩ m.ordinary) := by
  ext i
  simp only [mem_exh_inter_Iio, forall_mem_image, scalAssert]
  grind

-- (31a): the alternatives are informationally ordered with respect to the proposition.
theorem scalAssert_eq_exh
    (h : ∀ q ∈ m.alternatives, c ∩ q ⊆ c ∩ m.ordinary ∨ c ∩ m.ordinary ⊆ c ∩ q) :
    scalAssert m c = exh ((c ∩ ·) '' m.alternatives) (c ∩ m.ordinary) :=
  (scalAssert_eq_exh_inter_Iio m c).trans (exh_inter_Iio_eq_exh (forall_mem_image.2 h))

theorem scalAssert_eq_empty_iff :
    scalAssert m c = ∅ ↔ Dominated ((c ∩ ·) '' m.alternatives) (c ∩ m.ordinary) := by
  rw [scalAssert_eq_exh_inter_Iio, exh_inter_Iio_eq_empty_iff]

theorem scalAssert_eq_inter (h : ∀ q ∈ m.alternatives, c ∩ m.ordinary ⊆ c ∩ q) :
    scalAssert m c = c ∩ m.ordinary := by
  rw [scalAssert_eq_exh fun q hq ↦ .inr (h q hq), exh_eq_self (forall_mem_image.2 h)]

end ScalAssert

/-! ### Emphatic assertion -/

section EmphAssertable

variable {W α : Type*} [Preorder α] {μ : Set W → α} {m : WithAlternatives (Set W)} {c q : Set W}

/-- (40): The emphatic assertion of a proposition with alternatives is defined when the proposition
is less likely in the common ground than each alternative and than their conjunction. -/
structure EmphAssertable (μ : Set W → α) (m : WithAlternatives (Set W)) (c : Set W) : Prop where
  /-- (a): The proposition is less likely than each alternative. -/
  lt_of_mem : ∀ q ∈ m.alternatives, μ (c ∩ m.ordinary) < μ (c ∩ q)
  /-- (b): The proposition is less likely than the conjunction of the alternatives. -/
  lt_iInter : μ (c ∩ m.ordinary) < μ (⋂ q ∈ m.alternatives, c ∩ q)

/-- The second condition implies the first for a likelihood on which a proposition is at least as
likely as those that entail it. -/
theorem emphAssertable_iff (hμ : Monotone μ) :
    EmphAssertable μ m c ↔ μ (c ∩ m.ordinary) < μ (⋂ q ∈ m.alternatives, c ∩ q) :=
  ⟨fun h ↦ h.lt_iInter, fun h ↦ ⟨fun _ hq ↦ h.trans_le (hμ (biInter_subset_of_mem hq)), h⟩⟩

theorem EmphAssertable.not_subset (h : EmphAssertable μ m c) (hμ : Monotone μ)
    (hq : q ∈ m.alternatives) : ¬ c ∩ q ⊆ c ∩ m.ordinary :=
  fun hle ↦ (h.lt_of_mem q hq).not_ge (hμ hle)

end EmphAssertable

/-! ### Negation -/

section Negation

variable {W : Type u} {α : Type*} [Preorder α] {μ : Set W → α} {m : WithAlternatives (Set W)}
  {c : Set W}

-- (27): Under negation the proposition entails the alternatives it was entailed by.
theorem scalAssert_compl (h : ∀ q ∈ m.alternatives, q ⊆ m.ordinary) :
    scalAssert (compl <$> m) c = c ∩ m.ordinaryᶜ :=
  scalAssert_eq_inter fun q hq ↦ by
    obtain ⟨r, hr, rfl⟩ := WithAlternatives.mem_alternatives_map.1 hq
    exact inter_subset_inter_right c (compl_subset_compl.2 (h r hr))

theorem iInter_compl_alternatives (hne : m.alternatives.Nonempty) :
    ⋂ q ∈ (compl <$> m).alternatives, c ∩ q = c \ ⋃₀ m.alternatives := by
  obtain ⟨r, hr⟩ := hne
  ext i
  simp only [mem_iInter, WithAlternatives.mem_alternatives_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_inter_iff, mem_compl_iff, mem_sdiff, mem_sUnion, not_exists,
    not_and]
  exact ⟨fun hi ↦ ⟨(hi r hr).1, fun q hq ↦ (hi q hq).2⟩, fun hi q hq ↦ ⟨hi.1, hi.2 q hq⟩⟩

theorem not_emphAssertable_compl (hμ : Monotone μ) (hne : m.alternatives.Nonempty)
    (hcover : c ∩ m.ordinary ⊆ ⋃₀ m.alternatives) : ¬ EmphAssertable μ (compl <$> m) c := by
  rw [emphAssertable_iff hμ, iInter_compl_alternatives hne]
  exact fun hlt ↦ hlt.not_ge (hμ fun i hi ↦ ⟨hi.1, fun hp ↦ hi.2 (hcover ⟨hi.1, hp⟩)⟩)

/-- Under negation, where the alternatives entail the proposition, an emphatic assertion is defined
if and only if the alternatives do not cover the proposition in the common ground. -/
theorem emphAssertable_compl_iff (hμ : StrictMono μ) (hne : m.alternatives.Nonempty)
    (h : ∀ q ∈ m.alternatives, q ⊆ m.ordinary) :
    EmphAssertable μ (compl <$> m) c ↔ ¬ c ∩ m.ordinary ⊆ ⋃₀ m.alternatives := by
  refine ⟨fun he hc ↦ not_emphAssertable_compl hμ.monotone hne hc he, fun hc ↦ ?_⟩
  rw [emphAssertable_iff hμ.monotone, iInter_compl_alternatives hne]
  refine hμ (ssubset_of_subset_not_subset
    (fun i hi ↦ ⟨hi.1, fun ⟨q, hq, hiq⟩ ↦ hi.2 (h q hq hiq)⟩) fun hle ↦ hc fun i hi ↦ ?_)
  by_contra hn
  exact (hle ⟨hi.1, hn⟩).2 hi.2

end Negation

/-! ### *Anything* -/

section Anything

variable {W E : Type u} {α : Type*} [Preorder α] {μ : Set W → α} {thing P : W → Set E}
  {R : W → Set E} {x : WithAlternatives (W → Set E)} {c : Set W}

/-- (23): *Anything* denotes the most general property and has all the stronger properties as its
alternatives. -/
def anything (thing : W → Set E) : WithAlternatives (W → Set E) := ⟨thing, Iio thing⟩

/-- (37): Stressed *anything* leaves out of its alternatives the properties of minor things. -/
def stressedAnything (thing : W → Set E) (min : (W → Set E) → Prop) :
    WithAlternatives (W → Set E) :=
  ⟨thing, {P | P < thing ∧ ¬ min P}⟩

/-- (26): The background of *Mary saw anything* maps a property to the worlds at which it holds of
something in `R`, the entities that Mary saw. -/
def background (R P : W → Set E) : Set W := {i | (P i ∩ R i).Nonempty}

theorem monotone_background : Monotone (background R) :=
  fun _ _ h i hi ↦ hi.mono (inter_subset_inter_left _ (h i))

theorem background_sSup (A : Set (W → Set E)) :
    background R (sSup A) = ⋃₀ (background R '' A) := by
  ext i
  simp only [background, sSup_apply, iSup_eq_iUnion, mem_ofPred_eq, Set.Nonempty, mem_inter_iff,
    mem_iUnion, sUnion_image, Subtype.exists]
  grind

theorem subset_ordinary_of_mem (hx : ∀ P ∈ x.alternatives, P ≤ x.ordinary) :
    ∀ q ∈ (background R <$> x).alternatives, q ⊆ (background R <$> x).ordinary := by
  intro q hq
  obtain ⟨P, hP, rfl⟩ := WithAlternatives.mem_alternatives_map.1 hq
  exact monotone_background (hx P hP)

/-- (32): The scalar assertion of *Mary saw anything* is empty unless there is exactly one world in
the common ground at which Mary saw a thing. -/
theorem scalAssert_anything_eq_empty_iff :
    scalAssert (background R <$> anything thing) c = ∅ ↔ ∀ i, c ∩ background R thing ≠ {i} := by
  classical
  constructor
  · intro h i hi
    have hmem : i ∈ c ∩ background R thing := hi ▸ rfl
    refine (h ▸ (⟨hmem.1, hmem.2, ?_⟩ : i ∈ scalAssert (background R <$> anything thing) c) :
      i ∈ (∅ : Set W))
    rintro ⟨q, -, hlt, hq⟩
    refine hlt.2 ?_
    change c ∩ background R thing ⊆ c ∩ q
    rw [hi]
    exact singleton_subset_iff.2 ⟨hmem.1, hq⟩
  · refine fun h ↦ eq_empty_of_forall_notMem fun i ⟨hc, hi, hn⟩ ↦ hn ?_
    obtain ⟨j, ⟨hjc, hj⟩, hji⟩ : ∃ j ∈ c ∩ background R thing, j ≠ i := by
      by_contra! hall
      exact h i (Subset.antisymm hall (singleton_subset_iff.2 ⟨hc, hi⟩))
    let P : W → Set E := Function.update ⊥ i (thing i)
    have hP : P ≤ thing := update_le_iff.2 ⟨le_rfl, fun _ _ ↦ bot_le⟩
    have hjP : j ∉ background R P := by simp [background, P, Function.update_of_ne hji]
    refine ⟨background R P, WithAlternatives.mem_alternatives_map.2 ⟨P, ?_, rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_not_ge hP fun hle ↦ hjP (monotone_background hle hj)
    · exact inter_subset_inter_right c (monotone_background hP)
    · exact fun hle ↦ hjP (hle ⟨hjc, hj⟩).2
    · change i ∈ background R thing at hi
      simpa [background, P] using hi

-- (33): *Mary didn't see anything*
theorem scalAssert_compl_anything :
    scalAssert (compl <$> background R <$> anything thing) c = c ∩ (background R thing)ᶜ :=
  scalAssert_compl (subset_ordinary_of_mem fun _ hP ↦ le_of_lt hP)

-- (42b): *Mary got ANYthing*
theorem not_emphAssertable_stressedAnything {min : (W → Set E) → Prop} (hμ : Monotone μ)
    (hP : P < thing) (hmin : ¬ min P) :
    ¬ EmphAssertable μ (background R <$> stressedAnything thing min) c :=
  fun h ↦ h.not_subset hμ (WithAlternatives.mem_alternatives_map.2 ⟨P, ⟨hP, hmin⟩, rfl⟩)
    (inter_subset_inter_right c (monotone_background hP.le))

-- (42a): *Mary didn't get ANYthing*, defined where Mary may have got only minor things.
theorem emphAssertable_compl_stressedAnything_iff {min : (W → Set E) → Prop} (hμ : StrictMono μ)
    (hP : P < thing) (hmin : ¬ min P) :
    EmphAssertable μ (compl <$> background R <$> stressedAnything thing min) c ↔
      ∃ i ∈ c ∩ background R thing, ∀ Q < thing, ¬ min Q → i ∉ background R Q := by
  have hne : (background R <$> stressedAnything thing min).alternatives.Nonempty :=
    ⟨_, WithAlternatives.mem_alternatives_map.2 ⟨P, ⟨hP, hmin⟩, rfl⟩⟩
  rw [emphAssertable_compl_iff hμ hne (subset_ordinary_of_mem fun _ hQ ↦ le_of_lt hQ.1),
    not_subset]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_sUnion, WithAlternatives.mem_alternatives_map, stressedAnything, mem_ofPred_eq]
  grind

-- The alternatives together make up the meaning, as (24) requires of *anything*.
theorem not_emphAssertable_compl_of_sSup_eq (hμ : Monotone μ) (hne : x.alternatives.Nonempty)
    (hx : sSup x.alternatives = x.ordinary) :
    ¬ EmphAssertable μ (compl <$> background R <$> x) c := by
  have he : (background R <$> x).alternatives = background R '' x.alternatives := by
    ext; simp only [WithAlternatives.mem_alternatives_map, mem_image]
  refine not_emphAssertable_compl hμ (he ▸ hne.image _) ?_
  rw [he, ← background_sSup, hx]
  exact inter_subset_right

end Anything

/-! ### Exhaustive items under decreasing operators -/

section Exhaustive

open Negation Negation.Strength

variable {W E : Type u} {α : Type*} [Preorder α] {μ : Set W → α} {f : (W → Set E) → Set W}
  {x : WithAlternatives (W → Set E)} {c : Set W}

theorem iInter_alternatives_map (f : (W → Set E) → Set W) (x : WithAlternatives (W → Set E))
    (c : Set W) : ⋂ q ∈ (f <$> x).alternatives, c ∩ q = ⋂ P ∈ x.alternatives, c ∩ f P := by
  ext i; simp [WithAlternatives.mem_alternatives_map]

theorem not_emphAssertable_map (hμ : Monotone μ) (hne : x.alternatives.Nonempty)
    (h : f x.ordinary = ⋂ P ∈ x.alternatives, f P) : ¬ EmphAssertable μ (f <$> x) c := by
  rw [emphAssertable_iff hμ, iInter_alternatives_map, WithAlternatives.ordinary_map, h,
    inter_biInter hne]
  exact lt_irrefl _

theorem emphAssertable_map_univ_iff (hμ : StrictMono μ) (hf : Antitone f)
    (hx : ∀ P ∈ x.alternatives, P ≤ x.ordinary) :
    EmphAssertable μ (f <$> x) univ ↔ f x.ordinary ≠ ⋂ P ∈ x.alternatives, f P := by
  have hsub : f x.ordinary ⊆ ⋂ P ∈ x.alternatives, f P := subset_iInter₂ fun P hP ↦ hf (hx P hP)
  rw [emphAssertable_iff hμ.monotone, iInter_alternatives_map, WithAlternatives.ordinary_map]
  simp only [univ_inter]
  exact ⟨fun h he ↦ (he ▸ h).false, fun h ↦ hμ (hsub.ssubset_of_ne h)⟩

-- For any number of alternatives, the operator has to turn arbitrary joins into meets.
theorem forall_not_emphAssertable_iff_map_sSup (hμ : StrictMono μ) (hf : Antitone f) :
    (∀ (x : WithAlternatives (W → Set E)) (c : Set W), x.alternatives.Nonempty →
      sSup x.alternatives = x.ordinary → ¬ EmphAssertable μ (f <$> x) c) ↔
    ∀ A : Set (W → Set E), A.Nonempty → f (sSup A) = ⋂ P ∈ A, f P := by
  refine ⟨fun h A hA ↦ ?_, fun h x c hA hx ↦
    not_emphAssertable_map hμ.monotone hA (hx ▸ h _ hA)⟩
  by_contra hne
  exact h ⟨sSup A, A⟩ univ hA rfl
    ((emphAssertable_map_univ_iff hμ hf fun _ hP ↦ le_sSup hP).2 hne)

/-- A decreasing operator excludes every exhaustive item with finitely many alternatives from
emphatic assertion in every common ground if and only if it is anti-additive. -/
theorem forall_not_emphAssertable_iff_antiAdditive (hμ : StrictMono μ) (hf : Antitone f) :
    (∀ (x : WithAlternatives (W → Set E)) (c : Set W), x.alternatives.Nonempty →
      x.alternatives.Finite → sSup x.alternatives = x.ordinary →
        ¬ EmphAssertable μ (f <$> x) c) ↔ HasStrength f antiAdditive := by
  refine ⟨fun h P Q ↦ ?_, fun h x c hA hfin hx ↦ not_emphAssertable_map hμ.monotone hA ?_⟩
  · by_contra hne
    refine h ⟨P ⊔ Q, {P, Q}⟩ univ (insert_nonempty ..) (toFinite _) sSup_pair
      ((emphAssertable_map_univ_iff hμ hf (by simp)).2 ?_)
    simpa using hne
  · rw [← hx]
    clear hx
    generalize x.alternatives = A at hA hfin
    induction A, hfin using Finite.induction_on with
    | empty => exact absurd hA not_nonempty_empty
    | @insert P A _ _ ih =>
      rcases A.eq_empty_or_nonempty with rfl | hA'
      · simp
      · rw [sSup_insert, h, ih hA', biInter_insert]

end Exhaustive

/-! ### Quantified subjects -/

section Quantified

open Quantifier

variable {W E : Type u} {G α : Type*} [Preorder α] {μ : Set W → α}
  {x : WithAlternatives (W → Set E)} {c : Set W}

/-- The background of *`d` girls ate anything* maps a property to the worlds at which `d` holds of
the girls who ate something with it, where `R i g` is what the girl `g` ate at `i`. -/
def quantified (d : Quantifier G) (R : W → G → Set E) (P : W → Set E) : Set W :=
  {i | d {g | (P i ∩ R i g).Nonempty}}

theorem antitone_quantified {d : Quantifier G} (hd : Antitone d) (R : W → G → Set E) :
    Antitone (quantified d R) :=
  fun _ _ h i ↦ hd fun _ hg ↦ hg.mono (inter_subset_inter_left _ (h i))

-- *No girl ate anything*
theorem not_emphAssertable_no (hμ : Monotone μ) (A : Set G) (R : W → G → Set E)
    (hne : x.alternatives.Nonempty) (hx : sSup x.alternatives = x.ordinary) :
    ¬ EmphAssertable μ (quantified (Det.no A) R <$> x) c := by
  refine not_emphAssertable_map hμ hne ?_
  rw [← hx]
  ext i
  simp only [quantified, Det.no, sSup_apply, iSup_eq_iUnion, mem_ofPred_eq, mem_iInter,
    Set.Nonempty, mem_inter_iff, mem_iUnion, Subtype.exists]
  grind

-- The alternatives include the property of being one of the things that the girls ate.
theorem not_emphAssertable_quantified_anything {thing : W → Set E} (hμ : Monotone μ)
    (d : Quantifier G) (R : W → G → Set E) (h : (fun i ↦ thing i ∩ ⋃ g, R i g) < thing) :
    ¬ EmphAssertable μ (quantified d R <$> anything thing) c := by
  refine fun he ↦ he.not_subset hμ (WithAlternatives.mem_alternatives_map.2 ⟨_, h, rfl⟩)
    (inter_subset_inter_right c fun i hi ↦ ?_)
  change d _ at hi ⊢
  convert hi using 3 with g
  simp only [anything, Set.Nonempty, mem_inter_iff, mem_iUnion]
  grind

/-- What two girls ate at two worlds. At the first world one ate meat, which is `true`, and the
other ate vegetables, and at the second world neither ate anything. -/
def ate (i g : Bool) : Set Bool := {y | i = true ∧ y = g}

-- *Fewer than two girls ate anything*, where the alternatives to the edible things are the meat and
-- the vegetables.
theorem emphAssertable_fewerThanTwo :
    EmphAssertable id (quantified (Det.atMost 1 univ) ate <$>
      (⟨⊤, {fun _ ↦ {true}, fun _ ↦ {false}}⟩ : WithAlternatives (Bool → Set Bool))) univ := by
  refine (emphAssertable_map_univ_iff strictMono_id
    (antitone_quantified (Det.antitone_atMost 1 univ) _) fun _ _ ↦ le_top).2 fun h ↦ ?_
  have := (Set.ext_iff.1 h true).2 (by simp [quantified, ate, Det.atMost_apply])
  simp only [quantified, ate, Det.atMost_apply] at this
  simp at this
  exact Bool.false_ne_true (this (by simp) (by simp))

end Quantified

end Krifka1995
