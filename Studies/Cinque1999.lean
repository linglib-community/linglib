/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Extension.Linear
public import Linglib.Data.Examples.Cinque1999
public import Linglib.Syntax.Spine.Complement
public import Mathlib.Data.List.Chain
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.DeriveFintype

/-!
# Cinque (1999): Adverbs and functional heads

Cinque orders two kinds of expression separately. Adverbs fall into classes that occur in one order,
which is found from pairs that are acceptable in one order and not in the other. Functional heads,
realized as suffixes, particles, and auxiliaries, also occur in one order, where that of suffixes
mirrors that of the heads. Cinque then matches the two hierarchies: each adverb class is the
specifier of one head, and the matching preserves the order. Here each hierarchy is stated on its
own expressions and tested on its own evidence, and the matching is an order-preserving, one-to-one
map from each into the heads of the clause.

The second claim is that the hierarchy is universal. Each language gives evidence for a part of the
order only, and one order of the heads fits the evidence of every language.

The hierarchy is the spine that contains every head. The heads below a head on that spine are the
heads lower in the order, so the clause truncated at a head contains exactly those.

The last section asks a question that is not Cinque's: which comparisons the pooled evidence
settles. It settles those in the preorder its pairs generate, which are the ones that hold in every
linear order that fits. Any other comparison comes out differently in different linear orders that
fit, as with volitional modality and perfect aspect.

## Implementation notes

* The order is Cinque's second approximation of the hierarchy. His first approximation has a root
  modal head among the lowest aspects. The second keeps the volitional modal as its only root head,
  below habitual and the higher repetitive and frequentative aspects, and orders volition above
  obligation and ability or permission without placing those two among the heads; they are not heads
  here.
* Cinque's later order has further aspect heads, splits root modality into volition, obligation,
  ability, and permission, the last three between prospective and completive aspect, and moves the
  lower completive aspect above the lower repetitive and frequentative ones. It is not the one
  formalized here.
* Cinque marks the pairing of *characteristically* with generic or progressive aspect, and the head
  of *always*, as uncertain.
* The examples are those of the chapters on adverbs, on the order of functional heads, and on the
  matching of the two that bear on the order of two heads. Examples with *ora* and the higher
  adverbs, which Cinque attributes to a topic position, and the Fula suffixes, whose order he
  leaves open, are not among them. Nor are the examples of adverbs that cannot occur together in
  either order, as French *pas* and *plus*, and of the root modals that have no head in the list.
* The unmarked examples and those marked `?` are the accepted ones. The adverbs *mica* and *pas*,
  *saggiamente*, and *ora* have a place among the adverbs and no head in the list.
* No example orders an adverb against an affix, particle, or auxiliary, so the two bodies of
  evidence are disjoint.
* The distinction between higher and lower adverbs of the same form, as *di nuovo* 'again', is
  Cinque's and is made in the data.
* Cinque's stronger claim, that every language has all the heads, is not formalized.

## References

* [cinque-1999]
* [cinque-2006]
-/

@[expose] public section

namespace Cinque1999

/-- A head of the universal hierarchy of clausal functional projections, bottom-up, each with the
adverb class in its specifier. -/
inductive Head
  /-- *completely*, the lower singular completive aspect. -/
  | aspSgCompletiveII
  /-- *often*, the lower frequentative aspect. -/
  | aspFrequentativeII
  /-- *again*, the lower repetitive aspect. -/
  | aspRepetitiveII
  /-- *fast*, *early*, the lower celerative aspect. -/
  | aspCelerativeII
  /-- *well*, Voice. -/
  | voice
  /-- *tutto*, plural completive aspect. -/
  | aspPlCompletive
  /-- *completely*, the higher singular completive aspect. -/
  | aspSgCompletiveI
  /-- *almost*, prospective aspect. -/
  | aspProspective
  /-- *characteristically*, generic or progressive aspect. -/
  | aspGenericProgressive
  /-- *briefly*, durative aspect. -/
  | aspDurative
  /-- *soon*, proximative aspect. -/
  | aspProximative
  /-- *just*, retrospective aspect. -/
  | aspRetrospective
  /-- *always*, perfect aspect. -/
  | aspPerfect
  /-- *still*, continuative aspect. -/
  | aspContinuative
  /-- *no longer*, terminative aspect. -/
  | aspTerminative
  /-- *already*, anterior tense. -/
  | tAnterior
  /-- *quickly*, the higher celerative aspect. -/
  | aspCelerativeI
  /-- *intentionally*, volitional modality. -/
  | modVolitional
  /-- *often*, the higher frequentative aspect. -/
  | aspFrequentativeI
  /-- *again*, the higher repetitive aspect. -/
  | aspRepetitiveI
  /-- *usually*, habitual aspect. -/
  | aspHabitual
  /-- *possibly*, alethic possibility. -/
  | modPossibility
  /-- *necessarily*, alethic necessity. -/
  | modNecessity
  /-- *perhaps*, irrealis mood. -/
  | moodIrrealis
  /-- *then*, future tense. -/
  | tFuture
  /-- *once*, past tense. -/
  | tPast
  /-- *probably*, epistemic modality. -/
  | modEpistemic
  /-- *allegedly*, evidential mood. -/
  | moodEvidential
  /-- *fortunately*, evaluative mood. -/
  | moodEvaluative
  /-- *frankly*, speech-act mood. -/
  | moodSpeechAct
  deriving DecidableEq, Fintype, Repr

/-- The kinds of clausal functional head that Cinque's labels name. -/
inductive Family
  | mood
  | modality
  | tense
  | aspect
  | voice
  deriving DecidableEq, Fintype, Repr

namespace Head

/-- A head is below another when it is merged lower. -/
instance : LinearOrder Head := LinearOrder.lift' Head.ctorIdx (by decide)

/-- The kind of head. -/
def family : Head → Family
  | voice => .voice
  | tAnterior | tFuture | tPast => .tense
  | modVolitional | modPossibility | modNecessity | modEpistemic => .modality
  | moodIrrealis | moodEvidential | moodEvaluative | moodSpeechAct => .mood
  | _ => .aspect

/-- The **hierarchy** is the spine of all the heads, from the lowest to the highest. -/
def hierarchy : Spine Head := ⟨(List.range 30).map Head.ofNat⟩

theorem mem_hierarchy (h : Head) : h ∈ hierarchy := by cases h <;> decide

theorem pairwise_hierarchy : hierarchy.heads.Pairwise (· < ·) := by decide

/-- The heads below a head on the hierarchy are the heads lower in the order. -/
theorem mem_below_hierarchy_iff {c h : Head} : c ∈ hierarchy.below h ↔ c < h :=
  (Spine.mem_below_iff pairwise_hierarchy (mem_hierarchy h)).trans (and_iff_right (mem_hierarchy c))

end Head

/-! ### The order of adverbs and the order of heads -/

open Examples (AdverbClass Marker Example)

/-- An adverb class is below another if it is lower in the hierarchy of adverbs. -/
instance : LinearOrder AdverbClass :=
  LinearOrder.lift' (fun c ↦ OrderDual.toDual c.ctorIdx) (by decide)

/-- An affix, particle, or auxiliary is below another if it realizes a lower head. -/
instance : LinearOrder Marker := LinearOrder.lift' (fun m ↦ OrderDual.toDual m.ctorIdx) (by decide)

namespace Examples.Example

/-- The adverb classes of an example from the lowest to the highest, which is from right to left. -/
def ascendingAdverbs (e : Example) : List AdverbClass := e.adverbs.reverse

/-- The markers of an example from the lowest to the highest, which is from left to right for
suffixes and from right to left for particles and auxiliaries. -/
def ascendingMarkers (e : Example) : List Marker :=
  if e.direction = some .ascending then e.markers else e.markers.reverse

/-- An example is accepted if it is unmarked or marked `?`. -/
def Accepted (e : Example) : Prop :=
  e.datum.judgment = .acceptable ∨ e.datum.judgment = .marginal

instance : DecidablePred Accepted := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

end Examples.Example

/-- An example that orders adverbs is accepted iff they rise in the hierarchy of adverbs. -/
theorem accepted_iff_pairwise_ascendingAdverbs :
    ∀ e : Example, e.adverbs ≠ [] → (e.Accepted ↔ e.ascendingAdverbs.Pairwise (· < ·)) := by
  decide +kernel

/-- An example that orders affixes, particles, or auxiliaries is accepted iff they rise in the
hierarchy of heads. -/
theorem accepted_iff_pairwise_ascendingMarkers :
    ∀ e : Example, e.markers ≠ [] → (e.Accepted ↔ e.ascendingMarkers.Pairwise (· < ·)) := by
  decide +kernel

theorem adverbs_eq_nil_or_markers_eq_nil : ∀ e : Example, e.adverbs = [] ∨ e.markers = [] := by
  decide +kernel

/-! ### Matching the two hierarchies -/

/-- The head whose specifier an adverb class occupies, if the hierarchy has one. -/
def Examples.AdverbClass.head : AdverbClass → Option Head
  | .frankly => some .moodSpeechAct
  | .fortunately => some .moodEvaluative
  | .evidently => some .moodEvidential
  | .probably => some .modEpistemic
  | .thenPast => some .tPast
  | .thenFuture => some .tFuture
  | .perhaps => some .moodIrrealis
  | .necessarily => some .modNecessity
  | .usually => some .aspHabitual
  | .againHigh => some .aspRepetitiveI
  | .oftenHigh => some .aspFrequentativeI
  | .intentionally => some .modVolitional
  | .quicklyHigh => some .aspCelerativeI
  | .already => some .tAnterior
  | .noLonger => some .aspTerminative
  | .still => some .aspContinuative
  | .always => some .aspPerfect
  | .just => some .aspRetrospective
  | .soon => some .aspProximative
  | .briefly => some .aspDurative
  | .almost => some .aspProspective
  | .completelyHigh => some .aspSgCompletiveI
  | .everything => some .aspPlCompletive
  | .well => some .voice
  | .quicklyLow => some .aspCelerativeII
  | .againLow => some .aspRepetitiveII
  | .oftenLow => some .aspFrequentativeII
  | .completelyLow => some .aspSgCompletiveII
  | .now | .wisely | .negation => none

/-- The head an affix, particle, or verb realizes. -/
def Examples.Marker.head : Marker → Head
  | .speechAct => .moodSpeechAct
  | .evaluative => .moodEvaluative
  | .evidential => .moodEvidential
  | .epistemic => .modEpistemic
  | .past => .tPast
  | .future => .tFuture
  | .irrealis => .moodIrrealis
  | .necessity => .modNecessity
  | .possibility => .modPossibility
  | .volition => .modVolitional
  | .habitual => .aspHabitual
  | .frequentative => .aspFrequentativeI
  | .anterior => .tAnterior
  | .perfect => .aspPerfect
  | .retrospective => .aspRetrospective
  | .progressive => .aspGenericProgressive
  | .prospective => .aspProspective
  | .passive => .voice

private theorem head_lt_head_iff_aux : ∀ c d : AdverbClass,
    ∀ h ∈ c.head.toList, ∀ k ∈ d.head.toList, (h < k ↔ c < d) := by decide +kernel

/-- The matching of adverb classes with heads preserves the order and is one-to-one. -/
theorem head_lt_head_iff {c d : AdverbClass} {h k : Head} (hc : c.head = some h)
    (hd : d.head = some k) : h < k ↔ c < d :=
  head_lt_head_iff_aux c d h (by simp [hc]) k (by simp [hd])

/-- The matching of markers with the heads they realize preserves the order and is one-to-one. -/
theorem strictMono_head : StrictMono Marker.head := by decide +kernel

/-- An adverb class is attested below another if it comes right after it in an accepted example. -/
def AdverbBelow (c d : AdverbClass) : Prop :=
  ∃ e : Example, e.Accepted ∧ [c, d] <:+: e.ascendingAdverbs

/-- A marker is attested below another if it realizes the next lower head in an accepted example. -/
def MarkerBelow (m n : Marker) : Prop :=
  ∃ e : Example, e.Accepted ∧ [m, n] <:+: e.ascendingMarkers

theorem lt_of_transGen_adverbBelow {c d : AdverbClass} (h : Relation.TransGen AdverbBelow c d) :
    c < d :=
  Relation.transGen_minimal (r' := (· < ·)) (fun _ _ ⟨e, he, hl⟩ ↦ List.pairwise_pair.1
    (((accepted_iff_pairwise_ascendingAdverbs e fun h ↦ by
      simp [Example.ascendingAdverbs, h] at hl).1 he).sublist hl.sublist)) _ _ h

theorem lt_of_transGen_markerBelow {m n : Marker} (h : Relation.TransGen MarkerBelow m n) :
    m < n :=
  Relation.transGen_minimal (r' := (· < ·)) (fun _ _ ⟨e, he, hl⟩ ↦ List.pairwise_pair.1
    (((accepted_iff_pairwise_ascendingMarkers e fun h ↦ by
      simp [Example.ascendingMarkers, h] at hl).1 he).sublist hl.sublist)) _ _ h

/-- The two bodies of evidence never conflict under the matching: if the adverbs put one class below
another, the markers do not put the matching heads in the opposite order. -/
theorem not_transGen_markerBelow {c d : AdverbClass} {m n : Marker} (hc : c.head = some m.head)
    (hd : d.head = some n.head) (h : Relation.TransGen AdverbBelow c d) :
    ¬ Relation.TransGen MarkerBelow n m := fun h' ↦
  ((head_lt_head_iff hc hd).2 (lt_of_transGen_adverbBelow h)).asymm
    (strictMono_head (lt_of_transGen_markerBelow h'))

-- Both put past tense below epistemic modality and irrealis mood below future tense.
theorem adverbBelow_and_markerBelow :
    (AdverbBelow .thenPast .probably ∧ MarkerBelow .past .epistemic) ∧
      AdverbBelow .perhaps .thenFuture ∧ MarkerBelow .irrealis .future := by
  unfold AdverbBelow MarkerBelow
  decide +kernel

/-! ### Universality -/

/-- The heads of an example from the lowest to the highest. -/
def Examples.Example.heads (e : Example) : List Head :=
  e.ascendingAdverbs.filterMap AdverbClass.head ++ e.ascendingMarkers.map Marker.head

/-- The pairs the evidence of a language gives: `a` is right below `b` in some accepted example. -/
def AttestedIn (g : Glottocode) (a b : Head) : Prop :=
  ∃ e : Example, e.datum.language = g ∧ e.Accepted ∧ [a, b] <:+: e.heads

/-- The pairs the evidence of all languages gives. -/
def Attested (a b : Head) : Prop :=
  ∃ e : Example, e.Accepted ∧ [a, b] <:+: e.heads

theorem attested_iff_exists_attestedIn {a b : Head} : Attested a b ↔ ∃ g, AttestedIn g a b :=
  ⟨fun ⟨e, h⟩ ↦ ⟨_, e, rfl, h⟩, fun ⟨_, e, _, h⟩ ↦ ⟨e, h⟩⟩

/-- A transitive relation contains the attested pairs iff the heads of every accepted example rise
in it. -/
theorem attested_le_iff {s : Head → Head → Prop} [IsTrans Head s] :
    Attested ≤ s ↔ ∀ e : Example, e.Accepted → e.heads.Pairwise s := by
  simp_rw [← List.isChain_iff_pairwise, List.isChain_iff_forall_rel_of_append_cons_cons]
  refine ⟨fun h e he a b l₁ l₂ hl ↦ h a b ⟨e, he, l₁, l₂, by simp [hl]⟩, ?_⟩
  rintro h a b ⟨e, he, l₁, l₂, hl⟩
  exact h e he (l₁ := l₁) (l₂ := l₂) (by simp [← hl])

/-- The hierarchy fits the evidence. -/
theorem attested_le_lt : Attested ≤ ((· < ·) : Head → Head → Prop) :=
  attested_le_iff.2 (by decide +kernel)

/-- One order of the heads fits the evidence of every language. -/
theorem exists_isLinearOrder_forall_attestedIn_le :
    ∃ s : Head → Head → Prop, IsLinearOrder Head s ∧ ∀ g, AttestedIn g ≤ s :=
  ⟨(· ≤ ·), inferInstance,
    fun g a b h ↦ (attested_le_lt a b (attested_iff_exists_attestedIn.2 ⟨g, h⟩)).le⟩

/-! ### What the evidence settles -/

instance : IsPartialOrder Head (Relation.ReflTransGen Attested) where
  refl _ := .refl
  trans _ _ _ := .trans
  antisymm := (exists_isLinearOrder_iff.1
    ⟨((· ≤ ·) : Head → Head → Prop), inferInstance, fun a b h ↦ (attested_le_lt a b h).le⟩).antisymm

/-- The evidence settles that `a` is below `b` iff `a` is below `b` in every linear order that
fits. -/
theorem reflTransGen_attested_iff {a b : Head} : Relation.ReflTransGen Attested a b ↔
    ∀ s : Head → Head → Prop, IsLinearOrder Head s → Attested ≤ s → s a b := by
  refine rel_iff_forall_isLinearOrder.trans (forall₂_congr fun s _ ↦ ?_)
  exact imp_congr_left ⟨fun h a b hab ↦ h a b (.single hab),
    fun h a b hab ↦ Relation.reflTransGen_iff_forall_total.1 hab s inferInstance inferInstance h⟩

/-- If every accepted example that has a head of `S` has only heads of `S` above it, nothing in `S`
is settled to be below a head outside `S`. -/
theorem not_reflTransGen_attested {S : List Head} {a b : Head}
    (hS : ∀ e : Example, e.Accepted → e.heads.Pairwise fun x y ↦ x ∈ S → y ∈ S)
    (ha : a ∈ S) (hb : b ∉ S) : ¬ Relation.ReflTransGen Attested a b := fun h ↦
  have : IsPreorder Head fun x y ↦ x ∈ S → y ∈ S :=
    { refl := fun _ ↦ id, trans := fun _ _ _ h h' ↦ h' ∘ h }
  hb (Relation.reflTransGen_iff_forall_total.1 h _ this ⟨fun _ _ ↦ by tauto⟩
    (attested_le_iff.2 hS) ha)

/-- The evidence leaves the order of volitional modality and perfect aspect open. -/
theorem not_reflTransGen_modVolitional_aspPerfect :
    ¬ Relation.ReflTransGen Attested .modVolitional .aspPerfect ∧
      ¬ Relation.ReflTransGen Attested .aspPerfect .modVolitional :=
  ⟨not_reflTransGen_attested (S := [.modVolitional, .aspFrequentativeI, .aspRepetitiveI,
      .aspHabitual, .modPossibility, .modNecessity, .moodIrrealis, .tFuture, .tPast,
      .modEpistemic, .moodEvidential, .moodEvaluative, .moodSpeechAct])
      (by decide +kernel) (by decide) (by decide),
    not_reflTransGen_attested (S := [.aspPerfect, .aspContinuative, .aspTerminative, .tAnterior,
      .aspCelerativeI, .aspFrequentativeI, .aspRepetitiveI, .aspHabitual, .tFuture, .tPast,
      .modEpistemic, .moodEvidential, .moodEvaluative, .moodSpeechAct])
      (by decide +kernel) (by decide) (by decide)⟩

end Cinque1999
