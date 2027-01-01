/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Verb.Defs
public import Linglib.Syntax.Category.Verb.Diathesis.Basic
public import Linglib.Morphology.Morph.Basic

/-!
# Voice

A *voice* relates an initial and a derived diathesis of a verb's participants. It also records
its *pivot*, the syntactically privileged derived term, and its *marker*, the morphs coding it on
the verb. We define the voices by where they place each participant, and when a voice relates
two diatheses of a verb. Classifying a voice by its type of voice alternation needs the
constructions of its two diatheses and is done separately.

## Main definitions

* `Voice`: an initial and a derived diathesis, with a pivot and a marker.
* `Voice.of`: the voice with given frames and links.
* `Voice.image`, `Voice.preimages`, `Voice.newSlots`: the participants of a voice.
* `Voice.marked`: the voice with a marker.
* `Voice.refl`: the trivial voice of a frame with itself.
* `Voice.passive`, `antipassive`, `anticausative`, `causative`, `reflexive`, `applicative`,
  `patientVoice`, `obliqueVoice`, `leaveImplicit`: the voices.
* `Voice.Extends`: a linking of participants to slots extending another along a voice.
* `Voice.Relates`, `Verb.Alternates`: a voice relating two diatheses of a verb.
* `Verb.formIn`, `Verb.Marks`: the verb's form in a diathesis, and a voice the verb's form marks.

## Implementation notes

* Participants are numbered as a verb's are: those of the initial frame's slots in order, then
  those the voice adds. A participant the derived diathesis leaves out is suppressed.

## References

* [comrie-1989]
* [creissels-2024]
* [dixon-1994]
* [dixon-aikhenvald-2000]
* [fillmore-1986]
* [levin-1993]
* [song-1996]
-/

@[expose] public section

/-- A voice relates an initial and a derived diathesis of its participants, privileges a slot of
the derived diathesis as its pivot, and is coded by a marker on the verb; its classification is
computed from the two diatheses. -/
structure Voice where
  /-- The number of participants. -/
  arity : ℕ
  /-- The initial diathesis. -/
  initial : Diathesis arity
  /-- The derived diathesis, which leaves out the participants the voice suppresses. -/
  derived : Diathesis arity
  /-- The syntactically privileged term of the derived construction is by default its first core
  slot (S or A), unless a symmetrical voice selects another, and is `none` for an impersonal
  construction ([creissels-2024] §8.1.7). -/
  pivot : Option ArgumentFrame.Slot := derived.coreSlots.head?
  /-- The morphs (affixes or an auxiliary) coding the voice on the verb, in surface order; empty
      for a zero-marked or an unmarked voice. -/
  marker : List Morphology.Morph := []
  deriving DecidableEq, Repr

namespace Voice

open ArgumentFrame (Slot)

/-- The voice from frame `fr` to frame `gr`. Its participants are those of the slots of `fr`, in
order, followed by those the voice adds; `links` gives each participant's slot in `gr`, or `none`
if `gr` leaves it out. -/
def of (fr gr : ArgumentFrame) (links : List (Option Slot)) : Voice where
  arity := links.length
  initial := { fr with links := .ofFn fun i ↦ fr.slots[i.val]? }
  derived := { gr with links := ⟨links.toArray, List.size_toArray⟩ }

variable (v : Voice)

/-! ### The participants of a voice -/

/-- The derived slot of the participant of an initial slot. -/
def image (s : Slot) : Option Slot := (v.initial.participantAt s).bind v.derived.links.get

/-- The initial slots whose participant occupies a derived slot. -/
def preimages (t : Slot) : List Slot := v.initial.slots.filter fun s ↦ v.image s == some t

/-- A slot of the initial frame corresponds to the slot listed at its place. -/
theorem image_of_eq_some_iff {fr gr : ArgumentFrame} {l : List (Option Slot)} {s t : Slot} :
    (of fr gr l).image s = some t ↔ ∃ i : ℕ, fr.slots[i]? = some s ∧ l[i]? = some (some t) := by
  have hget (i : Fin (of fr gr l).arity) :
      (of fr gr l).initial.links.get i = fr.slots[i.val]? := by
    simp [of, Vector.get]
  have hget' (i : Fin (of fr gr l).arity) :
      (of fr gr l).derived.links.get i = l[i.val]'i.2 := by
    simp [of, Vector.get]
  simp only [image, Option.bind_eq_some_iff, Diathesis.participantAt]
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨i, (hget i).symm.trans (by simpa using List.find?_some hi),
      List.getElem?_eq_some_iff.2 ⟨i.2, (hget' i).symm.trans ht⟩⟩
  · rintro ⟨i, hs, ht⟩
    obtain ⟨hi, ht⟩ := List.getElem?_eq_some_iff.1 ht
    refine ⟨⟨i, hi⟩, List.find?_eq_some_iff_getElem.2
      ⟨by simpa using (hget ⟨i, hi⟩).trans hs, i, by rw [List.length_finRange]; exact hi,
        by ext; simp, fun j hj ↦ ?_⟩, (hget' _).trans ht⟩
    simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
    intro h
    have h : fr.slots[j]? = some s := (hget _).symm.trans h
    exact hj.ne ((fr.nodup_slots.getElem?_inj
      (List.getElem?_eq_some_iff.1 h).1).1 (h.trans hs.symm))

/-- The derived slots of the participants the voice adds. -/
def newSlots : List Slot :=
  (List.finRange v.arity).filterMap fun i ↦
    if v.initial.links.get i = none then v.derived.links.get i else none

/-! ### Marking -/

/-- The voice with the given marker. A language file states a voice with its marker, as in
`Voice.passive.marked [.suff "x"]`; the bare constants are unmarked. -/
def marked (ms : List Morphology.Morph) : Voice := { v with marker := ms }

@[simp] theorem marker_marked (ms : List Morphology.Morph) : (v.marked ms).marker = ms := rfl

variable {v}

/-! ### The trivial voice -/

/-- The trivial voice of a frame with itself is the initial construction of a system. -/
def refl (fr : ArgumentFrame) : Voice := of fr fr (fr.slots.map some)

theorem derived_refl (fr : ArgumentFrame) : (refl fr).derived = (refl fr).initial := by
  simp only [refl, of, Diathesis.mk.injEq, true_and, and_true]
  ext m hm
  simp only [List.length_map] at hm
  simp [List.getElem?_eq_getElem hm]

/-! ### The voices -/

open ArgumentFrame.Slot

/-- The active is the initial transitive construction. -/
def active : Voice := refl .np

/-- The agent voice of a symmetrical system, with the agent the pivot, is the active. -/
abbrev agentVoice : Voice := active

/-- The passive of a frame with a complement (by default the transitive frame). It makes the first
complement the subject and pivot, and denucleativizes the external argument while keeping it in
participant structure at position `a`: implied by default, and an oblique in a long passive
([creissels-2024] §8.3.2.1). -/
def passive (fr : ArgumentFrame := .np) (a : ArgumentFrame.Position := .implicit) : Voice :=
  of fr ⟨some .nominal, fr.complements.tail ++ [a]⟩ <|
    some (complement (fr.complements.length - 1)) :: some external ::
      (List.range (fr.complements.length - 1)).map (some ∘ complement)

/-- The passive moves the first complement to the subject, the other complements up by one, and the
subject after them. -/
theorem image_passive_eq_some_iff {a q p : ArgumentFrame.Position}
    {ps : List ArgumentFrame.Position} {s t : Slot} :
    (passive ⟨some q, p :: ps⟩ a).image s = some t ↔
      s = .external ∧ t = .complement ps.length ∨ s = .complement 0 ∧ t = .external ∨
        ∃ j < ps.length, s = .complement (j + 1) ∧ t = .complement j := by
  simp only [passive, image_of_eq_some_iff, ArgumentFrame.slots]
  constructor
  · rintro ⟨_ | _ | i, h, h'⟩ <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨j + 2, by simp [hj]⟩

/-- The impersonal passive denucleativizes the external argument as the passive does but leaves
the complements in place, with no subject. The initial P keeps its coding and the derived
construction has no pivot ([creissels-2024] §8.3.2.2). Applied to an intransitive frame, it
denucleativizes the S (§8.3.2.4). -/
def impersonalPassive (fr : ArgumentFrame := .np) : Voice :=
  { of fr ⟨none, fr.complements ++ [.implicit]⟩ <|
      some (complement fr.complements.length) ::
        (List.range fr.complements.length).map (some ∘ complement) with pivot := none }

/-- The antipassive denucleativizes the initial P and makes the initial A the S of an
intransitive construction ([creissels-2024] §8.3.2.3). The derived construction has the initial
P at position `p`: an oblique by default, an implicit argument, or an incorporated noun
(§10.2). -/
def antipassive (p : ArgumentFrame.Position := .adpositional) : Voice :=
  of .np ⟨some .nominal, [p]⟩ [some external, some (complement 0)]

/-- The voice that leaves the `i`-th complement of `fr` unexpressed but implied, with
interpretation `a`; every participant keeps its slot. Examples are Fillmore's null complements and
Levin's unexpressed object alternations. -/
def leaveImplicit (fr : ArgumentFrame) (i : ℕ) (a : Finset ImplicitInterp := Finset.univ) :
    Voice :=
  of fr (fr.leaveImplicit i a) (fr.slots.map some)

theorem image_leaveImplicit_eq_some_iff {fr : ArgumentFrame} {i : ℕ} {a : Finset ImplicitInterp}
    {s t : Slot} :
    (leaveImplicit fr i a).image s = some t ↔ s ∈ fr.slots ∧ s = t := by
  simp only [leaveImplicit, image_of_eq_some_iff, List.getElem?_map, Option.map_eq_some_iff,
    Option.some.injEq, exists_eq_right, List.mem_iff_getElem?]
  exact ⟨fun ⟨j, h, h'⟩ ↦ ⟨⟨j, h⟩, Option.some.inj (h.symm.trans h')⟩,
    fun ⟨⟨j, h⟩, e⟩ ↦ ⟨j, h, e ▸ h⟩⟩

/-- The anticausative suppresses the initial A from participant structure and makes the
initial P the S of an intransitive construction, [creissels-2024]'s decausativization
(§8.3.1.2). -/
def anticausative : Voice := of .np .intransitive [none, some external]

/-- The causative nucleativizes a causer as the A of a transitive construction whose P is the
initial S ([creissels-2024] §8.3.1.1). -/
def causative : Voice := of .intransitive .np [some (complement 0), some external]

/-- The reflexive cumulates the initial A and P in one S, an individual bearing both roles
([creissels-2024] §8.3.3). The object is left implicit, understood as the subject itself. -/
def reflexive : Voice := leaveImplicit .np 0 {.reflexive}

/-- The reciprocal cumulates the initial A and P in one S, a group whose members bear both roles
toward one another ([creissels-2024] §8.3.3). The object is left implicit, understood as the
subject's members. -/
def reciprocal : Voice := leaveImplicit .np 0 {.reciprocal}

/-- The applicative nucleativizes an applied participant as a second P beside the initial A
and P ([creissels-2024] §8.3.5). -/
def applicative : Voice :=
  of .np .np_np [some external, some (complement 0), some (complement 1)]

/-- The patient voice of a symmetrical system leaves the transitive construction unchanged and
makes the patient the pivot ([creissels-2024] §8.5.1). -/
def patientVoice : Voice := { refl .np with pivot := some (complement 0) }

/-- An oblique voice of a multiple symmetrical system leaves the transitive construction with
an oblique marking a case of type `r` unchanged and makes the oblique the pivot
([creissels-2024] §8.5.2). -/
def obliqueVoice (r : Case.Kind) : Voice :=
  { refl ⟨some .nominal, [.nominal, .adpositional {r}]⟩ with pivot := some (complement 1) }

/-! ### Alternating verbs -/

section Extends

variable {α : Type*} (v) (l l' : α → Option Slot)

/-- A linking `l'` of participants to slots extends the linking `l` along the voice when it
moves each participant of `l` along the voice's map of slots, and puts a participant with no slot
in `l`, if anywhere, at a slot the voice adds. -/
def Extends : Prop :=
  ∀ a, (∀ s ∈ l a, l' a = v.image s) ∧ (l a = none → ∀ t ∈ l' a, t ∈ v.newSlots)

instance [Fintype α] : Decidable (v.Extends l l') :=
  inferInstanceAs (Decidable (∀ _, _ ∧ _))

end Extends

section Relates

variable {n : ℕ} (c d : Diathesis n)

/-- A voice relates two diatheses `c` and `d` of a verb when their frames are at most its initial
and derived frames and the linking of `d` extends that of `c` along the voice. -/
def Relates : Prop :=
  c.toArgumentFrame ≤ v.initial.toArgumentFrame ∧ d.toArgumentFrame ≤ v.derived.toArgumentFrame ∧
    v.Extends c.links.get d.links.get

instance : Decidable (v.Relates c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Relates

/-- The verb alternates by `v` when the voice relates two of its diatheses. -/
def _root_.Verb.Alternates (w : Verb) (v : Voice) : Prop :=
  ∃ c ∈ w.valency.diatheses, ∃ d ∈ w.valency.diatheses, v.Relates c d

/-- Deciding the alternation skips a diathesis whose frame is not at most the initial one before
looking for a derived one. -/
instance (w : Verb) (v : Voice) : Decidable (w.Alternates v) :=
  decidable_of_iff (∃ c ∈ w.valency.diatheses, c.toArgumentFrame ≤ v.initial.toArgumentFrame ∧
      ∃ d ∈ w.valency.diatheses, v.Relates c d)
    ⟨fun ⟨c, hc, _, d, hd, h⟩ ↦ ⟨c, hc, d, hd, h⟩, fun ⟨c, hc, d, hd, h⟩ ↦ ⟨c, hc, h.1, d, hd, h⟩⟩

/-- The verb's form in a diathesis, the citation form unless the diathesis has its own. -/
def _root_.Verb.formIn (w : Verb) {n : ℕ} (d : Diathesis n) : List Morphology.Morph :=
  d.form.getD w.morphs

/-- The verb's form marks `v`: the voice relates two of its diatheses, and the derived one's form
is the initial one's with the voice's marker added. -/
def _root_.Verb.Marks (w : Verb) (v : Voice) : Prop :=
  ∃ c ∈ w.valency.diatheses, ∃ d ∈ w.valency.diatheses, v.Relates c d ∧
    (w.formIn c).Sublist (w.formIn d) ∧ (w.formIn d).Perm (w.formIn c ++ v.marker)

instance (w : Verb) (v : Voice) : Decidable (w.Marks v) :=
  inferInstanceAs (Decidable (∃ c ∈ w.valency.diatheses, ∃ d ∈ w.valency.diatheses, _ ∧ _ ∧ _))

theorem _root_.Verb.Marks.alternates {w : Verb} {v : Voice} (h : w.Marks v) : w.Alternates v :=
  let ⟨c, hc, d, hd, hr, _⟩ := h
  ⟨c, hc, d, hd, hr⟩

end Voice
