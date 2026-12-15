/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Prosody.Mora
public import Linglib.Phonology.Segmental.PHOIBLE

/-!
# Hayes (1989): Compensatory Lengthening in Moraic Phonology

Compensatory lengthening is the lengthening of one segment when another is lost. Hayes argues that
what is compensated for is a mora: the loss of a segment strands the mora that dominated it, and
another segment fills the mora. We state lengthening as a relation on moraic forms. Segment `i`
can lengthen into mora `m` when `m` is stranded, `i` is already part of a syllable or a mora, and
the line from `m` to `i` crosses no other.

Two gaps in the typology follow for every form. The loss of an onset lengthens nothing, because
an onset bears no mora. The loss of a vowel never lengthens the vowel of the following syllable,
because the new line would cross the line to the onset of that syllable. The loss of a
coda consonant strands a mora only in a language where the consonant has one of its own, so
lengthening presupposes a distinction of syllable weight, and in a doubly closed syllable it
presupposes syllables of three morae.

The attested types are derived on the paper's own forms: the loss of a coda consonant in Latin, the
double flop of Ancient Greek, the vowel loss of Middle English and the gemination of Ilokano.

## Implementation notes

Every step of a derivation adds or removes lines and leaves the tiers as they are, so the number of
morae is the same throughout by construction. A lost segment stays on its tier with no line.
Which of the possible lengthenings a language makes is the choice of that language; the paper
gives a rule of spreading from the left for Latin and from the right for Ilokano.

In the paper a mora that has lost its vowel is open to the vowel of the preceding syllable only
once its own syllable is gone. No Crossing on the prosodic structure does not require this, since a
syllable is unordered with respect to its own morae, so the derivation of Middle English is stated
with the syllable gone and no claim is made about the form where it remains.

Syllables are given by their onset, nucleus and coda, and the division of a word into syllables is
taken from the paper.

## TODO

* The trimming of Ilokano geminates by sonority, and the loss of unsyllabified consonants.
* The comparison with X theory.

## References

* [hayes-1989]
-/

@[expose] public section

namespace Hayes1989

open Autosegmental Prosody Prosody.MoraicForm

universe u

section General

variable {α : Type u} (X : MoraicForm α)

/-! ### The operations -/

/-- The loss of segment `i`, which removes its lines. -/
def lose (i : ℕ) : MoraicForm α := X.detach .segment (· = i)

/-- (23): a syllable none of whose morae has a segment loses its lines. -/
def parasiticDelinking : MoraicForm α :=
  X.detach .syllable fun s ↦ ∀ m ∈ moraeOf X s, moraSpan X m = ∅

/-- The length of segment `i`, its number of lines. -/
def length (i : ℕ) : ℕ :=
  ((Finset.range (X.word .mora).length).filter (X.Link .mora .segment · i)).card +
    ((Finset.range (X.word .syllable).length).filter (X.Link .syllable .segment · i)).card

/-- Segment `i` can lengthen into mora `m`: the mora is stranded, the segment is linked, and a line
joins them without crossing. -/
structure CanLengthen (m i : ℕ) : Prop where
  stranded : m ∈ stranded X
  length_pos : 0 < length X i
  noCrossing : (toStructure (X.addLine .mora .segment m i)).NoCrossing

instance (m i : ℕ) : Decidable (CanLengthen X m i) :=
  decidable_of_iff (m ∈ stranded X ∧ 0 < length X i ∧
      (toStructure (X.addLine .mora .segment m i)).NoCrossing)
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

variable {X} {m n s i c v : ℕ}

theorem CanLengthen.lt_length (h : CanLengthen X m i) : i < (X.word .segment).length := by
  have := h.length_pos
  simp only [length, Nat.add_pos_iff_pos_or_pos, Finset.card_pos] at this
  obtain ⟨_, h⟩ | ⟨_, h⟩ := this <;> exact (Finset.mem_filter.1 h).2.lt_right

/-! ### The asymmetries (§5) -/

/-- In a form without stranded morae, the loss of a segment that bears no mora lengthens
nothing. -/
theorem not_canLengthen_lose_of_onset (hX : stranded X = ∅)
    (hi : ∀ m, ¬ X.Link .mora .segment m i) (m j : ℕ) : ¬ CanLengthen (lose X i) m j := fun h ↦ by
  have := h.stranded
  rw [lose, stranded_detach, hX, Finset.empty_union, Finset.mem_filter] at this
  exact hi m (mem_moraSpan.1 (this.2 ▸ Finset.mem_singleton_self i))

/-- A stranded mora to the left of a syllable cannot lengthen anything that follows the onset of
that syllable. -/
theorem not_canLengthen_of_onset_lt (hc : X.Link .syllable .segment s c)
    (hs : (moraeOf X s).Nonempty) (hm : ∀ n ∈ moraeOf X s, m < n) (hcv : c < v) :
    ¬ CanLengthen X m v := fun h ↦ by
  have := ((noCrossing_addLine_iff (mem_stranded.1 h.stranded).1 h.lt_length).1 h.noCrossing).2
    (.mora, m) (.inl rfl) (.syllable, s) c (by simp) (.inr (.inl hc))
  exact absurd (this.1 ⟨hs, hm⟩) (not_le.2 hcv)

-- (68)
/-- A stranded mora to the right of a moraic coda cannot lengthen anything that precedes the
coda. -/
theorem not_canLengthen_of_lt_coda (hc : X.Link .mora .segment n c) (hn : n < m) (hvc : v < c) :
    ¬ CanLengthen X m v := fun h ↦ by
  have := ((noCrossing_addLine_iff (mem_stranded.1 h.stranded).1 h.lt_length).1 h.noCrossing).2
    (.mora, m) (.inl rfl) (.mora, n) c (by simp) (.inr hc)
  exact absurd (this.2 ⟨rfl, hn⟩) (not_le.2 hvc)

/-! ### The weight prerequisite (§6, §7) -/

/-- The loss of the only coda consonant of a syllable with a short vowel strands a mora exactly
when the language has heavy closed syllables. -/
theorem stranded_lose_coda_iff (limit : ℕ) (onset : List α) (a b : α) :
    (stranded (lose (syllable limit onset a 1 [b]) (onset.length + 1))).Nonempty ↔
      1 < weight (syllable limit onset a 1 [b]) 0 := by
  rw [weight_syllable]
  simp only [Finset.Nonempty, mem_stranded, lose, AR.link_detach, AR.word_detach, syllable,
    AR.link_fromRel, AR.word_fromRel, List.length_replicate, List.length_append, List.length_cons,
    List.length_nil]
  constructor
  · rintro ⟨m, hm, h⟩
    have := h onset.length
    simp at this hm
    simp
    omega
  · intro h
    simp at h
    refine ⟨1, by simp; omega, fun i ↦ ?_⟩
    simp
    omega

/-- In a doubly closed syllable with a short vowel, the loss of the first coda consonant strands a
mora exactly when the syllable has three morae. -/
theorem stranded_lose_first_coda_iff (limit : ℕ) (onset : List α) (a b d : α) :
    (stranded (lose (syllable limit onset a 1 [b, d]) (onset.length + 1))).Nonempty ↔
      weight (syllable limit onset a 1 [b, d]) 0 = 3 := by
  rw [weight_syllable]
  simp only [Finset.Nonempty, mem_stranded, lose, AR.link_detach, AR.word_detach, syllable,
    AR.link_fromRel, AR.word_fromRel, List.length_replicate, List.length_append, List.length_cons,
    List.length_nil]
  constructor
  · rintro ⟨m, hm, h⟩
    have h₀ := h onset.length
    have h₂ := h (onset.length + 2)
    simp at h₀ h₂ hm
    simp
    omega
  · intro h
    simp at h
    refine ⟨1, by simp; omega, fun i ↦ ?_⟩
    simp
    omega

end General

/-! ### The forms of the paper -/

section Forms

open Phonology Data.PHOIBLE

def a : Segment := .ofChart .«a»
def e : Segment := .ofChart .«e»
def i : Segment := .ofChart .«i»
def o : Segment := .ofChart .«o»
def u : Segment := .ofChart .«u»
def schwa : Segment := .ofChart .«ə»
def ae : Segment := .ofChart .«æ»
def b : Segment := .ofChart .«b»
def d : Segment := .ofChart .«d»
def g : Segment := .ofChart .«ɡ»
def k : Segment := .ofChart .«k»
def l : Segment := .ofChart .«l»
def n : Segment := .ofChart .«n»
def p : Segment := .ofChart .«p»
def s : Segment := .ofChart .«s»
def esh : Segment := .ofChart .«ʃ»
def t : Segment := .ofChart .«t»
def w : Segment := .ofChart .«w»

-- (75): Persian light, heavy, superheavy and ultraheavy syllables
theorem weight_persian :
    [syllable 3 [b] e 1 [], syllable 3 [t] a 2 [], syllable 3 [b] ae 1 [d], syllable 3 [t] a 2 [b],
      syllable 3 [d] ae 1 [s, t], syllable 3 [d] a 2 [esh, t]].map (weight · 0) =
      [1, 2, 2, 3, 3, 3] := by
  simp [weight_syllable]

/-- Latin *kas.nus*. -/
def kasnus : MoraicForm Segment := syllable 2 [k] a 1 [s] * syllable 2 [n] u 1 [s]

-- (17): the lost *s* lengthens the preceding vowel, or in other languages the following consonant
theorem kasnus_canLengthen :
    ∀ j < 6, CanLengthen (lose kasnus 2) 1 j ↔ j = 1 ∨ j = 3 := by decide

/-- Greek *od.wos*. -/
def odwos : MoraicForm Segment := syllable 2 [] o 1 [d] * syllable 2 [w] o 1 [s]

/-- The loss of *w*, after which *d* becomes the onset of the second syllable. -/
def odos : MoraicForm Segment :=
  ((lose odwos 2).eraseLine .mora .segment 1 1).addLine .syllable .segment 1 1

-- (21): the loss of *w* strands nothing, and the resyllabification of *d* does
theorem odos_canLengthen :
    stranded (lose odwos 2) = ∅ ∧ stranded odos = {1} ∧ CanLengthen odos 1 0 := by decide

/-- Middle English *ta.lə*. -/
def tale : MoraicForm Segment := syllable 2 [t] a 1 [] * syllable 2 [l] schwa 1 []

-- (24)–(25): the mora is free once the second syllable has lost its lines, and the vowel fills it
theorem tale_canLengthen : moraeOf (parasiticDelinking (lose tale 3)) 1 = ∅ ∧
    CanLengthen (parasiticDelinking (lose tale 3)) 1 1 := by decide

/-- The form *ə.la*, the mirror image of *ta.lə*. -/
def ela : MoraicForm Segment := syllable 2 [] schwa 1 [] * syllable 2 [l] a 1 []

-- (56), (66): only the consonant lengthens
theorem ela_canLengthen :
    ∀ j < 3, CanLengthen (parasiticDelinking (lose ela 0)) 0 j ↔ j = 1 := by decide

/-- The crossing of (66) is between a line of a mora and a line of a syllable, which the
No-Crossing Constraint on pairs of tiers permits. -/
theorem ela_noCrossing :
    ((parasiticDelinking (lose ela 0)).addLine .mora .segment 0 2).NoCrossing := by decide

/-- The form *tal.pə*, with a closed first syllable. -/
def talpe : MoraicForm Segment := syllable 2 [t] a 1 [l] * syllable 2 [p] schwa 1 []

-- (68): the consonant could lengthen and the vowel could not
theorem talpe_canLengthen :
    ∀ j < 5, CanLengthen (parasiticDelinking (lose talpe 4)) 2 j ↔ j = 2 := by decide

/-- Ilokano *ba.gi.en*. -/
def bagien : MoraicForm Segment :=
  syllable 2 [b] a 1 [] * syllable 2 [g] i 1 [] * syllable 2 [] e 1 [n]

/-- Glide formation removes *i* from its mora, and *g* and *i* become the onset of the last
syllable. -/
def bagyen : MoraicForm Segment :=
  let X := parasiticDelinking (bagien.eraseLine .mora .segment 1 3)
  (X.addLine .syllable .segment 2 2).addLine .syllable .segment 2 3

-- (39)–(40), (44): the consonant lengthens, as in Ilokano, or the vowel, as in English *patience*
theorem bagyen_canLengthen : ∀ j < 6, CanLengthen bagyen 1 j ↔ j = 1 ∨ j = 2 := by decide

end Forms

end Hayes1989
