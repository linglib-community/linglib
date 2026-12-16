/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Prosody.Mora
public import Linglib.Data.Examples.Hayes1989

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

The attested changes are derived from the paper's own forms. A language contributes the number of
morae its closed syllables may have and the side from which it fills an empty mora, and a word
contributes the segment that is lost or becomes a glide. The derived form is the form the paper
prints, whether or not it has a long segment.

## Implementation notes

Every step of a derivation adds or removes lines and leaves the tiers as they are, so the number of
morae is the same throughout by construction. A lost segment stays on its tier with no line.
The paper leaves the side of filling to each language, the preceding vowel in Latin and the
following consonant in Ilokano.

Segments are the letters of the paper's transcription, so that a derived form is compared with the
word as printed, less its stress, hyphens and syllable breaks. The features of segments play no
role.

In the paper a consonant before the vowel is linked to the syllable and one after it to a mora, so
the segments linked to a syllable directly are its onset. That they precede the rhyme is a condition
on forms here and not part of No Crossing, since an account that links a coda to the syllable does
not share it. It is what makes the deletion of a syllable without a vowel necessary in Middle
English: the stranded mora of *ta.lə* is closed to the vowel of *ta* while *l* is the onset of its
syllable.

The division of a word into syllables is given, and so are the consonants that become an onset
after the change: the *d* of Greek *oːdos* and the consonant and glide of Ilokano *baggyen*. The
paper's syllabification yields both. The other consonants left without a syllable join the last
mora.

The rows not derived are the Ilokano ones where a geminate is trimmed or does not arise, the two
stages of German without loss, and the two schematic rows for unattested changes, which the
asymmetries cover.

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

/-- Onsets come first: the segments linked to a syllable directly precede those of its morae. -/
def OnsetFirst : Prop :=
  ∀ ⦃s i m j⦄, X.Link .syllable .segment s i → X.Link .syllable .mora s m →
    X.Link .mora .segment m j → i < j

instance : Decidable (OnsetFirst X) :=
  decidable_of_iff (∀ a ∈ X.lines .syllable .segment, ∀ b ∈ X.lines .syllable .mora, a.1 = b.1 →
      ∀ c ∈ X.lines .mora .segment, b.2 = c.1 → a.2 < c.2)
    ⟨fun h _ _ _ _ h₁ h₂ h₃ ↦ h _ h₁ _ h₂ rfl _ h₃ rfl, by
      rintro h ⟨s, i⟩ h₁ ⟨_, m⟩ h₂ rfl ⟨_, j⟩ h₃ rfl
      exact h h₁ h₂ h₃⟩

/-- Segment `i` can lengthen into mora `m`: the mora is stranded, the segment is linked, and a line
joins them without crossing another or placing a segment of the rhyme before the onset. -/
structure CanLengthen (m i : ℕ) : Prop where
  stranded : m ∈ stranded X
  length_pos : 0 < length X i
  noCrossing : (toStructure (X.addLine .mora .segment m i)).NoCrossing
  onsetFirst : OnsetFirst (X.addLine .mora .segment m i)

instance (m i : ℕ) : Decidable (CanLengthen X m i) :=
  decidable_of_iff (m ∈ stranded X ∧ 0 < length X i ∧ OnsetFirst (X.addLine .mora .segment m i) ∧
      (toStructure (X.addLine .mora .segment m i)).NoCrossing)
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₄, h₃⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₄, h₃⟩⟩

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

/-- A stranded mora of a syllable with an onset cannot lengthen the onset or anything before it. The
mora is open to the preceding vowel only when it has left the syllable. -/
theorem not_canLengthen_of_le_onset (hc : X.Link .syllable .segment s c)
    (hm : X.Link .syllable .mora s m) (hvc : v ≤ c) : ¬ CanLengthen X m v := fun h ↦ by
  refine not_lt.2 hvc (h.onsetFirst (AR.link_addLine.2 (.inl hc)) (AR.link_addLine.2 (.inl hm))
    (AR.link_addLine.2 (.inr ?_)))
  exact ⟨by decide, hm.lt_right, h.lt_length, .inl ⟨rfl, rfl, rfl, rfl⟩⟩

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

-- (75): Persian light, heavy, superheavy and ultraheavy syllables
theorem weight_persian :
    [syllable 3 ['b'] 'e' 1 [], syllable 3 ['t'] 'a' 2 [], syllable 3 ['b'] 'æ' 1 ['d'],
      syllable 3 ['t'] 'a' 2 ['b'], syllable 3 ['d'] 'æ' 1 ['s', 't'],
      syllable 3 ['d'] 'a' 2 ['š', 't']].map (weight · 0) = [1, 2, 2, 3, 3, 3] := by
  simp [weight_syllable]

/-- The form *ə.la* after the loss of its first vowel. -/
def la : MoraicForm Char :=
  parasiticDelinking (lose (syllable 2 [] 'ə' 1 [] * syllable 2 ['l'] 'a' 1 []) 0)

-- (56), (66): only the consonant lengthens
theorem la_canLengthen : ∀ j < 3, CanLengthen la 0 j ↔ j = 1 := by decide

/-- The crossing of (66) is between a line of a mora and a line of a syllable, which the
No-Crossing Constraint on pairs of tiers permits. -/
theorem la_noCrossing : (la.addLine .mora .segment 0 2).NoCrossing := by decide

/-- The form *tal.pə* after the loss of its last vowel. -/
def talp : MoraicForm Char :=
  parasiticDelinking (lose (syllable 2 ['t'] 'a' 1 ['l'] * syllable 2 ['p'] 'ə' 1 []) 4)

-- (68): the consonant could lengthen and the vowel could not
theorem talp_canLengthen : ∀ j < 5, CanLengthen talp 2 j ↔ j = 2 := by decide

/-- The form *ta.lə* after the loss of its last vowel. -/
def tal : MoraicForm Char :=
  lose (syllable 2 ['t'] 'a' 1 [] * syllable 2 ['l'] 'ə' 1 []) 3

-- (24)–(25): nothing lengthens until the second syllable is gone, and then the vowel does
theorem tal_canLengthen : (∀ j < 4, ¬ CanLengthen tal 1 j) ∧
    ∀ j < 4, CanLengthen (parasiticDelinking tal) 1 j ↔ j = 1 := by decide

/-! ### Derivations -/

/-- The side from which a language fills an empty mora. -/
inductive Side
  | left | right

/-- The side of each language: the following consonant in Ilokano and Luganda, and the preceding
vowel in the others. -/
def side (l : Glottocode) : Side :=
  if l = "ilok1237" ∨ l = "gand1255" then .right else .left

/-- The greatest number of morae that a coda gives a syllable: three in Proto-Germanic, two in the
others. -/
def limit (l : Glottocode) : ℕ := if l = "germ1287" then 3 else 2

/-- A change to a segment: its loss, or its change into a glide, which removes it from its mora. -/
inductive Change
  | loss (i : ℕ)
  | glide (i : ℕ)

/-- The segment a change affects. -/
def Change.segment : Change → ℕ
  | .loss i | .glide i => i

/-- The segment a change loses. -/
def Change.lost : Change → Option ℕ
  | .loss i => some i
  | .glide _ => none

/-- A word with its change. -/
structure Derivation where
  /-- The syllables: onset, nucleus, morae of the nucleus, coda. -/
  word : List (List Char × Char × ℕ × List Char)
  /-- The change. -/
  change : Change
  /-- The syllables and segments of the onsets formed after the change. -/
  onsets : List (ℕ × ℕ) := []

/-- The form before the change. -/
def Derivation.input (D : Derivation) (l : Glottocode) : MoraicForm Char :=
  (D.word.map fun (o, v, n, c) ↦ syllable (limit l) o v n c).prod

/-- The segments that can lengthen into mora `m`. -/
def targets (X : MoraicForm Char) (m : ℕ) : List ℕ :=
  (List.range (X.word .segment).length).filter (CanLengthen X m ·)

/-- Compensatory lengthening: the first stranded mora is filled from the given side. -/
def fill (X : MoraicForm Char) (d : Side) : MoraicForm Char :=
  (((List.range (X.word .mora).length).find? (· ∈ stranded X)).bind fun m ↦
    (match d with
      | .left => (targets X m).head?
      | .right => (targets X m).getLast?).map (X.addLine .mora .segment m)).getD X

/-- Segment `i` becomes part of the onset of syllable `s`. -/
def toOnset (X : MoraicForm Char) (p : ℕ × ℕ) : MoraicForm Char :=
  (lose X p.2).addLine .syllable .segment p.1 p.2

/-- The segments without a line, apart from a lost one, join the last mora. -/
def adjoin (X : MoraicForm Char) (lost : Option ℕ) : MoraicForm Char :=
  ((List.range (X.word .segment).length).filter fun i ↦ length X i = 0 ∧ some i ≠ lost).foldl
    (fun Y ↦ Y.addLine .mora .segment ((X.word .mora).length - 1)) X

/-- The form after the change: the syllable that lost its nucleus loses its lines, onsets are
formed, the stranded mora is filled, and the remaining segments are adjoined. -/
def Derivation.output (D : Derivation) (l : Glottocode) : MoraicForm Char :=
  adjoin (fill (D.onsets.foldl toOnset (parasiticDelinking
    (lose (D.input l) D.change.segment))) (side l)) D.change.lost

/-- The letter of a high or mid vowel that has become a glide. -/
def glide : Char → Char
  | 'i' => 'y'
  | 'o' => 'w'
  | c => c

/-- The segments of a form with their lengths, without a lost one. -/
def surface (X : MoraicForm Char) (c : Option Change) : List (Char × ℕ) :=
  (List.zipIdx (X.word .segment)).filterMap fun (x, i) ↦ match c with
    | some (.loss j) => if i = j then none else some (x, length X i)
    | some (.glide j) => some (if i = j then glide x else x, length X i)
    | none => some (x, length X i)

/-- The segments of a printed word with their lengths: a length mark or a repeated letter adds one,
and stress, hyphens, syllable breaks and the asterisk are passed over. -/
def read (w : List Char) : List (Char × ℕ) :=
  (w.foldl (init := []) fun acc c ↦
    let c := match c with
      | 'á' => 'a' | 'é' => 'e' | 'ó' => 'o' | 'ú' => 'u' | c => c
    if c = '*' ∨ c = '-' ∨ c = '.' then acc else
    match acc with
    | (d, n) :: r => if c = 'ː' ∨ c = d then (d, n + 1) :: r else (c, 1) :: acc
    | [] => [(c, 1)]).reverse

/-- The derivation of each example, if it has one. -/
def derivation : Examples.Example → Option Derivation
  | .ex12b1 => some ⟨[(['k'], 'a', 1, ['s']), (['n'], 'u', 1, ['s'])], .loss 2, []⟩
  | .ex12b2 => some ⟨[(['k'], 'o', 1, ['s']), (['m'], 'i', 1, ['s'])], .loss 2, []⟩
  | .ex12b3 => some ⟨[(['f'], 'i', 1, []), (['d'], 'e', 1, ['s']), (['l'], 'i', 1, []),
      ([], 'a', 1, [])], .loss 4, []⟩
  | .ex14a => some ⟨[(['s', 'm'], 'e', 1, []), (['r'], 'e', 1, []), ([], 'o', 2, [])], .loss 0, []⟩
  | .ex14b => some ⟨[(['s', 'n'], 'u', 1, []), (['r'], 'u', 1, ['s'])], .loss 0, []⟩
  | .ex14c => some ⟨[(['s', 'l'], 'u', 2, []), (['b', 'r'], 'i', 1, []), (['k'], 'u', 1, ['s'])],
      .loss 0, []⟩
  | .ex19a => some ⟨[(['w'], 'o', 1, ['i']), (['k'], 'o', 1, ['s'])], .loss 0, []⟩
  | .ex19b => some ⟨[(['n'], 'e', 1, []), (['w'], 'o', 1, ['s'])], .loss 2, []⟩
  | .ex19c => some ⟨[([], 'o', 1, ['d']), (['w'], 'o', 1, ['s'])], .loss 2, [(1, 1)]⟩
  | .tale => some ⟨[(['t'], 'a', 1, []), (['l'], 'ə', 1, [])], .loss 3, []⟩
  | .ex27a1 => some ⟨[(['l'], 'u', 1, []), (['t'], 'o', 1, []), ([], 'e', 1, ['n'])], .glide 3,
      [(2, 2), (2, 3)]⟩
  | .ex27a4 => some ⟨[(['b'], 'a', 1, []), (['g'], 'i', 1, []), ([], 'e', 1, ['n'])], .glide 3,
      [(2, 2), (2, 3)]⟩
  | .ex46 => some ⟨[(['p'], 'a', 1, []), (['s'], 'i', 1, []), ([], 'ə', 1, ['n', 's'])], .glide 3,
      [(2, 2), (2, 3)]⟩
  | .ex55a => some ⟨[([], 'a', 1, ['i']), (['k'], 'a', 1, [])], .loss 1, []⟩
  | .turkish1 => some ⟨[(['s'], 'a', 1, ['v']), (['m'], 'a', 1, ['k'])], .loss 2, []⟩
  | .turkish2 => some ⟨[(['d'], 'a', 1, []), (['v'], 'u', 1, ['l'])], .loss 2, []⟩
  | .ex73a => some ⟨[(['s'], 'u', 1, ['l']), (['t'], 'a', 1, []), (['l'], 'i', 1, [])], .loss 2, []⟩
  | .ex73b => some ⟨[(['s'], 'u', 1, ['l', 't']), (['n'], 'ɨ', 1, [])], .loss 2, []⟩
  | .ex74 => some ⟨[(['θ'], 'a', 1, ['ŋ', 'x']), (['t'], 'a', 1, [])], .loss 2, []⟩
  | .ex76c => some ⟨[(['s', 'p', 'r'], 'e', 2, []), (['k'], 'ə', 1, [])], .loss 5, []⟩
  | .ex27b1 | .ex27c2 | .ex27d1 | .ex28 | .ex42 | .ex57 | .ex61 | .ex76a | .ex76b => none

/-- The form derived for an example is a form the paper prints for it, and its input begins with
one. -/
theorem output_mem_printed (x : Examples.Example) : ∀ D ∈ derivation x,
    surface (D.output x.datum.language) (some D.change) ∈
        x.datum.glossedWords.map (read ·.word) ∧
      ∃ w ∈ x.datum.glossedWords, read w.word <+: surface (D.input x.datum.language) none := by
  cases x <;> decide

end Hayes1989
