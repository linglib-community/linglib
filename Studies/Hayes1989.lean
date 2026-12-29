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

Two gaps in the typology follow. In a form where every mora has a segment, the loss of an onset
lengthens nothing, because an onset bears no mora. The loss of a vowel does not lengthen the vowel
of the following syllable when that syllable has an onset, because the new line would cross the line
to the onset. The loss of a coda consonant strands a mora only in a language where the consonant has
one of its own, so lengthening presupposes a distinction of syllable weight, and in a doubly closed
syllable it presupposes syllables of three morae.

The attested changes are derived from the paper's own forms. A language contributes the number of
morae its closed syllables may have, the side from which it fills an empty mora, and the side of the
syllable that takes in a mora whose own syllable is gone. A word contributes the segment that is
lost or becomes a glide. The derived form is the outcome the paper prints, whether or not it has a
long segment, and its syllables have as many morae as those of the source.

## Implementation notes

Every step of a derivation adds or removes lines and leaves the tiers as they are, so the morae on
the tier are the same throughout by construction. That the syllables still have them all at the end
is a theorem. A lost segment, and a syllable that has lost its nucleus, stay on their tiers without
lines. The nucleus is read off the form before the change, as the first segment on the morae of the
syllable.

Segments are the letters of the paper's transcription, so that a derived form is compared with the
word as printed, less its stress, hyphens, and syllable breaks. The features of segments play no
role.

In the paper a consonant before the vowel is linked to the syllable and one after it to a mora, so
the segments linked to a syllable directly are its onset. That they precede the rhyme is assumed
here as a condition on forms. The paper does not state it, and it is not part of No Crossing, since
an account that links a coda to the syllable does not share it. It is what makes the deletion of a
syllable without a nucleus necessary in Middle English: the stranded mora of *ta.lə* is closed to
the vowel of *ta* while *l* is the onset of its syllable.

A segment without any line cannot lengthen. The paper derives this from the maximality of
syllabification, by which the mora of *ta.lə* is filled before *l* finds a place.

The paper draws the line from a syllable to a stray mora together with the line that fills the mora.
Here it comes first, before onsets are formed. A mora joins the syllable after it only if that
syllable has no onset, for the reason that keeps *ə.la* from becoming *laː*. So *tia* becomes
*tyaː*, with *t* and *y* made an onset afterwards; the paper gives this case without a derivation.
The side of this syllable is recorded only for the languages where the paper has such a mora.

The division of a word into syllables is given, and so are the consonants that become an onset after
the change: the *d* of Greek *oːdos* and the consonant and glide of Ilokano *luttwen*. The paper's
syllabification yields both. The other consonants left without a syllable join the last mora.

Where the paper prints two outcomes for Ilokano, the one derived is the form with a geminate, which
it describes as the usual one after obstruents. The rows not derived are the Ilokano ones where a
geminate is trimmed or does not arise, the two stages of German without loss, and the two schematic
rows for unattested changes, which the asymmetries cover.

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

/-- The segments on the morae of syllable `s`. -/
def rhyme (s : ℕ) : Finset ℕ := (moraeOf X s).biUnion (moraSpan X)

/-- The nucleus of a syllable is the first segment on its morae. -/
def IsNucleus (s i : ℕ) : Prop := i ∈ rhyme X s ∧ ∀ j ∈ rhyme X s, i ≤ j

instance (s i : ℕ) : Decidable (IsNucleus X s i) := by unfold IsNucleus; infer_instance

/-- (23): a syllable whose nucleus is segment `i` loses its lines. -/
def parasiticDelinking (i : ℕ) : MoraicForm α := X.detach .syllable (IsNucleus X · i)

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
    (.mora, m) .refl (.syllable, s) c (by simp)
    (.single ⟨(by decide : MoraicTier.syllable < .segment), hc⟩)
  exact absurd (this.1 (precedes_mora_syllable_iff.2 ⟨hs, hm⟩)) (not_le.2 hcv)

-- (68)
/-- A stranded mora to the right of a moraic coda cannot lengthen anything that precedes the
coda. -/
theorem not_canLengthen_of_lt_coda (hc : X.Link .mora .segment n c) (hn : n < m) (hvc : v < c) :
    ¬ CanLengthen X m v := fun h ↦ by
  have := ((noCrossing_addLine_iff (mem_stranded.1 h.stranded).1 h.lt_length).1 h.noCrossing).2
    (.mora, m) .refl (.mora, n) c (by simp)
    (.single ⟨(by decide : MoraicTier.mora < .segment), hc⟩)
  exact absurd (this.2 ((AR.precedes_iff_lt Relation.not_transGen_lt).2 hn)) (not_le.2 hvc)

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

-- (75): Persian light, heavy, superheavy, and ultraheavy syllables
theorem weight_persian :
    [syllable 3 ['b'] 'e' 1 [], syllable 3 ['t'] 'a' 2 [], syllable 3 ['b'] 'æ' 1 ['d'],
      syllable 3 ['t'] 'a' 2 ['b'], syllable 3 ['d'] 'æ' 1 ['s', 't'],
      syllable 3 ['d'] 'a' 2 ['š', 't']].map (weight · 0) = [1, 2, 2, 3, 3, 3] := by
  simp [weight_syllable]

/-- The form *ə.la* after the loss of its first vowel. -/
def la : MoraicForm Char :=
  lose (parasiticDelinking (syllable 2 [] 'ə' 1 [] * syllable 2 ['l'] 'a' 1 []) 0) 0

-- (56), (66): only the consonant lengthens
theorem la_canLengthen : ∀ j < 3, CanLengthen la 0 j ↔ j = 1 := by decide

/-- The crossing of (66) is between a line of a mora and a line of a syllable, which the
No-Crossing Constraint on pairs of tiers permits. -/
theorem la_noCrossing : (la.addLine .mora .segment 0 2).NoCrossing := by decide

/-- The form *tal.pə* after the loss of its last vowel. -/
def talp : MoraicForm Char :=
  lose (parasiticDelinking (syllable 2 ['t'] 'a' 1 ['l'] * syllable 2 ['p'] 'ə' 1 []) 4) 4

-- (68): the consonant could lengthen and the vowel could not
theorem talp_canLengthen : ∀ j < 5, CanLengthen talp 2 j ↔ j = 2 := by decide

/-- The form *ta.lə*. -/
def tale : MoraicForm Char := syllable 2 ['t'] 'a' 1 [] * syllable 2 ['l'] 'ə' 1 []

-- (24)–(25): when the last vowel is lost, nothing lengthens unless its syllable is lost too, and
-- then the first vowel does
theorem tale_canLengthen : (∀ j < 4, ¬ CanLengthen (lose tale 3) 1 j) ∧
    ∀ j < 4, CanLengthen (lose (parasiticDelinking tale 3) 3) 1 j ↔ j = 1 := by decide

/-! ### Derivations -/

/-- A side of a mora. -/
inductive Side
  | left | right

/-- The part of the syllabification of a language that matters here. -/
structure Syllabification where
  /-- The greatest number of morae that a coda gives a syllable. -/
  limit : ℕ
  /-- The side from which an empty mora is filled. -/
  filler : Side
  /-- The side of the syllable that takes in a mora without one, where the paper has a case. -/
  host : Option Side := none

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
  /-- The syllabification of the language. -/
  language : Syllabification
  /-- The syllables: onset, nucleus, morae of the nucleus, coda. -/
  word : List (List Char × Char × ℕ × List Char)
  /-- The change. -/
  change : Change
  /-- The syllables and segments of the onsets formed after the change. -/
  onsets : List (ℕ × ℕ) := []
  /-- The place of the form before the change among the printed words. -/
  source : ℕ := 0
  /-- The place of the form after the change among the printed words. -/
  outcome : ℕ := 1

/-- The form before the change. -/
def Derivation.input (D : Derivation) : MoraicForm Char :=
  (D.word.map fun (o, v, n, c) ↦ syllable D.language.limit o v n c).prod

/-- The first mora without a segment. -/
def emptyMora (X : MoraicForm Char) : Option ℕ :=
  (List.range (X.word .mora).length).find? (· ∈ stranded X)

/-- The syllable that takes in mora `m` from the given side is the last syllable before the mora, or
the first after it if that syllable has no onset, since the line to the mora would cross the line
to the onset. A mora that has a syllable stays in it. -/
def host (X : MoraicForm Char) (d : Side) (m : ℕ) : Option ℕ :=
  let syllables := List.range (X.word .syllable).length
  if ∃ s ∈ syllables, X.Link .syllable .mora s m then none else
  match d with
  | .left => (syllables.filter fun s ↦ X.Precedes (· < ·) (.syllable, s) (.mora, m)).getLast?
  | .right => (syllables.find? fun s ↦ X.Precedes (· < ·) (.mora, m) (.syllable, s)).filter fun s ↦
      ∀ i ∈ List.range (X.word .segment).length, ¬ X.Link .syllable .segment s i

/-- The empty mora joins the syllable on the given side, if that syllable can take it in. -/
def joinHost (X : MoraicForm Char) (d : Side) : MoraicForm Char :=
  ((emptyMora X).bind fun m ↦ (host X d m).map (X.addLine .syllable .mora · m)).getD X

/-- Segment `i` lies on the given side of mora `m`: it is on an earlier mora, or it is on a later
mora or in the onset of a later syllable. -/
def Beside (X : MoraicForm Char) (m i : ℕ) : Side → Prop
  | .left => ∃ n ∈ List.range m, X.Link .mora .segment n i
  | .right => (∃ n ∈ List.range (X.word .mora).length, m < n ∧ X.Link .mora .segment n i) ∨
      ∃ s ∈ List.range (X.word .syllable).length,
        X.Link .syllable .segment s i ∧ X.Precedes (· < ·) (.mora, m) (.syllable, s)

instance (X : MoraicForm Char) (m i : ℕ) (d : Side) : Decidable (Beside X m i d) := by
  cases d <;> unfold Beside <;> infer_instance

-- (66): the stray mora of *ə.la* cannot join the following syllable, which has an onset
theorem host_la : host la .right 0 = none := by decide

/-- Compensatory lengthening: the empty mora, if there is one, is filled by a segment on the given
side that can lengthen into it. There is no result when no segment can. -/
def fill (X : MoraicForm Char) (d : Side) : Option (MoraicForm Char) :=
  match emptyMora X with
  | none => some X
  | some m => ((List.range (X.word .segment).length).find? fun i ↦
      Beside X m i d ∧ CanLengthen X m i).map (X.addLine .mora .segment m)

/-- Segment `i` becomes part of the onset of syllable `s`. -/
def toOnset (X : MoraicForm Char) (p : ℕ × ℕ) : MoraicForm Char :=
  (lose X p.2).addLine .syllable .segment p.1 p.2

/-- The segments without a line, apart from a lost one, join the last mora. -/
def adjoin (X : MoraicForm Char) (lost : Option ℕ) : MoraicForm Char :=
  ((List.range (X.word .segment).length).filter fun i ↦ length X i = 0 ∧ some i ≠ lost).foldl
    (fun Y ↦ Y.addLine .mora .segment ((X.word .mora).length - 1)) X

/-- The form after the change, if the empty mora can be filled. The syllable that loses its nucleus
loses its lines, its mora joins a neighbouring syllable, onsets are formed, the mora is filled, and
the remaining segments are adjoined. -/
def Derivation.output (D : Derivation) : Option (MoraicForm Char) :=
  let i := D.change.segment
  let X := lose (parasiticDelinking D.input i) i
  let Y := D.language.host.elim X (joinHost X)
  (fill (D.onsets.foldl toOnset Y) D.language.filler).map (adjoin · D.change.lost)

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
and stress, hyphens, syllable breaks, and the asterisk are passed over. -/
def read (w : List Char) : List (Char × ℕ) :=
  (w.foldl (init := []) fun acc c ↦
    let c := match c with
      | 'á' => 'a' | 'é' => 'e' | 'ó' => 'o' | 'ú' => 'u' | c => c
    if c = '*' ∨ c = '-' ∨ c = '.' then acc else
    match acc with
    | (d, n) :: r => if c = 'ː' ∨ c = d then (d, n + 1) :: r else (c, 1) :: acc
    | [] => [(c, 1)]).reverse

-- §3: coda consonants bear a mora in Latin, and an empty mora is filled by the preceding vowel,
-- as in most dialects of Greek
def latin : Syllabification := { limit := 2, filler := .left }
def greek : Syllabification := { limit := 2, filler := .left }
-- (24)–(26)
def middleEnglish : Syllabification := { limit := 2, filler := .left, host := some .left }
-- (38)–(40)
def ilokano : Syllabification := { limit := 2, filler := .right, host := some .left }
-- (46)
def english : Syllabification := { limit := 2, filler := .left, host := some .left }
-- (50): the mora of the glide stays with the vowel after it
def bantu : Syllabification := { limit := 2, filler := .right, host := some .right }
-- (55a)
def luganda : Syllabification := { limit := 2, filler := .right }
def turkish : Syllabification := { limit := 2, filler := .left }
-- (73): two morae at most, against three in (74) and (77)
def komi : Syllabification := { limit := 2, filler := .left }
def germanic : Syllabification := { limit := 3, filler := .left }
def lowGerman : Syllabification := { limit := 3, filler := .left, host := some .left }

/-- The derivation of each example, if it has one. -/
def derivation : Examples.Example → Option Derivation
  | .ex12b1 => some
      { language := latin, change := .loss 2,
        word := [(['k'], 'a', 1, ['s']), (['n'], 'u', 1, ['s'])] }
  | .ex12b2 => some
      { language := latin, change := .loss 2,
        word := [(['k'], 'o', 1, ['s']), (['m'], 'i', 1, ['s'])] }
  | .ex12b3 => some
      { language := latin, change := .loss 4,
        word := [(['f'], 'i', 1, []), (['d'], 'e', 1, ['s']), (['l'], 'i', 1, []),
          ([], 'a', 1, [])] }
  | .ex14a => some
      { language := latin, change := .loss 0,
        word := [(['s', 'm'], 'e', 1, []), (['r'], 'e', 1, []), ([], 'o', 2, [])] }
  | .ex14b => some
      { language := latin, change := .loss 0,
        word := [(['s', 'n'], 'u', 1, []), (['r'], 'u', 1, ['s'])] }
  | .ex14c => some
      { language := latin, change := .loss 0,
        word := [(['s', 'l'], 'u', 2, []), (['b', 'r'], 'i', 1, []), (['k'], 'u', 1, ['s'])] }
  | .ex19a => some
      { language := greek, change := .loss 0,
        word := [(['w'], 'o', 1, ['i']), (['k'], 'o', 1, ['s'])] }
  | .ex19b => some
      { language := greek, change := .loss 2,
        word := [(['n'], 'e', 1, []), (['w'], 'o', 1, ['s'])] }
  | .ex19c => some
      { language := greek, change := .loss 2, onsets := [(1, 1)],
        word := [([], 'o', 1, ['d']), (['w'], 'o', 1, ['s'])] }
  | .tale => some
      { language := middleEnglish, change := .loss 3,
        word := [(['t'], 'a', 1, []), (['l'], 'ə', 1, [])] }
  | .ex27a1 => some
      { language := ilokano, change := .glide 3, onsets := [(2, 2), (2, 3)],
        word := [(['l'], 'u', 1, []), (['t'], 'o', 1, []), ([], 'e', 1, ['n'])] }
  | .ex27a4 => some
      { language := ilokano, change := .glide 3, onsets := [(2, 2), (2, 3)],
        word := [(['b'], 'a', 1, []), (['g'], 'i', 1, []), ([], 'e', 1, ['n'])] }
  | .ex46 => some
      { language := english, change := .glide 3, onsets := [(2, 2), (2, 3)],
        word := [(['p'], 'a', 1, []), (['s'], 'i', 1, []), ([], 'ə', 1, ['n', 's'])] }
  | .ex50 => some
      { language := bantu, change := .glide 1, onsets := [(1, 0), (1, 1)],
        word := [(['t'], 'i', 1, []), ([], 'a', 1, [])] }
  | .ex55a => some
      { language := luganda, change := .loss 1,
        word := [([], 'a', 1, ['i']), (['k'], 'a', 1, [])] }
  | .turkish1 => some
      { language := turkish, change := .loss 2,
        word := [(['s'], 'a', 1, ['v']), (['m'], 'a', 1, ['k'])] }
  | .turkish2 => some
      { language := turkish, change := .loss 2,
        word := [(['d'], 'a', 1, []), (['v'], 'u', 1, ['l'])] }
  | .ex73a => some
      { language := komi, change := .loss 2,
        word := [(['s'], 'u', 1, ['l']), (['t'], 'a', 1, []), (['l'], 'i', 1, [])] }
  | .ex73b => some
      { language := komi, change := .loss 2,
        word := [(['s'], 'u', 1, ['l', 't']), (['n'], 'ɨ', 1, [])] }
  | .ex74 => some
      { language := germanic, change := .loss 2,
        word := [(['θ'], 'a', 1, ['ŋ', 'x']), (['t'], 'a', 1, [])] }
  | .ex76c => some
      { language := lowGerman, change := .loss 5, source := 1, outcome := 2,
        word := [(['s', 'p', 'r'], 'e', 2, []), (['k'], 'ə', 1, [])] }
  | .ex27b1 | .ex27c2 | .ex27d1 | .ex28 | .ex42 | .ex57 | .ex61 | .ex76a | .ex76b => none

/-- The form derived for each example is the outcome the paper prints, from the source it prints.
In Ilokano the printed source is the stem, without the suffix. -/
theorem surface_output (x : Examples.Example) : ∀ D ∈ derivation x,
    D.output.map (surface · (some D.change)) =
        (x.datum.glossedWords[D.outcome]?).map (read ·.word) ∧
      ∃ w ∈ x.datum.glossedWords[D.source]?, read w.word <+: surface D.input none := by
  cases x <;> decide

-- (26), (77): the filled mora belongs to the first syllable, and the second has no morae left
theorem weights_output : [Examples.Example.tale, .ex76c].map (fun x ↦
    ((derivation x).bind (·.output)).map fun X ↦ (weights X).toList) =
      [some [2, 0], some [3, 0]] := by
  decide

/-- (64), Moraic Conservation: the syllables of the form derived have as many morae in all as those
of its source. -/
theorem sum_weights_output (x : Examples.Example) : ∀ D ∈ derivation x,
    D.output.map (fun X ↦ (weights X).toList.sum) = some (weights D.input).toList.sum := by
  cases x <;> decide

end Hayes1989
