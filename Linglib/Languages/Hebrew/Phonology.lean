module

public import Linglib.Data.PHOIBLE.Inventories.IsraeliHebrew
public import Linglib.Phonology.Segmental.PHOIBLE
public import Linglib.Phonology.Segmental.NaturalClass

/-!
# Modern Hebrew phonology

Modern Hebrew has 20 consonants and five vowels in PHOIBLE's inventory 2449 of Israeli Hebrew.
They are segments named by their IPA symbols, with feature values from the PHOIBLE chart.

The stops /b/, /k/, and /p/ alternate with the fricatives /v/, /x/, and /f/ in native words, but
only where the root consonant is the historical ב, כ, or פ; the /k/ of ק and the /v/ of ו never
alternate. The alternating consonant of a root is the archisegment `B`, `K`, or `P`, the meet of
its two alternants, which leaves continuancy and the features that go with it unspecified. No
other consonant has what the two alternants share, so with continuancy supplied the archisegment
picks out the stop or the fricative.

## Main definitions

* `b`, `d`, …, `ʔ`: the consonants, and `consonants`, the set of them.
* `a`, `ɛ`, `i`, `o`, `u`: the vowels, and `vowels`, the set of them.
* `B`, `K`, `P`: the archisegments of the alternating stops.
* `radicals`: the consonants and the archisegments, the segments a root is made of.

## Main results

* `segments_heb`: the segments of inventory 2449 are the consonants and vowels.
* `isVowel_iff_mem_vowels`: the vowels are the segments that are vowels.
* `continuant_eq_none_iff`: the archisegments are the radicals unspecified for continuancy.
* `naturalClass_B`, `naturalClass_K`, `naturalClass_P`: the natural class of an archisegment
  among the consonants is its two alternants.

## References

* [moran-mccloy-2019]
-/

@[expose] public section

open Phonology Data.PHOIBLE

namespace Hebrew.Phonology

/-- The voiced bilabial stop /b/. -/
def b : Segment := .ofChart .«b»

/-- The voiced alveolar stop /d/. -/
def d : Segment := .ofChart .«d»

/-- The voiceless labiodental fricative /f/. -/
def f : Segment := .ofChart .«f»

/-- The voiced velar stop /ɡ/. -/
def «ɡ» : Segment := .ofChart .«ɡ»

/-- The voiceless glottal fricative /h/. -/
def h : Segment := .ofChart .«h»

/-- The palatal glide /j/. -/
def j : Segment := .ofChart .«j»

/-- The voiceless velar stop /k/. -/
def k : Segment := .ofChart .«k»

/-- The alveolar lateral /l/. -/
def l : Segment := .ofChart .«l»

/-- The bilabial nasal /m/. -/
def m : Segment := .ofChart .«m»

/-- The alveolar nasal /n/. -/
def n : Segment := .ofChart .«n»

/-- The voiceless bilabial stop /p/. -/
def p : Segment := .ofChart .«p»

/-- The voiced uvular fricative /ʁ/, the Modern Hebrew r. -/
def «ʁ» : Segment := .ofChart .«ʁ»

/-- The voiceless alveolar fricative /s/. -/
def s : Segment := .ofChart .«s»

/-- The voiceless postalveolar fricative /ʃ/. -/
def «ʃ» : Segment := .ofChart .«ʃ»

/-- The voiceless alveolar stop /t/. -/
def t : Segment := .ofChart .«t»

/-- The voiceless alveolar affricate /ts/. -/
def ts : Segment := .ofChart .«ts»

/-- The voiced labiodental fricative /v/. -/
def v : Segment := .ofChart .«v»

/-- The voiceless velar fricative /x/. -/
def x : Segment := .ofChart .«x»

/-- The voiced alveolar fricative /z/. -/
def z : Segment := .ofChart .«z»

/-- The glottal stop /ʔ/. -/
def «ʔ» : Segment := .ofChart .«ʔ»

/-- The consonants of Modern Hebrew. -/
def consonants : Finset Segment :=
  ⟨↑[b, d, f, «ɡ», h, j, k, l, m, n, p, «ʁ», s, «ʃ», t, ts, v, x, z, «ʔ»], by decide +kernel⟩

/-- The open vowel /a/. -/
def a : Segment := .ofChart .«a»

/-- The open-mid front vowel /ɛ/. -/
def «ɛ» : Segment := .ofChart .«ɛ»

/-- The close front vowel /i/. -/
def i : Segment := .ofChart .«i»

/-- The close-mid back vowel /o/. -/
def o : Segment := .ofChart .«o»

/-- The close back vowel /u/. -/
def u : Segment := .ofChart .«u»

/-- The vowels of Modern Hebrew. -/
def vowels : Finset Segment := ⟨↑[a, «ɛ», i, o, u], by decide +kernel⟩

/-- The segments of the phonemes of PHOIBLE's inventory 2449 are the consonants and vowels. -/
theorem segments_heb : Inventories.IsraeliHebrew.heb.segments = consonants ∪ vowels := by
  decide +kernel

/-- The vowels are the segments that are [+syllabic, −consonantal]. -/
theorem isVowel_iff_mem_vowels : ∀ c ∈ consonants ∪ vowels, c.IsVowel ↔ c ∈ vowels := by
  decide +kernel

/-! ### The alternating stops -/

/-- The archisegment of the alternating ב, the meet of /b/ and /v/. -/
def B : Segment := b ⊓ v

/-- The archisegment of the alternating כ, the meet of /k/ and /x/. -/
def K : Segment := k ⊓ x

/-- The archisegment of the alternating פ, the meet of /p/ and /f/. -/
def P : Segment := p ⊓ f

/-- The radicals, the segments a consonantal root is made of: the consonants and the
archisegments of the alternating stops. -/
def radicals : Finset Segment := consonants ∪ {B, K, P}

/-- The archisegments are the radicals that leave continuancy unspecified. -/
theorem continuant_eq_none_iff :
    ∀ c ∈ radicals, c .continuant = none ↔ c ∈ ({B, K, P} : Finset Segment) := by
  decide +kernel

/-- No consonant but /b/ and /v/ has what the two share. -/
theorem naturalClass_B : naturalClass B consonants = {b, v} := by decide +kernel

/-- No consonant but /k/ and /x/ has what the two share. -/
theorem naturalClass_K : naturalClass K consonants = {k, x} := by decide +kernel

/-- No consonant but /p/ and /f/ has what the two share. -/
theorem naturalClass_P : naturalClass P consonants = {p, f} := by decide +kernel

/-- Set to [−continuant], an archisegment picks out its stop, by `naturalClass_setFeature_inf`.
Set to [+continuant], it picks out its fricative in the same way. -/
example :
    naturalClass (B.setFeature .continuant false) consonants = {b} ∧
      naturalClass (K.setFeature .continuant false) consonants = {k} ∧
      naturalClass (P.setFeature .continuant false) consonants = {p} :=
  ⟨naturalClass_setFeature_inf naturalClass_B rfl rfl,
    naturalClass_setFeature_inf naturalClass_K rfl rfl,
    naturalClass_setFeature_inf naturalClass_P rfl rfl⟩

end Hebrew.Phonology
