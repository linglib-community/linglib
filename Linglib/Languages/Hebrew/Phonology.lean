module

public import Linglib.Data.PHOIBLE.Inventories.IsraeliHebrew
public import Linglib.Phonology.Segmental.PHOIBLE
public import Linglib.Phonology.Segmental.NaturalClass

/-!
# Modern Hebrew phonology

Modern Hebrew has 20 consonants and five vowels in PHOIBLE's inventory 2449 of Israeli Hebrew.
They are segments named by their IPA symbols, with feature values from the PHOIBLE chart.

The stops /b/, /k/ and /p/ alternate with the fricatives /v/, /x/ and /f/ in native words, but
only where the root consonant is the historical ב, כ or פ; the /k/ of ק and the /v/ of ו never
alternate. The alternating consonant of a root is the archisegment `B`, `K` or `P`, the meet of
its two alternants, which leaves continuancy and the features that go with it unspecified. Once
continuancy is supplied, the archisegment is realized as the one consonant that includes it.

## Main definitions

* `b`, `d`, …, `ʔ`: the consonants, and `consonants`, the set of them.
* `a`, `ɛ`, `i`, `o`, `u`: the vowels, and `vowels`, the set of them.
* `B`, `K`, `P`: the archisegments of the alternating stops.
* `radicals`: the consonants and the archisegments, the segments a root is made of.

## Main results

* `consonants_union_vowels`: the consonants and vowels are the segments of inventory 2449.
* `filter_isVowel_segments`: the vowels are the segments of the inventory that are vowels.
* `continuant_eq_none_iff`: the archisegments are the radicals unspecified for continuancy.
* `naturalClass_B`, `naturalClass_K`, `naturalClass_P`: the natural class of an archisegment
  among the consonants is its two alternants.
* `realization?_B_false` and the like: with continuancy supplied, an archisegment is realized
  as its stop or its fricative.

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

/-- The consonants and vowels are the segments of the phonemes of PHOIBLE's inventory 2449. -/
theorem consonants_union_vowels :
    consonants ∪ vowels = Inventories.IsraeliHebrew.heb.segments := by
  decide +kernel

/-- The vowels are the segments of the inventory that are vowels. -/
theorem filter_isVowel_segments :
    Inventories.IsraeliHebrew.heb.segments.filter (·.IsVowel) = vowels := by
  decide +kernel

/-- The consonants are the segments of the inventory that are not vowels. -/
theorem filter_not_isVowel_segments :
    Inventories.IsraeliHebrew.heb.segments.filter (¬ ·.IsVowel) = consonants := by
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

/-! ### Realization

With continuancy supplied, an archisegment is realized among the consonants as its stop or its
fricative. Each result is an instance of `realization?_setFeature_inf`. -/

theorem realization?_B_false : realization? (B.setFeature .continuant false) consonants = some b :=
  realization?_setFeature_inf naturalClass_B rfl rfl

theorem realization?_B_true : realization? (B.setFeature .continuant true) consonants = some v := by
  rw [B, inf_comm]
  exact realization?_setFeature_inf (by rw [inf_comm, Finset.pair_comm]; exact naturalClass_B)
    rfl rfl

theorem realization?_K_false : realization? (K.setFeature .continuant false) consonants = some k :=
  realization?_setFeature_inf naturalClass_K rfl rfl

theorem realization?_K_true : realization? (K.setFeature .continuant true) consonants = some x := by
  rw [K, inf_comm]
  exact realization?_setFeature_inf (by rw [inf_comm, Finset.pair_comm]; exact naturalClass_K)
    rfl rfl

theorem realization?_P_false : realization? (P.setFeature .continuant false) consonants = some p :=
  realization?_setFeature_inf naturalClass_P rfl rfl

theorem realization?_P_true : realization? (P.setFeature .continuant true) consonants = some f := by
  rw [P, inf_comm]
  exact realization?_setFeature_inf (by rw [inf_comm, Finset.pair_comm]; exact naturalClass_P)
    rfl rfl

end Hebrew.Phonology
