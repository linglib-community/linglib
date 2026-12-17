/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Dominance
public import Linglib.Phonology.Autosegmental.Edit
public import Linglib.Phonology.Prosody.Structure
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

/-!
# Moraic forms

The mora is the unit of syllable weight. A moraic form has a tier of syllables, a tier of morae
and a tier of segments. A syllable is linked to its morae and, directly, to segments that bear no
mora, such as the consonants of its onset; a mora is linked to the segments that bear it. The
weight of a syllable is its number of morae, so an onset adds no weight, a long vowel is one
segment on two morae, and a geminate is one segment on a mora of one syllable and in the onset of
the next. A moraic form is thus an
autosegmental representation on three tiers, and forms concatenate, lose lines and gain lines as
representations do.

A syllable dominates its morae and what they are linked to. Morae precede one another as their
tier orders them, and a mora precedes a syllable when it precedes every mora of that syllable.
This makes a moraic form a prosodic structure, and No Crossing on the structure compares a line
from a mora with a line from a syllable, which the No-Crossing Constraint, stated one pair of
tiers at a time, does not.

## Main definitions

* `Prosody.MoraicForm α`: moraic forms over segments in `α`.
* `MoraicForm.weight X s`: the number of morae of syllable `s`.
* `MoraicForm.weights`: the weights of the syllables of a form, as a monoid homomorphism.
* `MoraicForm.stranded X`: the morae linked to no segment.
* `MoraicForm.syllable`: the syllable with a given onset, nucleus and coda, in a language whose
  codas bear morae up to a given limit.
* `MoraicForm.toStructure X`: the prosodic structure of a moraic form.

## Main results

* `MoraicForm.weight_syllable`: the weight of a syllable from its nucleus, its coda and the limit.
* `MoraicForm.weight_mul_left`, `MoraicForm.weight_mul_right`: concatenation preserves weight.
* `MoraicForm.stranded_detach`: the morae that the loss of a segment strands.
* `MoraicForm.noCrossing_addLine_iff`: when a mora can be linked to a segment without crossing.

## Implementation notes

Constituents above the segment are represented both by trees and by tiers joined by lines. The
tiers serve here because a geminate has two mothers and a stranded mora has none; feet and larger
constituents are trees. A line from a syllable or a mora means dominance, and not the overlap in
time that a line from a tone does.

Accounts differ on whether a coda without a mora of its own shares the mora before it or is linked
to the syllable. Both are moraic forms, so a line from a syllable to a segment does not by itself
mark an onset. `syllable` builds the first kind, in a language where every coda consonant counts
alike.

Syllables and morae carry no label, and are named by their positions. A stranded mora keeps its
position, so its place among the other morae, and through them among the syllables, is not lost
with its lines. A syllable without morae is unordered with respect to the morae.

The tiers are ordered from the top down, and dominance follows lines down this order. They do not
form a tree, since a segment hangs from both the morae and the syllables. The precedence of a mora
and a syllable is computed from the lines between them and not stored.

## References

* [hyman-1985]
* [hayes-1989]
* [kornai-1995]
* [bird-klein-1990]
-/

@[expose] public section

open Autosegmental

universe u

namespace Prosody

/-- The tiers of a moraic form. -/
inductive MoraicTier
  | syllable | mora | segment
  deriving DecidableEq, Repr, Fintype

/-- The tiers from the top down. -/
instance : PartialOrder MoraicTier :=
  .lift (·.ctorIdx) fun i j ↦ by cases i <;> cases j <;> simp [MoraicTier.ctorIdx]

instance : DecidableLT MoraicTier := fun i j ↦
  inferInstanceAs (Decidable (i.ctorIdx < j.ctorIdx))

theorem MoraicTier.not_transGen_lt (i : MoraicTier) : ¬ Relation.TransGen (· < ·) i i := by
  rw [Relation.transGen_eq_self]
  exact lt_irrefl i

/-- The labels of a tier: a segment is labelled, a syllable and a mora are not. -/
abbrev MoraicTier.Label (α : Type u) : MoraicTier → Type u
  | .syllable | .mora => PUnit
  | .segment => α

/-- A moraic form: syllables, morae and segments, joined by association lines. -/
abbrev MoraicForm (α : Type u) : Type u := AR (MoraicTier.Label α)

namespace MoraicForm

open MoraicTier

variable {α : Type u} (X Y : MoraicForm α)

instance [DecidableEq α] : ∀ i, DecidableEq (Label α i)
  | .syllable | .mora => inferInstanceAs (DecidableEq PUnit)
  | .segment => inferInstanceAs (DecidableEq α)

/-! ### Weight -/

/-- The morae of syllable `s`. -/
def moraeOf (s : ℕ) : Finset ℕ :=
  (Finset.range (X.word .mora).length).filter (X.Link .syllable .mora s)

/-- The weight of a syllable is its number of morae. -/
def weight (s : ℕ) : ℕ := (moraeOf X s).card

/-- The segments mora `m` is linked to. -/
def moraSpan (m : ℕ) : Finset ℕ :=
  (Finset.range (X.word .segment).length).filter (X.Link .mora .segment m)

/-- The morae linked to no segment. -/
def stranded : Finset ℕ :=
  (Finset.range (X.word .mora).length).filter (moraSpan X · = ∅)

variable {X Y} {s m i : ℕ}

@[simp] theorem mem_moraeOf : m ∈ moraeOf X s ↔ X.Link .syllable .mora s m := by
  simpa [moraeOf] using AR.Link.lt_right

@[simp] theorem mem_moraSpan : i ∈ moraSpan X m ↔ X.Link .mora .segment m i := by
  simpa [moraSpan] using AR.Link.lt_right

theorem mem_stranded :
    m ∈ stranded X ↔ m < (X.word .mora).length ∧ ∀ i, ¬ X.Link .mora .segment m i := by
  simp [stranded, Finset.eq_empty_iff_forall_notMem]

theorem weight_mul_left (hs : s < (X.word .syllable).length) :
    weight (X * Y) s = weight X s := by
  refine congrArg _ (Finset.ext fun m ↦ ?_)
  simp only [mem_moraeOf, AR.link_mul]
  exact or_iff_left fun h ↦ absurd h.1 (not_le.2 hs)

theorem weight_mul_right : weight (X * Y) ((X.word .syllable).length + s) = weight Y s := by
  have h : moraeOf (X * Y) ((X.word .syllable).length + s) =
      (moraeOf Y s).map (addLeftEmbedding (X.word .mora).length) := by
    ext m
    simp only [mem_moraeOf, AR.link_mul, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · rintro (h | ⟨-, hm, h⟩)
      · exact absurd h.lt_left (by omega)
      · exact ⟨_, by simpa using h, by omega⟩
    · rintro ⟨m, h, rfl⟩
      exact .inr ⟨by omega, by omega, by simpa using h⟩
  rw [weight, h, Finset.card_map, weight]

/-- The weights of the syllables of a form in their order. Feet over syllables given by their
weights, `Foot ℕ`, parse this list. -/
def weights : MoraicForm α →* FreeMonoid ℕ where
  toFun X := .ofList ((List.range (X.word .syllable).length).map (weight X))
  map_one' := rfl
  map_mul' X Y := by
    rw [← FreeMonoid.ofList_append, AR.word_mul, List.length_append, List.range_add,
      List.map_append, List.map_map]
    refine congrArg _ (congrArg₂ _ (List.map_congr_left fun s hs ↦ ?_)
      (List.map_congr_left fun s _ ↦ weight_mul_right))
    exact weight_mul_left (List.mem_range.1 hs)

theorem toList_weights : (weights X).toList =
    (List.range (X.word .syllable).length).map (weight X) := rfl

/-- The loss of segment `i` strands the morae that were linked to it alone. -/
theorem stranded_detach : stranded (X.detach .segment (· = i)) =
    stranded X ∪ (Finset.range (X.word .mora).length).filter (moraSpan X · = {i}) := by
  ext m
  simp only [mem_stranded, AR.link_detach, AR.word_detach, Finset.mem_union, Finset.mem_filter,
    Finset.mem_range, Finset.ext_iff, mem_moraSpan, Finset.mem_singleton]
  grind

/-! ### Syllables -/

/-- The syllable with the given onset, nucleus and coda, whose nucleus has `n` morae. The
consonants of the coda bear a mora each while the syllable has fewer than `limit` morae, and the
others are linked to its last mora. With `limit ≤ 1`, a coda adds nothing to a nucleus that has a
mora. The segments of the rhyme that find no mora are linked to the syllable. -/
def syllable (limit : ℕ) (onset : List α) (nucleus : α) (n : ℕ) (coda : List α) : MoraicForm α :=
  .fromRel
    (fun
      | .syllable => [⟨⟩]
      | .mora => List.replicate (max n (min limit (n + coda.length))) ⟨⟩
      | .segment => onset ++ nucleus :: coda)
    fun i j p q ↦ i = .syllable ∧ j = .mora ∨ i = .syllable ∧ j = .segment ∧
        q < onset.length + (if 0 < n then 0 else if 0 < limit then 1 else 1 + coda.length) ∨
      i = .mora ∧ j = .segment ∧ (q = onset.length ∧ p < n ∨ onset.length < q ∧
        p = min (n + (q - onset.length - 1)) (max n (min limit (n + coda.length)) - 1))

/-- A syllable weighs what its nucleus weighs, or, when heavier, the nucleus and coda together up
to the limit. -/
theorem weight_syllable (limit : ℕ) (onset : List α) (nucleus : α) (n : ℕ) (coda : List α) :
    weight (syllable limit onset nucleus n coda) 0 = max n (min limit (n + coda.length)) := by
  have h : moraeOf (syllable limit onset nucleus n coda) 0 =
      Finset.range (max n (min limit (n + coda.length))) := by
    ext m
    simp [syllable]
  rw [weight, h, Finset.card_range]

/-! ### The prosodic structure of a moraic form -/

variable (X)

/-- A syllable dominates its morae, the segments they are linked to, and the segments it is linked
to itself. -/
theorem dom_iff {v w : MoraicTier × ℕ} : X.Dom (· < ·) v w ↔ v = w ∨
    match v, w with
    | (.syllable, s), (.mora, m) => X.Link .syllable .mora s m
    | (.mora, m), (.segment, i) => X.Link .mora .segment m i
    | (.syllable, s), (.segment, i) =>
      X.Link .syllable .segment s i ∨ ∃ m ∈ moraeOf X s, X.Link .mora .segment m i
    | _, _ => False := by
  have lt₁ : MoraicTier.syllable < .mora := by decide
  have lt₂ : MoraicTier.mora < .segment := by decide
  have lt₃ : MoraicTier.syllable < .segment := by decide
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | @tail b c _ h ih =>
      obtain ⟨hr, hl⟩ := h
      obtain ⟨_ | _ | _, a⟩ := v <;> obtain ⟨_ | _ | _, b⟩ := b <;> obtain ⟨_ | _ | _, c⟩ := c <;>
        first | (simp at *; done) | (simp at *; grind)
  · rintro (rfl | h)
    · exact .refl
    obtain ⟨_ | _ | _, a⟩ := v <;> obtain ⟨_ | _ | _, b⟩ := w <;> simp only [mem_moraeOf] at h
    · exact .single ⟨lt₁, h⟩
    · obtain h | ⟨m, h₁, h₂⟩ := h
      · exact .single ⟨lt₃, h⟩
      · exact .tail (b := (.mora, m)) (.single ⟨lt₁, h₁⟩) ⟨lt₂, h₂⟩
    · exact .single ⟨lt₂, h⟩

instance : DecidableRel (X.Dom (· < ·)) := fun ⟨i, p⟩ ⟨j, q⟩ ↦ by
  cases i <;> cases j <;> exact decidable_of_iff' _ (dom_iff X)

/-- Precedence: nodes of one tier stand in the order of the tier, and a mora precedes, or
follows, a syllable when it precedes, or follows, every mora of the syllable. -/
def Precedes : MoraicTier × ℕ → MoraicTier × ℕ → Prop
  | (.mora, m), (.syllable, s) => (moraeOf X s).Nonempty ∧ ∀ m' ∈ moraeOf X s, m < m'
  | (.syllable, s), (.mora, m) => (moraeOf X s).Nonempty ∧ ∀ m' ∈ moraeOf X s, m' < m
  | (i, p), (j, q) => i = j ∧ p < q

instance : DecidableRel (Precedes X) := fun ⟨i, p⟩ ⟨j, q⟩ ↦ by
  cases i <;> cases j <;> unfold Precedes <;> infer_instance

/-- The prosodic structure of a moraic form. -/
def toStructure : Structure (Σ i, Label α i) where
  Node := X.Pos
  dominance := X.dominance MoraicTier.not_transGen_lt
  Precedes v w := Precedes X (v.1, v.2) (w.1, w.2)
  label v := ⟨v.1, X.label v⟩

variable {X} in
theorem toStructure_lt_iff {v w : (toStructure X).Node} :
    v < w ↔ X.Dom (· < ·) (v.1, v.2) (w.1, w.2) ∧ v ≠ w :=
  AR.dominance_lt_iff MoraicTier.not_transGen_lt

instance : DecidableEq (toStructure X).Node := inferInstanceAs (DecidableEq X.Pos)

instance : DecidableLT (toStructure X).Node := fun _ _ ↦
  decidable_of_iff' _ toStructure_lt_iff

instance : DecidableRel (toStructure X).Precedes := fun v w ↦
  inferInstanceAs (Decidable (Precedes X (v.1, v.2) (w.1, w.2)))

instance : Fintype (toStructure X).Node := inferInstanceAs (Fintype X.Pos)

instance : Decidable (toStructure X).NoCrossing :=
  decidable_of_iff (∀ a a', (toStructure X).Precedes a a' → ∀ b, a < b → ∀ b', a' < b' →
      ¬ (toStructure X).Precedes b' b)
    ⟨fun h a a' b b' hp hb hb' ↦ h a a' hp b hb b' hb', fun h _ _ hp _ hb _ hb' ↦ h hp hb hb'⟩

variable {X}

private theorem lt_length_of_dom {v w : MoraicTier × ℕ} (h : X.Dom (· < ·) v w) (hne : v ≠ w) :
    v.2 < (X.word v.1).length ∧ w.2 < (X.word w.1).length :=
  ⟨h.lt_length_left hne, h.lt_length_right (h.lt_length_left hne)⟩

theorem noCrossing_iff : (toStructure X).NoCrossing ↔
    ∀ v v' w w', Precedes X v v' → X.Dom (· < ·) v w → v ≠ w → X.Dom (· < ·) v' w' → v' ≠ w' →
      ¬ Precedes X w' w := by
  have lt_iff {a b : (toStructure X).Node} :
      a < b ↔ X.Dom (· < ·) (a.1, a.2) (b.1, b.2) ∧
        ((a.1, (a.2 : ℕ)) : MoraicTier × ℕ) ≠ (b.1, (b.2 : ℕ)) :=
    toStructure_lt_iff.trans (and_congr_right' (not_congr AR.Pos.mk_inj.symm))
  refine ⟨fun h v v' w w' hp hw hne hw' hne' ↦ ?_, fun h a a' b b' hp hb hb' ↦ ?_⟩
  · have h₁ := lt_length_of_dom hw hne
    have h₂ := lt_length_of_dom hw' hne'
    exact h (a := ⟨v.1, v.2, h₁.1⟩) (a' := ⟨v'.1, v'.2, h₂.1⟩) (b := ⟨w.1, w.2, h₁.2⟩)
      (b' := ⟨w'.1, w'.2, h₂.2⟩) hp (lt_iff.2 ⟨hw, hne⟩) (lt_iff.2 ⟨hw', hne'⟩)
  · exact h _ _ _ _ hp (lt_iff.1 hb).1 (lt_iff.1 hb).2 (lt_iff.1 hb').1 (lt_iff.1 hb').2

variable (hm : m < (X.word .mora).length) (hi : i < (X.word .segment).length)
include hm hi

private theorem dom_addLine {v w : MoraicTier × ℕ} :
    (X.addLine .mora .segment m i).Dom (· < ·) v w ↔
    X.Dom (· < ·) v w ∨ X.Dom (· < ·) v (.mora, m) ∧ w = (.segment, i) := by
  obtain ⟨_ | _ | _, a⟩ := v <;> obtain ⟨_ | _ | _, b⟩ := w <;>
    simp [dom_iff, AR.link_addLine, hm, hi]; grind

omit hm hi in
private theorem precedes_addLine {v w : MoraicTier × ℕ} :
    Precedes (X.addLine .mora .segment m i) v w ↔ Precedes X v w := by
  have h (s) : moraeOf (X.addLine .mora .segment m i) s = moraeOf X s := by
    ext
    simp [AR.link_addLine]
  obtain ⟨_ | _ | _, a⟩ := v <;> obtain ⟨_ | _ | _, b⟩ := w <;> simp only [Precedes, h]

/-- A mora can be linked to segment `i` without crossing exactly when `i` is no later than any
segment of a node that the mora or its syllable precedes, and no earlier than any segment of a
node that precedes the mora or its syllable. -/
theorem noCrossing_addLine_iff :
    (toStructure (X.addLine .mora .segment m i)).NoCrossing ↔ (toStructure X).NoCrossing ∧
      ∀ v, X.Dom (· < ·) v (.mora, m) → ∀ w j, w ≠ (.segment, j) → X.Dom (· < ·) w (.segment, j) →
        (Precedes X v w → i ≤ j) ∧ (Precedes X w v → j ≤ i) := by
  simp only [noCrossing_iff, precedes_addLine, dom_addLine hm hi]
  have hseg {a b : ℕ} : Precedes X (.segment, a) (.segment, b) ↔ a < b := by simp [Precedes]
  have hirr (v) : ¬ Precedes X v v := by obtain ⟨_ | _ | _, a⟩ := v <;> simp [Precedes]
  have hne {v : MoraicTier × ℕ} (hv : X.Dom (· < ·) v (.mora, m)) : v ≠ (.segment, i) := by
    rintro rfl
    simp [dom_iff] at hv
  have tier {w a} (h : Precedes X w (.segment, a) ∨ Precedes X (.segment, a) w) :
      ∃ b, w = (.segment, b) := by
    obtain ⟨_ | _ | _, b⟩ := w <;> simp [Precedes] at h ⊢
  constructor
  · refine fun h ↦ ⟨fun v v' w w' hp hw hn hw' hn' ↦ h v v' w w' hp (.inl hw) hn (.inl hw') hn',
      fun v hv w j hwj hw ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
    · exact not_lt.1 fun hlt ↦ h v w _ _ hp (.inr ⟨hv, rfl⟩) (hne hv) (.inl hw) hwj (hseg.2 hlt)
    · exact not_lt.1 fun hlt ↦ h w v _ _ hp (.inl hw) hwj (.inr ⟨hv, rfl⟩) (hne hv) (hseg.2 hlt)
  · rintro ⟨h, hc⟩ v v' w w' hp (hw | ⟨hw, rfl⟩) hn (hw' | ⟨hw', rfl⟩) hn' hp'
    · exact h v v' w w' hp hw hn hw' hn' hp'
    · obtain ⟨b, rfl⟩ := tier (.inr hp')
      exact absurd ((hc v' hw' v b hn hw).2 hp) (not_le.2 (hseg.1 hp'))
    · obtain ⟨b, rfl⟩ := tier (.inl hp')
      exact absurd ((hc v hw v' b hn' hw').1 hp) (not_le.2 (hseg.1 hp'))
    · exact hirr _ hp'

end MoraicForm

end Prosody
