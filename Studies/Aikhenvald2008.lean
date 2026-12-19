module

public import Mathlib.Algebra.Group.Idempotent
public import Linglib.Data.Examples.Aikhenvald2008
public import Linglib.Data.Examples.Gloss
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.Manambu.Clause
public import Linglib.Core.Order.Interval.Algebra.Composition

/-!
# Aikhenvald (2008): The Manambu Language of East Sepik, Papua New Guinea

This file checks the grammar's account of medial clauses against the Manambu language file.
Same-subject medial verbs are uninflected and different-subject ones partially inflected, while a
marker neutral to switch-reference takes an uninflected or a fully inflected verb.

A marker places the time of its clause relative to the next clause's, and `timing` gives each
marker the element of the interval algebra it allows: the completives before the next clause's
time, *-ta:y* begun before it and overlapping it, *-taka* ending as it begins, *-kǝb* begun before
it and ending as it begins or within it, and *-n* before it or overlapping it. These elements are
ordered as the grammar describes the markers. The element of *-n*, the most general marker, lies
above that of every other marker that places a time, and the completives and *-ta:y*, which the
grammar contrasts on one verb, have disjoint elements. The only complex marker, *-ta:y-kǝb*, has
the same subject because *-ta:y* is the same-subject marker, and its element is the meet of its
parts' and lies strictly below each: its time begins before the next clause's begins and ends
within it.

A chain of completive clauses presents its events one after another: the product of the chain's
elements is precedence, so the first event precedes the final one. The markers of the grammar's
two chains of completive clauses are read off the rows, and both chains read 'after'.

## Implementation notes

*-ta:y-kǝb* takes the meet of its parts' elements, where the grammar describes its time in the
words it uses for *-ta:y*. The causal *-lǝk* and the conditional *-ga:y* leave the time open, and
their element is the top one. The rows mark the predicate of each medial clause and name its
marker, and no row has a chain that does not read 'after'. The readings 'after' and 'because' of
the same rows, with and without the completive auxiliary *napa-*, are checked in
`Studies/Aikhenvald2009.lean`, against the kinds of clause linking the later chapter gives the
markers.

## References

* [aikhenvald-2008]
-/

@[expose] public section

namespace Aikhenvald2008

open Manambu MedialMarker

/-- The inflection of a medial verb follows the switch-reference value of its marker. -/
theorem inflection_of_sr (m : MedialMarker) :
    (m.switchReference = some .ss → m.inflection = .uninflected) ∧
      (m.switchReference = some .ds → m.inflection = .partiallyInflected) ∧
      (m.switchReference = none →
        m.inflection = .uninflected ∨ m.inflection = .fullyInflected) := by
  decide +revert

/-! ### The times of medial clauses -/

/-- A time begun before the next clause's and overlapping it. -/
@[irreducible]
def cotemporaneous : IntervalAlgebra :=
  IntervalAlgebra.ofPred fun r ↦ r.fstFst = .lt ∧ r.sndFst = .gt

/-- A time begun before the next clause's and ending as it begins or within it. -/
@[irreducible]
def asSoonAs : IntervalAlgebra :=
  IntervalAlgebra.ofPred fun r ↦ r.fstFst = .lt ∧ r.sndFst ≠ .lt ∧ r.sndSnd = .lt

section

variable {T : Type*} [LinearOrder T] {i j : NonemptyInterval T}

@[simp] theorem relation_mem_cotemporaneous :
    i.relation j ∈ cotemporaneous ↔ i.fst < j.fst ∧ j.fst < i.snd := by
  rw [cotemporaneous, IntervalAlgebra.mem_ofPred]
  simp [NonemptyInterval.relation, NonemptyInterval.Comparisons.ofEndpoints, compare_lt_iff_lt,
    compare_gt_iff_gt]

@[simp] theorem relation_mem_asSoonAs :
    i.relation j ∈ asSoonAs ↔ i.fst < j.fst ∧ j.fst ≤ i.snd ∧ i.snd < j.snd := by
  rw [asSoonAs, IntervalAlgebra.mem_ofPred]
  simp [NonemptyInterval.relation, NonemptyInterval.Comparisons.ofEndpoints, compare_lt_iff_lt]

end

theorem cotemporaneous_le_overlaps : cotemporaneous ≤ IntervalAlgebra.overlaps :=
  IntervalAlgebra.forall_toSetRel_subset_iff.1 fun _ _ ⟨j, i⟩ h ↦
    IntervalAlgebra.relation_mem_overlaps.2 <| by
      obtain ⟨h₁, h₂⟩ := relation_mem_cotemporaneous.1 h
      exact ⟨(h₁.trans_le j.fst_le_snd).le, h₂.le⟩

theorem asSoonAs_le_endsNoLater : asSoonAs ≤ IntervalAlgebra.endsNoLater :=
  IntervalAlgebra.forall_toSetRel_subset_iff.1 fun _ _ _ h ↦
    IntervalAlgebra.relation_mem_endsNoLater.2 (relation_mem_asSoonAs.1 h).2.2.le

theorem disjoint_precedes_cotemporaneous : Disjoint IntervalAlgebra.precedes cotemporaneous :=
  disjoint_iff_inf_le.2 <| IntervalAlgebra.forall_toSetRel_subset_iff.1 fun _ _ _ h ↦ by
    obtain ⟨h₁, h₂⟩ := IntervalAlgebra.mem_inf.1 h
    exact absurd (IntervalAlgebra.relation_mem_precedes.1 h₁)
      (relation_mem_cotemporaneous.1 h₂).2.not_gt

/-- The element of the interval algebra in which a marker places the time of its clause relative
to the next clause's. -/
def timing : MedialMarker → IntervalAlgebra
  | ku | k => IntervalAlgebra.precedes
  | tay => cotemporaneous
  | taka => IntervalAlgebra.meets
  | keb => asSoonAs
  | taykeb => cotemporaneous ⊓ asSoonAs
  | n => IntervalAlgebra.ofPosition {.lt, .eq}
  | lek | gay => ⊤

/-- The marker *-n* is the most general: every marker that places the time of its clause places
it within the element of *-n*. -/
theorem timing_le_timing_n {m : MedialMarker} (h : timing m ≠ ⊤) : timing m ≤ timing n := by
  have h₁ : IntervalAlgebra.endsNoLater ≤ timing n := IntervalAlgebra.endsNoLater_le_ofPosition
  have h₂ : cotemporaneous ≤ timing n :=
    (cotemporaneous_le_overlaps.trans_eq IntervalAlgebra.ofPosition_one.symm).trans
      (IntervalAlgebra.ofPosition_mono (by decide))
  cases m
  case ku | k => exact IntervalAlgebra.precedes_le_endsNoLater.trans h₁
  case tay => exact h₂
  case taka => exact IntervalAlgebra.meets_le_endsNoLater.trans h₁
  case keb => exact asSoonAs_le_endsNoLater.trans h₁
  case taykeb => exact inf_le_left.trans h₂
  case n => exact le_rfl
  case lek | gay => exact absurd rfl h

-- the contrast of *-n*, the completive and *-ta:y* on one verb
theorem disjoint_timing_completive_tay {m : MedialMarker} (h : m = ku ∨ m = k) :
    Disjoint (timing m) (timing tay) := by
  rcases h with rfl | rfl <;> exact disjoint_precedes_cotemporaneous

/-- The only complex marker is *-ta:y* followed by *-kǝb*, with the switch-reference value of
*-ta:y*. -/
theorem complex_marker {m : MedialMarker} (h : 1 < m.morphs.length) :
    m.morphs = tay.morphs ++ keb.morphs ∧ m.switchReference = tay.switchReference := by
  decide +revert

theorem complex_marker_timing {T : Type*} [LinearOrder T] {i j : NonemptyInterval T} :
    i.relation j ∈ timing taykeb ↔ i.fst < j.fst ∧ j.fst < i.snd ∧ i.snd < j.snd := by
  simp only [timing, IntervalAlgebra.mem_inf, relation_mem_cotemporaneous, relation_mem_asSoonAs]
  exact ⟨fun ⟨⟨h₁, h₂⟩, _, _, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₁, h₂.le, h₃⟩⟩

theorem timing_taykeb_lt :
    timing taykeb < timing tay ∧ timing taykeb < timing keb := by
  refine ⟨lt_of_le_of_ne inf_le_left fun h ↦ ?_, lt_of_le_of_ne inf_le_right fun h ↦ ?_⟩
  · have h' : (⟨(0, 3), by decide⟩ : NonemptyInterval ℕ).relation ⟨(1, 2), by decide⟩ ∈
        timing tay := relation_mem_cotemporaneous.2 (by decide)
    exact absurd (complex_marker_timing.1 (h ▸ h')).2.2 (by decide)
  · have h' : (⟨(0, 1), by decide⟩ : NonemptyInterval ℕ).relation ⟨(1, 2), by decide⟩ ∈
        timing keb := relation_mem_asSoonAs.2 (by decide)
    exact absurd (complex_marker_timing.1 (h ▸ h')).2.1 (by decide)

theorem prod_timing_completive {ms : List MedialMarker} (hne : ms ≠ [])
    (h : ∀ m ∈ ms, m = ku ∨ m = k) : (ms.map timing).prod = IntervalAlgebra.precedes := by
  rw [List.prod_eq_pow_length _ IntervalAlgebra.precedes fun c hc ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc
    rcases h m hm with rfl | rfl <;> rfl]
  exact IsIdempotentElem.pow_eq IntervalAlgebra.precedes_mul_precedes (by simpa using hne)

/-- In a chain of completive clauses, each ending before the next begins, the first event precedes
the final one: `ts` are the times of the medial clauses from the last back to the first, and `t`
the time of the final clause. -/
theorem completive_chain {T : Type*} [LinearOrder T] {ms : List MedialMarker} (hne : ms ≠ [])
    (h : ∀ m ∈ ms, m = ku ∨ m = k) {t : NonemptyInterval T} {ts : List (NonemptyInterval T)}
    (hts : IntervalAlgebra.HoldsAlong (ms.reverse.map timing) t ts) :
    ((t :: ts).getLast (List.cons_ne_nil _ _)).Precedes t :=
  IntervalAlgebra.mem_toSetRel_precedes.1 <|
    prod_timing_completive (ms := ms.reverse) (by simpa using hne) (by simpa using h) ▸
      hts.mem_toSetRel_prod

/-! ### The grammar's chains -/

/-- The language file entry of a marker that a row names. -/
def Examples.Lexeme.entry : Examples.Lexeme → MedialMarker
  | .ku => MedialMarker.ku
  | .k => MedialMarker.k

/-- The markers of a row's medial clauses, in order. -/
def markers (x : Examples.Example) : List MedialMarker := (x.lexemes .medial).map (·.entry)

-- the last word of each marked predicate ends in the morphs of its marker
theorem morphs_suffix : ∀ x : Examples.Example, ∀ s ∈ x.datum.spans, ∀ l ∈ Examples.lexeme? s,
    ∃ w ∈ (s.words x.datum).getLast?, l.entry.morphs.map (·.form.toList) <:+ w.morphs := by
  decide

/-- The grammar's chains of completive clauses read 'after', and the product of each chain is
precedence: (18.17), (18.53). -/
theorem after_iff (x : Examples.Example) :
    x.reading .after = some .acceptable ↔
      ((markers x).map timing).prod = IntervalAlgebra.precedes :=
  iff_of_true (by decide +revert) (prod_timing_completive (by decide +revert) (by decide +revert))

end Aikhenvald2008
