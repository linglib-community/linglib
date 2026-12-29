module

public import Linglib.Data.Examples.Matthewson2006
public import Linglib.Data.Examples.Readers
public import Linglib.Semantics.Aspect.Perfect
public import Linglib.Semantics.Tense.Perspective
public import Linglib.Semantics.Tense.Pronoun

/-!
# Matthewson (2006): Temporal semantics in a superficially tenseless language

A St'át'imcets sentence with no temporal marking is past or present and never future. Matthewson
gives it a silent tense, a pronoun over reference times no part of which follows the utterance time.
The tense denotes wherever the English past does, and a temporal adverbial can restrict it exactly
when the adverbial's time may precede or overlap the utterance time, as the attested adverbials do.
The tense is one morpheme and not a silent past beside a silent present. With one conjoined
subject's event in the past and the other's at the utterance time, one nonfuture reference time
contains both, and no reference time that precedes the utterance time or lies within it does. The
future needs *kelh*, which places an event after the reference time. At the utterance time the event
is to come, and at a past reference time it need not be, which is the reading of English *would*.

## Main results

* `Matthewson2006.PAST_le_TENSE`: the tense denotes wherever the English past does.
* `Matthewson2006.exists_TENSE_dom_iff`: when a temporal adverbial can restrict the tense.
* `Matthewson2006.tense_and_not_past_or_present_of_split`: the tense is not a silent past beside a
  silent present.
* `Matthewson2006.precedes_of_mem_kelh`, `Matthewson2006.exists_kelh_not_precedes`: *kelh* at the
  utterance time and at a past reference time.

## Implementation notes

* Times are intervals and an assignment gives the reference time of each index, the index `0` being
  the utterance time, as for the tenses of [kratzer-1998].
* A sentence is true where its tense denotes a reference time of which the aspect phrase holds, the
  truth condition of `Definite.toTrivalent`.
* The English past has an entry in [matthewson-2006] and the present has none. The argument from
  conjoined subjects is stated for every tense whose reference time precedes the utterance time or
  lies within it, which covers a past, a present whose reference time is the utterance time or a
  part of it, and their disjunction. It does not cover a present whose reference time need only
  overlap the utterance time.
* Both conjuncts of (16)–(18) are perfective. The one in progress has the subinterval property, so
  that a part of it lies within the reference time (`Aspect.unbounded_le_perfective_iff`); the
  theorem takes that part as the event at the utterance time.
* A temporal adverbial restricts the tense as `Tense.Perspective.Restricted` has it: the adverbial's
  time contains the reference time and stands to the utterance time in one of the adverbial's
  positions.
* *Kelh* is the temporal operator of (36), `Aspect.prospective`; its modality and the enclitic *tu7*
  are not represented.

## References

* [matthewson-2006]
* [kratzer-1998]
* [partee-1973]
-/

@[expose] public section

namespace Matthewson2006

open IntervalAlgebra Aspect Set
open Tense (indexical mem_pronoun pronoun_mono)
open Tense.Perspective (Restricted)
open scoped Denotes

variable {W T E : Type*} [LinearOrder T] {τ : E → NonemptyInterval T} {P Q : W → E → Prop}
  {g : ℕ → NonemptyInterval T} {u : NonemptyInterval T} {w : W} {i : ℕ}

/-! ### The tenses -/

/-- (13): the tense of a superficially tenseless sentence denotes the reference time of its index,
defined where no part of it follows the utterance time. -/
abbrev TENSE (i : ℕ) : Definite (ℕ → NonemptyInterval T) W (NonemptyInterval T) :=
  indexical (toSetRel endsNoLater) i

/-- (11): the English past denotes a reference time before the utterance time, the past tense of
[partee-1973]. -/
abbrev PAST (i : ℕ) : Definite (ℕ → NonemptyInterval T) W (NonemptyInterval T) :=
  indexical (toSetRel precedes) i

theorem mem_TENSE {t : NonemptyInterval T} :
    t ∈ TENSE (W := W) i g w ↔ (g i).snd ≤ (g 0).snd ∧ g i = t := by
  simp

-- (13) in the paper's words
theorem TENSE_dom_iff :
    (TENSE (W := W) i g w).Dom ↔ ∀ k ≤ g i, ¬ (g 0).Precedes k := by
  simp [NonemptyInterval.forall_le_not_precedes_right_iff]

-- (15)
theorem exists_mem_TENSE_perfective : (∃ t ∈ TENSE i g w, perfective τ (P w) t) ↔
    (g i).snd ≤ (g 0).snd ∧ ∃ e, τ e ≤ g i ∧ P w e := by
  simp [perfective_iff]

-- (6): a nonfuture reference time is not after the utterance time
theorem not_precedes_of_mem_TENSE {t : NonemptyInterval T} (h : t ∈ TENSE (W := W) i g w) :
    ¬ (g 0).Precedes t := by
  obtain ⟨hle, rfl⟩ := mem_TENSE.1 h
  exact fun hlt ↦ (((g i).fst_le_snd.trans hle).not_gt hlt)

/-- The tense denotes wherever the English past does. -/
theorem PAST_le_TENSE : PAST (W := W) (T := T) i ≤ TENSE i :=
  pronoun_mono (toSetRel_mono precedes_le_endsNoLater)

theorem TENSE_dom_and_not_PAST_dom (h : g i = g 0) :
    (TENSE (W := W) i g w).Dom ∧ ¬ (PAST (W := W) i g w).Dom := by
  refine ⟨by simp [h], fun hp ↦ (g 0).fst_le_snd.not_gt ?_⟩
  simpa [h, NonemptyInterval.Precedes] using hp

/-- With every event of one conjunct before the utterance time and every event of the other
within it (16)–(18), some nonfuture reference time contains an event of each, and no reference
time that precedes the utterance time or lies within it does, so that no past or present tense
serves. -/
theorem tense_and_not_past_or_present_of_split (hi : i ≠ 0) (hP : ∃ e, P w e) (hQ : ∃ e, Q w e)
    (hP' : ∀ e, P w e → (τ e).Precedes u) (hQ' : ∀ e, Q w e → τ e ≤ u) :
    (∃ g : ℕ → NonemptyInterval T, g 0 = u ∧
        ∃ t ∈ TENSE i g w, (perfective τ (P w) ⊓ perfective τ (Q w)) t) ∧
      ∀ C ≤ precedes ⊔ IntervalAlgebra.le, ∀ g : ℕ → NonemptyInterval T, g 0 = u →
        ¬ ∃ t ∈ indexical (toSetRel C) i g w, (perfective τ (P w) ⊓ perfective τ (Q w)) t := by
  obtain ⟨e₁, h₁⟩ := hP
  obtain ⟨e₂, h₂⟩ := hQ
  refine ⟨⟨Function.update (fun _ ↦ u) i (τ e₁ ⊔ τ e₂), by simp [Function.update_of_ne hi.symm],
    τ e₁ ⊔ τ e₂, ?_, perfective_iff.2 ⟨e₁, le_sup_left, h₁⟩,
    perfective_iff.2 ⟨e₂, le_sup_right, h₂⟩⟩, ?_⟩
  · simpa [Function.update_of_ne hi.symm] using
      ⟨(hP' e₁ h₁).le.trans u.fst_le_snd,
        (NonemptyInterval.le_def.1 (hQ' e₂ h₂)).2⟩
  · rintro C hC g rfl ⟨t, ht, hp, hq⟩
    obtain ⟨hrel, rfl⟩ := mem_pronoun.1 ht
    obtain ⟨e, hle, he⟩ := perfective_iff.1 hp
    obtain ⟨e', hle', he'⟩ := perfective_iff.1 hq
    rcases IntervalAlgebra.mem_sup.1 (hC (mem_toSetRel.1 hrel)) with h | h
    · exact ((NonemptyInterval.le_def.1 (hQ' e' he')).1.trans ((τ e').fst_le_snd.trans
        (NonemptyInterval.le_def.1 hle').2)).not_gt (relation_mem_precedes.1 h)
    · exact ((NonemptyInterval.le_def.1 (hle.trans (relation_mem_le.1 h))).1.trans
        (τ e).fst_le_snd).not_gt (hP' e he)

/-! ### The future -/

-- (38)
theorem exists_mem_TENSE_kelh : (∃ t ∈ TENSE i g w, prospective (perfective τ (P w)) t) ↔
    (g i).snd ≤ (g 0).snd ∧ ∃ e, (g i).Precedes (τ e) ∧ P w e := by
  simp [prospective_perfective_iff]

/-- With the utterance time for its reference time, a sentence with *kelh* is true only of an
event after the utterance time (7). -/
theorem precedes_of_mem_kelh (h : g i = g 0)
    (ht : ∃ t ∈ TENSE i g w, prospective (perfective τ (P w)) t) :
    ∃ e, (g 0).Precedes (τ e) ∧ P w e :=
  h ▸ (exists_mem_TENSE_kelh.1 ht).2

/-- With a past reference time, a sentence with *kelh* is true of an event before the utterance
time, the reading of *would* in (39). -/
theorem exists_kelh_not_precedes :
    ∃ (P : Unit → NonemptyInterval ℤ → Prop) (g : ℕ → NonemptyInterval ℤ),
      (∃ t ∈ TENSE 1 g (), prospective (perfective id (P ())) t) ∧
        ∀ e, P () e → e.Precedes (g 0) := by
  refine ⟨fun _ e ↦ e = .pure 1, fun n ↦ if n = 0 then .pure 2 else .pure 0,
    ?_, ?_⟩
  · exact (exists_mem_TENSE_kelh (P := fun _ (e : NonemptyInterval ℤ) ↦ e = .pure 1)).2
      ⟨by decide, .pure 1, by decide, rfl⟩
  · rintro e rfl
    decide

/-! ### The adverbials -/

theorem exists_restricted_endsNoLater_iff [Nontrivial T] {D : PointAlgebra} :
    (∃ π r th : NonemptyInterval T, Restricted endsNoLater (ofPosition D) π r th) ↔
      .lt ∈ D ∨ .eq ∈ D := by
  constructor
  · rintro ⟨π, r, th, h⟩
    obtain ⟨o, ho, h | h⟩ := Tense.Perspective.exists_restricted_ofPosition_iff.1
      ⟨π, r, th, h.mono endsNoLater_le_ofPosition le_rfl⟩
    · rcases PointAlgebra.mem_insert.1 ho with rfl | ho
      · exact .inl h
      · exact .inr (PointAlgebra.mem_singleton.1 ho ▸ h)
    · exact .inr h
  · rintro (h | h)
    · obtain ⟨a, b, hab⟩ := exists_pair_lt T
      exact ⟨.pure b, .pure a, .pure a, mem_toSetRel.2 (relation_mem_endsNoLater.2 hab.le), le_rfl,
        mem_toSetRel_ofPosition.2
          (by rwa [NonemptyInterval.cmpUsing_precedes_pure, compare_lt_iff_lt.2 hab])⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty T)
      exact ⟨.pure a, .pure a, .pure a, mem_toSetRel.2 (relation_mem_endsNoLater.2 le_rfl), le_rfl,
        mem_toSetRel_ofPosition.2
          (by rwa [NonemptyInterval.cmpUsing_precedes_pure, compare_eq_iff_eq.2 rfl])⟩

/-- A temporal adverbial can restrict the tense exactly when its time may precede or overlap the
utterance time: some assignment makes the tense denote a reference time within a time that stands
to the utterance time in a position of `D`. -/
theorem exists_TENSE_dom_iff [Nontrivial T] (hi : i ≠ 0) {D : PointAlgebra} :
    (∃ (g : ℕ → NonemptyInterval T) (th : NonemptyInterval T), (TENSE (W := W) i g w).Dom ∧
      g i ≤ th ∧ (g 0, th) ∈ toSetRel (ofPosition D)) ↔ .lt ∈ D ∨ .eq ∈ D := by
  rw [← exists_restricted_endsNoLater_iff (T := T)]
  refine ⟨fun ⟨g, th, h⟩ ↦ ⟨g 0, g i, th, Tense.Perspective.restricted_iff_pronoun_dom.2 h⟩,
    fun ⟨π, r, th, h⟩ ↦ ⟨Function.update (fun _ ↦ π) i r, th, ?_⟩⟩
  rw [← Tense.Perspective.restricted_iff_pronoun_dom]
  simpa [Function.update_of_ne hi.symm] using h

/-- An adverbial with the positions `D` is compatible with the tense when on integer time the
tense denotes a reference time that it restricts. -/
def Locatable (D : PointAlgebra) : Prop :=
  ∃ (g : ℕ → NonemptyInterval ℤ) (th : NonemptyInterval ℤ), (TENSE (W := Unit) 1 g ()).Dom ∧
    g 1 ≤ th ∧ (g 0, th) ∈ toSetRel (ofPosition D)

instance (D : PointAlgebra) : Decidable (Locatable D) :=
  decidable_of_iff _ (exists_TENSE_dom_iff one_ne_zero).symm

/-- The positions of a row's adverbial relative to the utterance time. -/
def adverbial (e : Datum) : Option PointAlgebra :=
  (Examples.adverbial e).map fun
    | .past => ⟦Tense.past⟧
    | .present => ⟦Tense.present⟧
    | .future => ⟦Tense.future⟧

/-- A superficially tenseless sentence accepts the present and past adverbials of (5) and rejects
the future ones of (6). -/
theorem locatable_rows :
    Datum.Checks adverbial (fun D ↦ .ofProp (Locatable D)) Examples.all 6 := by
  decide

end Matthewson2006
