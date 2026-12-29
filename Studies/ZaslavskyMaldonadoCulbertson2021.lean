module

public import Linglib.Pragmatics.InformationBottleneck.Basic
public import Linglib.Syntax.Person.Configuration
public import Studies.Harbour2016
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Zaslavsky, Maldonado, and Culbertson (2021): Person systems and efficient compression

Zaslavsky, Maldonado, and Culbertson apply the Information Bottleneck to personal pronouns. The
person space has eleven referents, each a set of the speaker, the addressee, and others, with one,
two, or more members. A speaker's meaning for a referent $t$ gives a referent $u$ probability in
proportion to $\exp(-\gamma d(u, t))$, where $d$ is a weighted Hamming distance between features,
and a pronoun system is an encoder of meanings into forms.

Many languages name the inclusive with the form of the first person plural, and Zwicky observed that
none names it with that of the second or of the third instead. In the authors' computations, the
*unbiased* model, which weighs all features equally, rates the two unattested systems as efficient
as attested ones, and the *egocentric* model, which weighs the speaker sixteen times the addressee,
rates them less efficient.

Here the comparison of the first-inclusive and the second-inclusive system is exact. The second is
the first with the speaker and the addressee exchanged and the forms renamed. Under a need
distribution that the exchange preserves, the two are equally complex whatever the weights, so the
weights can separate them only in accuracy. If the speaker and the addressee also have the same
weight, the two are equally accurate, and the objective has the same value on both at every
trade-off. If the speaker weighs more than the addressee and four times the other features
together, as in the egocentric model, the second-inclusive system is the less accurate. It merges
groups that differ in whether they include the speaker, and what that feature alone tells about the
groups is already more than the meanings tell about those the first-inclusive system merges.
Harbour's two person features draw the line without weights: they generate the partition
of the groups in the first-inclusive system and in neither of the others.

## Implementation notes

A referent is a configuration of at most three members, three standing for three or more. Number is
one feature, as in the unbiased model, where the authors count the two bits that encode it as one,
so the number term of the distance is whether the numbers differ. The precision $\gamma$, which the
authors fix from the speaker's memory capacity, and the need distribution, which they infer from
corpora, are parameters. The accuracy is the information of a form about the referent that the
speaker's meaning gives, which is the information about it in the listener's interpretation of the
form.

The inferred need gives the speaker at least the probability of the addressee, so it need not be
preserved by the exchange, and the comparisons here do not cover it. The uniform need, which the
authors also consider, is preserved.

## TODO

* The comparison under the need distribution that the authors infer.
* The comparison with the third-inclusive system.

## References

* [zaslavsky-maldonado-culbertson-2021]
* [zaslavsky-kemp-regier-tishby-2018]
* [harbour-2016]
* [zwicky-1977b]
-/

@[expose] public section

namespace ZaslavskyMaldonadoCulbertson2021

open MeasureTheory ProbabilityTheory InformationTheory InformationBottleneck
open Person SpeechAct Finset Real

/-! ### The person space -/

/-- The configurations of one, two, or three members. -/
def referents : Finset Configuration :=
  (Finset.Iic ⟨Finset.univ, 3⟩).filter fun x ↦ x ≠ ⊥ ∧ x.card ≤ 3

/-- Fig. 1A: the person space, a referent of three members standing for those of three or more. -/
abbrev Referent := {x : Configuration // x ∈ referents}

namespace Referent

instance : MeasurableSpace Referent := ⊤
instance : DiscreteMeasurableSpace Referent := ⟨fun _ ↦ trivial⟩
instance : Nonempty Referent := ⟨⟨⟨{.speaker}, 0⟩, by decide⟩⟩

theorem card_eq : Fintype.card Referent = 11 := by decide

-- the smaller space of Cysouw's eight categories merges two and more members, except for the
-- speaker with the addressee alone
theorem category_eq_iff (r t : Referent) :
    r.1.category = t.1.category ↔ r = t ∨ r.1.participants = t.1.participants ∧
      0 < r.1.others ∧ 0 < t.1.others ∧ 2 ≤ r.1.card ∧ 2 ≤ t.1.card := by
  revert r t; decide

/-- The exchange of the speaker and the addressee. -/
def swap : Referent ≃ Referent :=
  Function.Involutive.toPerm
    (fun r ↦ ⟨⟨r.1.participants.image Role.other, r.1.others⟩, by revert r; decide⟩)
    fun r ↦ by revert r; decide

theorem mem_participants_swap {r : Referent} {i : Role} :
    i ∈ (swap r).1.participants ↔ i.other ∈ r.1.participants := by
  revert r i; decide

theorem others_swap (r : Referent) : (swap r).1.others = r.1.others := rfl

theorem card_swap (r : Referent) : (swap r).1.card = r.1.card := by
  revert r; decide

end Referent

open Referent

/-! ### The speaker's meanings -/

/-- The weights of the features of a referent. -/
structure Weights where
  /-- The weight of containing the speaker and of containing the addressee. -/
  participant : Role → ℝ
  /-- The weight of containing others. -/
  others : ℝ
  /-- The weight of number. -/
  number : ℝ

/-- The weighted Hamming distance between the features of two referents. -/
def Weights.dist (w : Weights) (u t : Referent) : ℝ :=
  (∑ i, if i ∈ u.1.participants ↔ i ∈ t.1.participants then 0 else w.participant i) +
    (if u.1.others = 0 ↔ t.1.others = 0 then 0 else w.others) +
    if u.1.card = t.1.card then 0 else w.number

/-- The weights of the egocentric model. -/
def egocentric : Weights := ⟨fun | .speaker => 16 | .addressee => 1, 0.1, 1⟩

theorem dist_swap {w : Weights} (h : w.participant .speaker = w.participant .addressee)
    (u t : Referent) : w.dist (swap u) (swap t) = w.dist u t := by
  have hw (i : Role) : w.participant i.other = w.participant i := by cases i <;> simp [h]
  simp only [Weights.dist, mem_participants_swap, others_swap, card_swap]
  congr 2
  exact Fintype.sum_equiv Role.other_involutive.toPerm _ _ fun i ↦ by simp [hw]

/-- The speaker's meaning of a referent `t` with precision `γ`, the distribution
$m_t(u) \propto \exp(-\gamma d(u, t))$. -/
noncomputable def meanings (w : Weights) (γ : ℝ) : Kernel Referent Referent :=
  Kernel.softmax fun t u ↦ ((-γ * w.dist u t : ℝ) : EReal)

instance (w : Weights) (γ : ℝ) : IsMarkovKernel (meanings w γ) :=
  Kernel.isMarkovKernel_softmax (fun t ↦ ⟨t, EReal.coe_ne_bot _⟩) fun _ _ ↦ EReal.coe_ne_top _

theorem meanings_comap_swap {w : Weights}
    (h : w.participant .speaker = w.participant .addressee) (γ : ℝ) :
    (meanings w γ).comap swap .of_discrete = (meanings w γ).map swap := by
  rw [meanings, Kernel.softmax_comap, Kernel.softmax_map_equiv]
  congr! 5 with t u
  rw [← dist_swap h _ t, Equiv.apply_symm_apply]

/-! ### Inclusive systems -/

/-- Fig. 1B: the system with a form for each person alone and another for its groups, in which the
inclusive has the form of the groups of the person `p`. The first-inclusive system is that of
Spanish, and the second-inclusive and third-inclusive systems are unattested. -/
def inclusiveAs (p : Person) (r : Referent) : Person × Bool :=
  (if r.1.participants = Finset.univ then p else .ofParticipants r.1.participants, 2 ≤ r.1.card)

instance : MeasurableSpace (Person × Bool) := ⊤
instance : DiscreteMeasurableSpace (Person × Bool) := ⟨fun _ ↦ trivial⟩

/-- The encoder of the system in which the inclusive has the form of the groups of `p`. -/
noncomputable def encoder (p : Person) : Kernel Referent (Person × Bool) :=
  Kernel.deterministic (inclusiveAs p) .of_discrete

instance (p : Person) : IsMarkovKernel (encoder p) := Kernel.isMarkovKernel_deterministic _

/-- The renaming of the forms of the first and the second person as each other. -/
def rename : Person × Bool ≃ Person × Bool := (Equiv.swap .first .second).prodCongr (.refl _)

theorem inclusiveAs_second (r : Referent) :
    inclusiveAs .second r = rename (inclusiveAs .first (swap r)) := by
  revert r; decide

theorem encoder_second :
    encoder .second = ((encoder .first).comap swap .of_discrete).map rename := by
  ext1 r
  rw [Kernel.map_apply _ .of_discrete, Kernel.comap_apply, encoder, encoder,
    Kernel.deterministic_apply, Kernel.deterministic_apply, Measure.map_dirac' .of_discrete,
    inclusiveAs_second]

private theorem measurableEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (e : α ≃ β) : MeasurableEmbedding e :=
  ⟨e.injective, .of_discrete, fun _ _ ↦ .of_discrete⟩

section Need

variable {need : Measure Referent} [IsProbabilityMeasure need] (hneed : need.map swap = need)

include hneed

/-- Under a need distribution that the exchange of the speaker and the addressee preserves, the
first-inclusive and the second-inclusive system are equally complex. -/
theorem complexity_second :
    complexity need (encoder .second) = complexity need (encoder .first) := by
  simp only [encoder_second]
  rw [complexity_map _ _ (measurableEmbedding rename),
    complexity_comap _ _ (measurableEmbedding swap), hneed]

theorem accuracy_second {w : Weights} (h : w.participant .speaker = w.participant .addressee)
    (γ : ℝ) :
    accuracy (meanings w γ) need (encoder .second) =
      accuracy (meanings w γ) need (encoder .first) := by
  rw [encoder_second, accuracy_map _ _ _ (measurableEmbedding rename),
    accuracy_comap _ _ (meanings w γ) _ .of_discrete (measurableEmbedding swap)
      (meanings_comap_swap h γ), hneed]

/-- If moreover the speaker and the addressee have the same weight, the two systems have the same
value of the Information Bottleneck objective at every trade-off. -/
theorem objective_second {w : Weights} (h : w.participant .speaker = w.participant .addressee)
    (γ β : ℝ) :
    objective (meanings w γ) need (encoder .second) β =
      objective (meanings w γ) need (encoder .first) β := by
  rw [objective, objective, complexity_second hneed, accuracy_second hneed h]

end Need

/-! ### The cost of a merger

Merging two forms that hold masses `s` and `t` at a state loses `mergeCost s t` of accuracy there.
The cost is homogeneous and superadditive. So if the masses `(e u, i u)` at every state are a
positive combination of the masses `(a, i)` summed over a cell and over its complement, merging `e`
with `i` costs more joint entropy than merging `a` with `i`. -/

section MergeCost

/-- The entropy that two masses have beyond that of their sum. -/
private noncomputable def mergeCost (s t : ℝ) : ℝ :=
  negMulLog s + negMulLog t - negMulLog (s + t)

private theorem mergeCost_mul (c s t : ℝ) :
    mergeCost (c * s) (c * t) = c * mergeCost s t := by
  simp only [mergeCost, ← mul_add, negMulLog_mul]
  ring

variable {s t s' t' : ℝ}

private theorem mergeCost_eq (hs : 0 < s) (ht : 0 < t) :
    mergeCost s t = (s + t) * binEntropy (s / (s + t)) := by
  have h : 1 - s / (s + t) = t / (s + t) := by field_simp; ring
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h, mergeCost, negMulLog]
  rw [log_div hs.ne' (by positivity), log_div ht.ne' (by positivity)]
  field_simp
  ring

private theorem div_add_mem_Icc (hs : 0 < s) (ht : 0 < t) : s / (s + t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

private theorem add_div_add_eq (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t') :
    (s + s') / (s + s' + (t + t')) = (s + t) / (s + t + (s' + t')) * (s / (s + t)) +
      (s' + t') / (s + t + (s' + t')) * (s' / (s' + t')) := by
  field_simp
  ring

private theorem mergeCost_add_le (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t') :
    mergeCost s t + mergeCost s' t' ≤ mergeCost (s + s') (t + t') := by
  have h := strictConcave_binEntropy.concaveOn.2 (div_add_mem_Icc hs ht) (div_add_mem_Icc hs' ht')
    (show 0 ≤ (s + t) / (s + t + (s' + t')) by positivity)
    (show 0 ≤ (s' + t') / (s + t + (s' + t')) by positivity) (by field_simp)
  rw [mergeCost_eq hs ht, mergeCost_eq hs' ht', mergeCost_eq (by positivity) (by positivity),
    add_div_add_eq hs ht hs' ht']
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left h (show 0 ≤ s + s' + (t + t') by positivity))
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem mergeCost_add_lt (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t')
    (hne : s * t' ≠ s' * t) :
    mergeCost s t + mergeCost s' t' < mergeCost (s + s') (t + t') := by
  have h := strictConcave_binEntropy.2 (div_add_mem_Icc hs ht) (div_add_mem_Icc hs' ht')
    (fun h ↦ hne (by rw [div_eq_div_iff (by positivity) (by positivity)] at h; linarith))
    (show 0 < (s + t) / (s + t + (s' + t')) by positivity)
    (show 0 < (s' + t') / (s + t + (s' + t')) by positivity) (by field_simp)
  rw [mergeCost_eq hs ht, mergeCost_eq hs' ht', mergeCost_eq (by positivity) (by positivity),
    add_div_add_eq hs ht hs' ht']
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left h (show 0 < s + s' + (t + t') by positivity))
  simp only [smul_eq_mul]
  field_simp
  ring

variable {U : Type*} {a e i : U → ℝ}

private theorem sum_mergeCost_le {A : Finset U} (hA : A.Nonempty) (ha : ∀ u, 0 < a u)
    (hi : ∀ u, 0 < i u) :
    ∑ u ∈ A, mergeCost (a u) (i u) ≤ mergeCost (∑ u ∈ A, a u) (∑ u ∈ A, i u) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons u s hu hs ih =>
    simp only [sum_cons]
    exact (add_le_add_right ih _).trans (mergeCost_add_le (ha u) (hi u)
      (sum_pos (fun _ _ ↦ ha _) hs) (sum_pos (fun _ _ ↦ hi _) hs))

private theorem sum_mergeCost_lt [Fintype U] [DecidableEq U] {S : Finset U} (hS : S.Nonempty)
    (hT : Sᶜ.Nonempty) (ha : ∀ u, 0 < a u) (hi : ∀ u, 0 < i u) (hsum : ∑ u, e u = ∑ u, a u)
    (h₁ : ∀ u, i u * ∑ v ∈ S, a v < e u * ∑ v ∈ S, i v)
    (h₂ : ∀ u, e u * ∑ v ∈ Sᶜ, i v < i u * ∑ v ∈ Sᶜ, a v) :
    ∑ u, mergeCost (a u) (i u) < ∑ u, mergeCost (e u) (i u) := by
  have hle : ∑ u, mergeCost (a u) (i u) ≤ mergeCost (∑ v ∈ S, a v) (∑ v ∈ S, i v) +
      mergeCost (∑ v ∈ Sᶜ, a v) (∑ v ∈ Sᶜ, i v) := by
    rw [← sum_add_sum_compl S]
    exact add_le_add (sum_mergeCost_le hS ha hi) (sum_mergeCost_le hT ha hi)
  refine hle.trans_lt ?_
  have hp := sum_pos (fun u _ ↦ ha u) hS
  have hq := sum_pos (fun u _ ↦ hi u) hS
  have hp' := sum_pos (fun u _ ↦ ha u) hT
  have hq' := sum_pos (fun u _ ↦ hi u) hT
  have he : ∑ u, e u = ∑ v ∈ S, a v + ∑ v ∈ Sᶜ, a v := by rw [hsum, sum_add_sum_compl]
  have hi' : ∑ u, i u = ∑ v ∈ S, i v + ∑ v ∈ Sᶜ, i v := (sum_add_sum_compl ..).symm
  have hU : (univ : Finset U).Nonempty := hS.mono (subset_univ _)
  have hD : 0 < (∑ v ∈ Sᶜ, a v) * ∑ v ∈ S, i v - (∑ v ∈ S, a v) * ∑ v ∈ Sᶜ, i v := by
    have := sum_lt_sum_of_nonempty hU fun u _ ↦ h₁ u
    rw [← sum_mul, ← sum_mul, he, hi'] at this
    linarith
  generalize ∑ v ∈ S, a v = p at *
  generalize ∑ v ∈ S, i v = q at *
  generalize ∑ v ∈ Sᶜ, a v = p' at *
  generalize ∑ v ∈ Sᶜ, i v = q' at *
  set D := p' * q - p * q'
  -- the coefficients of the state `u` on the complement of the cell and on the cell
  have hc (u) : 0 < (e u * q - i u * p) / D := div_pos (by linarith [h₁ u]) hD
  have hd (u) : 0 < (i u * p' - e u * q') / D := div_pos (by linarith [h₂ u]) hD
  have hcs : ∑ u, (e u * q - i u * p) / D = 1 := by
    rw [← sum_div, sum_sub_distrib, ← sum_mul, ← sum_mul, he, hi', div_eq_one_iff_eq hD.ne']
    simp only [D]
    ring
  have hds : ∑ u, (i u * p' - e u * q') / D = 1 := by
    rw [← sum_div, sum_sub_distrib, ← sum_mul, ← sum_mul, he, hi', div_eq_one_iff_eq hD.ne']
    simp only [D]
    ring
  calc mergeCost p q + mergeCost p' q'
      = ∑ u, (mergeCost ((i u * p' - e u * q') / D * p) ((i u * p' - e u * q') / D * q) +
          mergeCost ((e u * q - i u * p) / D * p') ((e u * q - i u * p) / D * q')) := by
        simp only [mergeCost_mul, sum_add_distrib, ← sum_mul, hcs, hds, one_mul]
    _ < _ := sum_lt_sum_of_nonempty hU fun u _ ↦ by
        have hc := hc u
        have hd := hd u
        refine (mergeCost_add_lt (by positivity) (by positivity) (by positivity) (by positivity)
          fun h ↦ ?_).trans_eq ?_
        · refine (mul_pos (mul_pos hd hc) hD).ne' ?_
          simp only [D] at h ⊢
          linear_combination -h
        · congr 1 <;> · field_simp; simp only [D]; ring

end MergeCost

/-! ### The egocentric model -/

section Egocentric

/-- The groups with the participants `P`. -/
private def groups (P : Finset Role) : Finset Referent :=
  {r | 2 ≤ r.1.card ∧ r.1.participants = P}

private def withSpeaker : Finset Referent := {r | .speaker ∈ r.1.participants}

private theorem withSpeaker_nonempty : withSpeaker.Nonempty := by decide

private theorem compl_withSpeaker_nonempty : withSpeakerᶜ.Nonempty := by decide

variable {w : Weights} {γ : ℝ} {t r u : Referent}

private theorem participants_of_mem {P : Finset Role} (h : t ∈ groups P) :
    t.1.participants = P := (mem_filter_univ _).1 h |>.2

/-- The weights under which the speaker counts for enough. -/
private structure SpeakerHeavy (w : Weights) : Prop where
  addressee : 0 ≤ w.participant .addressee
  others : 0 ≤ w.others
  number : 0 ≤ w.number
  speaker : w.participant .addressee + 4 * (w.others + w.number) < w.participant .speaker

/-! The distances from a referent to an exclusive, an inclusive, and a second person group. -/

private theorem dist_eq (u t : Referent) : w.dist u t =
    (if .speaker ∈ u.1.participants ↔ .speaker ∈ t.1.participants then 0
      else w.participant .speaker) +
    (if .addressee ∈ u.1.participants ↔ .addressee ∈ t.1.participants then 0
      else w.participant .addressee) +
    (if u.1.others = 0 ↔ t.1.others = 0 then 0 else w.others) +
    if u.1.card = t.1.card then 0 else w.number := by
  rw [Weights.dist, show (univ : Finset Role) = {.speaker, .addressee} by decide,
    sum_pair (by decide)]

private theorem dist_swap_right (u t : Referent) : w.dist u (swap t) =
    (if .speaker ∈ u.1.participants ↔ .addressee ∈ t.1.participants then 0
      else w.participant .speaker) +
    (if .addressee ∈ u.1.participants ↔ .speaker ∈ t.1.participants then 0
      else w.participant .addressee) +
    (if u.1.others = 0 ↔ t.1.others = 0 then 0 else w.others) +
    if u.1.card = t.1.card then 0 else w.number := by
  rw [dist_eq]
  simp only [mem_participants_swap, others_swap, card_swap, Role.other]

private theorem dist_exclusive_le (h : SpeakerHeavy w) (ht : t ∈ groups {.speaker})
    (hr : r ∈ groups univ) (u : Referent) :
    w.dist u t ≤ w.dist u r + (w.participant .addressee + w.others + w.number) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [dist_eq, participants_of_mem ht, participants_of_mem hr, mem_univ, mem_singleton,
    iff_true, reduceCtorEq]
  split_ifs <;> linarith

private theorem dist_inclusive_le (h : SpeakerHeavy w) (ht : t ∈ groups {.speaker})
    (hr : r ∈ groups univ) (u : Referent) :
    w.dist u r ≤ w.dist u t + (w.participant .addressee + w.others + w.number) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [dist_eq, participants_of_mem ht, participants_of_mem hr, mem_univ, mem_singleton,
    iff_true, reduceCtorEq]
  split_ifs <;> linarith

private theorem dist_inclusive_add_le (h : SpeakerHeavy w) (ht : t ∈ groups {.speaker})
    (hr : r ∈ groups univ) (hu : u ∈ withSpeaker) :
    w.dist u r + w.participant .speaker ≤ w.dist u (swap t) + (w.others + w.number) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hu := (mem_filter_univ _).1 hu
  rw [dist_swap_right, dist_eq u r]
  simp only [participants_of_mem ht, participants_of_mem hr, hu, mem_univ, mem_singleton,
    iff_true, reduceCtorEq, iff_false, not_true_eq_false, ite_true, ite_false]
  split_ifs <;> linarith

private theorem dist_swap_add_le (h : SpeakerHeavy w) (ht : t ∈ groups {.speaker})
    (hr : r ∈ groups univ) (hu : u ∈ withSpeakerᶜ) :
    w.dist u (swap t) + w.participant .speaker ≤ w.dist u r + (w.others + w.number) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hu : .speaker ∉ u.1.participants := by simpa [withSpeaker] using hu
  rw [dist_swap_right, dist_eq u r]
  simp only [participants_of_mem ht, participants_of_mem hr, hu, mem_univ, mem_singleton,
    iff_true, reduceCtorEq, ite_true, ite_false]
  split_ifs <;> linarith

/-! The total weights of an exclusive group and of its exchange are within a factor `ratio`. -/

private noncomputable def totalWeight (w : Weights) (γ : ℝ) (t : Referent) : ℝ :=
  ∑ u, exp (-γ * w.dist u t)

private theorem totalWeight_pos (t : Referent) : 0 < totalWeight w γ t :=
  sum_pos (fun _ _ ↦ exp_pos _) ⟨t, mem_univ _⟩

private noncomputable def ratio (w : Weights) (γ : ℝ) : ℝ :=
  exp (γ * ((w.participant .speaker - w.participant .addressee) / 2))

private theorem sum_referent (g : Referent → ℝ) : ∑ u, g u =
    (g ⟨⟨{.speaker}, 0⟩, by decide⟩ + g ⟨⟨{.speaker}, 1⟩, by decide⟩ +
      g ⟨⟨{.speaker}, 2⟩, by decide⟩) +
    (g ⟨⟨{.addressee}, 0⟩, by decide⟩ + g ⟨⟨{.addressee}, 1⟩, by decide⟩ +
      g ⟨⟨{.addressee}, 2⟩, by decide⟩) +
    (g ⟨⟨univ, 0⟩, by decide⟩ + g ⟨⟨univ, 1⟩, by decide⟩) +
    (g ⟨⟨∅, 1⟩, by decide⟩ + g ⟨⟨∅, 2⟩, by decide⟩ + g ⟨⟨∅, 3⟩, by decide⟩) := by
  rw [show (univ : Finset Referent) = {⟨⟨{.speaker}, 0⟩, by decide⟩,
    ⟨⟨{.speaker}, 1⟩, by decide⟩, ⟨⟨{.speaker}, 2⟩, by decide⟩, ⟨⟨{.addressee}, 0⟩, by decide⟩,
    ⟨⟨{.addressee}, 1⟩, by decide⟩, ⟨⟨{.addressee}, 2⟩, by decide⟩, ⟨⟨univ, 0⟩, by decide⟩,
    ⟨⟨univ, 1⟩, by decide⟩, ⟨⟨∅, 1⟩, by decide⟩, ⟨⟨∅, 2⟩, by decide⟩, ⟨⟨∅, 3⟩, by decide⟩}
    by decide]
  simp (decide := true) only [sum_insert, sum_singleton, mem_insert, mem_singleton,
    not_false_eq_true]
  ring

private theorem exp_dist_eq (t u : Referent) : exp (-γ * w.dist u t) =
    (if .speaker ∈ u.1.participants ↔ .speaker ∈ t.1.participants then 1
      else exp (-γ * w.participant .speaker)) *
    (if .addressee ∈ u.1.participants ↔ .addressee ∈ t.1.participants then 1
      else exp (-γ * w.participant .addressee)) *
    (if u.1.others = 0 ↔ t.1.others = 0 then 1 else exp (-γ * w.others)) *
    if u.1.card = t.1.card then 1 else exp (-γ * w.number) := by
  rw [dist_eq, mul_add, mul_add, mul_add, exp_add, exp_add, exp_add]
  congr 1
  · congr 1
    · congr 1 <;> split_ifs <;> simp
    · split_ifs <;> simp
  · split_ifs <;> simp

private theorem total_le_mul {x y z ρ g K₀ K₁ : ℝ} (hx : 0 < x) (hρ : 1 ≤ ρ)
    (hy : y = ρ * ρ * x) (hxy : x ≤ y) (hz : ρ * x ≤ z) (hg : 0 ≤ g) (h₀ : 0 ≤ K₀) (h₁ : 0 ≤ K₁)
    (h : z * K₀ ≤ g) :
    g + y * K₀ + x * K₁ + x * y * g ≤ ρ * (g + x * K₀ + y * K₁ + x * y * g) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have a : y * K₀ ≤ ρ * (x * K₀) + (ρ - 1) * g := by
    subst hy
    nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hz h₀).trans h)
      (sub_nonneg.2 hρ)]
  linarith [mul_le_mul_of_nonneg_right hxy h₁, mul_le_mul_of_nonneg_right hρ (mul_nonneg hy0.le h₁),
    mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_pos hx hy0).le hg)]

private theorem totalWeight_le (h : SpeakerHeavy w) (hγ : 0 < γ) (ht : t ∈ groups {.speaker}) :
    totalWeight w γ (swap t) ≤ ratio w γ * totalWeight w γ t ∧
      totalWeight w γ t ≤ ratio w γ * totalWeight w γ (swap t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hρ : 1 ≤ ratio w γ := one_le_exp (mul_nonneg hγ.le (by linarith))
  have hy : exp (-γ * w.participant .addressee) =
      ratio w γ * ratio w γ * exp (-γ * w.participant .speaker) := by
    rw [ratio, ← exp_add, ← exp_add]
    congr 1
    ring
  have hx : ratio w γ * exp (-γ * w.participant .speaker) ≤ exp (-γ * w.others) := by
    rw [ratio, ← exp_add]
    exact exp_le_exp.2 (by nlinarith)
  have hxy : exp (-γ * w.participant .speaker) ≤ exp (-γ * w.participant .addressee) :=
    exp_le_exp.2 (by nlinarith)
  have ho : exp (-γ * w.others) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hn : exp (-γ * w.number) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  obtain rfl | rfl : t = ⟨⟨{.speaker}, 1⟩, by decide⟩ ∨ t = ⟨⟨{.speaker}, 2⟩, by decide⟩ := by
    revert t; decide
  · rw [show swap ⟨⟨{.speaker}, 1⟩, by decide⟩ = ⟨⟨{.addressee}, 1⟩, by decide⟩ by decide]
    simp only [totalWeight, sum_referent, exp_dist_eq]
    simp (decide := true) only [ite_true, ite_false, one_mul, mul_one]
    have px := exp_pos (-γ * w.participant .speaker)
    have po := exp_pos (-γ * w.others)
    have pn := exp_pos (-γ * w.number)
    generalize exp (-γ * w.others) = o at *
    generalize exp (-γ * w.number) = n at *
    generalize exp (-γ * w.participant .speaker) = x at *
    generalize exp (-γ * w.participant .addressee) = y at *
    have hon : o * n ≤ n := mul_le_of_le_one_left pn.le ho
    have pon := mul_pos po pn
    have hoo : o * o ≤ 1 := (mul_le_of_le_one_left po.le ho).trans ho
    have hoon : o * (o * n) ≤ n := (mul_le_of_le_one_left pon.le ho).trans hon
    have p := total_le_mul (g := o * n + 1 + n) (K₀ := n + 1 + n) (K₁ := o + n) px hρ hy hxy hx
      (by linarith) (by linarith) (by linarith) (by linarith)
    have q := total_le_mul (g := o * n + 1 + n) (K₀ := o + n) (K₁ := n + 1 + n) px hρ hy hxy hx
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rw [show swap ⟨⟨{.speaker}, 2⟩, by decide⟩ = ⟨⟨{.addressee}, 2⟩, by decide⟩ by decide]
    simp only [totalWeight, sum_referent, exp_dist_eq]
    simp (decide := true) only [ite_true, ite_false, one_mul, mul_one]
    have px := exp_pos (-γ * w.participant .speaker)
    have po := exp_pos (-γ * w.others)
    have pn := exp_pos (-γ * w.number)
    generalize exp (-γ * w.others) = o at *
    generalize exp (-γ * w.number) = n at *
    generalize exp (-γ * w.participant .speaker) = x at *
    generalize exp (-γ * w.participant .addressee) = y at *
    have hon : o * n ≤ n := mul_le_of_le_one_left pn.le ho
    have pon := mul_pos po pn
    have hoo : o * o ≤ 1 := (mul_le_of_le_one_left po.le ho).trans ho
    have hoon : o * (o * n) ≤ n := (mul_le_of_le_one_left pon.le ho).trans hon
    have p := total_le_mul (g := o * n + 1 + n) (K₀ := n + 1 + n) (K₁ := o * n + 1) px hρ hy hxy hx
      (by linarith) (by linarith) (by linarith) (by linarith)
    have q := total_le_mul (g := o * n + 1 + n) (K₀ := o * n + 1) (K₁ := n + 1 + n) px hρ hy hxy hx
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩

private theorem mul_mul_lt_mul_mul {a b c a' b' c' α β ρ : ℝ} (ha : a ≤ α * a') (hb : b ≤ β * b')
    (hc : c ≤ ρ * c') (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha' : 0 < a') (hb' : 0 < b') (hc' : 0 < c')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α * β * ρ < 1) : a * b * c < a' * b' * c' :=
  calc a * b * c ≤ (α * a') * (β * b') * (ρ * c') :=
        mul_le_mul (mul_le_mul ha hb hb0 (by positivity)) hc hc0 (by positivity)
    _ = α * β * ρ * (a' * b' * c') := by ring
    _ < _ := mul_lt_of_lt_one_left (by positivity) h

private theorem exp_neg_mul_le {x y d : ℝ} (hγ : 0 < γ) (h : y ≤ x + d) :
    exp (-γ * x) ≤ exp (γ * d) * exp (-γ * y) := by
  rw [← exp_add]
  exact exp_le_exp.2 (by nlinarith)

private theorem exp_mul_exp_mul_ratio_lt_one (h : SpeakerHeavy w) (hγ : 0 < γ) :
    exp (γ * (w.participant .addressee + w.others + w.number)) *
      exp (γ * (w.others + w.number - w.participant .speaker)) * ratio w γ < 1 := by
  rw [ratio, ← exp_add, ← exp_add, exp_lt_one_iff]
  nlinarith [h.speaker]

private theorem meanings_real (t u : Referent) :
    (meanings w γ t).real {u} = exp (-γ * w.dist u t) / totalWeight w γ t := by
  rw [meanings, Kernel.softmax_coe_real_singleton, softmax_apply, totalWeight]

private theorem meanings_real_pos (t u : Referent) : 0 < (meanings w γ t).real {u} :=
  meanings_real t u ▸ div_pos (exp_pos _) (totalWeight_pos _)

private theorem meanings_mul_sum_withSpeaker_lt (h : SpeakerHeavy w) (hγ : 0 < γ)
    (ht : t ∈ groups {.speaker}) (hr : r ∈ groups univ) (u : Referent) :
    (meanings w γ r).real {u} * ∑ v ∈ withSpeaker, (meanings w γ (swap t)).real {v} <
      (meanings w γ t).real {u} * ∑ v ∈ withSpeaker, (meanings w γ r).real {v} := by
  have key := mul_mul_lt_mul_mul (exp_neg_mul_le hγ (dist_exclusive_le h ht hr u))
    (b := ∑ v ∈ withSpeaker, exp (-γ * w.dist v (swap t)))
    (b' := ∑ v ∈ withSpeaker, exp (-γ * w.dist v r))
    (by
      rw [mul_sum]
      exact sum_le_sum fun v hv ↦
        exp_neg_mul_le hγ (by linarith [dist_inclusive_add_le h ht hr hv]))
    (totalWeight_le h hγ ht).2 (sum_nonneg fun _ _ ↦ (exp_pos _).le) (totalWeight_pos _).le
    (exp_pos _) (sum_pos (fun _ _ ↦ exp_pos _) withSpeaker_nonempty) (totalWeight_pos _)
    (exp_pos _).le (exp_pos _).le (exp_mul_exp_mul_ratio_lt_one h hγ)
  simp only [meanings_real, ← sum_div]
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀
    (mul_pos (totalWeight_pos _) (totalWeight_pos _))
    (mul_pos (totalWeight_pos _) (totalWeight_pos _))]
  linarith [mul_lt_mul_of_pos_right key (totalWeight_pos (w := w) (γ := γ) r)]

private theorem meanings_mul_sum_compl_withSpeaker_lt (h : SpeakerHeavy w) (hγ : 0 < γ)
    (ht : t ∈ groups {.speaker}) (hr : r ∈ groups univ) (u : Referent) :
    (meanings w γ t).real {u} * ∑ v ∈ withSpeakerᶜ, (meanings w γ r).real {v} <
      (meanings w γ r).real {u} * ∑ v ∈ withSpeakerᶜ, (meanings w γ (swap t)).real {v} := by
  have key := mul_mul_lt_mul_mul (exp_neg_mul_le hγ (dist_inclusive_le h ht hr u))
    (b := ∑ v ∈ withSpeakerᶜ, exp (-γ * w.dist v r))
    (b' := ∑ v ∈ withSpeakerᶜ, exp (-γ * w.dist v (swap t)))
    (by
      rw [mul_sum]
      exact sum_le_sum fun v hv ↦ exp_neg_mul_le hγ (by linarith [dist_swap_add_le h ht hr hv]))
    (totalWeight_le h hγ ht).1 (sum_nonneg fun _ _ ↦ (exp_pos _).le) (totalWeight_pos _).le
    (exp_pos _) (sum_pos (fun _ _ ↦ exp_pos _) compl_withSpeaker_nonempty) (totalWeight_pos _)
    (exp_pos _).le (exp_pos _).le (exp_mul_exp_mul_ratio_lt_one h hγ)
  simp only [meanings_real, ← sum_div]
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀
    (mul_pos (totalWeight_pos _) (totalWeight_pos _))
    (mul_pos (totalWeight_pos _) (totalWeight_pos _))]
  linarith [mul_lt_mul_of_pos_right key (totalWeight_pos (w := w) (γ := γ) r)]

/-! The joint masses of the referents of a set with a state, and the accuracy of a system. -/

section Joint

variable (M : Kernel Referent Referent) [IsMarkovKernel M] (need : Measure Referent)
  [IsProbabilityMeasure need]

private noncomputable def joint (s : Finset Referent) (u : Referent) : ℝ :=
  ∑ r ∈ s, need.real {r} * (M r).real {u}

private theorem accuracy_encoder (p : Person) : accuracy M need (encoder p) =
    Hm[need.map (inclusiveAs p)] + Hm[M ∘ₘ need] -
      ∑ x, ∑ u, negMulLog (joint M need {r | inclusiveAs p r = x} u) := by
  have hfst : ((encoder p ×ₖ M) ∘ₘ need).fst = need.map (inclusiveAs p) := by
    rw [Measure.fst, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod,
      encoder, Measure.deterministic_comp_eq_map]
  have hsnd : ((encoder p ×ₖ M) ∘ₘ need).snd = M ∘ₘ need := by
    rw [Measure.snd, Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
  rw [accuracy, measureMutualInfo_eq_measureEntropy_add_sub, hfst, hsnd]
  congr 1
  rw [measureEntropy_eq_sum, Fintype.sum_prod_type]
  congr! 5 with x _ u _
  rw [Measure.comp_real_singleton, joint, sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_real_singleton, encoder, Kernel.deterministic_apply]
  by_cases h : inclusiveAs p r = x <;> simp [h, measureReal_def]

/-- The two systems differ in accuracy by the difference of the costs of their mergers. -/
private theorem accuracy_first_sub_accuracy_second (hneed : need.map swap = need) :
    accuracy M need (encoder .first) - accuracy M need (encoder .second) =
      ∑ u, mergeCost (joint M need (groups {.speaker}) u) (joint M need (groups univ) u) -
      ∑ u, mergeCost (joint M need (groups {.addressee}) u) (joint M need (groups univ) u) := by
  have hH : Hm[need.map (inclusiveAs .second)] = Hm[need.map (inclusiveAs .first)] := by
    have := complexity_second hneed
    rwa [encoder, encoder, complexity_deterministic, complexity_deterministic] at this
  have hfib : ∀ x : Person × Bool, x ≠ (.first, true) → x ≠ (.second, true) →
      ({r | inclusiveAs .first r = x} : Finset Referent) =
        ({r | inclusiveAs .second r = x} : Finset Referent) := by decide
  have h₁ : ({r | inclusiveAs .first r = (.first, true)} : Finset Referent) =
      (groups {.speaker}).disjUnion (groups univ) (by decide) := by decide
  have h₂ : ({r | inclusiveAs .first r = (.second, true)} : Finset Referent) =
      groups {.addressee} := by decide
  have h₃ : ({r | inclusiveAs .second r = (.first, true)} : Finset Referent) =
      groups {.speaker} := by decide
  have h₄ : ({r | inclusiveAs .second r = (.second, true)} : Finset Referent) =
      (groups {.addressee}).disjUnion (groups univ) (by decide) := by decide
  rw [accuracy_encoder, accuracy_encoder, hH, sub_sub_sub_cancel_left, ← sum_sub_distrib,
    ← sum_subset (subset_univ {(.first, true), (.second, true)}) fun x _ hx ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hx
      rw [hfib x hx.1 hx.2, sub_self], sum_pair (by decide), h₁, h₂, h₃, h₄]
  simp only [joint, mergeCost, sum_disjUnion, sum_sub_distrib, sum_add_distrib]
  ring

end Joint

variable {need : Measure Referent} [IsProbabilityMeasure need]

omit [IsProbabilityMeasure need] in
private theorem joint_addressee (hneed : need.map swap = need) (M : Kernel Referent Referent)
    (u : Referent) : joint M need (groups {.addressee}) u =
      ∑ t ∈ groups {.speaker}, need.real {t} * (M (swap t)).real {u} := by
  rw [show groups {.addressee} = (groups {.speaker}).map swap.toEmbedding by decide, joint,
    sum_map]
  refine sum_congr rfl fun t _ ↦ ?_
  conv_lhs => rw [← hneed]
  rw [Equiv.coe_toEmbedding, map_measureReal_apply .of_discrete (.singleton _),
    ← Set.image_singleton, Set.preimage_image_eq _ swap.injective]

private theorem sum_need_mul_pos {s : Finset Referent} (hs : ∃ t ∈ s, need {t} ≠ 0)
    {f : Referent → ℝ} (hf : ∀ t ∈ s, 0 < f t) : 0 < ∑ t ∈ s, need.real {t} * f t :=
  let ⟨t, ht, h⟩ := hs
  sum_pos' (fun t ht ↦ mul_nonneg measureReal_nonneg (hf t ht).le) ⟨t, ht, mul_pos
    (measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 h)) (hf t ht)⟩

/-- Let the need for the speaker and for the addressee be the same, and let some exclusive and some
inclusive group be needed. If the speaker weighs more than the addressee and four times the other
two features together, the second-inclusive system is less accurate than the first-inclusive one,
at every precision. -/
theorem accuracy_second_lt (hneed : need.map swap = need)
    (hexcl : ∃ t : Referent, 2 ≤ t.1.card ∧ t.1.participants = {.speaker} ∧ need {t} ≠ 0)
    (hincl : ∃ t : Referent, 2 ≤ t.1.card ∧ t.1.participants = univ ∧ need {t} ≠ 0)
    (ha : 0 ≤ w.participant .addressee) (ho : 0 ≤ w.others) (hn : 0 ≤ w.number)
    (hs : w.participant .addressee + 4 * (w.others + w.number) < w.participant .speaker)
    (hγ : 0 < γ) :
    accuracy (meanings w γ) need (encoder .second) <
      accuracy (meanings w γ) need (encoder .first) := by
  have h : SpeakerHeavy w := ⟨ha, ho, hn, hs⟩
  have hE : ∃ t ∈ groups {.speaker}, need {t} ≠ 0 := by simpa [groups, and_assoc] using hexcl
  have hI : ∃ t ∈ groups univ, need {t} ≠ 0 := by simpa [groups, and_assoc] using hincl
  rw [← sub_pos, accuracy_first_sub_accuracy_second _ _ hneed, sub_pos]
  refine sum_mergeCost_lt withSpeaker_nonempty compl_withSpeaker_nonempty (fun u ↦ ?_)
    (fun u ↦ sum_need_mul_pos hI fun _ _ ↦ meanings_real_pos ..) ?_ (fun u ↦ ?_) fun u ↦ ?_
  · rw [joint_addressee hneed]
    exact sum_need_mul_pos hE fun _ _ ↦ meanings_real_pos ..
  · simp only [joint_addressee hneed]
    simp only [joint]
    rw [sum_comm, sum_comm (s := univ)]
    simp [← mul_sum]
  · simp only [joint_addressee hneed]
    simp only [joint]
    rw [sum_comm, sum_comm (s := withSpeaker), ← sub_pos]
    simp only [← mul_sum]
    refine (sum_need_mul_pos hE fun t ht ↦ sum_need_mul_pos hI fun r hr ↦
      sub_pos.2 (meanings_mul_sum_withSpeaker_lt h hγ ht hr u)).trans_eq ?_
    rw [sum_mul_sum, sum_mul_sum, sum_comm (s := groups univ), ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ by ring
  · simp only [joint_addressee hneed]
    simp only [joint]
    rw [sum_comm, sum_comm (s := withSpeakerᶜ), ← sub_pos]
    simp only [← mul_sum]
    refine (sum_need_mul_pos hE fun t ht ↦ sum_need_mul_pos hI fun r hr ↦
      sub_pos.2 (meanings_mul_sum_compl_withSpeaker_lt h hγ ht hr u)).trans_eq ?_
    rw [sum_mul_sum, sum_mul_sum, sum_comm (s := groups univ), ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ by ring

/-- In the egocentric model under the uniform need, the second-inclusive system has the higher
value of the objective at every precision and every positive trade-off. -/
theorem objective_first_lt_egocentric (hγ : 0 < γ) {β : ℝ} (hβ : 0 < β) :
    objective (meanings egocentric γ) (uniformOn Set.univ) (encoder .first) β <
      objective (meanings egocentric γ) (uniformOn Set.univ) (encoder .second) β := by
  have hU : (uniformOn (Set.univ : Set Referent)).map swap = uniformOn Set.univ :=
    map_equiv_uniformOn_univ swap
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Referent)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hne (t : Referent) : uniformOn (Set.univ : Set Referent) {t} ≠ 0 := by
    simp [uniformOn_univ]
  rw [objective, objective, complexity_second hU]
  refine sub_lt_sub_left (mul_lt_mul_of_pos_left (accuracy_second_lt hU
    ⟨⟨⟨{.speaker}, 1⟩, by decide⟩, by decide, rfl, hne _⟩
    ⟨⟨⟨univ, 0⟩, by decide⟩, by decide, rfl, hne _⟩ ?_ ?_ ?_ ?_ hγ) hβ) _
  all_goals norm_num [egocentric]

end Egocentric

/-! ### Against Harbour's parameters -/

/-- The partition a pronoun system induces on the participant sets of groups: two share a part
when the groups with those participants have the same forms. -/
def groupPartition {α : Type*} [DecidableEq α] (form : Referent → α) : Person.Partition :=
  .ofSetoid <| .ker fun P ↦ (Finset.univ.filter fun r : Referent ↦
    2 ≤ r.1.card ∧ r.1.participants = P).image form

theorem groupPartition_first :
    groupPartition (inclusiveAs .first) = .ofFeatures {.participant, .speaker} := by
  decide

theorem groupPartition_second :
    groupPartition (inclusiveAs .second) = .ofFeatures {.addressee, .participant} := by
  decide

/-- Harbour's parameters generate the partition of the groups in the first-inclusive system and in
neither the second-inclusive nor the third-inclusive one. -/
theorem groupPartition_mem_image_partition_iff {p : Person} :
    groupPartition (inclusiveAs p) ∈ Finset.univ.image Harbour2016.Setting.partition ↔
      p = .first := by
  rw [Harbour2016.image_partition_eq]
  revert p; decide

end ZaslavskyMaldonadoCulbertson2021
