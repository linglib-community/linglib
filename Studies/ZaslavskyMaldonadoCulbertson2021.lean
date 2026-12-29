module

public import Linglib.Pragmatics.InformationBottleneck.Basic
public import Linglib.Syntax.Person.Configuration
public import Studies.Harbour2016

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
trade-off. Harbour's two person features draw the line without weights: they generate the partition
of the groups in the first-inclusive system and in neither of the others.

## Implementation notes

A referent is a configuration of at most three members, three standing for three or more. Number is
one feature, as in the unbiased model, where the authors count the two bits that encode it as one,
so the number term of the distance is whether the numbers differ. The precision $\gamma$, which the
authors fix from the speaker's memory capacity, and the need distribution, which they infer from
corpora, are parameters. The inferred need gives the speaker at least the probability of the
addressee, so it need not be preserved by the exchange. The uniform need, which the authors also
consider, is.

## TODO

The lower accuracy of the second-inclusive system in the egocentric model is not proved.

## References

* [zaslavsky-maldonado-culbertson-2021]
* [zaslavsky-kemp-regier-tishby-2018]
* [harbour-2016]
* [zwicky-1977b]
-/

@[expose] public section

namespace ZaslavskyMaldonadoCulbertson2021

open MeasureTheory ProbabilityTheory InformationBottleneck Person SpeechAct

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

section Need

variable {need : Measure Referent} [IsProbabilityMeasure need] (hneed : need.map swap = need)

include hneed

/-- Under a need distribution that the exchange of the speaker and the addressee preserves, the
first-inclusive and the second-inclusive system are equally complex. -/
theorem complexity_second :
    complexity need (encoder .second) = complexity need (encoder .first) := by
  simp only [encoder_second]
  rw [complexity_map _ _ .of_discrete rename.injective,
    complexity_comap _ _ .of_discrete swap.injective, hneed]

theorem accuracy_second {w : Weights} (h : w.participant .speaker = w.participant .addressee)
    (γ : ℝ) :
    accuracy (meanings w γ) need (encoder .second) =
      accuracy (meanings w γ) need (encoder .first) := by
  have : IsProbabilityMeasure (need.map swap) := by rwa [hneed]
  have : IsMarkovKernel (((encoder .first).comap swap .of_discrete).map rename) :=
    Kernel.IsMarkovKernel.map _ .of_discrete
  simp only [encoder_second]
  rw [accuracy_map _ _ _ .of_discrete rename.injective,
    accuracy_comap _ _ (meanings w γ) _ .of_discrete .of_discrete swap.injective
      (meanings_comap_swap h γ)]
  simp only [hneed]

/-- If moreover the speaker and the addressee have the same weight, the two systems have the same
value of the Information Bottleneck objective at every trade-off. -/
theorem objective_second {w : Weights} (h : w.participant .speaker = w.participant .addressee)
    (γ β : ℝ) :
    objective (meanings w γ) need (encoder .second) β =
      objective (meanings w γ) need (encoder .first) β := by
  rw [objective, objective, complexity_second hneed, accuracy_second hneed h]

end Need

-- the uniform need is preserved by the exchange
example : (uniformOn (Set.univ : Set Referent)).map swap = uniformOn Set.univ :=
  map_equiv_uniformOn_univ swap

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
