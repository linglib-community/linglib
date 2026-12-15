module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Linglib.Semantics.Modality.Content
public import Linglib.Semantics.Modality.ConversationalBackground.Necessity
public import Linglib.Semantics.Modality.Counterpart
public import Linglib.Logic.ComparativeProbability.WorldOrdering

/-!
# Kratzer (2012): Modals and Conditionals

This file formalizes the distinction the book's second chapter draws, in its typology of
conversational backgrounds, between realistic backgrounds representing evidence of things and
informational backgrounds representing the propositional content of a source of information.
A rumor that Roger was elected chief can feed either. As evidence of things it determines the
worlds that contain a counterpart of the rumor, produced the same way; whether Roger's
counterpart was elected there depends on how reliable the source is, so *given the rumor,
Roger must have been elected chief* is false when the rumor rests on shaky evidence and true
only when the source is reliable. As a source of information it determines the worlds
compatible with what it says, so the German reportative *sollen* in *dem Gerücht nach soll
Roger zum Häuptling gewählt worden sein* is true whatever the rumor's provenance, even a lie.
The informational background is therefore not realistic, since the actual world need not be
among the worlds the rumor describes.

The chapter's definition of necessity does not suppose that there are closest worlds. Over
the natural numbers, with an ordering source whose premises are "at least `n`" for each `n`, a
larger number is always a better world and none is best; the necessities are then the propositions
true from some number on, where truth at the best worlds would make every proposition necessary.

The chapter's revised comparative possibility (§2.4) compares two propositions only on the worlds
where they differ. Along a ranking of worlds without ties, the probability measures that preserve
it are exactly those in which each world outweighs all worse worlds together, and Kratzer's toy
measure, giving the world `wᵢ` the probability `2ⁱ/15`, is one of them. Once two worlds are
unranked and a third is not above them the comparison is no longer transitive, so no measure
preserves it; the chapter observes this of its own measure for a ranking with a tie. Under the
Limit Assumption a ranking without ties has a single best world, so necessity and possibility
collapse (§2.5). With a tie they come apart. The necessary propositions are then those necessary
however the tie is resolved, a supervaluation that Stalnaker proposed for counterfactuals, and the
merely possible ones are those holding at exactly one of the tied best worlds.

## Implementation notes

The worlds record whether Roger was elected and whether the rumor exists. There is one rumor in
each world where it exists, and both backgrounds are taken from it: the evidence-of-things
background from the worlds that contain a counterpart of it, the informational one from the worlds
compatible with its content. At a world without the rumor both are empty. Any two of the rumors
are counterparts, so nothing is kept constant about how the rumor came about, as when the evidence
is shaky. The case of a reliable source is stated for any counterpart relation that relates
reliable sources only to reliable ones.

The toy examples' worlds are `Fin 4`, the index of `wᵢ` being `i`, and all of them are
accessible, so comparative possibility is `Kratzer` of the induced ordering with no modal
base to restrict it. The chapter states the rankings `O₁` and `O₂` of §2.5 directly; here they are
induced by nested ordering sources, and `O₁` is the ranking of §2.4. The general results of
§2.4–§2.5 are Kratzer's question and caveats answered for these operators rather than theorems the
chapter proves.

## References

* [kratzer-2012]
* [kratzer-1981] — the original typology of conversational backgrounds
* [stalnaker-1981] — the supervaluation over resolutions of an ordering, for counterfactuals
* [rullmann-matthewson-davis-2008] — the St'át'imcets reportative the chapter contrasts with
  German *sollen*
-/

@[expose] public section

open ModalLogic
open scoped PremiseOrdering SetRel

namespace Kratzer2012


/-- A world records whether Roger was elected chief and whether the rumor that he was exists. -/
abbrev World := Bool × Bool

/-- Roger was elected chief. -/
def chief : Set World := {w | w.1 = true}

/-- The rumor exists. -/
def rumor : Set World := {w | w.2 = true}

/-- The rumors, one for each world where the rumor exists. -/
abbrev Rumor := rumor

/-- As evidence of things, the rumor makes accessible the worlds that contain a counterpart of it.
Any two of the rumors are counterparts. -/
def evidence : ConversationalBackground World :=
  .ofAnchor Subtype.val (Counterpart.domain (Subtype.val : Rumor → World) .univ fun _ ↦ ∅)

/-- As a source of information, the rumor makes accessible the worlds compatible with its
content. -/
def content : ConversationalBackground World :=
  .ofAnchor Subtype.val (Content.compatible fun _ : Rumor ↦ Part.some chief)

theorem accessibleWorlds_evidence (r : Rumor) : evidence.accessibleWorlds r = rumor := by
  rw [evidence, ConversationalBackground.accessibleWorlds_ofAnchor Subtype.val_injective]
  ext v
  simp [Counterpart.mem_domain]

theorem accessibleWorlds_content (r : Rumor) : content.accessibleWorlds r = chief := by
  rw [content, ConversationalBackground.accessibleWorlds_ofAnchor Subtype.val_injective]
  ext v
  simp

theorem evidence_realistic : evidence.IsRealistic :=
  ConversationalBackground.isRealistic_ofAnchor_iff.2 <|
    Counterpart.graph_subset_domain_iff.2 fun _ _ h ↦ h.elim

/-- The content of the rumor is no realistic background, since the rumor can be false. -/
theorem content_not_realistic : ¬ content.IsRealistic := fun h ↦ by
  have := Content.graph_subset_compatible_iff.1
    (ConversationalBackground.isRealistic_ofAnchor_iff.1 h) ⟨(false, true), rfl⟩
  simp [chief] at this

-- (8b)
theorem sollen_holds (r : Rumor) : chief ∈ content.simpleNecessity r := by
  simp [accessibleWorlds_content]

-- (8a)
theorem not_must_chief (r : Rumor) : chief ∉ evidence.simpleNecessity r := by
  rw [ConversationalBackground.mem_simpleNecessity, accessibleWorlds_evidence]
  exact fun h ↦ Bool.false_ne_true (h (show (false, true) ∈ rumor from rfl))

theorem can_chief (r : Rumor) : evidence.simplePossibility r chief := by
  rw [ConversationalBackground.simplePossibility_iff, accessibleWorlds_evidence]
  exact ⟨(true, true), rfl, rfl⟩

-- (8a)
theorem must_of_reliable {α W : Type*} {w : α → W} {C : SetRel α α} {F : α → Set (Set W)}
    {reliable : Set α} {chief : W → Prop} (hC : ∀ a b, a ~[C] b → a ∈ reliable → b ∈ reliable)
    (h : ∀ a ∈ reliable, chief (w a)) {a : α} (ha : a ∈ reliable) :
    □[Counterpart.domain w C F] chief a :=
  fun _ ⟨⟨b, hb, hv⟩, _⟩ ↦ hv ▸ h b (hC a b hb ha)

/-! ### Necessity without closest worlds (§2.4) -/

section NoClosestWorlds

open Filter

/-- The ordering source whose premises, at every world, are the propositions "at least `n`". -/
def atLeast : ConversationalBackground ℕ := fun _ ↦ Set.range Set.Ici

private theorem le_atLeast_iff (w a b : ℕ) : (a ≤[atLeast w] b) ↔ b ≤ a :=
  (Preorder.ofLowerSets_le_iff _ a b).trans
    ⟨fun h ↦ h (Set.Ici b) ⟨b, rfl⟩ Set.self_mem_Ici,
      by rintro h _ ⟨n, rfl⟩ hn; exact le_trans hn h⟩

theorem bestWorlds_atLeast (w : ℕ) : ConversationalBackground.bestWorlds ⊥ atLeast w = ∅ := by
  ext u
  simp only [ConversationalBackground.mem_bestWorlds, ConversationalBackground.accessibleWorlds_bot,
      Set.mem_univ, true_and,
    forall_true_left, le_atLeast_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨u + 1, Nat.le_succ u, Nat.not_succ_le_self u⟩

theorem not_limitAssumption_atLeast (w : ℕ) : ¬ ConversationalBackground.LimitAssumption ⊥ atLeast w
    := fun h ↦ by
  obtain ⟨v, hv, -⟩ := h 0 (by simp)
  rwa [bestWorlds_atLeast] at hv

/-- With no closest worlds, a proposition is a necessity when it is true at every world from some
world on. -/
theorem necessity_atLeast (w : ℕ) : ConversationalBackground.necessity ⊥ atLeast w = atTop := by
  ext s
  simp only [ConversationalBackground.mem_necessity, ConversationalBackground.accessibleWorlds_bot,
      Set.mem_univ, true_and,
    forall_true_left, le_atLeast_iff, mem_atTop_sets]
  exact ⟨fun h ↦ let ⟨v, _, hv⟩ := h 0; ⟨v, fun z hz ↦ hv z hz⟩,
    fun ⟨a, ha⟩ u ↦ ⟨max u a, le_max_left _ _, fun z hz ↦ ha z (le_trans (le_max_right _ _) hz)⟩⟩

-- p. 40: necessity is not truth at the closest worlds when there are none.
theorem necessity_atLeast_ne_principal_bestWorlds (w : ℕ) :
    ConversationalBackground.necessity ⊥ atLeast w ≠ 𝓟 (ConversationalBackground.bestWorlds ⊥
        atLeast w) := by
  rw [necessity_atLeast, bestWorlds_atLeast, principal_empty]; exact atTop_neBot.ne

end NoClosestWorlds

/-! ### Grades of possibility (§2.4–§2.5)

Comparative possibility on a ranking of worlds is the revised lift `Kratzer`, which compares
two propositions only on the worlds where they differ. Along a ranking without ties, the
probability measures that preserve it are those in which each world outweighs all worse worlds
together, and once two worlds are unranked with a third not above them, no measure giving that
third world weight preserves it. Under the Limit Assumption a ranking without ties has a single
best world, so necessity and possibility coincide. The toy examples of §2.4 and §2.5 are
instances on four worlds. -/

namespace Grades

open MeasureTheory ComparativeProbability ComparativePossibility
open scoped ENNReal

-- §2.5
theorem mem_necessity_iff_possibility {W : Type*} {f g : ConversationalBackground W}
    {w : W} (s : Set W) (hlim : f.LimitAssumption g w) (hne : (f.accessibleWorlds w).Nonempty)
    (htot : ∀ u ∈ f.accessibleWorlds w, ∀ v ∈ f.accessibleWorlds w, (u ≤[g w] v) ∨ (v ≤[g w] u))
    (hanti : ∀ u ∈ f.accessibleWorlds w, ∀ v ∈ f.accessibleWorlds w,
      (u ≤[g w] v) → (v ≤[g w] u) → u = v) :
    s ∈ f.necessity g w ↔ f.possibility g w s := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv, -⟩ := hlim u hu
  have hbest : ∀ x ∈ f.bestWorlds g w, x = v := fun x hx ↦
    (htot x hx.1 v hv.1).elim (fun h ↦ hanti x hx.1 v hv.1 h (hv.2 hx.1 h))
      (fun h ↦ hanti x hx.1 v hv.1 (hx.2 hv.1 h) h)
  rw [ConversationalBackground.necessity_eq_principal hlim, Filter.mem_principal,
    ConversationalBackground.possibility_iff_exists_bestWorlds hlim]
  exact ⟨fun h ↦ ⟨v, hv, h hv⟩,
    fun ⟨x, hx, hpx⟩ y hy ↦ (hbest y hy).trans (hbest x hx).symm ▸ hpx⟩

/-! #### The toy example of §2.4 -/

/-- The worlds `w₀`, `w₁`, `w₂`, `w₃` of the toy examples. -/
abbrev World := Fin 4

/-- The ordering source of §2.4, `{w₃}`, `{w₂, w₃}` and `{w₁, w₂, w₃}` at every world, which
induces the ranking `O₁` of §2.5. -/
def ideal : ConversationalBackground World := fun _ ↦ {Set.Ici 3, Set.Ici 2, Set.Ici 1}

theorem atLeastAsGoodAs_ideal_iff (v w z : World) : (w ≤[ideal v] z) ↔ z ≤ w := by
  simp only [Preorder.ofLowerSets_le_iff, ideal, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_Ici]
  fin_omega

theorem le_ideal_eq : (≤[ideal 0]).le = (· ≥ ·) :=
  funext₂ fun w z ↦ propext (atLeastAsGoodAs_ideal_iff 0 w z)

/-- Kratzer's probability measure gives `wᵢ` the probability `2ⁱ/15`. -/
noncomputable def prob : Measure World :=
  ∑ i : World, (2 ^ (i : ℕ) / 15 : ℝ≥0∞) • Measure.dirac i

-- p. 42
theorem prob_coe (s : Finset World) : prob s = ((∑ i ∈ s, 2 ^ (i : ℕ) : ℕ) : ℝ≥0∞) / 15 := by
  simp [prob, Set.indicator_apply, Finset.sum_ite_mem, ENNReal.sum_div]

/-- Kratzer's measure is a probability measure. -/
instance : IsProbabilityMeasure prob where
  measure_univ := by
    rw [← Finset.coe_univ, prob_coe, show (∑ i : World, 2 ^ (i : ℕ) : ℕ) = 15 from rfl]
    exact ENNReal.div_self (by norm_num) (by norm_num)

theorem superincreasing_prob : Superincreasing prob := by
  intro a
  rw [← Finset.coe_Iio, ← Finset.coe_singleton, prob_coe, prob_coe,
    ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num), Nat.cast_lt]
  revert a
  decide

-- p. 43: `p` is a better possibility than `q` (p. 41) when it is at least as good a possibility
-- in the revised sense and not conversely.
theorem betterPossibility_iff (p q : Set World) :
    AsymmRel (Kratzer (≤[ideal 0]).le) p q ↔ prob q < prob p := by
  have h := kratzer_iff_measure_le_iff.2 superincreasing_prob
  rw [AsymmRel, le_ideal_eq, h, h, lt_iff_le_not_ge]

theorem isTrans_kratzer_ideal : IsTrans (Set World) (Kratzer (≤[ideal 0]).le) :=
  le_ideal_eq ▸ inferInstance

/-! #### The rankings of §2.5 -/

/-- The ordering source `{w₂}`, `{w₂, w₃}`, `{w₁, w₂, w₃}`, which induces the ranking `O₂`,
`w₂ < w₃ < w₁ < w₀`. -/
def swapped : ConversationalBackground World := fun _ ↦ {{2}, Set.Ici 2, Set.Ici 1}

/-- The ordering source `{w₂, w₃}`, `{w₁, w₂, w₃}` of p. 46, which induces the ranking `O₃`,
`w₂, w₃ < w₁ < w₀`, with a tie. -/
def tied : ConversationalBackground World := fun _ ↦ {Set.Ici 2, Set.Ici 1}

theorem bestWorlds_ideal : ConversationalBackground.bestWorlds ⊥ ideal 0 = {3} := by
  ext x
  simp only [ConversationalBackground.mem_bestWorlds, ConversationalBackground.accessibleWorlds_bot,
      Set.mem_univ, true_and,
    forall_const, atLeastAsGoodAs_ideal_iff, Set.mem_singleton_iff]
  revert x
  decide

theorem bestWorlds_swapped : ConversationalBackground.bestWorlds ⊥ swapped 0 = {2} := by
  ext x
  simp only [ConversationalBackground.mem_bestWorlds, ConversationalBackground.accessibleWorlds_bot,
      Set.mem_univ, true_and,
    forall_const, Preorder.ofLowerSets_le_iff, swapped, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp,
    forall_eq]
  revert x
  decide

theorem bestWorlds_tied : ConversationalBackground.bestWorlds ⊥ tied 0 = {2, 3} := by
  ext x
  simp only [ConversationalBackground.mem_bestWorlds, ConversationalBackground.accessibleWorlds_bot,
      Set.mem_univ, true_and,
    forall_const, Preorder.ofLowerSets_le_iff, tied, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp,
    forall_eq]
  revert x
  decide

private theorem mem_necessity_iff_forall {g : ConversationalBackground World} (s : Set World) :
    s ∈ ConversationalBackground.necessity ⊥ g 0 ↔ ∀ v ∈ ConversationalBackground.bestWorlds ⊥ g 0,
        v ∈ s := by
  rw [ConversationalBackground.necessity_eq_principal_of_finite, Filter.mem_principal,
      Set.subset_def]

private theorem possibility_iff_exists {g : ConversationalBackground World} (s : Set World) :
    ConversationalBackground.possibility ⊥ g 0 s ↔ ∃ v ∈ ConversationalBackground.bestWorlds ⊥ g 0,
        v ∈ s :=
  ConversationalBackground.possibility_iff_exists_bestWorlds (.of_finite _ _ _)

-- §2.5
theorem mem_necessity_iff (s : Set World) :
    s ∈ ConversationalBackground.necessity ⊥ ideal 0 ↔ 8 / 15 ≤ prob s := by
  classical
  have h : ∀ t : Finset World, 8 ≤ ∑ i ∈ t, 2 ^ (i : ℕ) ↔ 3 ∈ t := by decide
  rw [mem_necessity_iff_forall, bestWorlds_ideal, ← Set.coe_toFinset s, prob_coe,
    ← not_lt, ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num),
    ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 8), Nat.cast_lt, not_lt, h, Set.mem_toFinset]
  simp

-- §2.5
theorem possibility_iff (s : Set World) :
    ConversationalBackground.possibility ⊥ ideal 0 s ↔ 8 / 15 ≤ prob s := by
  refine (mem_necessity_iff_possibility s (.of_finite _ _ _)
    ⟨0, by simp [ConversationalBackground.accessibleWorlds_bot]⟩ (fun u _ v _ ↦ ?_)
    (fun u _ v _ h h' ↦ ?_)).symm.trans (mem_necessity_iff s)
  · simp only [atLeastAsGoodAs_ideal_iff]
    exact le_total v u
  · exact le_antisymm ((atLeastAsGoodAs_ideal_iff 0 v u).1 h')
      ((atLeastAsGoodAs_ideal_iff 0 u v).1 h)

-- p. 44
theorem mem_necessity_tied_iff (s : Set World) :
    s ∈ ConversationalBackground.necessity ⊥ tied 0 ↔ 2 ∈ s ∧ 3 ∈ s := by
  simp [mem_necessity_iff_forall, bestWorlds_tied]

-- p. 44
theorem mem_necessity_tied_iff_and (s : Set World) :
    s ∈ ConversationalBackground.necessity ⊥ tied 0 ↔
      s ∈ ConversationalBackground.necessity ⊥ ideal 0 ∧ s ∈ ConversationalBackground.necessity ⊥
          swapped 0 := by
  simp [mem_necessity_iff_forall, bestWorlds_tied, bestWorlds_ideal, bestWorlds_swapped,
    and_comm]

-- p. 45
theorem possibility_and_iff (s : Set World) :
    ConversationalBackground.possibility ⊥ ideal 0 s ∧ ConversationalBackground.possibility ⊥
        swapped 0 s ↔
      s ∈ ConversationalBackground.necessity ⊥ ideal 0 ∧ s ∈ ConversationalBackground.necessity ⊥
          swapped 0 := by
  simp [mem_necessity_iff_forall, possibility_iff_exists, bestWorlds_ideal,
    bestWorlds_swapped]

-- p. 45
theorem merelyPossible_tied_iff (s : Set World) :
    (ConversationalBackground.possibility ⊥ tied 0 s ∧ s ∉ ConversationalBackground.necessity ⊥ tied
        0) ↔
      Xor (2 ∈ s) (3 ∈ s) := by
  simp only [mem_necessity_tied_iff, possibility_iff_exists, bestWorlds_tied,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  rw [xor_iff_or_and_not_and]

/-- The probability measure of p. 46 gives `w₀`, `w₁`, `w₂`, `w₃` the probabilities `1/11`,
`2/11`, `4/11` and `4/11`. -/
noncomputable def probTied : Measure World :=
  ∑ i : World, (((![1, 2, 4, 4] : World → ℕ) i : ℝ≥0∞) / 11) • Measure.dirac i

theorem probTied_coe (s : Finset World) :
    probTied s = ((∑ i ∈ s, (![1, 2, 4, 4] : World → ℕ) i : ℕ) : ℝ≥0∞) / 11 := by
  simp [probTied, Set.indicator_apply, Finset.sum_ite_mem, ENNReal.sum_div]

/-- The measure of p. 46 is a probability measure. -/
instance : IsProbabilityMeasure probTied where
  measure_univ := by
    rw [← Finset.coe_univ, probTied_coe,
      show (∑ i : World, (![1, 2, 4, 4] : World → ℕ) i : ℕ) = 11 from rfl]
    exact ENNReal.div_self (by norm_num) (by norm_num)

-- p. 46
theorem mem_necessity_tied_iff_probTied (s : Set World) :
    s ∈ ConversationalBackground.necessity ⊥ tied 0 ↔ 8 / 11 ≤ probTied s := by
  classical
  have h : ∀ t : Finset World, 8 ≤ ∑ i ∈ t, (![1, 2, 4, 4] : World → ℕ) i ↔ 2 ∈ t ∧ 3 ∈ t := by
    decide
  rw [mem_necessity_tied_iff, ← Set.coe_toFinset s, probTied_coe, ← not_lt,
    ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num),
    ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 8), Nat.cast_lt, not_lt, h]
  simp

-- p. 46
theorem possibility_tied_iff_probTied (s : Set World) :
    ConversationalBackground.possibility ⊥ tied 0 s ↔ 4 / 11 ≤ probTied s := by
  classical
  have h : ∀ t : Finset World, 4 ≤ ∑ i ∈ t, (![1, 2, 4, 4] : World → ℕ) i ↔ 2 ∈ t ∨ 3 ∈ t := by
    decide
  rw [possibility_iff_exists, bestWorlds_tied, ← Set.coe_toFinset s, probTied_coe,
    ← not_lt, ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num),
    ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 4), Nat.cast_lt, not_lt, h]
  simp

-- p. 46
theorem not_kratzer_tied_iff (μ : Measure World) :
    ¬ ∀ A B : Set World, Kratzer (≤[tied 0]).le A B ↔ μ B ≤ μ A := by
  refine not_forall_kratzer_iff_le (a := 2) (b := 3) (c := 1) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ μ <;>
  simp [AsymmRel, Preorder.ofLowerSets_le_iff, tied]

end Grades

end Kratzer2012
