module

public import Linglib.Pragmatics.OptimalAssertion.Basic

/-!
# The epistemic step: primary and secondary implicatures

Neo-Gricean accounts derive a scalar implicature in two steps. The *primary* implicature of an
assertion is that the speaker is not certain of a stronger alternative, and the *secondary*
implicature is that the speaker is certain that the alternative is false.

A speaker's epistemic state is a set of worlds `s : Set W`, and an epistemic proposition, what an
utterance implicates about the speaker, is a set of states `Set (Set W)`. Certainty `Kφ` is the
principal down-set `Set.Iic φ`. So `¬Kψ` is `(Set.Iic ψ)ᶜ`, `K¬ψ` is `Set.Iic ψᶜ`, and competence
`Kψ ∨ K¬ψ` is `Set.Iic ψ ∪ Set.Iic ψᶜ`. The empty state, a member of every `Set.Iic`, is the
inconsistent speaker.

Asserting `φ` implicates `Kφ` by Quality and the primary implicature `¬Kψ` of each alternative
`ψ` that asymmetrically entails `φ`. For such a `ψ`, `K¬ψ` is a secondary implicature if it is
consistent with `Kφ` and all the primary implicatures. The states satisfying `Kφ` and the primary
implicatures are those in which `φ` is an optimal assertion.

## Main definitions

* `OptimalAssertion.primaryImplicatures`: the primary implicatures of the stronger alternatives,
  conjoined.
* `OptimalAssertion.IsSecondaryImplicature`: the consistency condition on `K¬ψ`.

## Main results

* `OptimalAssertion.isSecondaryImplicature_iff`: `K¬ψ` is a secondary implicature iff `φ \ ψ`
  entails no stronger alternative.
* `OptimalAssertion.compl_Iic_inter_Iic_union`: on consistent states, `¬Kψ` and competence about
  `ψ` amount to `K¬ψ`, Geurts's Standard Recipe.
* `OptimalAssertion.isOptimal_iff_mem`: an assertion is optimal in the states that satisfy Quality
  and the primary implicatures.

## Implementation notes

The assertion enters the consistency check as `Kφ`, by Quality, as in Sauerland's own
derivation for disjunction. Against the bare proposition `φ` the secondary implicature `K¬A` of
*A or B* would not be blocked.

`Kφ` and the primary implicatures are the hearer's inferences about the speaker's beliefs, not
public commitments in the sense of `Commitment.perform`. The two meet at Quality, where Sincerity
turns the speaker's commitment to the asserted `φ` into the belief `Kφ`.

## References

* [sauerland-2004]
* [geurts-2010]
* [soames-1982]
* [horn-1989]
* [vanrooij-schulz-2004]
* [spector-2006]
-/

@[expose] public section

namespace OptimalAssertion

open Set

variable {W ι : Type*} {s φ ψ : Set W} {alts : Set (Set W)}

/-! ### Primary and secondary implicatures -/

/-- The primary implicatures of `φ` against `alts`, conjoined: the states not certain of any
alternative that asymmetrically entails `φ` ([sauerland-2004] (42)). -/
def primaryImplicatures (alts : Set (Set W)) (φ : Set W) : Set (Set W) :=
  ⋂ ψ ∈ alts ∩ Iio φ, (Iic ψ)ᶜ

@[simp] theorem mem_primaryImplicatures :
    s ∈ primaryImplicatures alts φ ↔ ∀ ψ ∈ alts, ψ ⊂ φ → ¬ s ⊆ ψ := by
  simp [primaryImplicatures]

/-- `K¬ψ` is a secondary implicature of asserting `φ` against `alts` iff `¬Kψ` is a primary
implicature and `K¬ψ` is consistent with `Kφ` and all the primary implicatures
([sauerland-2004] (43)). -/
def IsSecondaryImplicature (alts : Set (Set W)) (φ ψ : Set W) : Prop :=
  ψ ∈ alts ∧ ψ ⊂ φ ∧ ((Iic φ ∩ primaryImplicatures alts φ ∩ Iic ψᶜ) \ {∅}).Nonempty

/-- The strengthened meaning `φ \ ψ` is the canonical witness: `K¬ψ` is a secondary implicature
iff `φ \ ψ` entails no stronger alternative. -/
theorem isSecondaryImplicature_iff : IsSecondaryImplicature alts φ ψ ↔
    ψ ∈ alts ∧ ψ ⊂ φ ∧ ∀ χ ∈ alts, χ ⊂ φ → ¬ φ \ ψ ⊆ χ := by
  refine and_congr_right fun _ ↦ and_congr_right fun hψ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s, ⟨⟨hφ, hprim⟩, hs⟩, -⟩ χ hχ hχφ hsub
    exact mem_primaryImplicatures.1 hprim χ hχ hχφ fun w hw ↦ hsub ⟨hφ hw, hs hw⟩
  · exact ⟨φ \ ψ, ⟨⟨sdiff_subset, mem_primaryImplicatures.2 h⟩, fun _ hw ↦ hw.2⟩,
      (sdiff_nonempty.2 hψ.2).ne_empty⟩

theorem isSecondaryImplicature_range_iff {f : ι → Set W} {i : ι} :
    IsSecondaryImplicature (range f) φ (f i) ↔ f i ⊂ φ ∧ ∀ j, f j ⊂ φ → ¬ φ \ f i ⊆ f j := by
  simp [isSecondaryImplicature_iff]

theorem isSecondaryImplicature_singleton : IsSecondaryImplicature {ψ} φ ψ ↔ ψ ⊂ φ := by
  simp only [isSecondaryImplicature_iff, mem_singleton_iff, forall_eq, true_and,
    and_iff_left_iff_imp]
  exact fun h _ hsub ↦ h.2 fun w hw ↦ by_contra fun hψ ↦ hψ (hsub ⟨hw, hψ⟩)

/-! ### Competence and the Standard Recipe -/

/-- The Standard Recipe: on consistent states, the weak implicature `¬Kψ` together with
competence about `ψ`, `Kψ ∨ K¬ψ`, is the strong implicature `K¬ψ`. -/
theorem compl_Iic_inter_Iic_union (ψ : Set W) :
    (Iic ψ)ᶜ ∩ (Iic ψ ∪ Iic ψᶜ) = Iic ψᶜ \ {∅} := by
  ext s
  simp only [mem_inter_iff, mem_compl_iff, mem_Iic, mem_union, mem_sdiff, mem_singleton_iff]
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨hc.resolve_left h, fun he ↦ h (he ▸ empty_subset ψ)⟩,
    fun ⟨hψ, hs⟩ ↦ ⟨fun h ↦ ?_, Or.inr hψ⟩⟩
  obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.1 hs
  exact hψ hw (h hw)

/-! ### The speaker's side -/

/-- `φ` is an optimal assertion in the states that satisfy Quality and the primary
implicatures. -/
theorem isOptimal_iff_mem :
    IsOptimal alts φ s ↔ s ∈ Iic φ ∩ primaryImplicatures alts φ := by
  rw [isOptimal_iff, mem_inter_iff, mem_primaryImplicatures]
  exact and_congr_right fun _ ↦ ⟨fun h ψ hψ hlt hsub ↦ h ψ hψ hsub hlt,
    fun h ψ hψ hsub hlt ↦ h ψ hψ hlt hsub⟩

end OptimalAssertion
