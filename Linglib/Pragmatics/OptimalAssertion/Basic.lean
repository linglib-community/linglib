module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.SupClosed
public import Linglib.Semantics.Alternatives.Supported

/-!
# Optimal assertions

A speaker's information is a set of worlds `s`, and what she might have said a set of
alternatives. An assertion `φ` is admissible when she is certain of it, `s ⊆ φ`, the Maxim of
Quality, and optimal when it is admissible and she is certain of no alternative that
asymmetrically entails it. The alternatives the speaker is certain of are those her information
supports, `Alternatives.supported`. An optimal alternative is a minimal element of them, and their
least element when the alternatives are closed under intersection.

If *p or q* is optimal and `p` does not entail `q`, her information leaves open that `p` holds
without `q`. Where `s` is what the speaker believes, this is an ignorance inference. Where `s` is
the set of permitted worlds, it is a free choice inference.

This is Spector's optimal answer at the question that separates every two worlds, and the states
in which an assertion is optimal are those Sauerland's hearer infers from it. Benz and van Rooij's
optimal answers maximize the expert's expected utility in a support problem,
`SupportProblem.IsOptimal`; this predicate compares the alternatives by entailment alone.

## Main definitions

* `OptimalAssertion.IsOptimal`: the speaker is certain of the assertion and of no stronger
  alternative.

## Main results

* `OptimalAssertion.isOptimal_iff_minimal`: an alternative is optimal exactly when it is
  minimal among the alternatives the speaker is certain of.
* `OptimalAssertion.isOptimal_iff_isLeast`: with the alternatives closed under intersection,
  it is optimal exactly when it is the least of them.
* `OptimalAssertion.IsOptimal.nonempty_inter_sdiff`: an optimal disjunction leaves each disjunct
  open without the other.

## References

* [grice-1975]
* [spector-2007]
* [benz-vanrooij-2007]
* [sauerland-2004]
-/

@[expose] public section

namespace OptimalAssertion

open Set

variable {W : Type*} {s φ ψ : Set W} {alts : Set (Set W)}

/-- `φ` is an optimal assertion for a speaker in the state `s`, against the alternatives `alts`, if
the speaker is certain of `φ` and of no alternative that asymmetrically entails it ([spector-2007]'s
optimal answer, at the question that separates every two worlds). -/
@[mk_iff] structure IsOptimal (alts : Set (Set W)) (φ s : Set W) : Prop where
  /-- By Quality the assertion is admissible, in that the speaker is certain of it
  ([benz-vanrooij-2007]). -/
  admissible : s ⊆ φ
  /-- By Quantity the speaker is certain of no stronger alternative. -/
  not_ssubset : ∀ ψ ∈ alts, s ⊆ ψ → ¬ ψ ⊂ φ

/-- An alternative is optimal exactly when it is minimal among the alternatives the speaker is
certain of. -/
theorem isOptimal_iff_minimal (hφ : φ ∈ alts) :
    IsOptimal alts φ s ↔ Minimal (· ∈ Alternatives.supported alts s) φ :=
  ⟨fun h ↦ ⟨⟨hφ, h.admissible⟩, fun ψ hψ hle ↦
      by_contra fun hn ↦ h.not_ssubset ψ hψ.1 hψ.2 ⟨hle, hn⟩⟩,
    fun h ↦ ⟨h.1.2, fun _ hψ hsψ hlt ↦ hlt.2 (h.2 ⟨hψ, hsψ⟩ hlt.1)⟩⟩

/-- With the alternatives closed under intersection, an alternative is optimal exactly when it
entails every alternative the speaker is certain of. -/
theorem isOptimal_iff_isLeast (hinf : InfClosed alts) (hφ : φ ∈ alts) :
    IsOptimal alts φ s ↔ IsLeast (Alternatives.supported alts s) φ :=
  (isOptimal_iff_minimal hφ).trans <| DirectedOn.minimal_iff_isLeast fun _ ha _ hb ↦
    ⟨_, ⟨hinf ha.1 hb.1, subset_inter ha.2 hb.2⟩, inter_subset_left, inter_subset_right⟩

/-- If *`p` or `q`* is an optimal assertion, `q` is an alternative, and `p` does not entail `q`,
the state leaves open that `p` holds without `q`. -/
theorem IsOptimal.nonempty_inter_sdiff {p q : Set W} (h : IsOptimal alts (p ∪ q) s)
    (hq : q ∈ alts) (hpq : ¬ p ⊆ q) : (s ∩ (p \ q)).Nonempty :=
  let ⟨v, hv, hvq⟩ := not_subset.1 fun hsq ↦
    h.not_ssubset q hq hsq ⟨subset_union_right, fun hle ↦ hpq (subset_union_left.trans hle)⟩
  ⟨v, hv, (h.admissible hv).resolve_right hvq, hvq⟩

end OptimalAssertion
