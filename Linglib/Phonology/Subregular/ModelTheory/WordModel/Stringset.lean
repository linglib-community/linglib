module

public import Linglib.Phonology.Subregular.ModelTheory.WordModel.Factor
public import Linglib.Phonology.Subregular.Stringset.StrictlyLocal
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise

/-!
# Strictly local and strictly piecewise languages on word models

The strictly piecewise languages are the sets of words a set of forbidden factors cuts out under
precedence, and from width two up the strictly local languages are those it cuts out among padded
words under successor.

## Main results

* `Language.isStrictlyPiecewise_iff_isExtent_avoids`,
  `Language.isStrictlyLocal_iff_isExtent_avoids`:
  the strictly piecewise and the strictly local languages as extents of avoidance on word models.

## References

* [rogers-lambert-2019]
-/

@[expose] public section

open FirstOrder FirstOrder.Language List

namespace Language

open Subregular Subregular.WordModel

variable {α : Type*} {L : Language α} {k : ℕ}

/-- A language is strictly `k`-piecewise exactly when a set of forbidden `k`-factors cuts it out
among the word models of words under precedence. -/
theorem isStrictlyPiecewise_iff_isExtent_avoids :
    L.IsStrictlyPiecewise k ↔
      Order.IsExtent ((wordLanguage α {.prec}).Avoids (fun w : List α ↦ WordModel ({·}) w) k)
        (L : Set (List α)) := by
  refine isStrictlyPiecewise_iff_language_image.trans
    (Iff.trans ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩ isExtent_avoids_iff.symm)
  · have hw := (factors_subset_iUnion₂_factors_iff_sublist (b := id)).1 hw
    rw [← h]
    exact fun s hs hsw ↦ (hw s hsw hs).imp fun z hz ↦ ⟨hz.1, hz.2, hs⟩
  · exact Set.Subset.antisymm (fun w hw ↦ h w
      ((factors_subset_iUnion₂_factors_iff_sublist (b := id)).2
        fun c hc hck ↦ (hw c hck hc).imp fun z hz ↦ ⟨hz.1, hz.2.1⟩))
      fun w hw s hs hsw ↦ ⟨w, hw, hsw, hs⟩

/-- From width two up, a language is strictly `k`-local exactly when a set of forbidden
`k`-factors cuts it out among the word models of padded words under successor. -/
theorem isStrictlyLocal_iff_isExtent_avoids (hk : 2 ≤ k) :
    L.IsStrictlyLocal k ↔
      Order.IsExtent ((wordLanguage (Option α) {.succ}).Avoids
        (fun w : List α ↦ WordModel ({·}) (boundary k w)) k) (L : Set (List α)) := by
  have hlen (w : List α) : k ≤ (boundary k w).length := by rw [length_boundary]; omega
  refine isStrictlyLocal_iff_language_image.trans
    (Iff.trans ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩ isExtent_avoids_iff.symm)
  · have hw := (factors_subset_iUnion₂_factors_iff_infix (b := boundary k)).1 hw
    rw [← h]
    exact fun f hf hfw ↦ (hw f hfw hf.le).imp fun z hz ↦ ⟨hz.1, hz.2, hf⟩
  · refine Set.Subset.antisymm (fun w hw ↦ h w
      ((factors_subset_iUnion₂_factors_iff_infix (b := boundary k)).2 fun c hc hck ↦ ?_))
      fun w hw f hf hfw ↦ ⟨w, hw, hfw, hf⟩
    obtain ⟨d, hdw, hd, hcd⟩ := List.exists_infix_length_eq hc hck (hlen w)
    obtain ⟨z, hz, hdz, -⟩ := hw d hd hdw
    exact ⟨z, hz, hcd.trans hdz⟩

end Language
