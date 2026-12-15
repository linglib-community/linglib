/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Edit
public import Linglib.Phonology.Autosegmental.Realization
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Spreading a tier

Spreading tier `j` from the `m`th symbol of a realization onto the `n`th is a change of lines to
another tier `i`, `AR.spreadTier`: the token of the `n`th symbol on tier `i` is delinked from its
own token on `j` and linked to that of the `m`th. When the primitives have at most one token on
the two tiers, the result has no crossing lines exactly when no symbol strictly between the two
has a line between those tiers: a symbol with a line there blocks, and one without is
transparent.

## Main definitions

* `AR.spreadTier`: the change of lines that spreads a tier.

## Main results

* `AR.link_spreadTier`: the lines after spreading.
* `AR.noCrossing_spreadTier_iff`: spreading crosses no line if and only if nothing intervenes.

## References

* [sagey-1986]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [DecidableEq ι]

variable {S : Type*} (g₀ : S → AR τ) {w : List S} {i j : ι} {m n : ℕ}

/-- Spreading tier `j` from the `m`th symbol of a realization onto the `n`th: the token of the
`n`th symbol on tier `i` is delinked from its own token on `j` and linked to that of
the `m`th symbol. -/
def spreadTier (w : List S) (i j : ι) (m n : ℕ) : AR τ :=
  ((w.map g₀).prod.eraseLine i j (tierOffset g₀ i w n)
      (tierOffset g₀ j w n)).addLine
    i j (tierOffset g₀ i w n) (tierOffset g₀ j w m)

/-- Spreading a tier crosses no line exactly when no symbol strictly between the two has a line
between the two tiers. -/
theorem noCrossing_spreadTier_iff (hij : i ≠ j)
    (hp : ∀ s, ((g₀ s).word i).length ≤ 1) (hc : ∀ s, ((g₀ s).word j).length ≤ 1)
    (hm : m < w.length) (hn : n < w.length) (hmj : (g₀ w[m]).word j ≠ [])
    (hnp : (g₀ w[n]).word i ≠ []) (hw : (w.map g₀).prod.NoCrossing) :
    (spreadTier g₀ w i j m n).NoCrossing ↔
      ∀ k (hk : k < w.length), k ∈ Set.uIoo m n → ¬ (g₀ w[k]).Link i j 0 0 := by
  have mono := fun i ↦ tierOffset_mono g₀ i w
  have strict {i : ι} {k k' : ℕ} (hk : k < w.length) (hne : (g₀ w[k]).word i ≠ [])
      (hlt : k < k') : tierOffset g₀ i w k < tierOffset g₀ i w k' :=
    (Nat.lt_add_of_pos_right (List.length_pos_iff.2 hne)).trans_le
      (tierOffset_add_length_le g₀ i w hlt hk)
  rw [spreadTier, noCrossing_addLine_iff (X := eraseLine ..) hij
    (tierOffset_lt_length g₀ _ w hn hnp) (tierOffset_lt_length g₀ _ w hm hmj),
    and_iff_right (hw.anti eraseLine_le)]
  constructor
  · intro h k hk hkmn hl
    have hkp := List.ne_nil_of_length_pos hl.lt_left
    have hkj := List.ne_nil_of_length_pos hl.lt_right
    have hkn : k ≠ n := ne_of_mem_of_not_mem hkmn Set.right_notMem_uIoo
    have hne := mt (eq_of_tierOffset_eq g₀ _ w hk hn hkp hnp) hkn
    have hc := h (tierOffset g₀ i w k, tierOffset g₀ j w k) <| link_eraseLine.2
      ⟨(link_prod_map_of_length_le_one hp hc).2 ⟨k, hk, rfl, rfl, hl⟩, fun he ↦ hne he.2.2.1,
        fun he ↦ hij he.1⟩
    rcases le_total m n with hmn | hnm
    · rw [Set.uIoo_of_le hmn] at hkmn
      exact hc.elim (fun h ↦ (strict hk hkp hkmn.2).not_ge h.1)
        fun h ↦ (strict hm hmj hkmn.1).not_ge h.2
    · rw [Set.uIoo_of_ge hnm] at hkmn
      exact hc.elim (fun h ↦ (strict hk hkj hkmn.2).not_ge h.2)
        fun h ↦ (strict hn hnp hkmn.1).not_ge h.1
  · rintro h ⟨r, s⟩ hrs
    obtain ⟨k, hk, rfl, rfl, hl⟩ :=
      (link_prod_map_of_length_le_one hp hc).1 (link_eraseLine.1 hrs).1
    have hk' : k ∉ Set.uIoo m n := fun hmem ↦ h k hk hmem hl
    rw [Set.uIoo, Set.mem_Ioo, not_and_or, not_lt, not_lt, le_inf_iff, sup_le_iff] at hk'
    exact hk'.symm.imp (fun h ↦ ⟨mono _ h.2, mono _ h.1⟩) fun h ↦ ⟨mono _ h.2, mono _ h.1⟩

theorem link_spreadTier (hij : i ≠ j) (hm : m < w.length)
    (hn : n < w.length) (hmj : (g₀ w[m]).word j ≠ []) (hnp : (g₀ w[n]).word i ≠ [])
    {i' j' : ι} {p q : ℕ} :
    (spreadTier g₀ w i j m n).Link i' j' p q ↔
      ((w.map g₀).prod.Link i' j' p q ∧
        ¬ (i' = i ∧ j' = j ∧ p = tierOffset g₀ i w n ∧
          q = tierOffset g₀ j w n) ∧
        ¬ (i' = j ∧ j' = i ∧ p = tierOffset g₀ j w n ∧
          q = tierOffset g₀ i w n)) ∨
      (i' = i ∧ j' = j ∧ p = tierOffset g₀ i w n ∧
          q = tierOffset g₀ j w m ∨
        i' = j ∧ j' = i ∧ p = tierOffset g₀ j w m ∧
          q = tierOffset g₀ i w n) := by
  rw [spreadTier, link_addLine, link_eraseLine, word_eraseLine]
  exact or_congr_right ((and_iff_right hij).trans
    ((and_iff_right (tierOffset_lt_length g₀ _ w hn hnp)).trans
      (and_iff_right (tierOffset_lt_length g₀ _ w hm hmj))))

end Autosegmental.AR
