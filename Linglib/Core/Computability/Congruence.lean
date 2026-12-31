/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Congruence`.
-/
module

public import Mathlib.Order.BooleanSubalgebra
public import Linglib.Core.Computability.SyntacticMonoid

/-!
# Languages saturated by a congruence

A congruence `c` of the free monoid *saturates* a language `L` if `L` is a union of classes of `c`,
that is, if `c` is contained in the syntactic congruence of `L`. The languages that `c` saturates
form a Boolean algebra closed under quotients by words, and they are regular when `c` has finite
index. A map on words whose value at a concatenation is determined by its values at the two parts
gives a congruence, which saturates the languages that decide membership by the value of the map.

## Main definitions

* `Con.languages`: the Boolean algebra of languages that a congruence saturates.
* `FreeMonoid.kerCon`: the congruence relating two words with the same value under a map.

## Main results

* `Con.isRegular_of_mem_languages`: a language saturated by a congruence of finite index is regular.
* `Con.languages_inf`: when `c` has finite index, the languages saturated by `c ⊓ d` are the Boolean
  combinations of the languages saturated by `c` and those saturated by `d`.
* `FreeMonoid.mem_languages_kerCon`: the congruence of a map `g` saturates a language exactly when
  two words with the same value under `g` are both in it or both outside it.

## References

* [pin-mfa]
-/

@[expose] public section

/-! ### The languages a congruence saturates -/

namespace Con

open Language

variable {α β : Type*} {c d : Con (FreeMonoid α)} {L : Language α}

/-- The languages a congruence `c` of the free monoid saturates, the unions of classes of `c`.
They form a Boolean subalgebra of `Language α`. -/
def languages (c : Con (FreeMonoid α)) : BooleanSubalgebra (Language α) :=
  (saturated (.principal c)).comap
    (CompleteLatticeHom.setPreimage FreeMonoid.toList).toBoundedLatticeHom

@[simp] theorem mem_languages : L ∈ c.languages ↔ c ≤ L.syntacticCon := .rfl

/-- A congruence saturates a language exactly when congruent words are both in it or both out. -/
theorem mem_languages_iff_forall :
    L ∈ c.languages ↔ ∀ ⦃u v : FreeMonoid α⦄, c u v → (u.toList ∈ L ↔ v.toList ∈ L) :=
  le_syntactic_iff

/-- A congruence saturates a language exactly when its quotient map recognizes the language. -/
theorem mem_languages_iff_recognizes : L ∈ c.languages ↔ Recognizes c.mk' L := by
  rw [recognizes_iff_ker_le, mk'_ker, mem_languages]

/-- A language is saturated by its syntactic congruence, the coarsest that saturates it. -/
theorem _root_.Language.mem_languages_syntacticCon (L : Language α) :
    L ∈ L.syntacticCon.languages :=
  mem_languages.2 le_rfl

/-- A finer congruence saturates more languages. -/
theorem languages_antitone : Antitone (languages (α := α)) := fun _ _ h _ hL ↦ h.trans hL

theorem leftQuotient_mem_languages (h : L ∈ c.languages) (u : List α) :
    L.leftQuotient u ∈ c.languages :=
  h.trans (L.syntacticCon_le_leftQuotient u)

theorem rightQuotient_mem_languages (h : L ∈ c.languages) (u : List α) :
    L.rightQuotient u ∈ c.languages :=
  h.trans (L.syntacticCon_le_rightQuotient u)

/-- The inverse image of a language a congruence saturates, under a homomorphism of free monoids,
is saturated by the inverse image of the congruence. -/
theorem comap_mem_languages {d : Con (FreeMonoid β)} {L : Language β} (h : L ∈ d.languages)
    (φ : FreeMonoid α →* FreeMonoid β) :
    stringComap φ L ∈ (d.comap φ (map_mul φ)).languages :=
  mem_languages_iff_forall.2 fun _ _ huv ↦ mem_languages_iff_forall.1 h huv

/-- A language saturated by a congruence of finite index is regular. -/
theorem isRegular_of_mem_languages [Finite c.Quotient] (h : L ∈ c.languages) : L.IsRegular :=
  .of_factorsThrough_leftQuotient (g := fun w ↦ c.mk' (FreeMonoid.ofList w))
    (fun _ _ e ↦ Set.ext fun x ↦ mem_languages_iff_forall.1 h <| by
      simpa [FreeMonoid.ofList_append] using c.mul ((Con.eq c).1 e) (c.refl (.ofList x)))
    (Set.toFinite _)

/-- When `c` has finite index, the languages saturated by `c ⊓ d` are the Boolean combinations of
the languages saturated by `c` and those saturated by `d`. -/
theorem languages_inf [Finite c.Quotient] : (c ⊓ d).languages = c.languages ⊔ d.languages := by
  refine le_antisymm (fun L hL ↦ ?_)
    (sup_le (languages_antitone inf_le_left) (languages_antitone inf_le_right))
  have hc (q : c.Quotient) : {w | c.mk' (.ofList w) = q} ∈ c.languages :=
    mem_languages_iff_forall.2 fun u v h ↦
      show c.mk' u = q ↔ c.mk' v = q from (congrArg (· = q) ((Con.eq c).2 h)).to_iff
  have hd (q : c.Quotient) :
      {w | ∃ w' ∈ L, c.mk' (.ofList w') = q ∧ d (.ofList w) (.ofList w')} ∈ d.languages :=
    mem_languages_iff_forall.2 fun _ _ h ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨d.trans (d.symm h), d.trans h⟩
  have e : L = ⨆ q : c.Quotient, ({w | c.mk' (.ofList w) = q} ⊓
      {w | ∃ w' ∈ L, c.mk' (.ofList w') = q ∧ d (.ofList w) (.ofList w')} : Language α) := by
    ext w
    rw [Language.mem_iSup]
    refine ⟨fun hw ↦ ⟨_, rfl, w, hw, rfl, d.refl _⟩, ?_⟩
    rintro ⟨_, rfl, w', hw', hc, hd⟩
    exact (mem_languages_iff_forall.1 hL (u := .ofList w) (v := .ofList w')
      (inf_iff_and.2 ⟨(Con.eq c).1 hc.symm, hd⟩)).2 hw'
  rw [e]
  exact BooleanSubalgebra.iSup_mem fun q ↦ BooleanSubalgebra.inf_mem
    (le_sup_left (a := c.languages) (hc q))
    (le_sup_right (b := d.languages) (hd q))

end Con

/-! ### The congruence of a test map -/

namespace FreeMonoid

variable {α β : Type*} {g : List α → β}
  {hg : ∀ {u u' v v' : List α}, g u = g u' → g v = g v' → g (u ++ v) = g (u' ++ v')}
  {u v : FreeMonoid α} {L : Language α}

/-- The congruence of the free monoid relating two words with the same value under `g`, for a map
`g` whose value at a concatenation is determined by its values at the two parts. -/
def kerCon (g : List α → β)
    (hg : ∀ {u u' v v' : List α}, g u = g u' → g v = g v' → g (u ++ v) = g (u' ++ v')) :
    Con (FreeMonoid α) where
  toSetoid := Setoid.ker fun u : FreeMonoid α ↦ g u.toList
  mul' h₁ h₂ := hg h₁ h₂

@[simp] theorem kerCon_iff : kerCon g hg u v ↔ g u.toList = g v.toList := .rfl

/-- The congruence of a map with finite range has finite index. -/
theorem finite_quotient_kerCon (h : (Set.range g).Finite) : Finite (kerCon g hg).Quotient :=
  have : Finite (Set.range fun u : FreeMonoid α ↦ g u.toList) :=
    (h.subset (Set.range_comp_subset_range toList g)).to_subtype
  .of_equiv _ (Setoid.quotientKerEquivRange fun u : FreeMonoid α ↦ g u.toList).symm

/-- The congruence of `g` saturates a language exactly when two words with the same value under
`g` are both in it or both outside it. -/
theorem mem_languages_kerCon :
    L ∈ (kerCon g hg).languages ↔ ∀ ⦃a b : List α⦄, g a = g b → (a ∈ L ↔ b ∈ L) :=
  Con.mem_languages_iff_forall.trans
    ⟨fun h _ _ e ↦ h (u := .ofList _) (v := .ofList _) e, fun h _ _ e ↦ h e⟩

end FreeMonoid
