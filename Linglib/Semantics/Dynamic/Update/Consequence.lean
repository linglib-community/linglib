module

public import Linglib.Semantics.Dynamic.Update.Additive
public import Mathlib.Order.FixedPoints
public import Mathlib.Tactic.TFAE

/-!
# Consequence in dynamic semantics

A sentence is an update of information states, a state *accepts* a sentence if the update leaves it
unchanged, and a *text* updates a state sentence by sentence. Veltman defines three notions of
validity for an argument.

* It is *valid₁* if updating the minimal state with the premises gives a state that accepts the
  conclusion.
* It is *valid₂* if updating any state with the premises gives such a state.
* It is *valid₃* if every state that accepts the premises accepts the conclusion.

## Main definitions

* `DynamicSemantics.text`: the update of a state with a list of sentences.
* `DynamicSemantics.EntailsFrom`, `DynamicSemantics.Entails`,
  `DynamicSemantics.PreservesAcceptance`: the three notions of validity.

## Main results

* `DynamicSemantics.Entails.preservesAcceptance`: validity₂ implies validity₃.
* `DynamicSemantics.tfae_entails`: for additive updates the three notions coincide.
* `DynamicSemantics.exists_update_entailsFrom_iff`, `DynamicSemantics.exists_update_entails_iff`,
  `DynamicSemantics.exists_update_preservesAcceptance_iff`: the structural rules of each notion.

## Implementation notes

States are ordered by inclusion, so a more informed state lies lower and the minimal state is `⊤`.
Veltman orients the order the other way, with the minimal state `0` at the bottom and the sum of two
states their join.

A sentence is identified with its update, except in the structural characterizations, which relate
the sentences of a language `L`. Veltman states the characterization of validity₁ and refers to van
Benthem for a way to prove it; the canonical system used here has not been compared with that proof,
and the characterizations of validity₂ and validity₃ are not in Veltman's paper.

## References

* [F. Veltman, *Defaults in Update Semantics*][veltman-1996]
* [J. van Benthem, *Language in Action*][van-benthem-1991]
-/

@[expose] public section

namespace DynamicSemantics

open Function

universe u

variable {α : Type*}

/-! ### Texts -/

/-- The update of `σ` with a **text**, `σ[ψ₁]⋯[ψₙ]`, applies the sentences from the left. -/
def text (ψs : List (α → α)) (σ : α) : α := ψs.foldl (fun σ ψ ↦ ψ σ) σ

@[simp] theorem text_nil (σ : α) : text [] σ = σ := rfl

@[simp] theorem text_cons (ψ : α → α) (ψs : List (α → α)) (σ : α) :
    text (ψ :: ψs) σ = text ψs (ψ σ) := rfl

@[simp] theorem text_append (ψs χs : List (α → α)) (σ : α) :
    text (ψs ++ χs) σ = text χs (text ψs σ) :=
  List.foldl_append ..

theorem text_induction {ψs : List (α → α)} (P : (α → α) → Prop) (hid : P id)
    (hcomp : ∀ f g, P f → P g → P (g ∘ f)) (h : ∀ ψ ∈ ψs, P ψ) : P (text ψs) := by
  induction ψs with
  | nil => exact hid
  | cons ψ ψs ih =>
    rw [List.forall_mem_cons] at h
    exact hcomp _ _ h.1 (ih h.2)

theorem isFixedPt_text {ψs : List (α → α)} {σ : α} (h : ∀ ψ ∈ ψs, IsFixedPt ψ σ) :
    IsFixedPt (text ψs) σ :=
  text_induction (IsFixedPt · σ) rfl (fun _ _ hf hg ↦ IsFixedPt.comp hg hf) h

/-! ### Consequence -/

section Consequence

/-- `ψs` entails `φ` from `σ` if updating `σ` with `ψs` gives a state that accepts `φ`. Entailment
from the minimal state is Veltman's validity₁. -/
def EntailsFrom (σ : α) (ψs : List (α → α)) (φ : α → α) : Prop := IsFixedPt φ (text ψs σ)

/-- `ψs` **entails** `φ` if updating any state with `ψs` gives a state that accepts `φ`. This is
Veltman's validity₂. -/
def Entails (ψs : List (α → α)) (φ : α → α) : Prop := ∀ σ, EntailsFrom σ ψs φ

/-- `ψs` **preserves acceptance** to `φ` if every state that accepts each of `ψs` accepts `φ`. This
is Veltman's validity₃. -/
def PreservesAcceptance (ψs : List (α → α)) (φ : α → α) : Prop :=
  ∀ σ, (∀ ψ ∈ ψs, IsFixedPt ψ σ) → IsFixedPt φ σ

@[inherit_doc EntailsFrom]
scoped notation:50 ψs:51 " ⊩₁ " φ:51 => EntailsFrom ⊤ ψs φ

@[inherit_doc Entails]
scoped notation:50 ψs:51 " ⊩₂ " φ:51 => Entails ψs φ

@[inherit_doc PreservesAcceptance]
scoped notation:50 ψs:51 " ⊩₃ " φ:51 => PreservesAcceptance ψs φ

variable {σ : α} {ψs χs : List (α → α)} {φ f g : α → α}

theorem entails_singleton_iff : Entails [f] φ ↔ φ ∘ f = f :=
  ⟨fun h ↦ funext h, fun h σ ↦ congrFun h σ⟩

theorem Entails.trans (h₁ : Entails ψs g) (h₂ : Entails [g] φ) : Entails ψs φ :=
  fun σ ↦ (congrArg (IsFixedPt φ) (h₁ σ)).mp (h₂ _)

/-- Validity₂ implies validity₃ in every update system. -/
theorem Entails.preservesAcceptance (h : Entails ψs φ) : PreservesAcceptance ψs φ :=
  fun σ hσ ↦ (isFixedPt_text hσ).eq ▸ h σ

theorem PreservesAcceptance.mono (h : PreservesAcceptance ψs φ) (hsub : ψs ⊆ χs) :
    PreservesAcceptance χs φ :=
  fun σ hσ ↦ h σ fun ψ hψ ↦ hσ ψ (hsub hψ)

theorem Entails.append_left (h : Entails ψs φ) (χs : List (α → α)) : Entails (χs ++ ψs) φ :=
  fun σ ↦ by simpa [EntailsFrom] using h (text χs σ)

/-- **Sequential Monotony** and **Sequential Cut**, the two directions of the equivalence: inserting
a conclusion right after its premises does not change what follows. -/
theorem EntailsFrom.insert_iff (h : EntailsFrom σ ψs φ) {θs : List (α → α)} {χ : α → α} :
    EntailsFrom σ (ψs ++ φ :: θs) χ ↔ EntailsFrom σ (ψs ++ θs) χ := by
  simp only [EntailsFrom, text_append, text_cons, h.eq]

theorem entailsFrom_append_self (hφ : ∀ σ, IsFixedPt φ (φ σ)) : EntailsFrom σ (ψs ++ [φ]) φ := by
  simpa [EntailsFrom] using hφ _

theorem preservesAcceptance_iff_entails (h : ∀ σ, ∀ ψ ∈ ψs, IsFixedPt ψ (text ψs σ)) :
    PreservesAcceptance ψs φ ↔ Entails ψs φ :=
  ⟨fun hp σ ↦ hp _ (h σ), Entails.preservesAcceptance⟩

end Consequence

/-! ### Veltman's constraints -/

section Constraints

variable [Preorder α] {ψs : List (α → α)} {φ ψ : α → α}

theorem text_le (h : ∀ ψ ∈ ψs, ψ ≤ id) : text ψs ≤ id :=
  text_induction (· ≤ id) le_rfl (fun _ _ hf hg σ ↦ (hg _).trans (hf σ)) h

theorem monotone_text (h : ∀ ψ ∈ ψs, Monotone ψ) : Monotone (text ψs) :=
  text_induction Monotone monotone_id (fun _ _ hf hg ↦ hg.comp hf) h

/-- Validity₁ implies validity₂ when the premises satisfy Monotony and the conclusion Persistence,
whether or not the premises are persistent themselves. -/
theorem entailsFrom_top_iff_entails [OrderTop α] (hψs : ∀ ψ ∈ ψs, Monotone ψ)
    (hφ : IsLowerSet (fixedPoints φ)) : EntailsFrom ⊤ ψs φ ↔ Entails ψs φ :=
  ⟨fun h _ ↦ hφ (monotone_text hψs le_top) h, fun h ↦ h ⊤⟩

theorem isFixedPt_text_of_mem (h : ∀ ψ ∈ ψs, ψ ≤ id) (hψ : ψ ∈ ψs)
    (hidem : ∀ σ, IsFixedPt ψ (ψ σ)) (hpers : IsLowerSet (fixedPoints ψ)) (σ : α) :
    IsFixedPt ψ (text ψs σ) := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hψ
  simpa using hpers (text_le (fun χ hχ ↦ h χ (by simp [hχ])) _) (hidem _)

end Constraints

/-! ### Monotone updates -/

/-- Under Strengthening and Monotony the greatest state below `σ` that accepts a sentence is the
greatest fixed point of the update met with `σ`. -/
theorem isGreatest_gfp_inf_const [CompleteLattice α] (f : α →o α) (hle : ⇑f ≤ id) (σ : α) :
    IsGreatest (Set.Iic σ ∩ fixedPoints f) (f ⊓ OrderHom.const α σ).gfp := by
  convert OrderHom.isGreatest_gfp_le (f ⊓ OrderHom.const α σ) using 1
  exact Set.ext fun a ↦ ⟨fun h ↦ le_inf h.2.ge h.1, fun h ↦
    ⟨(le_inf_iff.1 h).2, le_antisymm (hle a) (le_inf_iff.1 h).1⟩⟩

/-! ### Additive updates -/

section Additive

variable [SemilatticeInf α] [OrderTop α] {φ : α → α} {ψs : List (α → α)}

/-- For additive updates the three consequence relations coincide. -/
theorem tfae_entails (hψs : ∀ ψ ∈ ψs, IsAdditive ψ) (hφ : IsAdditive φ) :
    [EntailsFrom ⊤ ψs φ, Entails ψs φ, PreservesAcceptance ψs φ].TFAE := by
  tfae_have 1 ↔ 2 :=
    entailsFrom_top_iff_entails (fun ψ hψ ↦ (hψs ψ hψ).monotone) hφ.isLowerSet_fixedPoints
  tfae_have 3 ↔ 2 := preservesAcceptance_iff_entails fun σ ψ hψ ↦
    isFixedPt_text_of_mem (fun χ hχ ↦ (hψs χ hχ).le) hψ (hψs ψ hψ).isFixedPt_apply
      (hψs ψ hψ).isLowerSet_fixedPoints σ
  tfae_finish

/-- For additive updates an argument is valid when the contents of the premises jointly entail the
content of the conclusion. -/
theorem preservesAcceptance_iff_forall_le (hψs : ∀ ψ ∈ ψs, IsAdditive ψ) (hφ : IsAdditive φ) :
    PreservesAcceptance ψs φ ↔ ∀ σ, (∀ ψ ∈ ψs, σ ≤ ψ ⊤) → σ ≤ φ ⊤ :=
  forall_congr' fun _ ↦ imp_congr
    (forall₂_congr fun ψ hψ ↦ (hψs ψ hψ).isFixedPt_iff) hφ.isFixedPt_iff

end Additive

/-! ### Structural rules -/

section StructuralRules

variable {L : Type u} {R : List L → L → Prop}

open Classical in
/-- The canonical update for a relation `R` between texts and sentences. A state is a list of
sentences. A sentence that the state already `R`-entails leaves it unchanged, and any other is
appended to it. -/
private noncomputable def canonicalUpdate (R : List L → L → Prop) (φ : L) (X : List L) : List L :=
  if R X φ then X else X ++ [φ]

private theorem isFixedPt_canonicalUpdate_iff {φ : L} {X : List L} :
    IsFixedPt (canonicalUpdate R φ) X ↔ R X φ := by
  by_cases h : R X φ <;> simp [IsFixedPt, canonicalUpdate, h]

private theorem isFixedPt_canonicalUpdate_apply (hrefl : ∀ X φ, R (X ++ [φ]) φ) (φ : L)
    (X : List L) : IsFixedPt (canonicalUpdate R φ) (canonicalUpdate R φ X) := by
  rw [isFixedPt_canonicalUpdate_iff, canonicalUpdate]
  split_ifs with h
  exacts [h, hrefl X φ]

private theorem entailsFrom_canonicalUpdate_iff
    (hins : ∀ ψs θs φ χ, R ψs φ → (R (ψs ++ φ :: θs) χ ↔ R (ψs ++ θs) χ)) (X ψs : List L) (φ : L) :
    EntailsFrom X (ψs.map (canonicalUpdate R)) (canonicalUpdate R φ) ↔ R (X ++ ψs) φ := by
  rw [EntailsFrom, isFixedPt_canonicalUpdate_iff]
  suffices ∀ Z, R (text (ψs.map (canonicalUpdate R)) X ++ Z) φ ↔ R (X ++ ψs ++ Z) φ by
    simpa using this []
  induction ψs generalizing X with
  | nil => simp
  | cons ψ ψs ih =>
    intro Z
    rw [List.map_cons, text_cons, ih]
    by_cases h : R X ψ
    · simp [canonicalUpdate, h, hins _ _ _ _ h]
    · simp [canonicalUpdate, h]

/-- Reflexivity, Sequential Monotony and Sequential Cut characterize validity₁ in the update systems
that satisfy Idempotence. -/
theorem exists_update_entailsFrom_iff :
    (∃ (α : Type u) (σ₀ : α) (u : L → α → α), (∀ φ σ, IsFixedPt (u φ) (u φ σ)) ∧
        ∀ ψs φ, R ψs φ ↔ EntailsFrom σ₀ (ψs.map u) (u φ)) ↔
      (∀ ψs φ, R (ψs ++ [φ]) φ) ∧
        ∀ ψs θs φ χ, R ψs φ → (R (ψs ++ φ :: θs) χ ↔ R (ψs ++ θs) χ) := by
  refine ⟨fun ⟨α, σ₀, u, hidem, hR⟩ ↦ ⟨fun ψs φ ↦ ?_, fun ψs θs φ χ h ↦ ?_⟩, fun ⟨hrefl, hins⟩ ↦
    ⟨List L, [], canonicalUpdate R, isFixedPt_canonicalUpdate_apply hrefl, fun ψs φ ↦ ?_⟩⟩
  · simpa [hR] using entailsFrom_append_self (hidem φ)
  · simpa [hR] using ((hR ψs φ).1 h).insert_iff
  · simpa using (entailsFrom_canonicalUpdate_iff hins [] ψs φ).symm

/-- The rules of validity₁ together with Left Monotony characterize validity₂ in the update systems
that satisfy Idempotence. -/
theorem exists_update_entails_iff :
    (∃ (α : Type u) (u : L → α → α), (∀ φ σ, IsFixedPt (u φ) (u φ σ)) ∧
        ∀ ψs φ, R ψs φ ↔ Entails (ψs.map u) (u φ)) ↔
      (∀ ψs φ, R (ψs ++ [φ]) φ) ∧
        (∀ ψs θs φ χ, R ψs φ → (R (ψs ++ φ :: θs) χ ↔ R (ψs ++ θs) χ)) ∧
        ∀ χs ψs φ, R ψs φ → R (χs ++ ψs) φ := by
  refine ⟨fun ⟨α, u, hidem, hR⟩ ↦ ⟨fun ψs φ ↦ ?_, fun ψs θs φ χ h ↦ ?_, fun χs ψs φ h ↦ ?_⟩,
    fun ⟨hrefl, hins, hleft⟩ ↦ ⟨List L, canonicalUpdate R,
      isFixedPt_canonicalUpdate_apply hrefl, fun ψs φ ↦ ⟨fun h X ↦ ?_, fun h ↦ ?_⟩⟩⟩
  · simpa [hR, Entails] using fun σ ↦ entailsFrom_append_self (σ := σ) (hidem φ)
  · simpa [hR, Entails] using forall_congr' fun σ ↦ ((hR ψs φ).1 h σ).insert_iff
  · simpa [hR] using ((hR ψs φ).1 h).append_left (χs.map u)
  · exact (entailsFrom_canonicalUpdate_iff hins X ψs φ).2 (hleft X ψs φ h)
  · simpa using (entailsFrom_canonicalUpdate_iff hins [] ψs φ).1 (h [])

/-- The rules of a classical consequence relation characterize validity₃ in the update systems that
satisfy Idempotence. -/
theorem exists_update_preservesAcceptance_iff :
    (∃ (α : Type u) (u : L → α → α), (∀ φ σ, IsFixedPt (u φ) (u φ σ)) ∧
        ∀ ψs φ, R ψs φ ↔ PreservesAcceptance (ψs.map u) (u φ)) ↔
      (∀ ψs φ, φ ∈ ψs → R ψs φ) ∧ ∀ ψs χs φ, (∀ χ ∈ χs, R ψs χ) → R χs φ → R ψs φ := by
  refine ⟨fun ⟨α, u, _, hR⟩ ↦ ⟨fun ψs φ h ↦ ?_, fun ψs χs φ hχs h ↦ ?_⟩, fun ⟨hrefl, hcut⟩ ↦
    ⟨List L, canonicalUpdate R, isFixedPt_canonicalUpdate_apply fun X φ ↦ hrefl _ _ (by simp),
      fun ψs φ ↦ ⟨fun h X hX ↦ ?_, fun h ↦ ?_⟩⟩⟩
  · exact (hR ψs φ).2 fun σ hσ ↦ hσ _ (List.mem_map_of_mem h)
  · refine (hR ψs φ).2 fun σ hσ ↦ (hR χs φ).1 h σ ?_
    simpa using fun χ hχ ↦ (hR ψs χ).1 (hχs χ hχ) σ hσ
  · rw [isFixedPt_canonicalUpdate_iff]
    exact hcut X ψs φ (fun χ hχ ↦
      isFixedPt_canonicalUpdate_iff.1 (hX _ (List.mem_map_of_mem hχ))) h
  · refine isFixedPt_canonicalUpdate_iff.1 (h ψs ?_)
    simpa [isFixedPt_canonicalUpdate_iff] using hrefl ψs

end StructuralRules

end DynamicSemantics
