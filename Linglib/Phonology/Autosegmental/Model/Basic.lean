/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Linglib.Core.ModelTheory.Factor
public import Linglib.Phonology.Autosegmental.Basic

/-!
# Autosegmental representations as structures

An autosegmental representation is a structure on its positions: each carries a label of its tier,
successor relates the neighbouring positions of one tier, and association the positions a line
joins. One representation is contained in another exactly when each of its words occurs in the
other's at an offset of the tier's own and its lines are lines there. A homomorphism between
representations is always injective, since successor fixes the distance between any two positions
of a tier, so that for representations occurrence and containment are one relation.

Both factors of a concatenation are contained in it. A structure that maps into a concatenation,
and only to positions of one of the two factors, maps into that factor.

This structure keeps the order of a tier and reads a line in both directions, on any family of
tiers. The Kripke model of a representation on a tree of tiers keeps only the dominance of one
position by another, and is the structure of its modal language.

## Main definitions

* `Autosegmental.language τ`: the signature of representations with labels `τ`.
* `Autosegmental.AR.Model X`: the positions of `X` as a structure.
* `Autosegmental.AR.Pos.place`: the tier of a position and its place there.

## Main results

* `Autosegmental.AR.isContained_iff_exists_offset`: containment of representations by the offsets
  of their tiers.
* `Autosegmental.AR.isContained_of_mul_of_lt`, `Autosegmental.AR.isContained_of_mul_of_le`:
  containment in one factor of a concatenation.

## References

* [jardine-2019]
* [chandlee-eyraud-heinz-jardine-rawski-2019]
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Structure Function

namespace Autosegmental

variable {ι : Type u} {τ : ι → Type v}

/-- The relation symbols of autosegmental representations. -/
inductive Rel (τ : ι → Type v) : ℕ → Type (max u v)
  /-- A position is on a tier and bears a label there. -/
  | label (a : Σ i, τ i) : Rel τ 1
  /-- One position immediately precedes another on their tier. -/
  | succ : Rel τ 2
  /-- A line joins two positions. -/
  | assoc : Rel τ 2

variable (τ) in
/-- The signature of autosegmental representations with labels in `τ i` on tier `i`. -/
def language : FirstOrder.Language := ⟨fun _ ↦ Empty, Rel τ⟩

instance : (language τ).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-! ### Representations as structures -/

namespace AR

variable {X Y : AR τ}

/-- The positions of a representation as a structure of the signature `language τ`. -/
def Model (X : AR τ) : Type u := X.Pos

instance (X : AR τ) : (language τ).Structure X.Model where
  RelMap
    | .label a, x => ⟨(x 0).1, X.label (x 0)⟩ = a
    | .succ, x => (x 0).1 = (x 1).1 ∧ ((x 1).2 : ℕ) = (x 0).2 + 1
    | .assoc, x => X.assoc.Adj (x 0) (x 1)

theorem Pos.ext_val {v w : X.Pos} (h : v.1 = w.1) (h' : (v.2 : ℕ) = w.2) : v = w := by
  obtain ⟨i, p⟩ := v
  obtain ⟨j, q⟩ := w
  obtain rfl : i = j := h
  exact congrArg _ (Fin.ext h')

/-- The tier of a position and its place there. -/
def Pos.place (v : X.Pos) : ι × ℕ := (v.1, v.2)

theorem Pos.place_injective : Injective (Pos.place : X.Pos → ι × ℕ) := fun _ _ ↦ Pos.mk_inj.1

/-- A type whose elements have the places of a representation is in bijection with its
positions. -/
noncomputable def Pos.equivOfPlace {M : Type*} (f : M → ι × ℕ) (hf : Injective f)
    (h : ∀ i p, (∃ m, f m = (i, p)) ↔ p < (X.word i).length) : M ≃ X.Pos :=
  .ofBijective (fun m ↦ ⟨(f m).1, (f m).2, (h _ _).1 ⟨m, rfl⟩⟩)
    ⟨fun _ _ hm ↦ hf (congrArg Pos.place hm), fun v ↦ ((h v.1 v.2).2 v.2.2).imp fun _ hm ↦
      Pos.place_injective hm⟩

@[simp] theorem Pos.place_equivOfPlace {M : Type*} {f : M → ι × ℕ} (hf : Injective f)
    (h : ∀ i p, (∃ m, f m = (i, p)) ↔ p < (X.word i).length) (m : M) :
    (Pos.equivOfPlace f hf h m).place = f m := rfl

theorem relMap_label {a : Σ i, τ i} {x : Fin 1 → X.Model} :
    RelMap (L := language τ) (Rel.label a) x ↔
      (X.word (Pos.place (x 0)).1)[(Pos.place (x 0)).2]?.map (Sigma.mk _) = some a := by
  have h : (X.word (Pos.place (x 0)).1)[(Pos.place (x 0)).2]? = some (X.label (x 0)) :=
    List.getElem?_eq_getElem _
  rw [h, Option.map_some, Option.some_inj]
  rfl

theorem relMap_succ {x : Fin 2 → X.Model} :
    RelMap (L := language τ) Rel.succ x ↔ (Pos.place (x 0)).1 = (Pos.place (x 1)).1 ∧
      (Pos.place (x 1)).2 = (Pos.place (x 0)).2 + 1 := .rfl

theorem relMap_assoc {x : Fin 2 → X.Model} :
    RelMap (L := language τ) Rel.assoc x ↔
      X.Link (Pos.place (x 0)).1 (Pos.place (x 1)).1 (Pos.place (x 0)).2 (Pos.place (x 1)).2 := .rfl

theorem label_map (φ : X.Model →[language τ] Y.Model) (v : X.Pos) :
    (⟨Sigma.fst (φ v : Y.Pos), Y.label (φ v)⟩ : Σ i, τ i) = ⟨v.1, X.label v⟩ :=
  φ.map_rel (Rel.label ⟨v.1, X.label v⟩) ![v] rfl

/-- A homomorphism of representations moves each tier by an offset of its own. -/
theorem exists_offset (φ : X.Model →[language τ] Y.Model) : ∃ o : ι → ℕ, ∀ i p hp,
    ∃ hq, φ (⟨i, p, hp⟩ : X.Pos) = (⟨i, p + o i, hq⟩ : Y.Pos) := by
  classical
  let f (v : X.Pos) : Y.Pos := φ v
  have tier (v : X.Pos) : (f v).1 = v.1 := congrArg Sigma.fst (label_map φ v)
  refine ⟨fun i ↦ if h : 0 < (X.word i).length then (f ⟨i, 0, h⟩).2 else 0, fun i p hp ↦ ?_⟩
  suffices h : ((f ⟨i, p, hp⟩).2 : ℕ) = p + (f ⟨i, 0, Nat.zero_lt_of_lt hp⟩).2 by
    simp only [Nat.zero_lt_of_lt hp, ↓reduceDIte]
    have hlt := (f ⟨i, p, hp⟩).2.2
    rw [h, show (f ⟨i, p, hp⟩).1 = i from tier _] at hlt
    exact ⟨hlt, Pos.ext_val (tier _) h⟩
  induction p with
  | zero => simp
  | succ p ih =>
    have h : _ ∧ ((f ⟨i, p + 1, hp⟩).2 : ℕ) = (f ⟨i, p, by omega⟩).2 + 1 :=
      φ.map_rel Rel.succ ![(⟨i, p, by omega⟩ : X.Pos), (⟨i, p + 1, hp⟩ : X.Pos)] ⟨rfl, rfl⟩
    rw [h.2, ih (by omega)]
    omega

/-- A homomorphism of representations is injective. -/
theorem injective_of_hom (φ : X.Model →[language τ] Y.Model) : Injective φ := by
  obtain ⟨o, ho⟩ := exists_offset φ
  rintro ⟨i, p, hp⟩ ⟨j, q, hq⟩ h
  obtain ⟨_, hv⟩ := ho i p hp
  obtain ⟨_, hw⟩ := ho j q hq
  have h : (⟨i, p + o i, _⟩ : Y.Pos) = ⟨j, q + o j, _⟩ := hv.symm.trans (h.trans hw)
  obtain rfl : i = j := congrArg Sigma.fst h
  have : p + o i = q + o i := congrArg (fun v : Y.Pos ↦ (v.2 : ℕ)) h
  exact Pos.ext_val rfl (by simpa using this)

/-- One representation is contained in another exactly when its words occur in the other's at
some offset of each tier, at which its lines are lines of the other. -/
theorem isContained_iff_exists_offset : (language τ).IsContained X.Model Y.Model ↔
    ∃ o : ι → ℕ, (∀ i, X.word i <+: (Y.word i).drop (o i)) ∧
      ∀ i j p q, X.Link i j p q → Y.Link i j (p + o i) (q + o j) := by
  constructor
  · rintro ⟨φ, -⟩
    obtain ⟨o, ho⟩ := exists_offset φ
    refine ⟨o, fun i ↦ List.prefix_iff_getElem?.2 fun p hp ↦ ?_, fun i j p q h ↦ ?_⟩
    · obtain ⟨hq, h⟩ := ho i p hp
      have hl := label_map φ ⟨i, p, hp⟩
      rw [h] at hl
      rw [List.getElem?_drop, Nat.add_comm, List.getElem?_eq_getElem hq]
      exact congrArg some (eq_of_heq (Sigma.mk.inj hl).2)
    · obtain ⟨_, hv⟩ := ho i p h.lt_left
      obtain ⟨_, hw⟩ := ho j q h.lt_right
      have hr : Y.assoc.Adj (φ (⟨i, p, h.lt_left⟩ : X.Pos)) (φ (⟨j, q, h.lt_right⟩ : X.Pos)) :=
        φ.map_rel Rel.assoc ![(⟨i, p, h.lt_left⟩ : X.Pos), (⟨j, q, h.lt_right⟩ : X.Pos)] h
      rw [hv, hw] at hr
      exact hr
  · rintro ⟨o, hw, hl⟩
    have hget (i p) (hp : p < (X.word i).length) : (Y.word i)[p + o i]? = some (X.word i)[p] := by
      rw [← List.prefix_iff_getElem?.1 (hw i) p hp, List.getElem?_drop, Nat.add_comm]
    let φ : X.Model →[language τ] Y.Model :=
      { toFun v := ⟨v.1, v.2 + o v.1, (List.getElem?_eq_some_iff.1 (hget _ _ v.2.2)).1⟩
        map_fun' f := isEmptyElim f
        map_rel' := by
          rintro _ (a | _ | _) x h
          · obtain rfl : (⟨(x 0).1, X.label (x 0)⟩ : Σ i, τ i) = a := h
            exact Sigma.ext rfl
              (heq_of_eq (List.getElem?_eq_some_iff.1 (hget _ _ (x 0).2.2)).2)
          · obtain ⟨h₁, h₂⟩ := h
            refine ⟨h₁, ?_⟩
            change ((x 1).2 : ℕ) + o (x 1).1 = (x 0).2 + o (x 0).1 + 1
            have := congrArg o h₁
            omega
          · exact hl _ _ _ _ h }
    exact ⟨φ, injective_of_hom φ⟩

theorem isContained_mul_right (X Y : AR τ) :
    (language τ).IsContained X.Model (X * Y).Model :=
  isContained_iff_exists_offset.2
    ⟨0, fun _ ↦ by simp, fun i j p q h ↦ by simpa using (link_mul i j p q).2 (.inl h)⟩

theorem isContained_mul_left (X Y : AR τ) :
    (language τ).IsContained Y.Model (X * Y).Model :=
  isContained_iff_exists_offset.2 ⟨fun i ↦ (X.word i).length, fun _ ↦ by simp, fun i j p q h ↦
    (link_mul i j _ _).2 <| .inr ⟨Nat.le_add_left .., Nat.le_add_left .., by simpa using h⟩⟩

/-! ### Structures mapping into representations -/

section Hom

variable {M : Type*} [(language τ).Structure M]

/-- Neighbours of a structure go to neighbouring positions of one tier or to the ends of a line. -/
theorem of_adj_gaifman (φ : M →[language τ] X.Model) {a b : M}
    (h : ((language τ).gaifman M).Adj a b) :
    let v : X.Pos := φ a
    let w : X.Pos := φ b
    (v.1 = w.1 ∧ ((w.2 : ℕ) = v.2 + 1 ∨ (v.2 : ℕ) = w.2 + 1)) ∨ X.Link v.1 w.1 v.2 w.2 := by
  obtain ⟨hne, hab⟩ := h
  have key {a b : M} (hne : a ≠ b) : (∃ (n : ℕ) (R : (language τ).Relations n) (xs : Fin n → M),
      RelMap R xs ∧ a ∈ Set.range xs ∧ b ∈ Set.range xs) →
      let v : X.Pos := φ a
      let w : X.Pos := φ b
      (v.1 = w.1 ∧ ((w.2 : ℕ) = v.2 + 1 ∨ (v.2 : ℕ) = w.2 + 1)) ∨ X.Link v.1 w.1 v.2 w.2 := by
    rintro ⟨_, _ | _ | _, xs, hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact absurd (congrArg xs (Subsingleton.elim i j)) hne
    · obtain ⟨h₁, h₂⟩ := φ.map_rel Rel.succ xs hR
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hne, .inl ⟨h₁, .inl h₂⟩, .inl ⟨h₁.symm, .inr h₂⟩, absurd rfl hne]
    · have h : X.Link _ _ _ _ := φ.map_rel Rel.assoc xs hR
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hne, .inr h, .inr h.symm, absurd rfl hne]
  exact hab.elim (key hne) fun ⟨n, R, xs, h, hb, ha⟩ ↦ key hne ⟨n, R, xs, h, ha, hb⟩

theorem isContained_of_mul_of_lt (φ : M →[language τ] (X * Y).Model) (hφ : Injective φ)
    (h : ∀ a, ((φ a).2 : ℕ) < (X.word (φ a).1).length) : (language τ).IsContained M X.Model := by
  let v (a : M) : (X * Y).Pos := φ a
  refine ⟨⟨fun a ↦ ⟨(v a).1, (v a).2, h a⟩, fun f ↦ isEmptyElim f, ?_⟩, fun a b hab ↦ hφ ?_⟩
  · rintro _ (a | _ | _) x hR
    · obtain rfl : (⟨(v (x 0)).1, (X * Y).label (v (x 0))⟩ : Σ i, τ i) = a :=
        φ.map_rel (Rel.label a) x hR
      exact Sigma.ext rfl (heq_of_eq (List.getElem_append_left (h (x 0))).symm)
    · exact φ.map_rel Rel.succ x hR
    · exact ((link_mul ..).1 (φ.map_rel Rel.assoc x hR)).resolve_right
        fun hl ↦ (h (x 0)).not_ge hl.1
  · exact Pos.ext_val (congrArg (fun w : X.Pos ↦ w.1) hab)
      (congrArg (fun w : X.Pos ↦ (w.2 : ℕ)) hab)

theorem isContained_of_mul_of_le (φ : M →[language τ] (X * Y).Model) (hφ : Injective φ)
    (h : ∀ a, (X.word (φ a).1).length ≤ ((φ a).2 : ℕ)) : (language τ).IsContained M Y.Model := by
  let v (a : M) : (X * Y).Pos := φ a
  have hv (a : M) : (X.word (v a).1).length ≤ (v a).2 := h a
  have hlt (a : M) : ((v a).2 : ℕ) - (X.word (v a).1).length < (Y.word (v a).1).length := by
    have h₁ := (v a).2.2
    have h₂ := hv a
    simp only [word_mul, List.length_append] at h₁
    omega
  refine ⟨⟨fun a ↦ ⟨(v a).1, (v a).2 - (X.word (v a).1).length, hlt a⟩,
    fun f ↦ isEmptyElim f, ?_⟩, fun a b hab ↦ hφ ?_⟩
  · rintro _ (a | _ | _) x hR
    · obtain rfl : (⟨(v (x 0)).1, (X * Y).label (v (x 0))⟩ : Σ i, τ i) = a :=
        φ.map_rel (Rel.label a) x hR
      exact Sigma.ext rfl (heq_of_eq (List.getElem_append_right (hv (x 0))).symm)
    · obtain ⟨h₁, h₂⟩ : (v (x 0)).1 = (v (x 1)).1 ∧ ((v (x 1)).2 : ℕ) = (v (x 0)).2 + 1 :=
        φ.map_rel Rel.succ x hR
      have h₃ := hv (x 0)
      refine ⟨h₁, ?_⟩
      change ((v (x 1)).2 : ℕ) - (X.word (v (x 1)).1).length =
        (v (x 0)).2 - (X.word (v (x 0)).1).length + 1
      have := congrArg (fun i ↦ (X.word i).length) h₁
      omega
    · exact ((link_mul ..).1 (φ.map_rel Rel.assoc x hR)).elim
        (fun hl ↦ absurd hl.lt_left (hv (x 0)).not_gt) fun hl ↦ hl.2.2
  · have h₁ : (v a).1 = (v b).1 := congrArg (fun w : Y.Pos ↦ w.1) hab
    have h₂ : ((v a).2 : ℕ) - (X.word (v a).1).length = (v b).2 - (X.word (v b).1).length :=
      congrArg (fun w : Y.Pos ↦ (w.2 : ℕ)) hab
    have := hv a
    have := hv b
    have := congrArg (fun i ↦ (X.word i).length) h₁
    exact Pos.ext_val (v := v a) (w := v b) h₁ (by omega)

end Hom

end AR

end Autosegmental
