/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Voice.Basic

/-!
# The action of a voice on a diathesis

A voice acts on a diathesis by relinking it along the voice's map of slots into the voice's
derived frame. The action moves the participants the diathesis expresses and places none that the
voice adds.

The composite of two voices has the composite map of slots, and adds the slots the first adds,
moved along the second, and those the second adds.

## Main definitions

* `Voice.apply`: the diathesis a voice derives from a diathesis.
* `Voice.comp`: the composite of two voices.

## Main results

* `Voice.image_comp`, `Voice.apply_comp`: the map of slots of a composite, and its action.
* `Voice.Extends.comp`, `Voice.Relates.comp`: if `v` relates `c` to `d` and `w` relates `d` to
  `e`, and `w` brings back no participant that `v` removed, the composite relates `c` to `e`.

## References

* [creissels-2024]
-/

@[expose] public section

open ArgumentFrame (Slot)

/-- The diathesis that the voice `v` derives from `d`. -/
def Voice.apply (v : Voice) {n : ℕ} (d : Diathesis n) : Diathesis n :=
  d.relink v.image v.derived.toArgumentFrame

/-! ### Composition -/

private theorem List.finRange_add' (n k : ℕ) :
    List.finRange (n + k) =
      (List.finRange n).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd n) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    by_cases hi : i < n
    · simp [List.getElem_append_left, hi]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [Fin.ext_iff]; omega

private theorem Vector.get_ofFn' {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]

private theorem List.find?_finRange_add {n k : ℕ} (p : Fin (n + k) → Bool)
    (hk : ∀ j, p (Fin.natAdd n j) = false) :
    (List.finRange (n + k)).find? p =
      ((List.finRange n).find? (p ∘ Fin.castAdd k)).map (Fin.castAdd k) := by
  have h : (List.finRange k).find? (p ∘ Fin.natAdd n) = none :=
    List.find?_eq_none.2 fun j _ ↦ by simp [hk j]
  rw [List.finRange_add', List.find?_append, List.find?_map, List.find?_map, h]
  simp

namespace Voice

variable (v w : Voice)

/-- The composite of `v` and `w` sends a slot along `v` and then along `w`. Its participants are
those of `v` followed by those `w` adds. -/
def comp : Voice where
  arity := v.arity + w.newSlots.length
  initial :=
    { toArgumentFrame := v.initial.toArgumentFrame
      links := .ofFn (Fin.append v.initial.links.get fun _ ↦ none)
      control := v.initial.control
      form := v.initial.form }
  derived :=
    { toArgumentFrame := w.derived.toArgumentFrame
      links := .ofFn (Fin.append (fun i ↦ (v.derived.links.get i).bind w.image)
        fun j ↦ some w.newSlots[j])
      control := w.derived.control
      form := w.derived.form }
  pivot := w.pivot
  marker := v.marker ++ w.marker

@[simp] theorem arity_comp : (v.comp w).arity = v.arity + w.newSlots.length := rfl

theorem comp_initial_get_castAdd (i : Fin v.arity) :
    (v.comp w).initial.links.get (Fin.castAdd _ i) = v.initial.links.get i := by
  exact (Vector.get_ofFn' _ _).trans (Fin.append_left _ _ i)

theorem comp_initial_get_natAdd (j : Fin w.newSlots.length) :
    (v.comp w).initial.links.get (Fin.natAdd _ j) = none := by
  exact (Vector.get_ofFn' _ _).trans (Fin.append_right _ _ j)

theorem comp_derived_get_castAdd (i : Fin v.arity) :
    (v.comp w).derived.links.get (Fin.castAdd _ i) = (v.derived.links.get i).bind w.image := by
  exact (Vector.get_ofFn' _ _).trans (Fin.append_left _ _ i)

theorem comp_derived_get_natAdd (j : Fin w.newSlots.length) :
    (v.comp w).derived.links.get (Fin.natAdd _ j) = some w.newSlots[j] := by
  exact (Vector.get_ofFn' _ _).trans (Fin.append_right _ _ j)

theorem participantAt_comp (s : Slot) :
    (v.comp w).initial.participantAt s = (v.initial.participantAt s).map (Fin.castAdd _) :=
  (List.find?_finRange_add (n := v.arity) (k := w.newSlots.length)
      (fun i ↦ decide ((v.comp w).initial.links.get i = some s))
      fun j ↦ by rw [comp_initial_get_natAdd]; rfl).trans <|
    congrArg (Option.map _) <| congrArg (List.find? · _) <| funext fun i ↦
      congrArg (fun o ↦ decide (o = some s)) (comp_initial_get_castAdd v w i)

/-- The slot map of a composite is the composite of the slot maps. -/
theorem image_comp (s : Slot) : (v.comp w).image s = (v.image s).bind w.image := by
  unfold image
  rw [participantAt_comp]
  cases v.initial.participantAt s with
  | none => rfl
  | some i => exact comp_derived_get_castAdd v w i

theorem mem_newSlots {t : Slot} :
    t ∈ v.newSlots ↔ ∃ i, v.initial.links.get i = none ∧ v.derived.links.get i = some t := by
  simp only [newSlots, List.mem_filterMap, List.mem_finRange, true_and]
  refine exists_congr fun i ↦ ?_
  split_ifs with h <;> simp [h]

/-- A composite adds the images under `w` of the slots `v` adds, and the slots `w` adds. -/
theorem mem_newSlots_comp {t : Slot} :
    t ∈ (v.comp w).newSlots ↔ (∃ u ∈ v.newSlots, w.image u = some t) ∨ t ∈ w.newSlots := by
  rw [mem_newSlots]
  constructor
  · rintro ⟨i, hi, ht⟩
    induction i using Fin.addCases with
    | left i =>
      rw [comp_initial_get_castAdd] at hi
      rw [comp_derived_get_castAdd] at ht
      obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.mp ht
      exact .inl ⟨u, (mem_newSlots v).mpr ⟨i, hi, hu⟩, hw⟩
    | right j =>
      rw [comp_derived_get_natAdd] at ht
      exact .inr (Option.some.inj ht ▸ List.getElem_mem _)
  · rintro (⟨u, hu, hw⟩ | ht)
    · obtain ⟨i, hi, hd⟩ := (mem_newSlots v).mp hu
      exact ⟨Fin.castAdd _ i, (comp_initial_get_castAdd v w i).trans hi,
        (comp_derived_get_castAdd v w i).trans (by rw [hd]; exact hw)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ⟨Fin.natAdd _ ⟨j, hj⟩, comp_initial_get_natAdd v w _, comp_derived_get_natAdd v w _⟩

variable {v w}

/-- If `l'` extends `l` along `v` and `l''` extends `l'` along `w`, and `w` gives no slot to a
participant that `v` removed, `l''` extends `l` along the composite. -/
theorem Extends.comp {α : Type*} {l l' l'' : α → Option Slot} (hv : v.Extends l l')
    (hw : w.Extends l' l'') (h : ∀ a, l a ≠ none → l' a = none → l'' a = none) :
    (v.comp w).Extends l l'' := fun a ↦ by
  refine ⟨fun s hs ↦ ?_, fun hl t ht ↦ ?_⟩
  · rw [image_comp]
    have hd := (hv a).1 s hs
    cases hvs : v.image s with
    | none => exact h a (by simp [Option.mem_def.mp hs]) (hd.trans hvs)
    | some u => exact (hw a).1 u (hd.trans hvs)
  · rw [mem_newSlots_comp]
    cases hd : l' a with
    | none => exact .inr ((hw a).2 hd t ht)
    | some u => exact .inl ⟨u, (hv a).2 hl u hd, ((hw a).1 u hd).symm.trans ht⟩

/-- If `v` relates `c` to `d` and `w` relates `d` to `e`, and no participant that `v` removes
is brought back by `w`, their composite relates `c` to `e`. -/
theorem Relates.comp {n : ℕ} {c d e : Diathesis n} (hv : v.Relates c d) (hw : w.Relates d e)
    (h : ∀ i, c.links.get i ≠ none → d.links.get i = none → e.links.get i = none) :
    (v.comp w).Relates c e :=
  ⟨hv.1, hw.2.1, hv.2.2.comp hw.2.2 h⟩

/-- Applying a composite is applying `v` and then `w`. -/
theorem apply_comp (v w : Voice) {n : ℕ} (d : Diathesis n) :
    (v.comp w).apply d = w.apply (v.apply d) := by
  unfold apply
  rw [Diathesis.relink_relink]
  exact congrArg (Diathesis.relink · _ d) (funext (image_comp v w))

end Voice
