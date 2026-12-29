/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Harmony.Pattern
public import Linglib.Phonology.SearchCopy.Basic

/-!
# Harmony systems

A harmony system is a harmony pattern together with the targets of the process and a write of the
harmonic value into them. The pattern states which words are harmonic; the targets are the
segments the process fills in, which a fully specified segment need not be even where it must
agree with its neighbours.

A system is read as a search-and-copy rule: the pattern's tier gives the visible segments, the
targets on it search, its triggers are the sources, and its direction is the direction of search.
A blocker, on the tier and no trigger, halts the search, and the target takes the default.
Without a default, and with targets that are undergoers, a harmonic word is a fixed point of the
run, and where moreover the targets on the tier are all the undergoers and every trigger has a
value, the fixed points are exactly the harmonic words. The run's output is harmonic when every
visible undergoer of the input is a target or already agrees with a segment before it that is no
target, as in a harmonic stem followed by suffixes whose vowels lack a value. A disharmonic stem
stays disharmonic, since its vowels are not targets. A system is saturated when every visible
segment is a target that participates and has a value. On a saturated system without a default
the run writes the value of the first visible segment into every visible segment.

## Main definitions

* `Phonology.Harmony.System`: a pattern, the targets, and a write.
* `Phonology.Harmony.System.searchCopy`: the search-and-copy rule of a system.
* `Phonology.Harmony.System.Saturated`: every visible segment is a participating target with a
  value.

## Main results

* `Phonology.Harmony.System.apply_eq_self_of_harmonic`: a harmonic word is a fixed point.
* `Phonology.Harmony.System.harmonic_iff_apply_eq_self`: where the targets on the tier are the
  undergoers and every trigger has a value, the harmonic words are the fixed points.
* `Phonology.Harmony.System.apply_eq_map`: on a saturated system the run writes the value of
  the first visible segment into every visible segment.
* `Phonology.Harmony.System.harmonic_apply`: the run's output is harmonic when the visible
  undergoers of the input are targets or already agree with what precedes them.
* `Phonology.Harmony.System.harmonic_apply_append`: a harmonic stem with alternating suffixes
  surfaces harmonic.

## Implementation notes

A system commits to no mechanism: autosegmental spreading, Agreement by Correspondence and
alignment are not derived here. A transparent target does not undergo. A pattern read from the
right edge is run from it. Not every harmony is a condition on tiers. In Uyghur a suffix takes the
backness of the last harmonizing vowel of its stem, and that of the last dorsal only where there is
no such vowel. The resulting language is not tier-based strictly local, and it is not an
intersection of such languages on several tiers.

## References

* [rose-walker-2011]
* [nevins-2010]
* [ritter-vanderhulst-2024-themes]
* [burness-mcmullin-nevins-2024]
* [belth-2026]
* [goldsmith-1976]
* [rose-walker-2004]
* [mayer-major-2018]
-/

@[expose] public section

namespace Phonology.Harmony

/-! ### Systems -/

/-- A harmony system consists of a pattern, the targets, a write of the harmonic value into
a target, which with the pattern's valuation forms a lens on the targets, and a last-resort
default. -/
structure System (α : Type*) where
  /-- The descriptive pattern. -/
  pattern : Pattern α Bool
  /-- The segments that undergo. -/
  IsTarget : α → Prop
  [decTarget : DecidablePred IsTarget]
  /-- The segment with the harmonic value written into it. -/
  write : Bool → α → α
  /-- Reading back a value written into a target gives that value. -/
  value_write : ∀ v s, IsTarget s → pattern.value (write v s) = some v
  /-- Writing the value a target already carries leaves it unchanged. -/
  write_value : ∀ v s, IsTarget s → pattern.value s = some v → write v s = s
  /-- The value a target takes when no source reaches it. -/
  default : Option Bool := none

attribute [instance] System.decTarget

namespace System

variable {α : Type*} (sys : System α)

/-- The search-and-copy rule of a system takes the pattern's tier as the visible segments, the
targets on it as the needy segments, its triggers as the sources, and its direction as the
direction of search. -/
def searchCopy : SearchCopy α where
  tier := sys.pattern.OnTier
  IsTarget s := sys.IsTarget s ∧ sys.pattern.OnTier s
  IsSource s _ := sys.pattern.IsTrigger s
  value := sys.pattern.value
  write := sys.write
  write_value v s h := sys.write_value v s h.1
  default := sys.default
  direction := sys.pattern.direction

@[simp] theorem searchCopy_tier : sys.searchCopy.tier = sys.pattern.OnTier := rfl

@[simp] theorem searchCopy_direction :
    sys.searchCopy.direction = sys.pattern.direction := rfl

theorem found_some_of_isTrigger {a : α} (h : sys.pattern.IsTrigger a) (t : α) :
    sys.searchCopy.found t (some a) = sys.pattern.value a :=
  sys.searchCopy.found_some_of_isSource h

theorem found_some_of_not_isTrigger {a : α} (h : ¬ sys.pattern.IsTrigger a) (t : α) :
    sys.searchCopy.found t (some a) = none :=
  sys.searchCopy.found_some_of_not_isSource h

theorem emit_eq_write_of_found_eq_some {s : α} (h : sys.IsTarget s) (hs : sys.pattern.OnTier s)
    {w : Option α} {v : Bool} (hf : sys.searchCopy.found s w = some v) :
    sys.searchCopy.emit w s = sys.write v s := by
  rw [sys.searchCopy.emit_of_isTarget ⟨h, hs⟩, SearchCopy.copied, hf]; rfl

theorem emit_of_not_onTier {s : α} (h : ¬ sys.pattern.OnTier s) (w : Option α) :
    sys.searchCopy.emit w s = s :=
  sys.searchCopy.emit_of_not_isTarget (fun ht ↦ h ht.2) w

/-! ### Fixed points and image -/

/-- Without a default and with targets that are undergoers, a segment compatible with the one
before it is output unchanged. -/
theorem emit_some_eq_self_of_compatible (hd : sys.default = none)
    (hu : ∀ s, sys.IsTarget s → sys.pattern.OnTier s → sys.pattern.IsUndergoer s) {a x : α}
    (h : sys.pattern.Compatible a x) : sys.searchCopy.emit (some a) x = x := by
  by_cases ht : sys.IsTarget x ∧ sys.pattern.OnTier x
  · by_cases hs : sys.pattern.IsTrigger a
    · have hval := h hs (hu x ht.1 ht.2)
      rcases hv : sys.pattern.value a with _ | v
      · exact sys.searchCopy.emit_of_found_eq_none hd (by rw [sys.found_some_of_isTrigger hs, hv])
      · exact sys.searchCopy.emit_eq_self
          (by rw [sys.found_some_of_isTrigger hs, hv]) (hval ▸ hv)
    · exact sys.searchCopy.emit_of_found_eq_none hd (sys.found_some_of_not_isTrigger hs x)
  · exact sys.searchCopy.emit_of_not_isTarget ht _

/-- A harmonic word is a fixed point of the run, provided there is no default and the targets
are undergoers. -/
theorem apply_eq_self_of_harmonic (hd : sys.default = none)
    (hu : ∀ s, sys.IsTarget s → sys.pattern.OnTier s → sys.pattern.IsUndergoer s) {w : List α}
    (h : sys.pattern.Harmonic w) : sys.searchCopy.apply w = w := by
  rw [sys.pattern.harmonic_iff_isChain_orient] at h
  rw [sys.searchCopy.apply_eq_self_iff_isChain (fun _ h ↦ h.2) hd]
  exact h.imp fun _ _ ↦ sys.emit_some_eq_self_of_compatible hd hu

/-- A system is saturated when every visible segment is a target that participates and has a
value. -/
def Saturated : Prop :=
  ∀ s, sys.pattern.OnTier s →
    sys.IsTarget s ∧ sys.pattern.Participates s ∧ (sys.pattern.value s).isSome

/-- Where the undergoers on the tier are targets, a visible segment output unchanged after a
segment that has a value if it is a trigger is compatible with it. -/
theorem compatible_of_emit_some_eq_self
    (ht : ∀ s, sys.pattern.OnTier s → sys.pattern.IsUndergoer s → sys.IsTarget s)
    {a x : α} (hv : sys.pattern.IsTrigger a → (sys.pattern.value a).isSome)
    (hx : sys.pattern.OnTier x) (h : sys.searchCopy.emit (some a) x = x) :
    sys.pattern.Compatible a x := fun hta hux ↦ by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hv hta)
  rw [sys.emit_eq_write_of_found_eq_some (ht x hx hux) hx
    (by rw [sys.found_some_of_isTrigger hta, hv])] at h
  have hvx : sys.pattern.value x = some v := by
    have := sys.value_write v x (ht x hx hux); rwa [h] at this
  exact hv.trans hvx.symm

/-- Without a default, where the targets on the tier are the undergoers and every trigger on it has
a value, the harmonic words are exactly the fixed points of the run. -/
theorem harmonic_iff_apply_eq_self (hd : sys.default = none)
    (ht : ∀ s, sys.pattern.OnTier s → (sys.IsTarget s ↔ sys.pattern.IsUndergoer s))
    (hv : ∀ s, sys.pattern.OnTier s → sys.pattern.IsTrigger s → (sys.pattern.value s).isSome)
    (w : List α) :
    sys.pattern.Harmonic w ↔ sys.searchCopy.apply w = w := by
  rw [sys.pattern.harmonic_iff_isChain_orient,
    sys.searchCopy.apply_eq_self_iff_isChain (fun _ h ↦ h.2) hd]
  exact List.IsChain.iff_of_mem_imp fun a b ha hb ↦
    ⟨sys.emit_some_eq_self_of_compatible hd fun s h hs ↦ (ht s hs).1 h,
      sys.compatible_of_emit_some_eq_self (fun s hs ↦ (ht s hs).2)
        (hv a (of_decide_eq_true (List.mem_filter.1 ha).2))
        (of_decide_eq_true (List.mem_filter.1 hb).2)⟩

private theorem runFrom_some_eq_map (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier)
    (v : Bool) : ∀ (w : List α) (a : α), sys.pattern.OnTier a → sys.pattern.value a = some v →
      sys.searchCopy.toMealy.runFrom (some a) w =
        w.map fun s ↦ if sys.pattern.OnTier s then sys.write v s else s
  | [], _, _, _ => rfl
  | x :: xs, a, ha, hv => by
    rw [List.map_cons]
    by_cases hx : sys.pattern.OnTier x
    · have he : sys.searchCopy.emit (some a) x = sys.write v x :=
        sys.emit_eq_write_of_found_eq_some (hs x hx).1 hx
          (by rw [sys.found_some_of_isTrigger (hs a ha).2.1.1, hv])
      rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx, ite_eq_left hx, he,
        runFrom_some_eq_map hs hw v xs (sys.write v x) ((hw v x ⟨(hs x hx).1, hx⟩).2 hx)
          (sys.value_write v x (hs x hx).1)]
    · rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, ite_eq_right hx,
        sys.emit_of_not_onTier hx, runFrom_some_eq_map hs hw v xs a ha hv]

private theorem scan_eq_map (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier)
    (hd : sys.default = none) (w : List α) : sys.searchCopy.scan w = w.map fun s ↦
      if sys.pattern.OnTier s then
        ((sys.pattern.tier w).head?.bind sys.pattern.value).elim s (sys.write · s)
      else s := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [SearchCopy.scan_eq_runFrom, List.map_cons]
    by_cases hx : sys.pattern.OnTier x
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs x hx).2.2
      rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx, ite_eq_left hx,
        sys.searchCopy.emit_of_found_eq_none hd (sys.searchCopy.found_none x),
        sys.pattern.tier_cons_of_onTier hx, List.head?_cons, Option.bind_some, hv,
        Option.elim_some, sys.write_value v x (hs x hx).1 hv,
        sys.runFrom_some_eq_map hs hw v xs x hx hv]
      simp only [Option.elim_some]
    · rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, ite_eq_right hx,
        sys.emit_of_not_onTier hx, sys.pattern.tier_cons_of_not_onTier hx]
      exact congrArg _ ih

/-- On a saturated system without a default whose writes stay visible, the run writes the
value of the first visible segment in the direction of spreading into every visible
segment. -/
theorem apply_eq_map (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier)
    (hd : sys.default = none) (w : List α) : sys.searchCopy.apply w = w.map fun s ↦
      if sys.pattern.OnTier s then
        ((sys.pattern.tier (sys.pattern.direction.orient w)).head?.bind
          sys.pattern.value).elim s (sys.write · s)
      else s := by
  rw [SearchCopy.apply, searchCopy_direction, sys.scan_eq_map hs hw hd, ← Edge.map_orient,
    Edge.orient_orient]

/-! ### Harmonic outputs -/

variable {sys}

private theorem compatible_emit {q : Option α} {a b : α} (ha : sys.pattern.OnTier a)
    (hb : sys.pattern.OnTier b)
    (hv : sys.pattern.IsTrigger a → sys.pattern.value a = none →
      (sys.IsTarget a ∨ sys.default = none) ∧
        (sys.default = none → sys.IsTarget b → sys.pattern.value b = none))
    (h : sys.pattern.IsUndergoer b →
      sys.IsTarget b ∨ ¬ sys.IsTarget a ∧ sys.pattern.Compatible a b) :
    sys.pattern.Compatible (sys.searchCopy.emit q a)
      (sys.searchCopy.emit (some (sys.searchCopy.emit q a)) b) := fun hta hub ↦ by
  by_cases ht : sys.IsTarget b
  · rcases hx : sys.pattern.value (sys.searchCopy.emit q a) with _ | v
    · obtain ⟨he, hd⟩ : sys.searchCopy.emit q a = a ∧ (sys.IsTarget a → sys.default = none) := by
        by_cases hta' : sys.IsTarget a
        · rw [sys.searchCopy.emit_of_isTarget ⟨hta', ha⟩] at hx ⊢
          rcases hc : sys.searchCopy.copied a q with _ | v
          · exact ⟨rfl, fun _ ↦ (Option.or_eq_none_iff.1 hc).2⟩
          · rw [hc] at hx
            exact absurd (hx.symm.trans (sys.value_write v a hta')) (by simp)
        · exact ⟨sys.searchCopy.emit_of_not_isTarget (fun h' ↦ hta' h'.1) q, (absurd · hta')⟩
      rw [he] at hta hx
      obtain ⟨hor, hbn⟩ := hv hta hx
      have hd := hor.elim hd id
      rw [he, sys.searchCopy.emit_of_found_eq_none hd
        (by rw [sys.found_some_of_isTrigger hta, hx]), hbn hd ht]
    · rw [sys.emit_eq_write_of_found_eq_some ht hb (by rw [sys.found_some_of_isTrigger hta, hx]),
        sys.value_write v b ht]
  · rw [sys.searchCopy.emit_of_not_isTarget (s := b) fun h' ↦ ht h'.1] at hub ⊢
    obtain ⟨hna, hc⟩ := (h hub).resolve_left ht
    rw [sys.searchCopy.emit_of_not_isTarget (s := a) fun h' ↦ hna h'.1] at hta ⊢
    exact hc hta hub

private theorem onTier_emit {q : Option α} {a : α} (ha : sys.pattern.OnTier a)
    (hw : sys.IsTarget a → ∀ v, sys.pattern.OnTier (sys.write v a)) :
    sys.pattern.OnTier (sys.searchCopy.emit q a) := by
  by_cases ht : sys.IsTarget a
  · rw [sys.searchCopy.emit_of_isTarget ⟨ht, ha⟩]
    cases sys.searchCopy.copied a q with
    | none => exact ha
    | some v => exact hw ht v
  · rwa [sys.searchCopy.emit_of_not_isTarget fun h ↦ ht h.1]

private theorem isChain_tier_runFrom : ∀ (w : List α) (q : Option α) (a : α),
    sys.pattern.OnTier a →
      (∀ s ∈ w, sys.pattern.OnTier s → sys.IsTarget s → ∀ v, sys.pattern.OnTier (sys.write v s)) →
      (∀ s ∈ a :: w, sys.pattern.OnTier s → sys.pattern.IsTrigger s → sys.pattern.value s = none →
        (sys.IsTarget s ∨ sys.default = none) ∧
          (sys.default = none → ∀ t ∈ w, sys.IsTarget t → sys.pattern.value t = none)) →
      ((a :: sys.pattern.tier w).IsChain fun a b ↦ sys.pattern.IsUndergoer b →
        sys.IsTarget b ∨ ¬ sys.IsTarget a ∧ sys.pattern.Compatible a b) →
      (sys.searchCopy.emit q a :: sys.pattern.tier (sys.searchCopy.toMealy.runFrom
        (some (sys.searchCopy.emit q a)) w)).IsChain sys.pattern.Compatible
  | [], _, _, _, _, _, _ => List.isChain_singleton _
  | x :: xs, q, a, ha, hw, hv, hc => by
    have hw' := fun s hs ↦ hw s (List.mem_cons_of_mem _ hs)
    have hv' : ∀ s ∈ a :: x :: xs, sys.pattern.OnTier s → sys.pattern.IsTrigger s →
        sys.pattern.value s = none → (sys.IsTarget s ∨ sys.default = none) ∧
          (sys.default = none → ∀ t ∈ xs, sys.IsTarget t → sys.pattern.value t = none) :=
      fun s hs ho ht hn ↦ (hv s hs ho ht hn).imp_right
        fun h hd t ht ↦ h hd t (List.mem_cons_of_mem _ ht)
    by_cases hx : sys.pattern.OnTier x
    · rw [sys.pattern.tier_cons_of_onTier hx, List.isChain_cons_cons] at hc
      rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx,
        sys.pattern.tier_cons_of_onTier (onTier_emit hx (hw x List.mem_cons_self hx)),
        List.isChain_cons_cons]
      exact ⟨compatible_emit ha hx (fun ht hn ↦ (hv a List.mem_cons_self ha ht hn).imp_right
          fun h hd ↦ h hd x List.mem_cons_self) hc.1,
        isChain_tier_runFrom xs _ x hx hw'
          (fun s hs ↦ hv' s (List.mem_cons_of_mem _ hs)) hc.2⟩
    · rw [sys.pattern.tier_cons_of_not_onTier hx] at hc
      rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, sys.emit_of_not_onTier hx,
        sys.pattern.tier_cons_of_not_onTier hx]
      exact isChain_tier_runFrom xs q a ha hw'
        (fun s hs ↦ hv' s (by simp only [List.mem_cons] at hs ⊢; tauto)) hc

private theorem isChain_tier_scan (w : List α)
    (hw : ∀ s ∈ w, sys.pattern.OnTier s → sys.IsTarget s → ∀ v, sys.pattern.OnTier (sys.write v s))
    (hv : ∀ s ∈ w, sys.pattern.OnTier s → sys.pattern.IsTrigger s → sys.pattern.value s = none →
      (sys.IsTarget s ∨ sys.default = none) ∧
        (sys.default = none → ∀ t ∈ w, sys.IsTarget t → sys.pattern.value t = none))
    (hc : (sys.pattern.tier w).IsChain fun a b ↦ sys.pattern.IsUndergoer b →
      sys.IsTarget b ∨ ¬ sys.IsTarget a ∧ sys.pattern.Compatible a b) :
    (sys.pattern.tier (sys.searchCopy.scan w)).IsChain sys.pattern.Compatible := by
  rw [SearchCopy.scan_eq_runFrom]
  induction w with
  | nil => exact List.isChain_nil
  | cons x xs ih =>
    have hw' := fun s hs ↦ hw s (List.mem_cons_of_mem _ hs)
    have hv' : ∀ s ∈ x :: xs, sys.pattern.OnTier s → sys.pattern.IsTrigger s →
        sys.pattern.value s = none → (sys.IsTarget s ∨ sys.default = none) ∧
          (sys.default = none → ∀ t ∈ xs, sys.IsTarget t → sys.pattern.value t = none) :=
      fun s hs ho ht hn ↦ (hv s hs ho ht hn).imp_right
        fun h hd t ht ↦ h hd t (List.mem_cons_of_mem _ ht)
    by_cases hx : sys.pattern.OnTier x
    · rw [sys.pattern.tier_cons_of_onTier hx] at hc
      rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx,
        sys.pattern.tier_cons_of_onTier (onTier_emit hx (hw x List.mem_cons_self hx))]
      exact isChain_tier_runFrom xs none x hx hw' hv' hc
    · rw [sys.pattern.tier_cons_of_not_onTier hx] at hc
      rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, sys.emit_of_not_onTier hx,
        sys.pattern.tier_cons_of_not_onTier hx]
      exact ih hw' (fun s hs ↦ hv' s (List.mem_cons_of_mem _ hs)) hc

/-- The run's output is harmonic when every undergoer on the tier of the input is a target, or
follows a segment that is no target and with which it is compatible. The targets of the word must
stay visible when written, and a trigger of the word without a value must be a target that takes
the default, or else there must be no default and no target with a value. -/
theorem harmonic_apply (w : List α)
    (hw : ∀ s ∈ w, sys.pattern.OnTier s → sys.IsTarget s → ∀ v, sys.pattern.OnTier (sys.write v s))
    (hv : ∀ s ∈ w, sys.pattern.OnTier s → sys.pattern.IsTrigger s → sys.pattern.value s = none →
      (sys.IsTarget s ∨ sys.default = none) ∧
        (sys.default = none → ∀ t ∈ w, sys.IsTarget t → sys.pattern.value t = none))
    (hc : (sys.pattern.tier (sys.pattern.direction.orient w)).IsChain fun a b ↦
      sys.pattern.IsUndergoer b →
        sys.IsTarget b ∨ ¬ sys.IsTarget a ∧ sys.pattern.Compatible a b) :
    sys.pattern.Harmonic (sys.searchCopy.apply w) := by
  have hm (s : α) : s ∈ sys.pattern.direction.orient w ↔ s ∈ w := by
    cases sys.pattern.direction <;> simp
  rw [sys.pattern.harmonic_iff_isChain_orient, SearchCopy.apply, searchCopy_direction,
    Edge.orient_orient]
  exact isChain_tier_scan _ (by simpa only [hm] using hw) (by simpa only [hm] using hv) hc

/-- A harmonic stem without targets, followed by suffixes whose visible undergoers are targets
without values, surfaces harmonic under rightward spreading. -/
theorem harmonic_apply_append (hdir : sys.pattern.direction = .left) (u v : List α)
    (hu : sys.pattern.Harmonic u)
    (hut : ∀ s ∈ u, ¬ sys.IsTarget s)
    (huv : ∀ s ∈ u, sys.pattern.OnTier s → sys.pattern.IsTrigger s → (sys.pattern.value s).isSome)
    (hvt : ∀ s ∈ v, sys.pattern.OnTier s → sys.IsTarget s ∧ sys.pattern.value s = none ∧
      ∀ b, sys.pattern.OnTier (sys.write b s))
    (hvo : ∀ s ∈ v, sys.IsTarget s → sys.pattern.OnTier s) :
    sys.pattern.Harmonic (sys.searchCopy.apply (u ++ v)) := by
  refine sys.harmonic_apply _ (fun s hs ho ht ↦ ?_) (fun s hs ho ht hn ↦ ?_) ?_
  · exact (List.mem_append.1 hs).elim (fun h ↦ absurd ht (hut s h)) fun h ↦ (hvt s h ho).2.2
  · refine ⟨.inl ?_, fun _ t ht htt ↦ ?_⟩
    · exact (List.mem_append.1 hs).elim (fun h ↦ by simpa [hn] using huv s h ho ht)
        fun h ↦ (hvt s h ho).1
    · exact (List.mem_append.1 ht).elim (fun h ↦ absurd htt (hut t h))
        fun h ↦ (hvt t h (hvo t h htt)).2.1
  · rw [hdir, Edge.orient_left, Pattern.tier, List.filter_append, List.isChain_append]
    rw [Pattern.Harmonic, Pattern.licit_eq_compatible hdir] at hu
    have hmem : ∀ {x}, x ∈ sys.pattern.tier v → sys.IsTarget x := fun hx ↦
      (hvt _ (List.mem_filter.1 hx).1 (of_decide_eq_true (List.mem_filter.1 hx).2)).1
    refine ⟨List.IsChain.imp_of_mem_imp (fun a b ha _ h _ ↦
        .inr ⟨hut a (List.mem_filter.1 ha).1, h⟩) hu,
      List.isChain_iff_forall_rel_of_append_cons_cons.2 fun _ b _ _ h _ ↦ .inl (hmem (by
        rw [Pattern.tier, h]; simp)),
      fun _ _ b hb _ ↦ .inl (hmem (List.mem_of_mem_head? hb))⟩

end System

end Phonology.Harmony
