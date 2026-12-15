/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Jardine2019
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise
public import Linglib.Phonology.Subregular.Stringset.TierStrictlyLocal
public import Studies.Jardine2017

/-!
# Jardine (2019): The expressivity of autosegmental grammars

Let each symbol of a string be a high-toned, a low-toned or a falling-toned mora. Its primitive is
its melody over one mora, and the representation of a string is the concatenation of the
primitives between boundaries, in which equal neighbouring tones merge. Grammars of forbidden
subgraphs of at most four nodes then describe the sets of strings that model the tone patterns of
Kagoshima Japanese, Chuave and Kameyama Japanese, and unbounded tonal plateauing.

The class of languages such grammars describe is compared with the classes defined on strings. One
low tone stands for any number of low-toned moras, so that the plateauing set, which is neither
strictly local nor tier-based strictly local at any width, has a grammar of graphs on three nodes.
If the concatenation did not merge, no grammar would describe it. In the other direction, a
contour contains its level tones, so that HL cannot be excluded without HF, and a melody that
alternates merges nothing, so that no grammar relates its two ends. The strictly local, the
strictly piecewise and the star-free languages therefore each have a member outside the class.

## Implementation notes

* One marker stands for both boundaries. An arc tells the initial boundary from the final one.
* Labels, primitives and nodes are those of the study of Jardine (2017), where the symbols are the
  syllable tones of a language.

## TODO

* Every language of the class is star-free, which the paper proves by a first-order translation
  of the representations.
* The grammars are checked on the strings the paper lists, and not proved to describe their sets
  at every length.

## References

* [jardine-2017]
* [jardine-2019]
-/

@[expose] public section

open Autosegmental Autosegmental.AR FirstOrder.Language Language Subregular Tone

namespace Jardine2019

open Examples Jardine2017

/-! ### The mapping from strings to representations -/

/-- The syllable tone of a symbol. -/
def tone : Symbol → Jardine2017.Examples.SyllableTone
  | .high => .high
  | .low => .low
  | .falling => .falling

/-- (23), (24): the mapping from symbols and boundaries to primitives. -/
def gT (s : Option Symbol) : AR Label := primitive (s.map tone)

theorem word_gT_ne_nil (s : Option Symbol) (i : Tier) : (gT s).word i ≠ [] := by
  revert s i
  decide

theorem isCleanAt_gT (s : Option Symbol) : (gT s).IsCleanAt .upper := by
  revert s
  decide

/-! ### The grammars -/

/-- A high tone is linked to two moras. -/
def highSpread : Graph Label 4 :=
  { n := 3, label := ![H, σ, σ], arcs := [], lines := [(0, 1), (0, 2)] }

/-- A low tone at the end of the melody is linked to two moras. -/
def finalLowSpread : Graph Label 4 :=
  { n := 4, label := ![L, melodyEdge, σ, σ], arcs := [(0, 1)], lines := [(0, 2), (0, 3)] }

/-- A low tone stands between two high tones. -/
def plateau : Graph Label 4 :=
  { n := 3, label := ![H, L, H], arcs := [(0, 1), (1, 2)], lines := [] }

/-- The melody is one low tone. -/
def allLow : Graph Label 4 :=
  { n := 3, label := ![melodyEdge, L, melodyEdge], arcs := [(0, 1), (1, 2)], lines := [] }

/-- A mora has a high and a low tone. -/
def contour : Graph Label 4 :=
  { n := 3, label := ![H, L, σ], arcs := [], lines := [(0, 2), (1, 2)] }

/-- A high tone that is not initial is linked to two moras. -/
def noninitialHighSpread : Graph Label 4 :=
  { n := 4, label := ![L, H, σ, σ], arcs := [(0, 1)], lines := [(1, 2), (1, 3)] }

/-- A mora with a high and a low tone is followed by another. -/
def nonfinalContour : Graph Label 4 :=
  { n := 4, label := ![H, L, σ, σ], arcs := [(2, 3)], lines := [(0, 2), (1, 2)] }

/-- (26), (29), (31), (33), (35): the grammar of each set of strings. -/
def grammar : Stringset → List (Graph Label 4)
  | .spreading => [highSpread]
  | .kagoshima => [finalLowSpread, highSpread, plateau, allLow, contour]
  | .chuave => [allLow, contour]
  | .plateauing => [plateau, contour]
  | .kameyama => [noninitialHighSpread, plateau, allLow, nonfinalContour]

/-- The strings whose representations contain none of the graphs of a grammar. -/
abbrev stringset (s : Stringset) : Language Symbol :=
  .forbiddenSubgraph .upper gT (grammar s)

theorem isSome_stringset (x : Word) : x.stringset.isSome := by
  revert x
  decide +kernel

/-- Each grammar admits the strings the paper lists for its set and excludes those the paper
says it excludes. -/
theorem mem_stringset_iff_acceptable (x : Word) :
    ∀ s ∈ x.stringset, x.symbols ∈ stringset s ↔ x.datum.judgment = .acceptable := by
  revert x
  decide +kernel

/-! ### The realization of a string without falling tones -/

/-- The melody of the realization of a string. -/
private def upperWord (w : List (Option Symbol)) : List (Option TRN) :=
  (WithMerge.realize .upper gT w).word .upper

private theorem upperWord_append (v w : List (Option Symbol)) :
    upperWord (v ++ w) = OCP.mergeAppend (upperWord v) (upperWord w) := by
  simp [upperWord, WithMerge.realize]

private theorem upperWord_replicate (m : ℕ) :
    upperWord (List.replicate (m + 1) (some Symbol.low)) = [some TRN.L] := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [List.replicate_succ', upperWord_append, ih]
    decide

private theorem eq_of_link_prod {w : List (Option Symbol)} (hw : some .falling ∉ w) {p q : ℕ}
    (h : (w.map gT).prod.Link .upper .lower p q) : p = q := by
  induction w generalizing p q with
  | nil => simp at h
  | cons s w ih =>
    rw [List.mem_cons, not_or] at hw
    have hs : ((gT s).word .upper).length = 1 ∧ ((gT s).word .lower).length = 1 := by
      replace hw := hw.1
      clear h
      revert s
      decide
    rw [List.map_cons, List.prod_cons, link_mul] at h
    rcases h with h | ⟨hp, hq, h⟩
    · have := h.lt_left
      have := h.lt_right
      omega
    · have := ih hw.2 h
      omega

private theorem eq_of_link_realize {w : List (Option Symbol)} (hw : some .falling ∉ w) {p p' q : ℕ}
    (h : (WithMerge.realize .upper gT w).Link .upper .lower p q)
    (h' : (WithMerge.realize .upper gT w).Link .upper .lower p' q) : p = p' := by
  rw [WithMerge.realize, WithMerge.prod_map_toMerge isCleanAt_gT, WithMerge.ofMerge_toMerge,
    link_collapse_upper_lower] at h h'
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r', hr', rfl⟩ := h'
  rw [eq_of_link_prod hw hr, eq_of_link_prod hw hr']

private theorem not_isContained_contour {w : List (Option Symbol)} (hw : some .falling ∉ w) :
    ¬ (language Label).IsContained (Fin contour.factor.n)
      (WithMerge.realize .upper gT w).Model := by
  rw [Graph.isContained_factor_iff]
  rintro ⟨p, hp, -⟩
  have h₀ : (upperWord w)[p (0 : Fin 3)]? = some (some TRN.H) := hp.getElem?_eq (0 : Fin 3)
  have h₁ : (upperWord w)[p (1 : Fin 3)]? = some (some TRN.L) := hp.getElem?_eq (1 : Fin 3)
  have h : p (0 : Fin 3) = p (1 : Fin 3) := eq_of_link_realize hw
    (hp.link ((0 : Fin 3), (2 : Fin 3)) (by decide))
    (hp.link ((1 : Fin 3), (2 : Fin 3)) (by decide))
  rw [h, h₁] at h₀
  exact absurd h₀ (by decide)

private theorem isContained_plateau_iff {w : List (Option Symbol)} :
    (language Label).IsContained (Fin plateau.factor.n) (WithMerge.realize .upper gT w).Model ↔
      ∃ a : ℕ, (upperWord w)[a]? = some (some TRN.H) ∧ (upperWord w)[a + 1]? = some (some TRN.L) ∧
        (upperWord w)[a + 2]? = some (some TRN.H) := by
  rw [Graph.isContained_factor_iff]
  constructor
  · rintro ⟨p, hp, -⟩
    have h₁ : p (1 : Fin 3) = p (0 : Fin 3) + 1 :=
      (hp.succ ((0 : Fin 3), (1 : Fin 3)) (by decide)).2
    have h₂ : p (2 : Fin 3) = p (1 : Fin 3) + 1 :=
      (hp.succ ((1 : Fin 3), (2 : Fin 3)) (by decide)).2
    refine ⟨p (0 : Fin 3), hp.getElem?_eq (0 : Fin 3), ?_, ?_⟩
    · rw [← h₁]
      exact hp.getElem?_eq (1 : Fin 3)
    · rw [show p (0 : Fin 3) + 2 = p (2 : Fin 3) by omega]
      exact hp.getElem?_eq (2 : Fin 3)
  · rintro ⟨a, h₀, h₁, h₂⟩
    refine ⟨fun x : Fin 3 ↦ a + x, ⟨fun x : Fin 3 ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩, ?_⟩
    · fin_cases x
      exacts [h₀, h₁, h₂]
    · obtain rfl | rfl : e = ((0 : Fin 3), (1 : Fin 3)) ∨ e = ((1 : Fin 3), (2 : Fin 3)) := by
        simpa [plateau] using he
      exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
    · simp [plateau] at he
    · intro x y h
      exact Fin.ext (Nat.add_left_cancel (Prod.ext_iff.1 h).2)

private theorem mem_plateauing_iff {w : List Symbol} (hw : .falling ∉ w) :
    w ∈ stringset .plateauing ↔ ¬ ∃ a : ℕ, (upperWord (boundary 2 w))[a]? = some (some TRN.H) ∧
      (upperWord (boundary 2 w))[a + 1]? = some (some TRN.L) ∧
        (upperWord (boundary 2 w))[a + 2]? = some (some TRN.H) := by
  have := not_isContained_contour (w := boundary 2 w) (by simpa [boundary] using hw)
  simp [mem_forbiddenSubgraph, grammar, isContained_plateau_iff, this]

/-! ### Plateauing and the local classes (Theorem 3) -/

theorem not_isStrictlyLocal_plateauing (k : ℕ) : ¬ (stringset .plateauing).IsStrictlyLocal k := by
  intro h
  have hu (m : ℕ) (u v : List Symbol) :
      upperWord (boundary 2 (u ++ .low :: .replicate m .low ++ v)) =
      OCP.mergeAppend (OCP.mergeAppend (upperWord (none :: u.map some)) [some TRN.L])
        (upperWord (v.map some ++ [none])) := by
    rw [← upperWord_replicate m, ← upperWord_append, ← upperWord_append]
    simp [boundary, List.replicate_succ]
  have hf (m : ℕ) {u v : List Symbol} (hu : .falling ∉ u) (hv : .falling ∉ v) :
      .falling ∉ u ++ .low :: .replicate m .low ++ v := by
    simp [hu, hv, List.mem_replicate]
  have key := h.suffixSubstitutionClosed [.high, .low] [] [.low] [.high]
    (.replicate (k - 1) .low) (by simp)
    ((mem_plateauing_iff (hf _ (u := [.high]) (v := []) (by decide) (by decide))).2 ?_)
    ((mem_plateauing_iff (hf _ (u := []) (v := [.high]) (by decide) (by decide))).2 ?_)
  · refine (mem_plateauing_iff (hf _ (u := [.high]) (v := [.high]) (by decide) (by decide))).1 key
      ⟨1, ?_⟩
    rw [hu]
    decide
  all_goals
    rw [hu]
    rintro ⟨a, h₀, h₁, h₂⟩
    have ha : a + 2 < 4 := (List.getElem?_eq_some_iff.1 h₂).1
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals
      revert h₀ h₁ h₂
      decide

/-- The set of strings with at most one plateau of high tones is tier-based strictly local at no
width. -/
theorem not_isTierStrictlyLocal_plateauing (k : ℕ) :
    ¬ (stringset .plateauing).IsTierStrictlyLocal k := by
  refine fun h ↦ not_isStrictlyLocal_plateauing k (h.isStrictlyLocal fun a ha ↦ ?_)
  rw [syntacticClass_eq_one_iff] at ha
  cases a
  · exact absurd (ha [.high, .low] []) (by decide +kernel)
  · exact absurd (ha [.high] [.high]) (by decide +kernel)
  · exact absurd (ha [] []) (by decide +kernel)

-- Without merging the plateauing set has no grammar.
theorem not_isExtent_plateauing_of_bridging {k : ℕ} (hk : 2 ≤ k) :
    ¬ Order.IsExtent ((language Label).Omits
      (fun w : List Symbol ↦ ((boundary 2 w).map gT).prod.Model) k) (stringset .plateauing) :=
  fun h ↦ not_isStrictlyLocal_plateauing k (isStrictlyLocal_of_isExtent_omits word_gT_ne_nil hk h)

/-! ### Languages outside the class (Theorems 2 to 4) -/

/-- The strings without a high tone directly before a low one. -/
def highLowFree : Language Symbol :=
  (StrictlyLocalGrammar.ofForbidden {[some .high, some .low]}).language 2

/-- The strings that do not both begin with a high tone and end in a low one. -/
def notHighToLow : Language Symbol := {w | ¬ (w.head? = some .high ∧ w.getLast? = some .low)}

/-- The strings with at most one falling tone. -/
def atMostOneFalling : Language Symbol := (shuffleIdeal [.falling, .falling])ᶜ

private theorem mem_notHighToLow {w : List Symbol} :
    w ∈ notHighToLow ↔ ¬ (w.head? = some .high ∧ w.getLast? = some .low) := .rfl

private theorem mem_atMostOneFalling {w : List Symbol} :
    w ∈ atMostOneFalling ↔ ¬ [.falling, .falling].Sublist w := .rfl

theorem isStrictlyLocal_highLowFree : highLowFree.IsStrictlyLocal 2 := ⟨_, rfl⟩

theorem isStarFree_notHighToLow : notHighToLow.IsStarFree := by
  have aux {v w : List Symbol} (h : v.take 1 = w.take 1) : v.head? = w.head? := by
    cases v <;> cases w <;> simp_all
  refine IsGeneralizedDefinite.isStarFree (k := 1) fun v w h₁ h₂ ↦ ?_
  rw [List.rtake_eq_reverse_take_reverse, List.rtake_eq_reverse_take_reverse,
    List.reverse_inj] at h₂
  rw [mem_notHighToLow, mem_notHighToLow, aux h₁, ← List.head?_reverse, aux h₂, List.head?_reverse]

theorem isStrictlyPiecewise_atMostOneFalling : atMostOneFalling.IsStrictlyPiecewise 2 :=
  isStrictlyPiecewise_compl_shuffleIdeal le_rfl

/-- No grammar excludes the string HL without excluding HF, whose representation contains that of
HL. -/
theorem not_isAutosegmentalStrictlyLocal_highLowFree (k : ℕ) :
    ¬ highLowFree.IsAutosegmentalStrictlyLocal .upper gT k := by
  intro h
  refine absurd (h.mem_of_isContained (v := [.high, .low]) (w := [.high, .falling])
    (isContained_iff_exists_offset.2 ⟨0, by decide, fun i j p q hl ↦ ?_⟩) ?_) ?_
  · have : ∀ i j, (WithMerge.realize .upper gT (boundary 2 [.high, .low])).lines i j ⊆
        (WithMerge.realize .upper gT (boundary 2 [.high, .falling])).lines i j := by decide
    simpa using mem_lines.1 (this i j (mem_lines.2 hl))
  · rintro f - hf rfl
    revert hf
    decide
  · exact fun hw ↦ hw [some .high, some .low] rfl (by decide) rfl

private theorem isCleanAt_iff {w : List (Option Symbol)} : (w.map gT).prod.IsCleanAt .upper ↔
    (w.flatMap fun s ↦ (gT s).word .upper).IsChain (· ≠ ·) := by
  rw [IsCleanAt, OCP.IsClean, word_prod, List.map_map, ← List.flatMap_def]
  rfl

private theorem word_gT_high : (gT (some .high)).word .upper = [some TRN.H] := rfl

private theorem word_gT_low : (gT (some .low)).word .upper = [some TRN.L] := rfl

private theorem word_gT_falling :
    (gT (some .falling)).word .upper = [some TRN.H, some TRN.L] := rfl

private theorem word_gT_none : (gT none).word .upper = [none] := rfl

private theorem isCleanAt_boundary_high_low (k : ℕ) :
    ((boundary 2 ([.high] ++ (List.replicate k [Symbol.low, .high]).flatten ++ [.low])).map
      gT).prod.IsCleanAt .upper := by
  have key : (some TRN.H :: (((List.replicate k [Symbol.low, .high]).flatten.map some ++
      [some Symbol.low, none]).flatMap fun s ↦ (gT s).word .upper)).IsChain (· ≠ ·) := by
    induction k with
    | zero => decide
    | succ k ih =>
      simpa [List.replicate_succ, word_gT_high, word_gT_low, show TRN.H ≠ TRN.L by decide,
        show TRN.L ≠ TRN.H by decide] using ih
  rw [isCleanAt_iff]
  simpa [boundary, word_gT_high, word_gT_low, word_gT_none] using key

private theorem isCleanAt_boundary_falling_falling (k : ℕ) :
    ((boundary 2 ([.falling] ++ (List.replicate k [Symbol.high, .low]).flatten ++ [.falling])).map
      gT).prod.IsCleanAt .upper := by
  have key : (some TRN.L :: (((List.replicate k [Symbol.high, .low]).flatten.map some ++
      [some Symbol.falling, none]).flatMap fun s ↦ (gT s).word .upper)).IsChain (· ≠ ·) := by
    induction k with
    | zero => decide
    | succ k ih =>
      simpa [List.replicate_succ, word_gT_high, word_gT_low, show TRN.H ≠ TRN.L by decide,
        show TRN.L ≠ TRN.H by decide] using ih
  rw [isCleanAt_iff]
  simpa [boundary, word_gT_falling, word_gT_none, show TRN.H ≠ TRN.L by decide] using key

/-- The strings that do not both begin with a high tone and end in a low one are not
autosegmental strictly local at any size. -/
theorem not_isAutosegmentalStrictlyLocal_notHighToLow (k : ℕ) :
    ¬ notHighToLow.IsAutosegmentalStrictlyLocal .upper gT k := by
  intro h
  refine absurd (h.append_append_mem word_gT_ne_nil isCleanAt_gT (u₁ := [.high]) (v₁ := [])
    (u₂ := []) (v₂ := [.low]) (x := (List.replicate (k + 1) [.low, .high]).flatten) ?_ ?_ ?_
    (isCleanAt_boundary_high_low (k + 1))) ?_
  · simp
    omega
  · simp [mem_notHighToLow, List.replicate_succ', List.getLast?_cons]
  · simp [mem_notHighToLow, List.replicate_succ]
  · simp [mem_notHighToLow, List.getLast?_cons]

/-- The strings with at most one falling tone are not autosegmental strictly local at any size. -/
theorem not_isAutosegmentalStrictlyLocal_atMostOneFalling (k : ℕ) :
    ¬ atMostOneFalling.IsAutosegmentalStrictlyLocal .upper gT k := by
  intro h
  have hx : Symbol.falling ∉ (List.replicate k [Symbol.high, .low]).flatten := by
    simp [List.mem_replicate]
  have hmem {w : List Symbol} (hw : w.count Symbol.falling ≤ 1) : w ∈ atMostOneFalling := by
    refine mem_atMostOneFalling.2 fun h ↦ ?_
    have : 2 ≤ w.count Symbol.falling := h.count_le Symbol.falling
    omega
  have h₁ : [.falling] ++ (List.replicate k [Symbol.high, .low]).flatten ++ [] ∈
      atMostOneFalling := hmem (by simp [List.count_eq_zero_of_not_mem hx])
  have h₂ : [] ++ (List.replicate k [Symbol.high, .low]).flatten ++ [.falling] ∈
      atMostOneFalling := hmem (by simp [List.count_append, List.count_eq_zero_of_not_mem hx])
  have h₃ := h.append_append_mem word_gT_ne_nil isCleanAt_gT (by simp; omega) h₁ h₂
    (isCleanAt_boundary_falling_falling k)
  refine mem_atMostOneFalling.1 h₃ ?_
  rw [List.append_assoc, List.singleton_append]
  exact List.Sublist.cons_cons _ (List.singleton_sublist.2 (by simp))

-- The Kagoshima set has LH and not its subsequence L.
theorem not_isStrictlyPiecewise_kagoshima (k : ℕ) :
    ¬ (stringset .kagoshima).IsStrictlyPiecewise k :=
  fun h ↦ absurd (h.isSublistClosed (v := [.low]) (w := [.low, .high]) (by decide)
    (by decide +kernel)) (by decide +kernel)

end Jardine2019
