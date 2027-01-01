/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Jardine2019
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise
public import Linglib.Phonology.Subregular.Stringset.TierStrictlyLocal
public import Linglib.Phonology.Tone.Plateauing
public import Studies.Jardine2017

/-!
# Jardine (2019): The expressivity of autosegmental grammars

Let each symbol of a string be a high-toned, a low-toned, or a falling-toned mora. Its primitive is
its melody over one mora, and the representation of a string is the concatenation of the
primitives between boundaries, in which equal neighbouring tones merge. Grammars of forbidden
subgraphs of at most four nodes then describe the sets of strings that model the tone patterns of
Kagoshima Japanese, Chuave, and Kameyama Japanese, and unbounded tonal plateauing.

The class of languages such grammars describe is compared with the classes defined on strings. One
low tone stands for any number of low-toned moras, so that the plateauing set, which is neither
strictly local nor tier-based strictly local at any width, has a grammar of graphs on three nodes.
On strings that set is strictly 3-piecewise: it holds the strings of level tones with no low tone
between two high ones, which are those that plateauing leaves as they are.
If the concatenation did not merge, no grammar would describe it. In the other direction, a
contour contains its level tones, so that HL cannot be excluded without HF, and a melody that
alternates merges nothing, so that no grammar relates its two ends. The strictly local, the
strictly piecewise, and the star-free languages therefore each have a member outside the class.

## Implementation notes

* One marker stands for both boundaries. An arc tells the initial boundary from the final one.
* Labels, primitives, and nodes are those of the study of Jardine (2017), where the symbols are the
  syllable tones of a language.

## TODO

* Every language of the class is star-free, which the paper proves by a first-order translation
  of the representations.
* The grammars other than the one for plateauing are checked on the strings the paper lists, and
  not proved to describe their sets at every length.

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

theorem isCleanAt_gT (s : Option Symbol) : ∀ m ∈ ({.upper} : Set Tier), (gT s).IsCleanAt m := by
  rintro _ rfl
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
  .forbiddenSubgraph {.upper} gT (grammar s)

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
  (WithMerge.realize {.upper} gT w).word .upper

private theorem upperWord_eq (w : List (Option Symbol)) :
    upperWord w = (w.flatMap fun s ↦ (gT s).word .upper).destutter (· ≠ ·) := by
  rw [upperWord, WithMerge.realize, WithMerge.prod_map_toMerge isCleanAt_gT,
    WithMerge.ofMerge_toMerge, word_collapse_of_mem _ rfl, word_prod, List.map_map,
    ← List.flatMap_def]
  rfl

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
    (h : (WithMerge.realize {.upper} gT w).Link .upper .lower p q)
    (h' : (WithMerge.realize {.upper} gT w).Link .upper .lower p' q) : p = p' := by
  rw [WithMerge.realize, WithMerge.prod_map_toMerge isCleanAt_gT, WithMerge.ofMerge_toMerge,
    link_collapse_upper_lower] at h h'
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r', hr', rfl⟩ := h'
  rw [eq_of_link_prod hw hr, eq_of_link_prod hw hr']

private theorem not_isContained_contour {w : List (Option Symbol)} (hw : some .falling ∉ w) :
    ¬ (language Label).IsContained (Fin contour.factor.n)
      (WithMerge.realize {.upper} gT w).Model := by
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
    (language Label).IsContained (Fin plateau.factor.n) (WithMerge.realize {.upper} gT w).Model ↔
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

/-- In an alternating word, an `x` before a `y` before an `x` with no third letter between two
`x`s puts the three next to each other somewhere. -/
private theorem exists_consecutive_of_sublist {α : Type*} {l : List α} {x y : α}
    (hl : l.IsChain (· ≠ ·)) (hz : ∀ z, [x, z, x].Sublist l → z = x ∨ z = y)
    (h : [x, y, x].Sublist l) : ∃ a : ℕ, l[a]? = some x ∧ l[a + 1]? = some y ∧
      l[a + 2]? = some x := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 h
  have h₀ : l[f 0]? = some x := (hf 0).symm
  have h₁ : l[f 1]? = some y := (hf 1).symm
  have h₂ : l[f 2]? = some x := (hf 2).symm
  have h01 : f 0 < f 1 := f.strictMono zero_lt_one
  have h12 : f 1 < f 2 := f.strictMono one_lt_two
  have hlen := (List.getElem?_eq_some_iff.1 h₂).1
  have between (i : ℕ) (hi : f 0 ≤ i) (hi' : i ≤ f 2) (hy : l[i]? ≠ some y) : l[i]? = some x := by
    rcases hi.eq_or_lt with rfl | hi
    · exact h₀
    rcases hi'.eq_or_lt with rfl | hi'
    · exact h₂
    have hil := hi'.trans hlen
    have hs := ((List.singleton_sublist.2 (List.mem_take_iff_getElem?.2 ⟨f 0, hi, h₀⟩)).append
      ((List.singleton_sublist.2 (List.mem_drop_iff_getElem?.2 ⟨f 2, hi', h₂⟩)).cons_cons l[i]))
    rw [← List.drop_eq_getElem_cons hil, List.take_append_drop] at hs
    rw [List.getElem?_eq_getElem hil] at hy ⊢
    rcases hz _ hs with e | e
    · rw [e]
    · exact absurd (congrArg some e) hy
  have step (i : ℕ) (hi : i + 1 < l.length) : l[i]? ≠ l[i + 1]? := by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
    exact fun e ↦ List.isChain_iff_getElem.1 hl i hi (Option.some.inj e)
  obtain ⟨a, ha⟩ : ∃ a, f 1 = a + 1 := ⟨f 1 - 1, by omega⟩
  rw [ha] at h₁
  refine ⟨a, between a (by omega) (by omega) ?_, h₁, between (a + 2) (by omega) (by omega) ?_⟩
  · exact h₁ ▸ step a (by omega)
  · exact h₁ ▸ (step (a + 1) (by omega)).symm

private theorem isContained_plateau_boundary_iff {w : List Symbol} (hw : .falling ∉ w) :
    (language Label).IsContained (Fin plateau.factor.n)
      (WithMerge.realize {.upper} gT (boundary 2 w)).Model ↔ [.high, .low, .high].Sublist w := by
  let t : Symbol → Option TRN := fun s ↦ if s = .high then some TRN.H else some TRN.L
  have hword : ((boundary 2 w).flatMap fun s ↦ (gT s).word .upper) =
      none :: (w.map t ++ [none]) := by
    have : (w.map some).flatMap (fun s ↦ (gT s).word .upper) = w.map t := by
      induction w with
      | nil => rfl
      | cons s w ih =>
        rw [List.mem_cons, not_or] at hw
        rw [List.map_cons, List.flatMap_cons, ih hw.2]
        cases s
        exacts [rfl, rfl, absurd rfl hw.1]
    simp only [boundary, List.flatMap_append, this]
    rfl
  have hsub {x y : TRN} {z : Option TRN} :
      [some x, z, some y].Sublist (none :: (w.map t ++ [none])) ↔
        [some x, z, some y].Sublist (w.map t) := by
    refine ⟨fun h ↦ ?_, fun h ↦ (h.trans (List.sublist_append_left _ _)).cons _⟩
    have h := (List.sublist_cons_iff.1 h).resolve_right (by simp)
    rw [← List.reverse_sublist] at h ⊢
    simpa [List.sublist_cons_iff] using h
  have hmap : [some TRN.H, some TRN.L, some TRN.H].Sublist (w.map t) ↔
      [.high, .low, .high].Sublist w := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.map t⟩
    obtain ⟨l, hl, e⟩ := List.sublist_map_iff.1 h
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, l = [a, b, c] :=
      List.length_eq_three.1 (by simpa using (congrArg List.length e).symm)
    have ha : a ≠ .falling := fun e ↦ hw (hl.subset (by simp [e]))
    have hb : b ≠ .falling := fun e ↦ hw (hl.subset (by simp [e]))
    have hc : c ≠ .falling := fun e ↦ hw (hl.subset (by simp [e]))
    clear * - hl e ha hb hc
    have hHL : TRN.H ≠ TRN.L := by decide
    cases a <;> cases b <;> cases c <;> simp_all [t, hHL.symm]
  rw [isContained_plateau_iff, upperWord_eq, hword, ← hmap, ← hsub]
  refine ⟨fun ⟨a, h₀, h₁, h₂⟩ ↦ ?_, fun h ↦ exists_consecutive_of_sublist
    (List.isChain_destutter _ _) (fun z hz ↦ ?_)
    ((List.IsChain.sublist_destutter_ne_iff (by decide)).2 h)⟩
  · refine List.Sublist.trans ?_ (List.destutter_sublist (· ≠ ·) _)
    convert (List.take_sublist 3 _).trans (List.drop_sublist a _) using 1
    refine List.ext_getElem? fun i ↦ ?_
    rcases i with _ | _ | _ | i <;> simp [List.getElem?_drop, *]
  · have hz := (hsub.1 (hz.trans (List.destutter_sublist _ _))).subset
      (show z ∈ [some TRN.H, z, some TRN.H] by simp)
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hz
    cases s <;> simp [t]

/-- The plateauing grammar describes the strings without a falling tone in which no low tone
stands between two high ones, at every length. -/
theorem mem_stringset_plateauing_iff {w : List Symbol} :
    w ∈ stringset .plateauing ↔ .falling ∉ w ∧ ¬ [.high, .low, .high].Sublist w := by
  by_cases hw : .falling ∈ w
  · refine iff_of_false (fun h ↦ ?_) fun h ↦ h.1 hw
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hw
    refine h contour (by simp [grammar]) ?_
    have h₁ : (language Label).IsContained (Fin contour.factor.n)
        (WithMerge.realize {.upper} gT [some .falling]).Model := by decide +kernel
    have h₂ := h₁.trans (WithMerge.isContained_realize_append_right (M := {.upper}) (g := gT)
      [some .falling] (v.map some ++ [none]))
    have h₃ := h₂.trans (WithMerge.isContained_realize_append_left (M := {.upper}) (g := gT)
      (none :: u.map some) _)
    have e : boundary 2 (u ++ .falling :: v) =
        (none :: u.map some) ++ ([some .falling] ++ (v.map some ++ [none])) := by simp [boundary]
    exact e ▸ h₃
  · have := not_isContained_contour (w := boundary 2 w) (by simpa [boundary] using hw)
    simp [mem_forbiddenSubgraph, grammar, isContained_plateau_boundary_iff hw, this, hw]

/-- The plateauing grammar describes the outputs of plateauing on strings of level tones. -/
theorem mem_stringset_plateauing_iff_plateau_eq_self {w : List Symbol} :
    w ∈ stringset .plateauing ↔ .falling ∉ w ∧ Tone.plateau .high w = w := by
  rw [mem_stringset_plateauing_iff, plateau_eq_self_iff_forall_not_sublist]
  refine and_congr_right fun hw ↦ ⟨fun h b hb hs ↦ ?_, fun h ↦ h _ (by decide)⟩
  cases b
  exacts [hb rfl, h hs, hw (hs.subset (by simp))]

/-- The plateauing set is strictly 3-piecewise. -/
theorem isStrictlyPiecewise_plateauing : (stringset .plateauing).IsStrictlyPiecewise 3 := by
  refine isStrictlyPiecewise_iff_exists_iInf.2
    ⟨{[.falling], [.high, .low, .high]}, by simp, Language.ext fun w ↦ ?_⟩
  simp only [mem_iInf, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact mem_stringset_plateauing_iff.trans
    (and_congr_left' (not_congr List.singleton_sublist.symm))

/-! ### Plateauing and the local classes (Theorem 3) -/

theorem not_isStrictlyLocal_plateauing (k : ℕ) : ¬ (stringset .plateauing).IsStrictlyLocal k := by
  intro h
  have hmem {w : List Symbol} (hw : .falling ∉ w) (hc : w.count .high ≤ 1) :
      w ∈ stringset .plateauing := mem_stringset_plateauing_iff.2 ⟨hw, fun hs ↦ by
    have : 2 ≤ w.count .high := by simpa using hs.count_le Symbol.high
    omega⟩
  refine (mem_stringset_plateauing_iff.1 (h.suffixSubstitutionClosed [.high, .low] [] [.low]
    [.high] (.replicate (k - 1) .low) (by simp) (hmem ?_ ?_) (hmem ?_ ?_))).2 ?_
  all_goals simp [List.mem_replicate, List.count_replicate]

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
    ¬ highLowFree.IsAutosegmentalStrictlyLocal {.upper} gT k := by
  intro h
  refine absurd (h.mem_of_isContained (v := [.high, .low]) (w := [.high, .falling])
    (isContained_iff_exists_offset.2 ⟨0, by decide, fun i j p q hl ↦ ?_⟩) ?_) ?_
  · have : ∀ i j, (WithMerge.realize {.upper} gT (boundary 2 [.high, .low])).lines i j ⊆
        (WithMerge.realize {.upper} gT (boundary 2 [.high, .falling])).lines i j := by decide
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
    ¬ notHighToLow.IsAutosegmentalStrictlyLocal {.upper} gT k := by
  intro h
  refine absurd (h.append_append_mem word_gT_ne_nil isCleanAt_gT (u₁ := [.high]) (v₁ := [])
    (u₂ := []) (v₂ := [.low]) (x := (List.replicate (k + 1) [.low, .high]).flatten) ?_ ?_ ?_
    (by simpa using isCleanAt_boundary_high_low (k + 1))) ?_
  · simp
    omega
  · simp [mem_notHighToLow, List.replicate_succ', List.getLast?_cons]
  · simp [mem_notHighToLow, List.replicate_succ]
  · simp [mem_notHighToLow, List.getLast?_cons]

/-- The strings with at most one falling tone are not autosegmental strictly local at any size. -/
theorem not_isAutosegmentalStrictlyLocal_atMostOneFalling (k : ℕ) :
    ¬ atMostOneFalling.IsAutosegmentalStrictlyLocal {.upper} gT k := by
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
    (by simpa using isCleanAt_boundary_falling_falling k)
  refine mem_atMostOneFalling.1 h₃ ?_
  rw [List.append_assoc, List.singleton_append]
  exact List.Sublist.cons_cons _ (List.singleton_sublist.2 (by simp))

-- The Kagoshima set has LH and not its subsequence L.
theorem not_isStrictlyPiecewise_kagoshima (k : ℕ) :
    ¬ (stringset .kagoshima).IsStrictlyPiecewise k :=
  fun h ↦ absurd (h.isSublistClosed (v := [.low]) (w := [.low, .high]) (by decide)
    (by decide +kernel)) (by decide +kernel)

end Jardine2019
