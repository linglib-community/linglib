/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.Transduction
public import Linglib.Phonology.Autosegmental.WithMerge.Factorization
public import Linglib.Phonology.Autosegmental.Model.Basic
public import Linglib.Phonology.Tone.Basic

/-!
# Jardine, Danis, and Iacoponi (2021): Q-Theory and autosegmental representations

In Q-Theory a vowel has exactly three subsegments, each with a tone, and adjacent subsegments with
the same tone correspond. Jardine, Danis, and Iacoponi turn such a representation into an
autosegmental one by merging each chain of corresponding subsegments into one autosegment, and turn
an autosegmental representation with at most three tones on a vowel into a Q-Theory one by giving
each vowel a fixed string of subsegments. They conclude that the two theories express the same
constraints. Correspondence across vowels is the sharing of an autosegment, and correspondence
within a vowel is the absence of a contour.

Merging chains is a first-order transduction, so every first-order constraint on autosegmental
representations has an equivalent on Q-Theory representations. Splitting vowels is one too, so the
converse holds over the vowels that the translation produces, which have the strings `aaa`, `abb`,
and `abc`. It does not hold over all vowels. A vowel with `aab` and a vowel with `abb` have the same
autosegmental representation, and Q-Theory has a constraint that separates them.

## Implementation notes

* Adjacent subsegments with the same tone always correspond, as in the paper's chart of vowels, and
  correspondence is transitive and restricted to chains of adjacent subsegments.
* Correspondence between vowels is left out of the signature. The paper reduces it to identity of
  the two strings of subsegments.
* The equivalence of constraints is shown in Danis and Jardine's companion paper. That it fails
  for vowels outside the paper's chart, and that the representations obtained by merging are the
  strings of contours of one to three tones, are consequences drawn here.
* Every vowel bears a tone, and every tone is on a vowel.

## TODO

Consonants without tone, which correspondence skips, and correspondence between subsegments that
are not adjacent are not covered.

## References

* [jardine-danis-iacoponi-2021]
* [danis-jardine-2019]
* [jardine-heinz-2015]
-/

@[expose] public section

open Autosegmental Autosegmental.AR Tier Tone

namespace JardineDanisIacoponi2021

variable {T : Type}

/-- A Q-Theory representation: a string of vowels, each with three tones in order. -/
abbrev QR (T : Type) : Type := FreeMonoid (Fin 3 → T)

/-- The subsegments of a representation, in order. -/
def tones (w : QR T) : List T := w.toList.flatMap List.ofFn

/-- The autosegmental representation with an autosegment for each subsegment. -/
def split : QR T →* AR (TwoTier T Unit) := FreeMonoid.lift fun s ↦ primitive (List.ofFn s) ()

@[simp] theorem length_tones (w : QR T) : (tones w).length = 3 * w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul s w ih =>
    simp only [tones, FreeMonoid.toList_of_mul, List.flatMap_cons,
      List.length_append, List.length_ofFn, List.length_cons] at ih ⊢
    omega

@[simp] theorem word_upper_split (w : QR T) : (split w).word upper = tones w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul s w ih =>
    rw [map_mul, word_mul, ih]
    rfl

@[simp] theorem length_word_lower_split (w : QR T) :
    ((split w).word lower).length = w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul s w ih =>
    rw [map_mul, word_mul, List.length_append, ih, FreeMonoid.toList_of_mul, List.length_cons,
      Nat.add_comm]
    rfl

theorem link_split {w : QR T} {p i : ℕ} :
    (split w).Link upper lower p i ↔ i < w.toList.length ∧ p / 3 = i := by
  induction w using FreeMonoid.inductionOn' generalizing p i with
  | one => exact iff_of_false (fun h ↦ by simpa using h.lt_left) fun h ↦ absurd h.1 (by simp)
  | of_mul s w ih =>
    have h : split (.of s) = primitive (List.ofFn s) () := rfl
    rw [map_mul, link_mul, ih, h, link_primitive, FreeMonoid.toList_of_mul, List.length_cons]
    simp only [word_primitive_upper, word_primitive_lower, List.length_ofFn, List.length_singleton]
    omega

section

variable [DecidableEq T]

/-- The chain of correspondence that a subsegment belongs to. Adjacent subsegments correspond when
they have the same tone. -/
def chain (w : QR T) (p : ℕ) : ℕ := List.runIdx (tones w) p

/-- (16): the autosegmental representation with an autosegment for each chain of corresponding
subsegments, linked to the vowels of the subsegments in the chain. -/
def toAR : QR T →* WithMerge {upper} (TwoTier T Unit) := (WithMerge.collapseHom {upper}).comp split

theorem word_upper_toAR (w : QR T) :
    (toAR w).ofMerge.word upper = (tones w).destutter (· ≠ ·) :=
  (word_collapse_of_mem _ rfl).trans (by rw [word_upper_split])

theorem length_word_lower_toAR (w : QR T) :
    ((toAR w).ofMerge.word lower).length = w.toList.length :=
  (congrArg _ (word_collapse_of_notMem _ (by decide))).trans (length_word_lower_split w)

theorem link_toAR {w : QR T} {r i : ℕ} : (toAR w).ofMerge.Link upper lower r i ↔
    i < w.toList.length ∧ ∃ j < 3, chain w (3 * i + j) = r := by
  refine link_collapse_upper_lower.trans ?_
  simp only [link_split, word_upper_split]
  constructor
  · rintro ⟨p, ⟨hi, rfl⟩, rfl⟩
    exact ⟨hi, p % 3, by omega, by rw [Nat.div_add_mod]; rfl⟩
  · rintro ⟨hi, j, hj, rfl⟩
    exact ⟨_, ⟨hi, by omega⟩, rfl⟩

theorem chain_monotone (w : QR T) : Monotone (chain w) := List.runIdx_monotone _

theorem chain_succ {w : QR T} {p : ℕ} (h : p + 1 < 3 * w.toList.length) :
    chain w (p + 1) = chain w p ∨ chain w (p + 1) = chain w p + 1 := by
  rw [chain, List.runIdx_succ (by simpa using h)]
  split_ifs <;> simp [chain]

/-! ### The contours of vowels -/

/-- The string of autosegments of a vowel with the given subsegments. -/
def contour (s : Fin 3 → T) : {as : List T // OCP.IsClean as} × Unit :=
  (⟨(List.ofFn s).destutter (· ≠ ·), List.isChain_destutter _ _⟩, ())

theorem toAR_eq (w : QR T) :
    toAR w = (WithMerge.ofMelodies T Unit (FreeMonoid.map contour w)).1 := by
  refine DFunLike.congr_fun (f := toAR)
    (g := (WithMerge.associated (TwoTier T Unit) {upper} lower).subtype.comp
      ((WithMerge.ofMelodies T Unit).comp (FreeMonoid.map contour))) ?_ w
  exact FreeMonoid.hom_eq fun s ↦
    (WithMerge.collapseHom_primitive _ _).trans (WithMerge.coe_ofMelodies_of (contour s)).symm

/-- (10): the strings of subsegments that vowels with one, two, and three tones have. -/
def IsCanonical (s : Fin 3 → T) : Prop := s 0 = s 1 → s 1 = s 2

instance : DecidablePred (IsCanonical (T := T)) := fun _ ↦ inferInstanceAs (Decidable (_ → _))

theorem chain_eq_iff {w : QR T} {p q : ℕ} (hp : p + 1 < 3 * w.toList.length) (hq : q = p + 1) :
    chain w p = chain w q ↔ (tones w)[p]? = (tones w)[q]? := by
  subst hq
  have h : p + 1 < (tones w).length := by simpa using hp
  rw [chain, chain, List.runIdx_succ h, List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem (by omega), Option.some_inj]
  split_ifs with h <;> simp [h]

omit [DecidableEq T] in
theorem getElem?_tones {w : QR T} {i : ℕ} (hi : i < w.toList.length) (j : Fin 3) :
    (tones w)[3 * i + j]? = some ((w.toList[i]'hi) j) := by
  induction w using FreeMonoid.inductionOn' generalizing i with
  | one => exact absurd hi (by simp)
  | of_mul s w ih =>
    have h : tones (.of s * w) = List.ofFn s ++ tones w := rfl
    rw [h]
    rcases i with _ | i
    · rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]
      simp
    · rw [List.getElem?_append_right (by simp; omega)]
      have hi' : i < w.toList.length := by simpa using hi
      have := ih hi'
      simp only [List.length_ofFn, show 3 * (i + 1) + (j : ℕ) - 3 = 3 * i + j by omega, this]
      rfl

theorem chain_vowel {w : QR T} (hw : ∀ s ∈ w.toList, IsCanonical s) {i : ℕ}
    (hi : i < w.toList.length)
    (h : chain w (3 * i) = chain w (3 * i + 1)) :
    chain w (3 * i + 1) = chain w (3 * i + 2) := by
  have h0 := getElem?_tones hi 0
  have h1 := getElem?_tones hi 1
  have h2 := getElem?_tones hi 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at h0 h1 h2
  rw [chain_eq_iff (by omega) rfl, h0, h1, Option.some_inj] at h
  rw [chain_eq_iff (by omega) rfl, h1, h2, Option.some_inj]
  exact hw _ (List.getElem_mem _) h

theorem contour_injOn : Set.InjOn (contour (T := T)) {s | IsCanonical s} := by
  intro s hs t ht h
  have h : (List.ofFn s).destutter (· ≠ ·) = (List.ofFn t).destutter (· ≠ ·) :=
    congrArg (fun c ↦ c.1.1) h
  have hs : s 0 = s 1 → s 1 = s 2 := hs
  have ht : t 0 = t 1 → t 1 = t 2 := ht
  simp only [List.ofFn_succ, List.ofFn_zero, List.destutter_cons', List.destutter'_cons,
    List.destutter'_nil, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
  funext j
  by_cases h1 : s 0 = s 1 <;> by_cases h2 : s 1 = s 2 <;> by_cases h3 : t 0 = t 1 <;>
    by_cases h4 : t 1 = t 2 <;> fin_cases j <;> simp_all

end

/-! ### Representations as structures -/

open FirstOrder Language Structure

/-- (8): the relations of Q-Theory representations are those of autosegmental ones, and
correspondence. -/
inductive QRel (T : Type) : ℕ → Type
  /-- A label, succession, or the relation of a vowel to its subsegments. -/
  | ofRel {n : ℕ} (R : Rel (TwoTier T Unit) n) : QRel T n
  /-- Correspondence. -/
  | corr : QRel T 2

variable (T) in
/-- (8): the signature of Q-Theory representations. -/
def qLanguage : Language := ⟨fun _ ↦ Empty, QRel T⟩

instance : (qLanguage T).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The vowels and subsegments of a representation. -/
def QModel (w : QR T) : Type := (split w).Model

variable [DecidableEq T]

/-- The tier of an element and its place there, all members of a chain having one place. -/
def merged {w : QR T} (v : QModel w) : Tier × ℕ :=
  (v.1, if v.1 = upper then chain w v.2 else v.2)

instance (w : QR T) : (qLanguage T).Structure (QModel w) where
  RelMap
    | .ofRel R, x => RelMap (L := Autosegmental.language _) (M := (split w).Model) R x
    | .corr, x => merged (x 0) = merged (x 1)

section Formulas

variable {α : Type} {n : ℕ}

/-- The formula that two elements correspond. -/
def qCorr (a b : α ⊕ Fin n) : (qLanguage T).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := qLanguage T) QRel.corr (.var a) (.var b)

/-- The formula that one element follows another on its tier. -/
def qSucc (a b : α ⊕ Fin n) : (qLanguage T).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := qLanguage T) (QRel.ofRel .succ) (.var a) (.var b)

/-- The formula that a vowel and a subsegment are associated. -/
def qAssoc (a b : α ⊕ Fin n) : (qLanguage T).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := qLanguage T) (QRel.ofRel .assoc) (.var a) (.var b)

variable (T) in
/-- The transduction that keeps the vowels and the first subsegment of each chain. -/
def mergeChains : (qLanguage T).Transduction (Autosegmental.language (TwoTier T Unit)) Unit where
  dom _ := ∼ (∃' (qCorr (.inr 0) (.inl 0) ⊓ qSucc (.inr 0) (.inl 0)))
  rel R _ := match R with
    | .label a => Relations.formula₁ (L := qLanguage T) (QRel.ofRel (.label a)) (.var 0)
    | .succ => ∃' (qCorr (.inl 0) (.inr 0) ⊓ qSucc (.inr 0) (.inl 1))
    | .assoc => ∃' ∃' (qCorr (.inl 0) (.inr 0) ⊓ qCorr (.inl 1) (.inr 1) ⊓ qAssoc (.inr 0) (.inr 1))

end Formulas

@[simp] theorem realize_qCorr {α : Type} {n : ℕ} {w : QR T} {a b : α ⊕ Fin n} {v : α → QModel w}
    {x : Fin n → QModel w} : (qCorr (T := T) a b).Realize v x ↔
      merged (Sum.elim v x a) = merged (Sum.elim v x b) := BoundedFormula.realize_rel₂

@[simp] theorem realize_qSucc {α : Type} {n : ℕ} {w : QR T} {a b : α ⊕ Fin n} {v : α → QModel w}
    {x : Fin n → QModel w} : (qSucc (T := T) a b).Realize v x ↔
      (Sum.elim v x a).1 = (Sum.elim v x b).1 ∧
        ((Sum.elim v x b).2 : ℕ) = (Sum.elim v x a).2 + 1 := BoundedFormula.realize_rel₂

@[simp] theorem realize_qAssoc {α : Type} {n : ℕ} {w : QR T} {a b : α ⊕ Fin n} {v : α → QModel w}
    {x : Fin n → QModel w} : (qAssoc (T := T) a b).Realize v x ↔
      (split w).Link (Sum.elim v x a).1 (Sum.elim v x b).1 (Sum.elim v x a).2
        (Sum.elim v x b).2 := BoundedFormula.realize_rel₂

theorem realize_label {w : QR T} {a : Σ i, TwoTier T Unit i} {v : Fin 1 → QModel w} :
    (Relations.formula₁ (L := qLanguage T) (QRel.ofRel (.label a)) (.var 0)).Realize v ↔
      (⟨(v 0).1, (split w).label (v 0)⟩ : Σ i, TwoTier T Unit i) = a := Formula.realize_rel₁

theorem realize_dom_mergeChains {w : QR T} {v : QModel w} {c : Unit} :
    ((mergeChains T).dom c).Realize (fun _ ↦ v) ↔
      ∀ u : QModel w, merged u = merged v → ¬ (u.1 = v.1 ∧ (v.2 : ℕ) = u.2 + 1) := by
  simp [mergeChains, Formula.Realize, Fin.snoc]

theorem merged_mono {w : QR T} {u v : QModel w} (h : u.1 = v.1) (h' : (u.2 : ℕ) ≤ v.2) :
    (merged u).2 ≤ (merged v).2 := by
  simp only [merged, h]
  split_ifs
  exacts [chain_monotone w h', h']

theorem mergeChains_injective {w : QR T} :
    Function.Injective fun v : (mergeChains T).Output (QModel w) ↦ merged v.val := by
  suffices ∀ u v : (mergeChains T).Output (QModel w), merged u.val = merged v.val →
      (u.val.2 : ℕ) ≤ v.val.2 from fun u v h ↦
    Transduction.Output.ext rfl (Pos.ext_val (congrArg Prod.fst h)
      ((this u v h).antisymm (this v u h.symm)))
  intro u v h
  by_contra! hlt
  have h1 : u.val.1 = v.val.1 := congrArg Prod.fst h
  let z : QModel w := ⟨u.val.1, u.val.2 - 1, (Nat.sub_le _ _).trans_lt u.val.2.2⟩
  have hz : (z.2 : ℕ) = u.val.2 - 1 := rfl
  refine realize_dom_mergeChains.1 u.realize_dom z (Prod.ext rfl ?_) ⟨rfl, by omega⟩
  have h2 : (merged u.val).2 = (merged v.val).2 := congrArg Prod.snd h
  exact (merged_mono (by exact rfl) (by omega)).antisymm
    (h2.trans_le (merged_mono (by exact h1.symm) (by omega)))

theorem exists_mergeChains {w : QR T} (v : QModel w) :
    ∃ u : (mergeChains T).Output (QModel w), merged u.val = merged v := by
  obtain ⟨i, p, hp⟩ := v
  induction p with
  | zero =>
    exact ⟨⟨((), ⟨i, 0, hp⟩), realize_dom_mergeChains.2 fun _ _ h ↦ by simpa using h.2⟩, rfl⟩
  | succ p ih =>
    by_cases h : ∃ u : QModel w, merged u = merged (⟨i, p + 1, hp⟩ : QModel w) ∧
      u.1 = i ∧ p + 1 = (u.2 : ℕ) + 1
    · obtain ⟨⟨_, q, hq⟩, hu, rfl, hpq⟩ := h
      obtain rfl : p = q := by simpa using hpq
      exact (ih _).imp fun _ h ↦ h.trans hu
    · exact ⟨⟨((), ⟨i, p + 1, hp⟩), realize_dom_mergeChains.2 fun u hu h' ↦
        h ⟨u, hu, h'⟩⟩, rfl⟩

theorem merged_upper {w : QR T} {p : ℕ} (hp : p < ((split w).word upper).length) :
    merged (⟨upper, p, hp⟩ : QModel w) = (upper, chain w p) := rfl

theorem merged_lower {w : QR T} {p : ℕ} (hp : p < ((split w).word lower).length) :
    merged (⟨lower, p, hp⟩ : QModel w) = (lower, p) := rfl

theorem merged_lt {w : QR T} (v : QModel w) :
    (merged v).2 < ((toAR w).ofMerge.word (merged v).1).length := by
  obtain ⟨_ | _, p, hp⟩ := v
  · rw [merged_upper, word_upper_toAR]
    exact List.runIdx_lt_length_destutter _ (by rwa [word_upper_split] at hp)
  · rw [merged_lower, length_word_lower_toAR]
    exact hp.trans_eq (length_word_lower_split w)

theorem exists_merged_eq {w : QR T} (i : Tier) (p : ℕ)
    (hp : p < ((toAR w).ofMerge.word i).length) : ∃ v : QModel w, merged v = (i, p) := by
  cases i with
  | upper =>
    rw [word_upper_toAR] at hp
    obtain ⟨k, hk, rfl⟩ := List.exists_runIdx_eq hp
    exact ⟨⟨upper, k, by rwa [word_upper_split]⟩, merged_upper _⟩
  | lower =>
    exact ⟨⟨lower, p, hp.trans_eq ((length_word_lower_toAR w).trans
      (length_word_lower_split w).symm)⟩, merged_lower _⟩

/-- The kept elements as the positions of the autosegmental representation. -/
noncomputable def mergeChainsEquiv (w : QR T) :
    (mergeChains T).Output (QModel w) ≃ (toAR w).ofMerge.Pos :=
  Pos.equivOfPlace (fun v ↦ merged v.val) mergeChains_injective fun i p ↦
    ⟨by rintro ⟨v, hv⟩; have := merged_lt v.val; rwa [hv] at this, fun hp ↦ by
      obtain ⟨v, hv⟩ := exists_merged_eq i p hp
      exact (exists_mergeChains v).imp fun _ h ↦ h.trans hv⟩

theorem place_mergeChainsEquiv {w : QR T} (v : (mergeChains T).Output (QModel w)) :
    (mergeChainsEquiv w v).place = merged v.val := rfl

theorem getElem?_merged {w : QR T} (v : QModel w) :
    ((toAR w).ofMerge.word (merged v).1)[(merged v).2]?.map (Sigma.mk _) =
      some (⟨v.1, (split w).label v⟩ : Σ i, TwoTier T Unit i) := by
  have h (i : Tier) {l : List (TwoTier T Unit i)} {p q : ℕ} (hp : p < ((split w).word i).length)
      (h : l[q]? = ((split w).word i)[p]?) : l[q]?.map (Sigma.mk i) =
        some (⟨i, (split w).label ⟨i, p, hp⟩⟩ : Σ i, TwoTier T Unit i) := by
    rw [h, List.getElem?_eq_getElem hp]
    rfl
  obtain ⟨_ | _, p, hp⟩ := v
  · refine h upper hp ?_
    change ((toAR w).ofMerge.word upper)[chain w p]? = _
    rw [word_upper_toAR, chain, List.getElem?_destutter_runIdx (by rwa [word_upper_split] at hp),
      word_upper_split]
  · exact h lower hp (congrArg (·[p]?)
      (word_collapse_of_notMem (split w) (M := {upper}) (i := lower) nofun))

theorem succ_merged_iff {w : QR T} (u v : (mergeChains T).Output (QModel w)) :
    (∃ z : QModel w, merged u.val = merged z ∧ z.1 = v.val.1 ∧ (v.val.2 : ℕ) = z.2 + 1) ↔
      (merged u.val).1 = (merged v.val).1 ∧ (merged v.val).2 = (merged u.val).2 + 1 := by
  have hv := realize_dom_mergeChains.1 v.realize_dom
  have step (z : QModel w) (h : z.1 = v.val.1) (h' : (v.val.2 : ℕ) = z.2 + 1) :
      (merged v.val).2 = (merged z).2 + 1 := by
    have hz := hv z
    generalize v.val = v at *
    obtain ⟨i, p, hp⟩ := z
    obtain ⟨j, q, hq⟩ := v
    obtain rfl : i = j := h
    obtain rfl : q = p + 1 := h'
    cases i with
    | upper =>
      refine (chain_succ (by simpa using hq)).resolve_left fun h ↦ hz ?_ ⟨rfl, rfl⟩
      exact congrArg (Prod.mk upper) h.symm
    | lower => rfl
  constructor
  · rintro ⟨z, hz, h, h'⟩
    exact ⟨(congrArg Prod.fst hz).trans h, hz ▸ step z h h'⟩
  · rintro ⟨h, h'⟩
    have hpos : 0 < (v.val.2 : ℕ) := by
      by_contra! h0
      have : (merged v.val).2 ≤ 0 := by
        have h0 : (v.val.2 : ℕ) = 0 := by omega
        simp only [merged, h0]
        split_ifs
        exacts [(List.runIdx_zero _).le, le_rfl]
      omega
    let z : QModel w := ⟨v.val.1, v.val.2 - 1, (Nat.sub_le _ _).trans_lt v.val.2.2⟩
    have hz : (v.val.2 : ℕ) = z.2 + 1 := (Nat.sub_add_cancel hpos).symm
    exact ⟨z, Prod.ext h (by have := step z rfl hz; omega), rfl, hz⟩

private theorem collapseIdx_split (w : QR T) (i : Tier) (p : ℕ) :
    (split w).collapseIdx {upper} i p = if i = upper then chain w p else p := by
  cases i <;> simp [collapseIdx, chain, word_upper_split]

theorem link_merged_iff {w : QR T} (u v : QModel w) :
    (∃ y z : QModel w, merged u = merged y ∧ merged v = merged z ∧
      (split w).Link y.1 z.1 y.2 z.2) ↔
      (toAR w).ofMerge.Link (merged u).1 (merged v).1 (merged u).2 (merged v).2 := by
  refine Iff.trans ?_ link_collapse.symm
  simp only [collapseIdx_split]
  constructor
  · rintro ⟨y, z, hy, hz, h⟩
    rw [hy, hz]
    exact ⟨_, _, h, rfl, rfl⟩
  · rintro ⟨p, q, h, hp, hq⟩
    exact ⟨⟨_, p, h.lt_left⟩, ⟨_, q, h.lt_right⟩, Prod.ext rfl hp.symm, Prod.ext rfl hq.symm, h⟩

noncomputable def mergeChainsIso (w : QR T) :
    (mergeChains T).Output (QModel w) ≃[Autosegmental.language (TwoTier T Unit)]
      (toAR w).ofMerge.Model where
  toEquiv := mergeChainsEquiv w
  map_fun' f := isEmptyElim f
  map_rel' := by
    rintro _ (a | _ | _) x
    · refine relMap_label.trans ?_
      refine (Eq.congr_left (getElem?_merged (x 0).val)).trans (Option.some_inj.trans ?_)
      exact (realize_label (w := w) (a := a) (v := fun i ↦ (x i).val)).symm
    · refine relMap_succ.trans ((succ_merged_iff (x 0) (x 1)).symm.trans ?_)
      rw [Transduction.relMap_output]
      simp [mergeChains, Formula.Realize, Fin.snoc]
    · refine relMap_assoc.trans ((link_merged_iff (x 0).val (x 1).val).symm.trans ?_)
      rw [Transduction.relMap_output]
      simp [mergeChains, Formula.Realize, Fin.snoc, and_assoc]

/-- Every first-order constraint on autosegmental representations has an equivalent first-order
constraint on Q-Theory representations. -/
theorem exists_sentence_toAR (φ : (Autosegmental.language (TwoTier T Unit)).Sentence) :
    ∃ ψ : (qLanguage T).Sentence, ∀ w : QR T, QModel w ⊨ ψ ↔ (toAR w).ofMerge.Model ⊨ φ :=
  ⟨(mergeChains T).onSentence φ, fun w ↦ (Transduction.realize_onSentence φ).trans
    (StrongHomClass.realize_sentence (mergeChainsIso w) φ)⟩

/-! ### From autosegmental representations -/

section Formulas

variable {α : Type} {n : ℕ}

/-- The language of autosegmental representations with tones over vowels. -/
abbrev aLanguage (T : Type) : Language := Autosegmental.language (TwoTier T Unit)

/-- The formula that one element follows another on its tier. -/
def aSucc (a b : α ⊕ Fin n) : (aLanguage T).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := aLanguage T) Rel.succ (.var a) (.var b)

/-- The formula that two elements are linked. -/
def aAssoc (a b : α ⊕ Fin n) : (aLanguage T).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := aLanguage T) Rel.assoc (.var a) (.var b)

/-- The tone `k` is the first of the vowel `a`. -/
def first (a : α) (k : Fin n) : (aLanguage T).BoundedFormula α n :=
  aAssoc (.inl a) (.inr k) ⊓
    ∼ (∃' (aAssoc (.inl a) (.inr (Fin.last n)) ⊓ aSucc (.inr (Fin.last n)) (.inr k.castSucc)))

/-- The tone `k` is the last of the vowel `a`. -/
def last (a : α) (k : Fin n) : (aLanguage T).BoundedFormula α n :=
  aAssoc (.inl a) (.inr k) ⊓
    ∼ (∃' (aAssoc (.inl a) (.inr (Fin.last n)) ⊓ aSucc (.inr k.castSucc) (.inr (Fin.last n))))

/-- The tone `k` is the second of the vowel `a`. -/
def second (a : α) (k : Fin n) : (aLanguage T).BoundedFormula α n :=
  aAssoc (.inl a) (.inr k) ⊓
    ∃' (first a (Fin.last n) ⊓ aSucc (.inr (Fin.last n)) (.inr k.castSucc))

/-- The tone `k` is the one that the given subsegment of the vowel `a` has: the first, the second
or only, or the last. -/
def toneAt (j : Fin 3) (a : α) (k : Fin n) : (aLanguage T).BoundedFormula α n :=
  match j with
  | 0 => first a k
  | 1 => second a k ⊔ (first a k ⊓ last a k)
  | 2 => last a k

variable (T) in
/-- The transduction that gives each vowel three subsegments. -/
def splitVowels : (aLanguage T).Transduction (qLanguage T) (Option (Fin 3)) where
  dom _ := Relations.formula₁ (L := aLanguage T) (Rel.label ⟨lower, ()⟩) (.var 0)
  rel R c := match R with
    | .ofRel (.label ⟨upper, t⟩) => match c 0 with
      | none => ⊥
      | some j => ∃' (toneAt j 0 0 ⊓
          Relations.boundedFormula₁ (L := aLanguage T) (Rel.label ⟨upper, t⟩) (.var (.inr 0)))
    | .ofRel (.label ⟨lower, _⟩) => match c 0 with
      | none => ⊤
      | some _ => ⊥
    | .ofRel .succ => match c 0, c 1 with
      | none, none => aSucc (.inl 0) (.inl 1)
      | some i, some j =>
        if (j : ℕ) = i + 1 then (Term.var 0).equal (.var 1)
        else if i = 2 ∧ j = 0 then aSucc (.inl 0) (.inl 1) else ⊥
      | _, _ => ⊥
    | .ofRel .assoc => match c 0, c 1 with
      | none, some _ => (Term.var 0).equal (.var 1)
      | some _, none => (Term.var 0).equal (.var 1)
      | _, _ => ⊥
    | .corr => match c 0, c 1 with
      | none, none => (Term.var 0).equal (.var 1)
      | some i, some j => ∃' (toneAt i 0 0 ⊓ toneAt j 1 0)
      | _, _ => ⊥

end Formulas

omit [DecidableEq T] in
@[simp] theorem realize_aSucc {α : Type} {n : ℕ} {X : AR (TwoTier T Unit)} {a b : α ⊕ Fin n}
    {v : α → X.Model} {x : Fin n → X.Model} : (aSucc (T := T) a b).Realize v x ↔
      (Pos.place (Sum.elim v x a)).1 = (Pos.place (Sum.elim v x b)).1 ∧
        (Pos.place (Sum.elim v x b)).2 = (Pos.place (Sum.elim v x a)).2 + 1 :=
  BoundedFormula.realize_rel₂

omit [DecidableEq T] in
@[simp] theorem realize_aAssoc {α : Type} {n : ℕ} {X : AR (TwoTier T Unit)} {a b : α ⊕ Fin n}
    {v : α → X.Model} {x : Fin n → X.Model} : (aAssoc (T := T) a b).Realize v x ↔
      X.Link (Pos.place (Sum.elim v x a)).1 (Pos.place (Sum.elim v x b)).1
        (Pos.place (Sum.elim v x a)).2 (Pos.place (Sum.elim v x b)).2 :=
  BoundedFormula.realize_rel₂

theorem link_vowel {w : QR T} {i p : ℕ} {t : Tier} (hi : i < w.toList.length) :
    (toAR w).ofMerge.Link lower t i p ↔ t = upper ∧
      (p = chain w (3 * i) ∨ p = chain w (3 * i + 1) ∨ p = chain w (3 * i + 2)) := by
  cases t with
  | lower => exact iff_of_false (fun h ↦ h.ne rfl) (by simp)
  | upper =>
    rw [link_comm, link_toAR]
    constructor
    · rintro ⟨-, j, hj, rfl⟩
      match j, hj with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
    · rintro ⟨-, rfl | rfl | rfl⟩
      exacts [⟨hi, 0, by simp⟩, ⟨hi, 1, by simp⟩, ⟨hi, 2, by simp⟩]

theorem exists_link_vowel {w : QR T} {i : ℕ} (hi : i < w.toList.length) {P : Tier × ℕ → Prop} :
    (∃ z : (toAR w).ofMerge.Model, ((Pos.place z).1 = upper ∧ ((Pos.place z).2 = chain w (3 * i) ∨
      (Pos.place z).2 = chain w (3 * i + 1) ∨ (Pos.place z).2 = chain w (3 * i + 2))) ∧
        P (Pos.place z)) ↔
      P (upper, chain w (3 * i)) ∨ P (upper, chain w (3 * i + 1)) ∨
        P (upper, chain w (3 * i + 2)) := by
  constructor
  · rintro ⟨⟨t, p, hp⟩, ⟨rfl, h⟩, hP⟩
    change p = _ ∨ p = _ ∨ p = _ at h
    obtain rfl | rfl | rfl := h
    exacts [.inl hP, .inr (.inl hP), .inr (.inr hP)]
  · have h (p : ℕ) (h : p = chain w (3 * i) ∨ p = chain w (3 * i + 1) ∨ p = chain w (3 * i + 2)) :
        p < ((toAR w).ofMerge.word upper).length := ((link_vowel hi).2 ⟨rfl, h⟩).lt_right
    rintro (hP | hP | hP)
    exacts [⟨⟨upper, _, h _ (.inl rfl)⟩, ⟨rfl, .inl rfl⟩, hP⟩,
      ⟨⟨upper, _, h _ (.inr (.inl rfl))⟩, ⟨rfl, .inr (.inl rfl)⟩, hP⟩,
      ⟨⟨upper, _, h _ (.inr (.inr rfl))⟩, ⟨rfl, .inr (.inr rfl)⟩, hP⟩]

theorem realize_toneAt {w : QR T} (hw : ∀ s ∈ w.toList, IsCanonical s) {α : Type} {n : ℕ}
    (j : Fin 3) {a : α} {k : Fin n} {v : α → (toAR w).ofMerge.Model}
    {x : Fin n → (toAR w).ofMerge.Model} {i : ℕ} (hi : i < w.toList.length)
    (ha : Pos.place (v a) = (lower, i)) :
    (toneAt (T := T) j a k).Realize v x ↔
      Pos.place (x k) = (upper, chain w (3 * i + j)) := by
  have h₁ := chain_succ (w := w) (p := 3 * i) (by omega)
  have h₂ : chain w (3 * i + 2) = chain w (3 * i + 1) ∨
    chain w (3 * i + 2) = chain w (3 * i + 1) + 1 := chain_succ (by omega)
  have h₃ := chain_vowel hw hi
  have hpred (y : Tier × ℕ) :=
    exists_link_vowel hi (P := fun z ↦ z.1 = y.1 ∧ y.2 = z.2 + 1)
  have hsucc (y : Tier × ℕ) :=
    exists_link_vowel hi (P := fun z ↦ y.1 = z.1 ∧ z.2 = y.2 + 1)
  have hfirst {n : ℕ} (k : Fin n) (x : Fin n → (toAR w).ofMerge.Model) :
      (first (T := T) a k).Realize v x ↔ Pos.place (x k) = (upper, chain w (3 * i)) := by
    simp only [first, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, realize_aAssoc, realize_aSucc, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, ha, link_vowel hi, hpred]
    generalize Pos.place (x k) = y
    obtain ⟨_ | _, y⟩ := y <;> simp only [Prod.mk.injEq, true_and, reduceCtorEq, false_and]
    omega
  have hlast {n : ℕ} (k : Fin n) (x : Fin n → (toAR w).ofMerge.Model) :
      (last (T := T) a k).Realize v x ↔ Pos.place (x k) = (upper, chain w (3 * i + 2)) := by
    simp only [last, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, realize_aAssoc, realize_aSucc, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, ha, link_vowel hi, hsucc]
    generalize Pos.place (x k) = y
    obtain ⟨_ | _, y⟩ := y <;> simp only [Prod.mk.injEq, true_and, reduceCtorEq, false_and]
    omega
  have hsecond : (second (T := T) a k).Realize v x ↔
      Pos.place (x k) = (upper, chain w (3 * i + 1)) ∧
        chain w (3 * i) ≠ chain w (3 * i + 1) := by
    have h0 : chain w (3 * i) < ((toAR w).ofMerge.word upper).length :=
      ((link_vowel (t := upper) hi).2 ⟨rfl, .inl rfl⟩).lt_right
    simp only [second, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, realize_aAssoc, realize_aSucc, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, ha, link_vowel hi, hfirst]
    generalize Pos.place (x k) = y
    constructor
    · rintro ⟨⟨hu, h⟩, z, hz, -, h'⟩
      rw [hz] at h'
      dsimp only at h'
      exact ⟨Prod.ext hu (by dsimp only; omega), by omega⟩
    · rintro ⟨rfl, hne⟩
      exact ⟨⟨rfl, .inr (.inl rfl)⟩, ⟨upper, _, h0⟩, rfl, rfl, by
        change _ = chain w (3 * i) + 1
        dsimp only
        omega⟩
  match j with
  | 0 => exact hfirst k x
  | 1 =>
    simp only [toneAt, BoundedFormula.realize_sup, BoundedFormula.realize_inf, hfirst, hlast,
      hsecond, Fin.val_one]
    generalize Pos.place (x k) = y
    obtain ⟨_ | _, y⟩ := y <;> simp only [Prod.mk.injEq, true_and, reduceCtorEq, false_and, or_self]
    omega
  | 2 => exact hlast k x

omit [DecidableEq T] in
theorem realize_aLabel {α : Type} {n : ℕ} {X : AR (TwoTier T Unit)} {a : Σ i, TwoTier T Unit i}
    {b : α ⊕ Fin n} {v : α → X.Model} {x : Fin n → X.Model} :
    (Relations.boundedFormula₁ (L := aLanguage T) (Rel.label a) (.var b)).Realize v x ↔
      (X.word (Pos.place (Sum.elim v x b)).1)[(Pos.place (Sum.elim v x b)).2]?.map (Sigma.mk _) =
        some a := BoundedFormula.realize_rel₁.trans relMap_label

theorem exists_place_eq {w : QR T} (x : (splitVowels T).Output (toAR w).ofMerge.Model) :
    ∃ i < w.toList.length, Pos.place x.val = (lower, i) := by
  have h : (⟨x.val.1, AR.label _ x.val⟩ : Σ i, TwoTier T Unit i) = ⟨lower, ()⟩ := x.realize_dom
  have h1 : x.val.1 = lower := congrArg Sigma.fst h
  exact ⟨x.val.2, x.val.2.2.trans_eq ((congrArg (fun t ↦ ((toAR w).ofMerge.word t).length) h1).trans
    (length_word_lower_toAR w)), Prod.ext h1 rfl⟩

/-- The tier and place that a copy of a vowel has in the Q-Theory representation. -/
def expand {w : QR T} (x : (splitVowels T).Output (toAR w).ofMerge.Model) : Tier × ℕ :=
  match x.copy with
  | none => (lower, (Pos.place x.val).2)
  | some j => (upper, 3 * (Pos.place x.val).2 + j)

theorem expand_injective {w : QR T} :
    Function.Injective (expand : (splitVowels T).Output (toAR w).ofMerge.Model → _) := by
  intro x y h
  obtain ⟨i, -, hi⟩ := exists_place_eq x
  obtain ⟨i', -, hi'⟩ := exists_place_eq y
  simp only [expand, hi, hi'] at h
  rcases hx : x.copy with _ | j <;> rcases hy : y.copy with _ | j' <;>
    simp only [hx, hy, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
  · exact Transduction.Output.ext (hx.trans hy.symm)
      (Pos.place_injective (hi.trans (h ▸ hi'.symm)))
  · obtain rfl : i = i' := by omega
    obtain rfl : j = j' := by omega
    exact Transduction.Output.ext (hx.trans hy.symm) (Pos.place_injective (hi.trans hi'.symm))

theorem exists_expand_eq_iff {w : QR T} (t : Tier) (p : ℕ) :
    (∃ x : (splitVowels T).Output (toAR w).ofMerge.Model, expand x = (t, p)) ↔
      p < ((split w).word t).length := by
  have mk (c : Option (Fin 3)) (i : ℕ) (hi : i < w.toList.length) :
      ∃ x : (splitVowels T).Output (toAR w).ofMerge.Model, x.copy = c ∧
        Pos.place x.val = (lower, i) :=
    ⟨⟨(c, ⟨lower, i, by rwa [length_word_lower_toAR]⟩), Formula.realize_rel₁.2 rfl⟩, rfl, rfl⟩
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi, hxi⟩ := exists_place_eq x
    simp only [expand, hxi] at hx
    rcases hc : x.copy with _ | j <;> simp only [hc, Prod.mk.injEq] at hx <;>
      obtain ⟨rfl, rfl⟩ := hx
    · rwa [length_word_lower_split]
    · rw [word_upper_split, length_tones]
      omega
  · intro hp
    cases t with
    | lower =>
      obtain ⟨x, hc, hx⟩ := mk none p (by rwa [length_word_lower_split] at hp)
      exact ⟨x, by simp only [expand, hc, hx]⟩
    | upper =>
      rw [word_upper_split, length_tones] at hp
      obtain ⟨x, hc, hx⟩ := mk (some ⟨p % 3, Nat.mod_lt _ (by decide)⟩) (p / 3) (by omega)
      exact ⟨x, by simp only [expand, hc, hx, Nat.div_add_mod]⟩

omit [DecidableEq T] in
theorem link_split_lower {w : QR T} {i p : ℕ} {t : Tier} :
    (split w).Link lower t i p ↔ t = upper ∧ i < w.toList.length ∧ p / 3 = i := by
  cases t with
  | lower => exact iff_of_false (fun h ↦ h.ne rfl) (by simp)
  | upper => rw [link_comm, link_split]; simp

omit [DecidableEq T] in
theorem link_split_upper {w : QR T} {i p : ℕ} {t : Tier} :
    (split w).Link upper t p i ↔ t = lower ∧ i < w.toList.length ∧ p / 3 = i := by
  cases t with
  | upper => exact iff_of_false (fun h ↦ h.ne rfl) (by simp)
  | lower => rw [link_split]; simp

theorem relMap_qLabel {w : QR T} {a : Σ i, TwoTier T Unit i} {x : Fin 1 → QModel w} {y : Tier × ℕ}
    (h : Pos.place (x 0) = y) : RelMap (L := qLanguage T) (QRel.ofRel (.label a)) x ↔
      ((split w).word y.1)[y.2]?.map (Sigma.mk _) = some a :=
  by subst h; exact relMap_label (X := split w) (a := a) (x := x)

theorem relMap_qSucc {w : QR T} {x : Fin 2 → QModel w} {y z : Tier × ℕ}
    (h : Pos.place (x 0) = y) (h' : Pos.place (x 1) = z) :
    RelMap (L := qLanguage T) (QRel.ofRel .succ) x ↔ y.1 = z.1 ∧ z.2 = y.2 + 1 :=
  h ▸ h' ▸ relMap_succ (X := split w)

theorem relMap_qAssoc {w : QR T} {x : Fin 2 → QModel w} {y z : Tier × ℕ}
    (h : Pos.place (x 0) = y) (h' : Pos.place (x 1) = z) :
    RelMap (L := qLanguage T) (QRel.ofRel .assoc) x ↔ (split w).Link y.1 z.1 y.2 z.2 :=
  h ▸ h' ▸ relMap_assoc (X := split w)

theorem relMap_qCorr {w : QR T} {x : Fin 2 → QModel w} {y z : Tier × ℕ}
    (h : Pos.place (x 0) = y) (h' : Pos.place (x 1) = z) :
    RelMap (L := qLanguage T) QRel.corr x ↔
      (y.1, if y.1 = upper then chain w y.2 else y.2) =
        (z.1, if z.1 = upper then chain w z.2 else z.2) :=
  h ▸ h' ▸ Iff.rfl

/-- The formula that an element has a given label. -/
def qLabel {α : Type} {n : ℕ} (a : Σ i, TwoTier T Unit i) (b : α ⊕ Fin n) :
    (qLanguage T).BoundedFormula α n :=
  Relations.boundedFormula₁ (L := qLanguage T) (QRel.ofRel (.label a)) (.var b)

theorem realize_qLabel {α : Type} {n : ℕ} {w : QR T} {a : Σ i, TwoTier T Unit i} {b : α ⊕ Fin n}
    {v : α → QModel w} {x : Fin n → QModel w} : (qLabel a b).Realize v x ↔
      ((split w).word (Pos.place (Sum.elim v x b)).1)[(Pos.place (Sum.elim v x b)).2]?.map
        (Sigma.mk _) = some a :=
  BoundedFormula.realize_rel₁.trans (relMap_qLabel rfl)

/-- The three subsegments given to each vowel, with the vowels, are the Q-Theory representation. -/
noncomputable def splitVowelsIso {w : QR T} (hw : ∀ s ∈ w.toList, IsCanonical s) :
    (splitVowels T).Output (toAR w).ofMerge.Model ≃[qLanguage T] QModel w where
  toEquiv := Pos.equivOfPlace expand expand_injective exists_expand_eq_iff
  map_fun' f := isEmptyElim f
  map_rel' := by
    have tone (i : ℕ) (hi : i < w.toList.length) (j : Fin 3) (P : Tier × ℕ → Prop) :
        (∃ y : (toAR w).ofMerge.Model, Pos.place y = (upper, chain w (3 * i + j)) ∧
          P (Pos.place y)) ↔ P (upper, chain w (3 * i + j)) := by
      refine ⟨fun ⟨y, hy, h⟩ ↦ hy ▸ h, fun h ↦ ⟨⟨upper, _, ?_⟩, rfl, h⟩⟩
      exact (link_toAR.2 ⟨hi, j, j.2, rfl⟩).lt_left
    have eq {x : Fin 2 → (splitVowels T).Output (toAR w).ofMerge.Model} {i i' : ℕ}
        (hx : Pos.place (x 0).val = (lower, i)) (hy : Pos.place (x 1).val = (lower, i')) :
        ((Term.var 0).equal (.var 1) : (aLanguage T).Formula (Fin 2)).Realize
          (fun k ↦ (x k).val) ↔ i = i' := by
      refine Formula.realize_equal.trans (Pos.place_injective.eq_iff.symm.trans ?_)
      change Pos.place (x 0).val = Pos.place (x 1).val ↔ _
      rw [hx, hy, Prod.mk_right_inj]
    have tn {n : ℕ} {x : Fin n → (splitVowels T).Output (toAR w).ofMerge.Model} {i : ℕ}
        (hi : i < w.toList.length) (k : Fin n) (hx : Pos.place (x k).val = (lower, i))
        (j : Fin 3) (y : (toAR w).ofMerge.Model) :
        (toneAt (T := T) j k 0).Realize (fun k ↦ (x k).val) (Fin.snoc default y : Fin (0 + 1) → _) ↔
          Pos.place y = (upper, chain w (3 * i + j)) := realize_toneAt hw j hi hx
    have sn (y : (toAR w).ofMerge.Model) : (Fin.snoc default y : Fin (0 + 1) → _) 0 = y := rfl
    have bot {n : ℕ} {P : Prop} (hP : ¬ P) {v : Fin n → (toAR w).ofMerge.Model} :
        P ↔ (⊥ : (aLanguage T).Formula (Fin n)).Realize v := iff_of_false hP id
    rintro _ ((⟨_ | _, t⟩ | _ | _) | _) x
    · obtain ⟨i, hi, hx⟩ := exists_place_eq (x 0)
      rcases hc : (x 0).copy with _ | j
      · have he : expand (x 0) = (lower, i) := by simp only [expand, hc, hx]
        refine Iff.trans (relMap_qLabel (by exact he)) ?_
        rw [Transduction.relMap_output]
        simp only [splitVowels, hc]
        exact bot (by simp)
      · have he : expand (x 0) = (upper, 3 * i + j) := by simp only [expand, hc, hx]
        refine Iff.trans (relMap_qLabel (by exact he)) ?_
        rw [Transduction.relMap_output]
        simp only [splitVowels, hc, Formula.Realize, BoundedFormula.realize_ex,
          BoundedFormula.realize_inf, tn hi 0 hx, realize_aLabel, Sum.elim_inr, sn]
        refine Iff.trans ?_ (tone i hi j fun y ↦
          ((toAR w).ofMerge.word y.1)[y.2]?.map (Sigma.mk _) = some _).symm
        rw [word_upper_toAR, chain, List.getElem?_destutter_runIdx (by rw [length_tones]; omega),
          word_upper_split]
    · obtain ⟨i, hi, hx⟩ := exists_place_eq (x 0)
      rcases hc : (x 0).copy with _ | j
      · have he : expand (x 0) = (lower, i) := by simp only [expand, hc, hx]
        refine Iff.trans (relMap_qLabel (by exact he)) ?_
        rw [Transduction.relMap_output]
        simp only [splitVowels, hc]
        refine iff_of_true ?_ (Formula.realize_top.2 trivial)
        rw [List.getElem?_eq_getElem (by rwa [length_word_lower_split])]
        rfl
      · have he : expand (x 0) = (upper, 3 * i + j) := by simp only [expand, hc, hx]
        refine Iff.trans (relMap_qLabel (by exact he)) ?_
        rw [Transduction.relMap_output]
        simp only [splitVowels, hc]
        exact bot (by simp)
    all_goals
      obtain ⟨i, hi, hx⟩ := exists_place_eq (x 0)
      obtain ⟨i', hi', hy⟩ := exists_place_eq (x 1)
    · refine (relMap_qSucc (y := expand (x 0)) (z := expand (x 1)) rfl rfl).trans ?_
      rw [Transduction.relMap_output]
      rcases hc : (x 0).copy with _ | j <;> rcases hc' : (x 1).copy with _ | j' <;>
        simp only [splitVowels, expand, hc, hc', hx, hy]
      · rw [Formula.Realize, realize_aSucc]
        simp only [Sum.elim_inl, hx, hy]
      · exact bot (by simp)
      · exact bot (by simp)
      · split_ifs with h h'
        · refine Iff.trans ?_ (eq hx hy).symm
          rw [true_and]
          omega
        · obtain ⟨rfl, rfl⟩ := h'
          rw [Formula.Realize, realize_aSucc]
          simp only [Sum.elim_inl, hx, hy, Fin.val_two, Fin.val_zero, true_and]
          omega
        · refine bot fun ⟨_, h1⟩ ↦ h' ?_
          constructor <;> ext <;> simp only [Fin.val_two, Fin.val_zero] <;> omega
    · refine (relMap_qAssoc (y := expand (x 0)) (z := expand (x 1)) rfl rfl).trans ?_
      rw [Transduction.relMap_output]
      rcases hc : (x 0).copy with _ | j <;> rcases hc' : (x 1).copy with _ | j' <;>
        simp only [splitVowels, expand, hc, hc', hx, hy, link_split_lower, link_split_upper]
      · exact bot (by simp)
      · refine Iff.trans ?_ (eq hx hy).symm
        rw [true_and]
        omega
      · refine Iff.trans ?_ (eq hx hy).symm
        rw [true_and]
        omega
      · exact bot (by simp)
    · refine (relMap_qCorr (y := expand (x 0)) (z := expand (x 1)) rfl rfl).trans ?_
      rw [Transduction.relMap_output]
      rcases hc : (x 0).copy with _ | j <;> rcases hc' : (x 1).copy with _ | j' <;>
        simp only [splitVowels, expand, hc, hc', hx, hy]
      · refine Iff.trans ?_ (eq hx hy).symm
        simp
      · exact bot (by simp)
      · exact bot (by simp)
      · simp only [Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
          tn hi 0 hx, tn hi' 1 hy]
        refine Iff.trans ?_ (tone i hi j fun y ↦ y = _).symm
        simp

/-- Every first-order constraint on Q-Theory representations has an equivalent first-order
constraint on autosegmental representations, over the strings of canonical vowels. -/
theorem exists_sentence_of_isCanonical (φ : (qLanguage T).Sentence) :
    ∃ ψ : (aLanguage T).Sentence, ∀ w : QR T, (∀ s ∈ w.toList, IsCanonical s) →
      ((toAR w).ofMerge.Model ⊨ ψ ↔ QModel w ⊨ φ) :=
  ⟨(splitVowels T).onSentence φ, fun _ hw ↦ (Transduction.realize_onSentence φ).trans
    (StrongHomClass.realize_sentence (splitVowelsIso hw) φ)⟩

/-! ### Distinctions between vowels with the same contour -/

theorem toAR_eq_toAR_iff {w w' : QR T} :
    toAR w = toAR w' ↔ w.toList.map contour = w'.toList.map contour := by
  rw [toAR_eq, toAR_eq, Subtype.val_injective.eq_iff, WithMerge.ofMelodies_injective.eq_iff]
  exact FreeMonoid.toListEquiv.injective.eq_iff.symm

theorem toAR_injOn : Set.InjOn (toAR (T := T)) {w | ∀ s ∈ w.toList, IsCanonical s} := by
  intro w hw w' hw' h
  have h := toAR_eq_toAR_iff.1 h
  refine FreeMonoid.toListEquiv.injective (List.ext_getElem
    (by simpa [FreeMonoid.toListEquiv] using congrArg List.length h)
    fun i hi hi' ↦ contour_injOn (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem hi')) ?_)
  exact (List.getElem_map _).symm.trans
    ((List.getElem_of_eq h (by simpa [FreeMonoid.toListEquiv] using hi)).trans (List.getElem_map _))

theorem exists_contour_eq {c : {as : List T // OCP.IsClean as} × Unit}
    (h : c.1.1.length ∈ Set.Icc 1 3) : ∃ s, IsCanonical s ∧ contour s = c := by
  obtain ⟨⟨as, hc⟩, ⟨⟩⟩ := c
  change as.length ∈ Set.Icc 1 3 at h
  match as, h, hc with
  | [a], _, _ => exact ⟨![a, a, a], fun _ ↦ rfl, by simp [contour, List.destutter, List.destutter']⟩
  | [a, b], _, hc =>
    have hab : a ≠ b := by simpa [OCP.IsClean] using hc
    exact ⟨![a, b, b], fun _ ↦ rfl, by simp [contour, List.destutter, List.destutter', hab]⟩
  | [a, b, c], _, hc =>
    have hab : a ≠ b ∧ b ≠ c := by simpa [OCP.IsClean] using hc
    exact ⟨![a, b, c], fun h ↦ absurd h hab.1,
      by simp [contour, List.destutter, List.destutter', hab]⟩

theorem length_contour_mem_Icc (s : Fin 3 → T) : (contour s).1.1.length ∈ Set.Icc 1 3 := by
  change ((List.ofFn s).destutter (· ≠ ·)).length ∈ _
  refine ⟨List.length_pos_iff.2 fun h ↦ ?_, ?_⟩
  · exact List.ofFn_eq_nil_iff.not.2 (by decide) ((List.destutter_eq_nil _).1 h)
  · exact (List.destutter_sublist _ _).length_le.trans_eq List.length_ofFn

theorem exists_toAR_eq_iff {l : FreeMonoid ({as : List T // OCP.IsClean as} × Unit)} :
    (∃ w, toAR w = (WithMerge.ofMelodies T Unit l).1) ↔
      ∀ c ∈ l.toList, c.1.1.length ∈ Set.Icc 1 3 := by
  simp only [toAR_eq, Subtype.val_injective.eq_iff, WithMerge.ofMelodies_injective.eq_iff]
  constructor
  · rintro ⟨w, rfl⟩ c hc
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hc
    exact length_contour_mem_Icc s
  · intro h
    obtain ⟨w, hw⟩ : ∃ w : List (Fin 3 → T), w.map contour = l.toList :=
      (Set.ext_iff.1 (Set.range_list_map contour) _).2 fun c hc ↦
        (exists_contour_eq (h c hc)).imp fun _ h ↦ h.2
    exact ⟨.ofList w, FreeMonoid.toListEquiv.injective hw⟩

/-- Over all vowels, some first-order constraint on Q-Theory representations has no equivalent on
autosegmental representations. -/
theorem exists_sentence_forall_not_iff [Nontrivial T] : ∃ φ : (qLanguage T).Sentence,
    ¬ ∃ ψ : (aLanguage T).Sentence, ∀ w : QR T, (toAR w).ofMerge.Model ⊨ ψ ↔ QModel w ⊨ φ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  let φ : (qLanguage T).Sentence := ∃' ∃' (qSucc (.inr 0) (.inr 1) ⊓
    (qLabel ⟨upper, a⟩ (.inr 0) ⊓ qLabel ⟨upper, a⟩ (.inr 1)))
  have hφ (w : QR T) : QModel w ⊨ φ ↔
      ∃ i, (tones w)[i]? = some a ∧ (tones w)[i + 1]? = some a := by
    have hl {t : Tier} {i : ℕ} (h : ((split w).word t)[i]?.map (Sigma.mk t) =
        some (⟨upper, a⟩ : Σ i, TwoTier T Unit i)) : t = upper ∧ (tones w)[i]? = some a := by
      obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact ⟨rfl, by rw [← word_upper_split, hc, eq_of_heq h]⟩
    have hr : QModel w ⊨ φ ↔ ∃ x y : QModel w,
        (x.1 = y.1 ∧ (y.2 : ℕ) = x.2 + 1) ∧
        ((split w).word x.1)[(x.2 : ℕ)]?.map (Sigma.mk _) = some ⟨upper, a⟩ ∧
          ((split w).word y.1)[(y.2 : ℕ)]?.map (Sigma.mk _) = some ⟨upper, a⟩ := by
      simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_qSucc, realize_qLabel]
      rfl
    rw [hr]
    constructor
    · rintro ⟨x, y, ⟨-, h⟩, hx, hy⟩
      exact ⟨x.2, (hl hx).2, h ▸ (hl hy).2⟩
    · rintro ⟨i, hx, hy⟩
      rw [← word_upper_split] at hx hy
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨hi', -⟩ := List.getElem?_eq_some_iff.1 hy
      exact ⟨⟨upper, i, hi⟩, ⟨upper, i + 1, hi'⟩, ⟨rfl, rfl⟩, congrArg (Option.map _) hx,
        congrArg (Option.map _) hy⟩
  refine ⟨φ, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  have h : toAR (.of ![a, a, b]) = toAR (.of ![a, b, b]) :=
    toAR_eq_toAR_iff.2 (by simp [contour, List.destutter, List.destutter', hab])
  have h' := (hφ _).1 ((hψ _).1 (h ▸ (hψ _).2 ((hφ (.of ![a, a, b])).2 ⟨0, rfl, rfl⟩)))
  obtain ⟨i, h₁, h₂⟩ := h'
  match i with
  | 0 => exact hab (Option.some_injective _ h₂).symm
  | 1 => exact hab (Option.some_injective _ h₁).symm
  | 2 => cases h₂
  | i + 3 => cases h₁

/-! ### Constraints -/

/-- Adjacent subsegments of different vowels correspond. -/
def CorrAcross (w : QR T) : Prop :=
  ∀ i, i + 1 < w.toList.length → chain w (3 * i + 2) = chain w (3 * (i + 1))

/-- Adjacent subsegments of one vowel correspond. -/
def CorrWithin (w : QR T) : Prop := ∀ i < w.toList.length,
  chain w (3 * i) = chain w (3 * i + 1) ∧ chain w (3 * i + 1) = chain w (3 * i + 2)

/-- Adjacent vowels share an autosegment. -/
def Share (X : AR (TwoTier T Unit)) : Prop := ∀ i, i + 1 < (X.word lower).length →
  ∃ p, X.Link upper lower p i ∧ X.Link upper lower p (i + 1)

/-- No vowel is linked to two autosegments. -/
def NoContour (X : AR (TwoTier T Unit)) : Prop :=
  ∀ i p q, X.Link upper lower p i → X.Link upper lower q i → p = q

/-- Correspondence across vowels is the sharing of an autosegment. -/
theorem share_toAR_iff {w : QR T} : Share (toAR w).ofMerge ↔ CorrAcross w := by
  rw [Share, length_word_lower_toAR]
  refine forall₂_congr fun i hi ↦ ?_
  simp only [link_toAR]
  constructor
  · rintro ⟨p, ⟨-, j, hj, rfl⟩, -, j', hj', h⟩
    refine (chain_monotone w (by omega)).antisymm ?_
    calc chain w (3 * (i + 1)) ≤ chain w (3 * (i + 1) + j') := chain_monotone w (by omega)
      _ = chain w (3 * i + j) := h
      _ ≤ _ := chain_monotone w (by omega)
  · intro h
    exact ⟨_, ⟨by omega, 2, by omega, rfl⟩, hi, 0, by omega, h.symm⟩

/-- Correspondence within vowels is the absence of contours. -/
theorem noContour_toAR_iff {w : QR T} : NoContour (toAR w).ofMerge ↔ CorrWithin w := by
  simp only [NoContour, link_toAR]
  constructor
  · intro h i hi
    exact ⟨h i _ _ ⟨hi, 0, by omega, rfl⟩ ⟨hi, 1, by omega, rfl⟩,
      h i _ _ ⟨hi, 1, by omega, rfl⟩ ⟨hi, 2, by omega, rfl⟩⟩
  · rintro h i _ _ ⟨hi, j, hj, rfl⟩ ⟨-, j', hj', rfl⟩
    obtain ⟨h₁, h₂⟩ := h i hi
    have key (j : ℕ) (hj : j < 3) : chain w (3 * i + j) = chain w (3 * i) := by
      match j, hj with
      | 0, _ => rfl
      | 1, _ => exact h₁.symm
      | 2, _ => exact (h₁.trans h₂).symm
    rw [key j hj, key j' hj']

-- Section 4.1
theorem contour_eq_contour_iff {s t : Fin 3 → T} (hs : IsCanonical s) (ht : IsCanonical t) :
    contour s = contour t ↔ s = t :=
  contour_injOn.eq_iff hs ht

/-! ### Basaá and Changzhi -/

/-- The candidate (20a), with a high and a falling vowel. -/
def spread : QR TRN := .ofList [![.H, .H, .H], ![.H, .L, .L] ]

/-- The candidate (20b), with a high and a low vowel. -/
def faithful : QR TRN := .ofList [![.H, .H, .H], ![.L, .L, .L] ]

-- (18a)
theorem toAR_spread : toAR spread =
    .toMerge (ofLines [TRN.H, TRN.L] [(), ()] {(0, 0), (0, 1), (1, 1)}) := by
  decide

theorem toAR_faithful : toAR faithful =
    .toMerge (ofLines [TRN.H, TRN.L] [(), ()] {(0, 0), (1, 1)}) := by
  decide

-- (18b)
theorem toAR_plateau : toAR (.ofList [![TRN.H, .H, .H], ![.H, .H, .H], ![.H, .H, .H] ]) =
    .toMerge (ofLines [TRN.H] [(), (), ()] {(0, 0), (0, 1), (0, 2)}) := by
  decide

instance (w : QR T) : Decidable (CorrAcross w) :=
  decidable_of_iff (∀ i < w.toList.length, i + 1 < w.toList.length →
    chain w (3 * i + 2) = chain w (3 * (i + 1))) ⟨fun h i hi ↦ h i (by omega) hi, fun h i _ ↦ h i⟩

instance (w : QR T) : Decidable (CorrWithin w) := inferInstanceAs (Decidable (∀ i < _, _))

-- (20), (21)
theorem spread_violations : Share (toAR spread).ofMerge ∧ ¬ NoContour (toAR spread).ofMerge := by
  rw [share_toAR_iff, noContour_toAR_iff]
  decide

theorem faithful_violations :
    ¬ Share (toAR faithful).ofMerge ∧ NoContour (toAR faithful).ofMerge := by
  rw [share_toAR_iff, noContour_toAR_iff]
  decide

-- Figures 3 and 4
theorem contour_changzhi : contour ![TRN.H, .L, .L] ≠ contour ![TRN.H, .L, .H] := by decide

end JardineDanisIacoponi2021
