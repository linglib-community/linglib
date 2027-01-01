/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.GroupTheory.FreeGroup.FreeMonoid
public import Linglib.Phonology.Autosegmental.TwoTier
public import Linglib.Phonology.Tone.Basic

/-!
# Kornai (1995): Formal Phonology

Kornai asks for a coding function that writes an autosegmental representation on two tiers, a
*bistring*, as a string. A code is *invertible* if distinct bistrings receive distinct strings, and
*compositional* if the string of a concatenation is the concatenation of the strings. Wiebe showed
that no code of all well-formed bistrings is both. Two isolated symbols on separate tiers commute,
so their codes do, and in a free monoid commutation passes through a nonempty string to the codes
of two symbols of one tier, which do not commute.

The *scanning code* reads the two tiers as the tapes of a coder that starts at their first
positions. At each pair of positions it records `1` if they are associated and `0` if not, and it
records `t` or `b` when it advances one tape alone. Karttunen's *triple code* adds the labels of
the two tiers. On well-formed bistrings with no empty tier the scanning code determines the
lines. Both codes are compositional if the last positions of the left factor are associated, and
an association at the start of the right factor is not enough. So the triple code is an injective
multiplicative map on the well-formed bistrings that end in an association.

## Implementation notes

* A coding function on all well-formed bistrings is required to be multiplicative only on them, and
  nothing is required of the code of the empty bistring.
* The coder is defined on a relation between two initial segments of `ℕ`, so that the code of a
  factor of a product is the code of the product's relation inside the factor's positions. Kornai's
  coder starts at the first positions of both tapes, so the code says nothing about a bistring with
  an empty tier. Lines can continue from both scanned positions only when two lines cross, a case
  Kornai's coder leaves open; the definition then advances the lower tape.
* The triple code is defined from the scanning code, as Kornai obtains it, by a transducer that
  reads the scanning code and the two words.

## TODO

Kornai also argues that no code is at once fully invertible, compositional, and iconic, from the
asymptotic number of well-formed bistrings with a given number of nodes on each tier. That count
is not formalized, nor is the characterization of the strings that are codes.

## References

* [kornai-1995]
* [wiebe-1992]
-/

@[expose] public section

open Autosegmental Tier

namespace Kornai1995

/-! ### Compositional and invertible codes -/

section

variable {τ : Tier → Type*}

/-- No coding function that is compositional on the well-formed bistrings is invertible on them,
given two symbols of the upper alphabet and one of the lower. -/
theorem not_injOn_of_map_mul {α : Type*} [Nontrivial (τ upper)] [Nonempty (τ lower)]
    (f : AR τ → FreeMonoid α)
    (hf : ∀ X Y : AR τ, X.NoCrossing → Y.NoCrossing → f (X * Y) = f X * f Y) :
    ¬ Set.InjOn f {X | X.NoCrossing} := fun h ↦
  let g : (∀ i, FreeMonoid (τ i)) →ₙ* FreeMonoid α :=
    { toFun w := f (AR.ofWordsHom w)
      map_mul' v w := by rw [map_mul]; exact hf _ _ (by simp) (by simp) }
  FreeMonoid.not_injective_pi g (i := upper) (j := lower) nofun fun _ _ hvw ↦
    AR.ofWordsHom_injective (h (by simp) (by simp) hvw)

end

/-! ### The scanning code -/

section

/-- The letters of the scanning code: `zero` and `one` record whether the scanned positions are
associated, `top` and `bottom` that the coder advanced the upper or the lower tape alone. -/
inductive ScanSymbol
  | zero
  | one
  | top
  | bottom
  deriving DecidableEq

/-- The scanning code of the relation `L` between the positions below `m` and the positions below
`n`, read from positions `x` and `y`: whether `L x y` holds, then the code from the next pair of
positions. Once one position is at its end the other advances; otherwise the lower position
advances if a line leaves `x` further on, the upper position if a line leaves `y` further on,
and both if neither. -/
def scanFrom (m n : ℕ) (L : ℕ → ℕ → Prop) [DecidableRel L] (x y : ℕ) : List ScanSymbol :=
  (if L x y then .one else .zero) ::
    if hx : x + 1 < m then
      if hy : y + 1 < n then
        if ∃ q < n, y < q ∧ L x q then .bottom :: scanFrom m n L x (y + 1)
        else if ∃ p < m, x < p ∧ L p y then .top :: scanFrom m n L (x + 1) y
        else scanFrom m n L (x + 1) (y + 1)
      else .top :: scanFrom m n L (x + 1) y
    else if hy : y + 1 < n then .bottom :: scanFrom m n L x (y + 1)
    else []
termination_by (m - x) + (n - y)

variable {m n : ℕ} {L L' : ℕ → ℕ → Prop} [DecidableRel L] [DecidableRel L']

theorem head?_scanFrom (x y : ℕ) :
    (scanFrom m n L x y).head? = some (if L x y then .one else .zero) := by
  rw [scanFrom]; rfl

theorem scanFrom_ne_nil (x y : ℕ) : scanFrom m n L x y ≠ [] := fun h ↦ by
  simpa [h] using head?_scanFrom (m := m) (n := n) (L := L) x y

theorem cons_ne_scanFrom {s : ScanSymbol} (hs : s = .top ∨ s = .bottom) (c : List ScanSymbol)
    (x y : ℕ) : s :: c ≠ scanFrom m n L x y := fun h ↦ by
  have := congrArg List.head? h
  rw [head?_scanFrom] at this
  rcases hs with rfl | rfl <;> split_ifs at this <;> simp at this

theorem scanFrom_add (a b : ℕ) (h : ∀ p < m, ∀ q < n, (L (a + p) (b + q) ↔ L' p q)) {x y : ℕ}
    (hx : x < m) (hy : y < n) :
    scanFrom (a + m) (b + n) L (a + x) (b + y) = scanFrom m n L' x y := by
  induction hk : (m - x) + (n - y) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
  conv_lhs => rw [scanFrom]
  conv_rhs => rw [scanFrom]
  simp only [h x hx y hy]
  congr 1
  have eb : b + y + 1 = b + (y + 1) := by omega
  have ea : a + x + 1 = a + (x + 1) := by omega
  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < n
  · have ihb := ih ((m - x) + (n - (y + 1))) (by omega) hx hy1 rfl
    have iht := ih ((m - (x + 1)) + (n - y)) (by omega) hx1 hy rfl
    have ihd := ih ((m - (x + 1)) + (n - (y + 1))) (by omega) hx1 hy1 rfl
    rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left hx1, dite_eq_left hy1]
    have e1 : (∃ q < b + n, b + y < q ∧ L (a + x) q) ↔ ∃ q < n, y < q ∧ L' x q := by
      constructor
      · rintro ⟨q, hq, hyq, hl⟩
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ q by omega)
        exact ⟨q, by omega, by omega, (h x hx q (by omega)).1 hl⟩
      · rintro ⟨q, hq, hyq, hl⟩
        exact ⟨b + q, by omega, by omega, (h x hx q hq).2 hl⟩
    have e2 : (∃ p < a + m, a + x < p ∧ L p (b + y)) ↔ ∃ p < m, x < p ∧ L' p y := by
      constructor
      · rintro ⟨p, hp, hxp, hl⟩
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ p by omega)
        exact ⟨p, by omega, by omega, (h p (by omega) y hy).1 hl⟩
      · rintro ⟨p, hp, hxp, hl⟩
        exact ⟨a + p, by omega, by omega, (h p hp y hy).2 hl⟩
    simp only [e1, e2]
    split_ifs
    · rw [eb, ihb]
    · rw [ea, iht]
    · rw [ea, eb, ihd]
  · rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left hx1, dite_eq_right hy1,
      ea, ih ((m - (x + 1)) + (n - y)) (by omega) hx1 hy rfl]
  · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right hx1, dite_eq_left hy1,
      eb, ih ((m - x) + (n - (y + 1))) (by omega) hx hy1 rfl]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hx1, dite_eq_right hy1]

theorem scanFrom_congr (h : ∀ p < m, ∀ q < n, (L p q ↔ L' p q)) {x y : ℕ} (hx : x < m)
    (hy : y < n) : scanFrom m n L x y = scanFrom m n L' x y := by
  simpa using scanFrom_add 0 0 (by simpa using h) hx hy

theorem scanFrom_append {M N : ℕ} (hM : m + 1 < M) (hN : n + 1 < N) (hL : L m n)
    (hsep : ∀ p q, L p q → (p ≤ m ↔ q ≤ n)) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ n) :
    scanFrom M N L x y = scanFrom (m + 1) (n + 1) L x y ++ scanFrom M N L (m + 1) (n + 1) := by
  induction hk : (m - x) + (n - y) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
  conv_lhs => rw [scanFrom]
  conv_rhs => arg 1; rw [scanFrom]
  rw [dite_eq_left (show x + 1 < M by omega), dite_eq_left (show y + 1 < N by omega)]
  by_cases hxm : x + 1 < m + 1 <;> by_cases hyn : y + 1 < n + 1
  · have ihb := ih ((m - x) + (n - (y + 1))) (by omega) hx (show y + 1 ≤ n by omega) rfl
    have iht := ih ((m - (x + 1)) + (n - y)) (by omega) (show x + 1 ≤ m by omega) hy rfl
    have ihd := ih ((m - (x + 1)) + (n - (y + 1))) (by omega) (show x + 1 ≤ m by omega)
      (show y + 1 ≤ n by omega) rfl
    have e1 : (∃ q < N, y < q ∧ L x q) ↔ ∃ q < n + 1, y < q ∧ L x q :=
      ⟨fun ⟨q, _, hyq, hl⟩ ↦ ⟨q, by have := (hsep x q hl).1 (by omega); omega, hyq, hl⟩,
        fun ⟨q, _, hyq, hl⟩ ↦ ⟨q, by omega, hyq, hl⟩⟩
    have e2 : (∃ p < M, x < p ∧ L p y) ↔ ∃ p < m + 1, x < p ∧ L p y :=
      ⟨fun ⟨p, _, hxp, hl⟩ ↦ ⟨p, by have := (hsep p y hl).2 (by omega); omega, hxp, hl⟩,
        fun ⟨p, _, hxp, hl⟩ ↦ ⟨p, by omega, hxp, hl⟩⟩
    rw [dite_eq_left hxm, dite_eq_left hyn]
    simp only [e1, e2]
    split_ifs <;> simp only [List.cons_append, List.cons.injEq, true_and] <;> assumption
  · obtain rfl : y = n := by omega
    have hxm' : x < m := by omega
    have iht := ih ((m - (x + 1)) + (y - y)) (by omega) (show x + 1 ≤ m by omega) le_rfl rfl
    have e1 : ¬ ∃ q < N, y < q ∧ L x q := fun ⟨q, _, hyq, hl⟩ ↦
      absurd ((hsep x q hl).1 (by omega)) (by omega)
    rw [dite_eq_left hxm, dite_eq_right hyn, ite_eq_right e1,
      ite_eq_left (show ∃ p < M, x < p ∧ L p y from ⟨m, Nat.lt_of_succ_lt hM, hxm', hL⟩)]
    simpa only [List.cons_append, List.cons.injEq, true_and]
  · obtain rfl : x = m := by omega
    have hyn' : y < n := by omega
    have ihb := ih ((x - x) + (n - (y + 1))) (by omega) le_rfl (show y + 1 ≤ n by omega) rfl
    rw [dite_eq_right hxm, dite_eq_left hyn,
      ite_eq_left (show ∃ q < N, y < q ∧ L x q from ⟨n, Nat.lt_of_succ_lt hN, hyn', hL⟩)]
    simpa only [List.cons_append, List.cons.injEq, true_and]
  · obtain rfl : x = m := by omega
    obtain rfl : y = n := by omega
    have e1 : ¬ ∃ q < N, y < q ∧ L x q := fun ⟨q, _, hyq, hl⟩ ↦
      absurd ((hsep x q hl).1 le_rfl) (by omega)
    have e2 : ¬ ∃ p < M, x < p ∧ L p y := fun ⟨p, _, hxp, hl⟩ ↦
      absurd ((hsep p y hl).2 le_rfl) (by omega)
    rw [dite_eq_right hxm, dite_eq_right hyn, ite_eq_right e1, ite_eq_right e2]
    rfl

private theorem scanFrom_eq_cons (hL : ∀ ⦃p q p' q'⦄, L p q → L p' q' → p < p' → q ≤ q')
    (hb : ∀ p q, L p q → p < m ∧ q < n) {x y : ℕ} (hx : x < m) (hy : y < n) :
    ∃ t, scanFrom m n L x y = (if L x y then .one else .zero) :: t ∧
      (t = [] ∧ m = x + 1 ∧ n = y + 1 ∨
        y + 1 < n ∧ (∀ p, x < p → ¬ L p y) ∧ t = .bottom :: scanFrom m n L x (y + 1) ∨
        x + 1 < m ∧ (∀ q, y < q → ¬ L x q) ∧ t = .top :: scanFrom m n L (x + 1) y ∨
        x + 1 < m ∧ y + 1 < n ∧ (∀ p, x < p → ¬ L p y) ∧ (∀ q, y < q → ¬ L x q) ∧
          t = scanFrom m n L (x + 1) (y + 1)) := by
  rw [scanFrom]
  refine ⟨_, rfl, ?_⟩
  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < n
  · rw [dite_eq_left hx1, dite_eq_left hy1]
    split_ifs with h1 h2
    · obtain ⟨q, -, hyq, hq⟩ := h1
      exact .inr <| .inl ⟨hy1, fun p hxp hp ↦ absurd (hL hq hp hxp) (by omega), rfl⟩
    · exact .inr <| .inr <| .inl ⟨hx1, fun q hyq hq ↦ h1 ⟨q, (hb x q hq).2, hyq, hq⟩, rfl⟩
    · exact .inr <| .inr <| .inr ⟨hx1, hy1, fun p hxp hp ↦ h2 ⟨p, (hb p y hp).1, hxp, hp⟩,
        fun q hyq hq ↦ h1 ⟨q, (hb x q hq).2, hyq, hq⟩, rfl⟩
  · rw [dite_eq_left hx1, dite_eq_right hy1]
    exact .inr <| .inr <| .inl ⟨hx1, fun q hyq hq ↦ absurd (hb x q hq).2 (by omega), rfl⟩
  · rw [dite_eq_right hx1, dite_eq_left hy1]
    exact .inr <| .inl ⟨hy1, fun p hxp hp ↦ absurd (hb p y hp).1 (by omega), rfl⟩
  · rw [dite_eq_right hx1, dite_eq_right hy1]
    exact .inl ⟨rfl, by omega, by omega⟩

private theorem ite_scanSymbol_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then ScanSymbol.one else .zero) = if Q then .one else .zero) : P ↔ Q := by
  split_ifs at h <;> simp_all

theorem scanFrom_inj {m' n' : ℕ} (hL : ∀ ⦃p q p' q'⦄, L p q → L p' q' → p < p' → q ≤ q')
    (hL' : ∀ ⦃p q p' q'⦄, L' p q → L' p' q' → p < p' → q ≤ q')
    (hb : ∀ p q, L p q → p < m ∧ q < n) (hb' : ∀ p q, L' p q → p < m' ∧ q < n') {x y : ℕ}
    (hx : x < m) (hy : y < n) (hx' : x < m') (hy' : y < n')
    (h : scanFrom m n L x y = scanFrom m' n' L' x y) :
    m = m' ∧ n = n' ∧ ∀ p q, x ≤ p → y ≤ q → (L p q ↔ L' p q) := by
  induction hk : (m - x) + (n - y) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
  obtain ⟨t, ht, hc⟩ := scanFrom_eq_cons hL hb hx hy
  obtain ⟨t', ht', hc'⟩ := scanFrom_eq_cons hL' hb' hx' hy'
  rw [ht, ht', List.cons.injEq] at h
  obtain ⟨hbit, rfl⟩ := h
  have hxy := ite_scanSymbol_iff hbit
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨hy1, hp, rfl⟩ | ⟨hx1, hq, rfl⟩ | ⟨hx1, hy1, hp, hq, rfl⟩ <;>
  rcases hc' with ⟨he, rfl, rfl⟩ | ⟨hy1', hp', he⟩ | ⟨hx1', hq', he⟩ |
    ⟨hx1', hy1', hp', hq', he⟩
  · refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hxp.eq_or_lt with rfl | hxp
    · rcases hyq.eq_or_lt with rfl | hyq
      · exact hxy
      · exact iff_of_false (fun h ↦ absurd (hb _ _ h).2 (by omega))
          fun h ↦ absurd (hb' _ _ h).2 (by omega)
    · exact iff_of_false (fun h ↦ absurd (hb _ _ h).1 (by omega))
        fun h ↦ absurd (hb' _ _ h).1 (by omega)
  · simp at he
  · simp at he
  · exact (scanFrom_ne_nil _ _ he.symm).elim
  · simp at he
  · obtain ⟨rfl, rfl, hag⟩ := ih _ (by omega) hx hy1 hx' hy1' (List.cons.inj he).2 rfl
    refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hyq.eq_or_lt with rfl | hyq
    · rcases hxp.eq_or_lt with rfl | hxp
      exacts [hxy, iff_of_false (hp p hxp) (hp' p hxp)]
    · exact hag p q hxp hyq
  · simp at he
  · exact (cons_ne_scanFrom (.inr rfl) _ _ _ he).elim
  · simp at he
  · simp at he
  · obtain ⟨rfl, rfl, hag⟩ := ih _ (by omega) hx1 hy hx1' hy' (List.cons.inj he).2 rfl
    refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hxp.eq_or_lt with rfl | hxp
    · rcases hyq.eq_or_lt with rfl | hyq
      exacts [hxy, iff_of_false (hq q hyq) (hq' q hyq)]
    · exact hag p q hxp hyq
  · exact (cons_ne_scanFrom (.inl rfl) _ _ _ he).elim
  · exact (scanFrom_ne_nil _ _ he).elim
  · exact (cons_ne_scanFrom (.inr rfl) _ _ _ he.symm).elim
  · exact (cons_ne_scanFrom (.inl rfl) _ _ _ he.symm).elim
  · obtain ⟨rfl, rfl, hag⟩ := ih _ (by omega) hx1 hy1 hx1' hy1' he rfl
    refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hxp.eq_or_lt with rfl | hxp
    · rcases hyq.eq_or_lt with rfl | hyq
      exacts [hxy, iff_of_false (hq q hyq) (hq' q hyq)]
    · rcases hyq.eq_or_lt with rfl | hyq
      exacts [iff_of_false (hp p hxp) (hp' p hxp), hag p q hxp hyq]

theorem scanFrom_eq_cons_tail (x y : ℕ) :
    scanFrom m n L x y = (if L x y then .one else .zero) :: (scanFrom m n L x y).tail :=
  (List.cons_head?_tail (head?_scanFrom x y)).symm

theorem tail_scanFrom (x y : ℕ) :
    (scanFrom m n L x y).tail =
      if x + 1 < m then
        if y + 1 < n then
          if ∃ q < n, y < q ∧ L x q then .bottom :: scanFrom m n L x (y + 1)
          else if ∃ p < m, x < p ∧ L p y then .top :: scanFrom m n L (x + 1) y
          else scanFrom m n L (x + 1) (y + 1)
        else .top :: scanFrom m n L (x + 1) y
      else if y + 1 < n then .bottom :: scanFrom m n L x (y + 1)
      else [] := by
  rw [scanFrom, List.tail_cons]
  simp only [dite_eq_ite]

/-! ### The triple code -/

/-- A letter of the triple code: the label of the upper tape if the coder advanced it to reach the
scanned pair, whether the pair is associated, and the label of the lower tape if the coder advanced
it. -/
structure ScanTriple (α β : Type*) where
  /-- The label of the upper tape, or a blank. -/
  top : Option α
  /-- Whether the scanned positions are associated. -/
  linked : Bool
  /-- The label of the lower tape, or a blank. -/
  bottom : Option β
  deriving DecidableEq

namespace ScanTriple

variable {α β : Type*}

/-- The triples of a scanning code labelled from the words `u` and `v`: each `0` or `1` takes the
next label of each tape the coder advanced to reach it, and a blank for the other tape when the
preceding letter is `t` or `b`. -/
def ofScan : List ScanSymbol → List α → List β → List (ScanTriple α β)
  | .top :: s :: c, a :: u, v => ⟨some a, s = .one, none⟩ :: ofScan c u v
  | .bottom :: s :: c, u, b :: v => ⟨none, s = .one, some b⟩ :: ofScan c u v
  | .one :: c, a :: u, b :: v => ⟨some a, true, some b⟩ :: ofScan c u v
  | .zero :: c, a :: u, b :: v => ⟨some a, false, some b⟩ :: ofScan c u v
  | _, _, _ => []

/-- The part of the scanning code a triple encodes is its bit, preceded by `t` or `b` when one of
its labels is blank. -/
def toScan (t : ScanTriple α β) : List ScanSymbol :=
  match t.top, t.bottom with
  | some _, none => [.top, if t.linked then .one else .zero]
  | none, some _ => [.bottom, if t.linked then .one else .zero]
  | _, _ => [if t.linked then .one else .zero]

theorem ofScan_append {c c' : List ScanSymbol} {u u' : List α} {v v' : List β}
    (hc : (ofScan c u v).flatMap toScan = c) (hu : (ofScan c u v).filterMap top = u)
    (hv : (ofScan c u v).filterMap bottom = v) :
    ofScan (c ++ c') (u ++ u') (v ++ v') = ofScan c u v ++ ofScan c' u' v' := by
  fun_induction ofScan c u v
  case case5 => subst hc hu hv; simp
  all_goals
    rename_i ih
    simp only [ofScan, List.flatMap_cons, List.filterMap_cons, toScan, List.cons_append,
      List.nil_append, List.cons.injEq, true_and] at hc hu hv ⊢
    exact ih hc.2 hu hv

theorem ofScan_bit (P : Prop) [Decidable P] (c : List ScanSymbol) (a : α) (u : List α) (b : β)
    (v : List β) :
    ofScan ((if P then .one else .zero) :: c) (a :: u) (b :: v) =
      ⟨some a, decide P, some b⟩ :: ofScan c u v := by
  split_ifs <;> simp [ofScan, *]

end ScanTriple

open ScanTriple

theorem ofScan_tail_scanFrom {α β : Type*} {u : List α} {v : List β} {x y : ℕ}
    (hu : x + u.length + 1 = m) (hv : y + v.length + 1 = n) :
    (ofScan (scanFrom m n L x y).tail u v).flatMap toScan = (scanFrom m n L x y).tail ∧
      (ofScan (scanFrom m n L x y).tail u v).filterMap top = u ∧
      (ofScan (scanFrom m n L x y).tail u v).filterMap bottom = v := by
  induction hk : u.length + v.length using Nat.strong_induction_on generalizing x y u v with
  | _ k ih =>
  have down (hy : y + 1 < n) :
      (ofScan (.bottom :: scanFrom m n L x (y + 1)) u v).flatMap toScan =
          .bottom :: scanFrom m n L x (y + 1) ∧
        (ofScan (.bottom :: scanFrom m n L x (y + 1)) u v).filterMap top = u ∧
        (ofScan (.bottom :: scanFrom m n L x (y + 1)) u v).filterMap bottom = v := by
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by rintro rfl; simp at hv; omega)
    simp only [List.length_cons] at hv hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (u.length + v.length) (by omega) (x := x) (y := y + 1) hu
      (by omega) rfl
    rw [scanFrom_eq_cons_tail x (y + 1)]
    simp only [ofScan, List.flatMap_cons, List.filterMap_cons, toScan, h₁, h₂, h₃]
    split_ifs <;> simp_all
  have up (hx : x + 1 < m) :
      (ofScan (.top :: scanFrom m n L (x + 1) y) u v).flatMap toScan =
          .top :: scanFrom m n L (x + 1) y ∧
        (ofScan (.top :: scanFrom m n L (x + 1) y) u v).filterMap top = u ∧
        (ofScan (.top :: scanFrom m n L (x + 1) y) u v).filterMap bottom = v := by
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by rintro rfl; simp at hu; omega)
    simp only [List.length_cons] at hu hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (u.length + v.length) (by omega) (x := x + 1) (y := y) (by omega)
      hv rfl
    rw [scanFrom_eq_cons_tail (x + 1) y]
    simp only [ofScan, List.flatMap_cons, List.filterMap_cons, toScan, h₁, h₂, h₃]
    split_ifs <;> simp_all
  have both (hx : x + 1 < m) (hy : y + 1 < n) :
      (ofScan (scanFrom m n L (x + 1) (y + 1)) u v).flatMap toScan =
          scanFrom m n L (x + 1) (y + 1) ∧
        (ofScan (scanFrom m n L (x + 1) (y + 1)) u v).filterMap top = u ∧
        (ofScan (scanFrom m n L (x + 1) (y + 1)) u v).filterMap bottom = v := by
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by rintro rfl; simp at hu; omega)
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by rintro rfl; simp at hv; omega)
    simp only [List.length_cons] at hu hv hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (u.length + v.length) (by omega) (x := x + 1) (y := y + 1)
      (by omega) (by omega) rfl
    rw [scanFrom_eq_cons_tail (x + 1) (y + 1), ofScan_bit]
    simp only [List.flatMap_cons, List.filterMap_cons, toScan, h₁, h₂, h₃]
    split_ifs <;> simp_all
  rw [tail_scanFrom]
  split_ifs with h₁ h₂ h₃ h₄ h₂
  · exact down h₂
  · exact up h₁
  · exact both h₁ h₂
  · exact up h₁
  · exact down h₂
  · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ofScan]

end

/-! ### The codes of bistrings -/

open ScanTriple

section

variable {τ : Tier → Type*}

/-- The scanning code of a bistring is that of its lines, read from the first positions of both
tiers. -/
def scanningCode (X : AR τ) : List ScanSymbol :=
  scanFrom (X.word upper).length (X.word lower).length (X.Link upper lower) 0 0

variable {X Y : AR τ}

/-- Two well-formed bistrings with no empty tier have the same scanning code exactly when they have
words of the same lengths and the same lines. -/
theorem scanningCode_eq_iff (hX : X.NoCrossing) (hY : Y.NoCrossing) (hXi : X.word upper ≠ [])
    (hXj : X.word lower ≠ []) (hYi : Y.word upper ≠ []) (hYj : Y.word lower ≠ []) :
    scanningCode X = scanningCode Y ↔
      (X.word upper).length = (Y.word upper).length ∧
        (X.word lower).length = (Y.word lower).length ∧
        ∀ p q, X.Link upper lower p q ↔ Y.Link upper lower p q := by
  have hXi' := List.length_pos_iff.2 hXi
  have hXj' := List.length_pos_iff.2 hXj
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := scanFrom_inj (AR.isChain_lines_iff.1 (hX upper lower))
      (AR.isChain_lines_iff.1 (hY upper lower)) (fun _ _ h ↦ ⟨h.lt_left, h.lt_right⟩)
      (fun _ _ h ↦ ⟨h.lt_left, h.lt_right⟩) hXi' hXj' (List.length_pos_iff.2 hYi)
      (List.length_pos_iff.2 hYj) h
    exact ⟨h₁, h₂, fun p q ↦ h₃ p q (Nat.zero_le _) (Nat.zero_le _)⟩
  · unfold scanningCode
    rw [← h₁, ← h₂]
    exact scanFrom_congr (fun p _ q _ ↦ h₃ p q) hXi' hXj'

/-- The scanning code of a concatenation whose left factor associates its last positions is the
concatenation of the codes. -/
theorem scanningCode_mul (hYi : Y.word upper ≠ []) (hYj : Y.word lower ≠ [])
    (h : X.Link upper lower ((X.word upper).length - 1) ((X.word lower).length - 1)) :
    scanningCode (X * Y) = scanningCode X ++ scanningCode Y := by
  have hi := h.lt_left
  have hj := h.lt_right
  have hYi' := List.length_pos_iff.2 hYi
  have hYj' := List.length_pos_iff.2 hYj
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hi)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hj)
  have hsep : ∀ p q, (X * Y).Link upper lower p q → (p ≤ m ↔ q ≤ n) := fun p q hpq ↦ by
    rcases (AR.link_mul upper lower p q).1 hpq with h | ⟨hp, hq, -⟩
    · have := h.lt_left; have := h.lt_right; omega
    · omega
  have hL : (X * Y).Link upper lower m n :=
    (AR.link_mul upper lower m n).2 (.inl (by simpa [hm, hn] using h))
  unfold scanningCode
  rw [scanFrom_append (m := m) (n := n) (by simp; omega) (by simp; omega) hL hsep (Nat.zero_le _)
    (Nat.zero_le _), ← hm, ← hn]
  congr 1
  · refine scanFrom_congr (fun p hp q hq ↦ ?_) (by omega) (by omega)
    rw [AR.link_mul]
    exact or_iff_left fun ⟨h, _⟩ ↦ by omega
  · have := scanFrom_add (L := (X * Y).Link upper lower) (L' := Y.Link upper lower)
      (X.word upper).length (X.word lower).length (fun p _ q _ ↦ by
        rw [AR.link_mul]
        have : ¬ X.Link upper lower ((X.word upper).length + p) ((X.word lower).length + q) :=
          fun h ↦ by have := h.lt_left; omega
        simp [this]) (x := 0) (y := 0) hYi' hYj'
    simpa using this

/-- The triple code of a bistring is its scanning code labelled from the two words. -/
def tripleCode (X : AR τ) : List (ScanTriple (τ upper) (τ lower)) :=
  ofScan (scanningCode X) (X.word upper) (X.word lower)

theorem tripleCode_decode (hi : X.word upper ≠ []) (hj : X.word lower ≠ []) :
    (tripleCode X).flatMap toScan = scanningCode X ∧
      (tripleCode X).filterMap top = X.word upper ∧
      (tripleCode X).filterMap bottom = X.word lower := by
  obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil hi
  obtain ⟨b, v, hv⟩ := List.exists_cons_of_ne_nil hj
  have hu' : 0 + u.length + 1 = (X.word upper).length := by simp [hu]
  have hv' : 0 + v.length + 1 = (X.word lower).length := by simp [hv]
  obtain ⟨h₁, h₂, h₃⟩ := ofScan_tail_scanFrom (L := X.Link upper lower) hu' hv'
  unfold tripleCode scanningCode
  rw [scanFrom_eq_cons_tail, hu, hv, ofScan_bit]
  simp only [List.flatMap_cons, List.filterMap_cons, toScan, ← hu, ← hv, h₁, h₂, h₃]
  split_ifs <;> simp_all

theorem tripleCode_mul (hYi : Y.word upper ≠ []) (hYj : Y.word lower ≠ [])
    (h : X.Link upper lower ((X.word upper).length - 1) ((X.word lower).length - 1)) :
    tripleCode (X * Y) = tripleCode X ++ tripleCode Y := by
  have hi : X.word upper ≠ [] := List.length_pos_iff.1 (by have := h.lt_left; omega)
  have hj : X.word lower ≠ [] := List.length_pos_iff.1 (by have := h.lt_right; omega)
  obtain ⟨h₁, h₂, h₃⟩ := tripleCode_decode hi hj
  unfold tripleCode at *
  rw [scanningCode_mul hYi hYj h, AR.word_mul, AR.word_mul]
  exact ofScan_append h₁ h₂ h₃

/-- The well-formed bistrings whose last positions are associated, a subsemigroup. -/
def linkedAtEnd : Subsemigroup (AR τ) where
  carrier := {X | X.NoCrossing ∧
    X.Link upper lower ((X.word upper).length - 1) ((X.word lower).length - 1)}
  mul_mem' {X Y} hX hY := by
    have hi := hY.2.lt_left
    have hj := hY.2.lt_right
    refine ⟨hX.1.mul hY.1, (AR.link_mul upper lower _ _).2 (.inr ⟨?_, ?_, ?_⟩)⟩ <;>
      simp only [AR.word_mul, List.length_append]
    · omega
    · omega
    · rw [Nat.add_sub_assoc (by omega), Nat.add_sub_cancel_left, Nat.add_sub_assoc (by omega),
        Nat.add_sub_cancel_left]
      exact hY.2

/-- The triple code as a multiplicative map on the well-formed bistrings that end in an
association. -/
def tripleCodeHom :
    linkedAtEnd (τ := τ) →ₙ* FreeMonoid (ScanTriple (τ upper) (τ lower)) where
  toFun X := FreeMonoid.ofList (tripleCode (X : AR τ))
  map_mul' X Y := by
    have hi := Y.2.2.lt_left
    have hj := Y.2.2.lt_right
    show FreeMonoid.ofList (tripleCode (X * Y : AR τ)) = _
    rw [tripleCode_mul (List.length_pos_iff.1 (by omega)) (List.length_pos_iff.1 (by omega)) X.2.2]
    rfl

@[simp] theorem tripleCodeHom_apply (X : linkedAtEnd (τ := τ)) :
    tripleCodeHom X = FreeMonoid.ofList (tripleCode (X : AR τ)) := rfl

/-- The triple code is injective on the well-formed bistrings that end in an association. -/
theorem tripleCodeHom_injective :
    Function.Injective (tripleCodeHom (τ := τ)) := by
  rintro ⟨X, hX, hXl⟩ ⟨Y, hY, hYl⟩ h
  have h : tripleCode X = tripleCode Y := congrArg FreeMonoid.toList h
  have hXu : X.word upper ≠ [] := List.length_pos_iff.1 (by have := hXl.lt_left; omega)
  have hXd : X.word lower ≠ [] := List.length_pos_iff.1 (by have := hXl.lt_right; omega)
  have hYu : Y.word upper ≠ [] := List.length_pos_iff.1 (by have := hYl.lt_left; omega)
  have hYd : Y.word lower ≠ [] := List.length_pos_iff.1 (by have := hYl.lt_right; omega)
  have hs : scanningCode X = scanningCode Y := by
    rw [← (tripleCode_decode hXu hXd).1, h, (tripleCode_decode hYu hYd).1]
  refine Subtype.ext <| AR.ext_of_upper_lower ?_ ?_
    ((scanningCode_eq_iff hX hY hXu hXd hYu hYd).1 hs).2.2
  · rw [← (tripleCode_decode hXu hXd).2.1, h, (tripleCode_decode hYu hYd).2.1]
  · rw [← (tripleCode_decode hXu hXd).2.2, h, (tripleCode_decode hYu hYd).2.2]

end

/-! ### Kornai's examples -/

section

open ScanSymbol

/-- A bistring of `m` unlabelled upper positions, `n` unlabelled lower positions, and the lines
`L`. -/
abbrev unlabelled (m n : ℕ) (L : Finset (ℕ × ℕ)) : AR (TwoTier Unit Unit) :=
  AR.ofLines (List.replicate m ()) (List.replicate n ()) L

/-- (11), (12): The lines of each well-formed bistring of two positions on each tier, with its
scanning code. -/
def pairs : List (Finset (ℕ × ℕ) × List ScanSymbol) :=
  [(∅, [zero, zero]),
    ({(0, 0)}, [one, zero]),
    ({(1, 1)}, [zero, one]),
    ({(0, 0), (1, 1)}, [one, one]),
    ({(1, 0)}, [zero, top, one, bottom, zero]),
    ({(0, 1)}, [zero, bottom, one, top, zero]),
    ({(0, 0), (1, 0)}, [one, top, one, bottom, zero]),
    ({(0, 1), (1, 1)}, [zero, bottom, one, top, one]),
    ({(0, 0), (0, 1)}, [one, bottom, one, top, zero]),
    ({(1, 0), (1, 1)}, [zero, top, one, bottom, one]),
    ({(0, 0), (1, 0), (1, 1)}, [one, top, one, bottom, one]),
    ({(0, 0), (0, 1), (1, 1)}, [one, bottom, one, top, one])]

theorem scanningCode_pairs : ∀ e ∈ pairs, scanningCode (unlabelled 2 2 e.1) = e.2 := by
  simp [pairs, scanningCode, scanFrom]
  decide

theorem noCrossing_unlabelled_iff (L : Finset (ℕ × ℕ)) (hL : L ⊆ .range 2 ×ˢ .range 2) :
    (unlabelled 2 2 L).NoCrossing ↔ L ∈ pairs.map Prod.fst := by
  rw [← Finset.mem_powerset] at hL
  revert L
  decide

/-- The scanning code is not compositional on (11E) and (11J), nor on a bistring followed by one
that starts in an association. -/
theorem scanningCode_mul_ne :
    scanningCode (unlabelled 2 2 {(1, 0)} * unlabelled 2 2 {(1, 0), (1, 1)}) ≠
        scanningCode (unlabelled 2 2 {(1, 0)}) ++ scanningCode (unlabelled 2 2 {(1, 0), (1, 1)}) ∧
      scanningCode (unlabelled 1 2 {(0, 0)} * unlabelled 1 1 {(0, 0)}) ≠
        scanningCode (unlabelled 1 2 {(0, 0)}) ++ scanningCode (unlabelled 1 1 {(0, 0)}) := by
  simp [scanningCode, scanFrom, AR.link_mul]

/-- The upper alphabet of (15). -/
inductive Letter
  | a | c | d | e | f | g | h | k
  deriving DecidableEq

open Letter Tone.TRN in
/-- (15): A bistring of eight letters over seven tones. -/
def ex15 : AR (TwoTier Letter Tone.TRN) :=
  .ofLines [a, k, c, d, e, f, g, h] [H, H, L, M, H, L, M]
    {(0, 0), (1, 0), (2, 1), (4, 3), (5, 5), (6, 5)}

-- (14)
theorem scanningCode_ex15 : scanningCode ex15 =
    [one, top, one, one, zero, one, zero, bottom, one, top, one, zero] := by
  simp [ex15, scanningCode, scanFrom]
  decide

open Letter Tone.TRN in
theorem tripleCode_ex15 : tripleCode ex15 =
    [⟨a, true, H⟩, ⟨k, true, none⟩, ⟨c, true, H⟩, ⟨d, false, L⟩, ⟨e, true, M⟩, ⟨f, false, H⟩,
      ⟨none, true, L⟩, ⟨g, true, none⟩, ⟨h, false, M⟩] := by
  rw [tripleCode, scanningCode_ex15]
  rfl

end

end Kornai1995
