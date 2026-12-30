module

public import Linglib.Semantics.Degree.Marginality.Hyperreal
public import Linglib.Semantics.Degree.Marginality.Sorites
public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Analysis.Real.Hyperreal

/-!
# Itzhaki (2021): Qualitative versus Quantitative Representation: A Non-Standard Analysis of the Sorites Paradox

Individuals are mapped to degrees in two ways. A quantitative map sends a pile to its number of
grains and a person to their height, in an archimedean scale. A qualitative map takes values in
the hyperreals: the qualitative size of a heap is its number of grains plus an infinite number
`H`, and the qualitative magnitude of a change `r` below the smallest relevant unit is `ε * r`
for an infinitesimal `ε`.

The paradox has two sources. Heaps are the pluralities of infinite qualitative size, so being a
heap does not change along finite differences, the marginal ones of `Hyperreal.finiteScale`.
Being tall is having a degree whose standard part is at least the standard, which does not change
along infinitesimal differences, the marginal ones of `Hyperreal.infinitesimalScale`. The premises
of either paradox hold because its steps are marginal and the distance from the base case to the
counterexample is not. Under the quantitative map the intermediate values are all degrees of some
individual, a chain of steps leads from the base case to the counterexample, and the premises are
inconsistent.

When a gradable adjective modifies a collective noun, as in *small heap*, sizes are compared up
to a finite difference. The premises then hold for some standard exactly when the two heaps are
infinitely far apart.

## Main results

* `Itzhaki2021.sorites_not_heap`, `Itzhaki2021.sorites_heap`: the premises of the paradox of the
  heap, in both directions, hold along finite differences in qualitative size.
* `Itzhaki2021.sorites_le_stdPart`: the premises of the paradox for *tall* hold along infinitesimal
  differences between degrees.
* `Itzhaki2021.not_sorites_of_forall_exists`, `Itzhaki2021.not_sorites_tall`: the premises are
  inconsistent under the quantitative maps.
* `Itzhaki2021.merged_iff`: the premises of the merged paradox hold for some standard exactly when
  one heap is infinitely smaller than the other.

## Implementation notes

* Being indistinguishable and being finitely close are at most marginal difference in
  `Hyperreal.infinitesimalScale` and `Hyperreal.finiteScale`, and being infinitely less is largely
  smaller than in the latter. The preorder of the merged paradox is the order of the blocks of
  `Hyperreal.finiteScale`. The standard part is mathlib's `ArchimedeanClass.stdPart`.
* Whether the size of a heap is known is a parameter of the qualitative size; no result depends on
  it.
* The pluralities of the heap model are their sizes, one of each size.
* The paradox for *tall* is stated on the hyperreal degrees and not on individuals, since no
  individual's height is another's less an infinitesimal. Its tolerance premise at the height of
  an individual is the induction premise as Itzhaki states it.
* Closure of the infinite numbers under products with a finite number (9d) is stated for a number
  that is not infinitesimal. Itzhaki asks only that it be nonzero, but `ω * ε = 1`.
* The merged paradox is stated for an arbitrary size map. Under the qualitative size with a single
  `H` any two heaps are finitely close, and the comparison of two heaps takes them to have
  qualitative sizes `H` and `G`.

## References

* [itzhaki-2021]
-/

@[expose] public section

namespace Itzhaki2021

open ArchimedeanClass Hyperreal Relation MarginalScale

/-! ### Finite, infinitesimal, and infinite hyperreals -/

-- (9d): an infinite number plus a finite one is infinite
theorem mk_add_neg {H a : ℝ*} (hH : mk H < 0) (ha : 0 ≤ mk a) : mk (H + a) < 0 :=
  (mk_add_eq_mk_left (hH.trans_le ha)).symm ▸ hH

-- (9d): an infinite number times a finite one that is not infinitesimal is infinite
example {H a : ℝ*} (hH : mk H < 0) (ha : mk a = 0) : mk (H * a) < 0 := by
  rwa [mk_mul, ha, add_zero]

-- (9d): being nonzero is not enough
example : ω * ε = 1 := by rw [mul_comm, epsilon_mul_omega]

-- §2.2.2: every finite number is a difference of two infinite ones
theorem exists_sub_of_mk_nonneg {a : ℝ*} (ha : 0 ≤ mk a) :
    ∃ G H : ℝ*, mk G < 0 ∧ mk H < 0 ∧ a = G - H :=
  ⟨ω + a, ω, mk_add_neg archimedeanClassMk_omega_neg ha, archimedeanClassMk_omega_neg, by ring⟩

-- (14), (67): distinct reals are distinguishable
theorem not_atMostMarginal_coe {r s : ℝ} (h : r ≠ s) :
    ¬ infinitesimalScale.AtMostMarginal (r : ℝ*) s := by
  rw [infinitesimalScale_atMostMarginal_iff, ← coe_sub,
    archimedeanClassMk_coe (sub_ne_zero.2 h.symm)]
  exact lt_irrefl 0

theorem stdPart_eq_of_atMostMarginal {x y : ℝ*} (h : infinitesimalScale.AtMostMarginal x y) :
    stdPart x = stdPart y := by
  rw [← stdPart_add_eq_left (infinitesimalScale_atMostMarginal_iff.1 h), add_sub_cancel]

-- (22)
theorem stdPart_coe_sub (r : ℝ) {e : ℝ*} (he : 0 < mk e) : stdPart ((r : ℝ*) - e) = r := by
  rw [stdPart_sub_eq_left he, stdPart_coe]

/-! ### Collective nouns -/

section Heap

variable {De : Type*} (heap known : De → Prop) [DecidablePred heap] [DecidablePred known]
  (size : De → ℕ) (H : ℝ*)

/-- The qualitative size (36) maps a heap of known size to `H` plus its size, a heap of unknown
size to `H`, and anything else to its size. -/
noncomputable def qualSize (x : De) : ℝ* :=
  if heap x then (if known x then H + size x else H) else size x

variable {heap known size H} {x y a b : De}

theorem qualSize_of_not_heap (hx : ¬ heap x) : qualSize heap known size H x = size x := by
  simp [qualSize, hx]

/-- The heaps are the pluralities whose qualitative size is infinite (37). -/
theorem mk_qualSize_neg_iff (hH : mk H < 0) : mk (qualSize heap known size H x) < 0 ↔ heap x := by
  refine ⟨fun h ↦ by_contra fun hx ↦ h.not_ge ?_, fun hx ↦ ?_⟩
  · rw [qualSize_of_not_heap hx]
    exact mk_natCast_nonneg _
  · unfold qualSize
    split_ifs
    exacts [mk_add_neg hH (mk_natCast_nonneg _), hH]

-- (37b)
theorem natCast_lt_qualSize (hH : mk H < 0) (hpos : 0 < H) (hx : heap x) (n : ℕ) :
    (n : ℝ*) < qualSize heap known size H x := by
  have hn : (n : ℝ*) < H := lt_of_mk_lt_mk_of_nonneg (hH.trans_le (mk_natCast_nonneg n)) hpos.le
  unfold qualSize
  split_ifs
  exacts [hn.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _)), hn]

/-- Pluralities whose qualitative sizes are finitely close are both heaps or both not. -/
theorem heap_congr (hH : mk H < 0) (h : finiteScale.AtMostMarginal
    (qualSize heap known size H x) (qualSize heap known size H y)) : heap x ↔ heap y := by
  have key {x y : De} (h : finiteScale.AtMostMarginal
      (qualSize heap known size H x) (qualSize heap known size H y)) (hx : heap x) : heap y := by
    rw [← mk_qualSize_neg_iff (heap := heap) (known := known) (size := size) hH] at hx ⊢
    simpa using mk_add_neg hx (finiteScale_atMostMarginal_iff.1 h)
  exact ⟨key h, key h.symm⟩

-- (76): two heaps are finitely close in qualitative size
theorem atMostMarginal_qualSize (hx : heap x) (hy : heap y) :
    finiteScale.AtMostMarginal (qualSize heap known size H x) (qualSize heap known size H y) := by
  have hn (m n : ℕ) : 0 ≤ mk ((m : ℝ*) - n) :=
    (le_min (mk_natCast_nonneg m) (mk_natCast_nonneg n)).trans (min_le_mk_sub ..)
  rw [finiteScale_atMostMarginal_iff]
  unfold qualSize
  split_ifs
  · simpa using hn _ _
  · simpa using mk_natCast_nonneg (S := ℝ*) _
  · simpa using mk_natCast_nonneg (S := ℝ*) _
  · simp

/-- Under the qualitative size the premises of the paradox of the heap (52) hold along finite
differences, and so along the addition of a grain (38a). -/
theorem sorites_not_heap (hH : mk H < 0) (ha : ¬ heap a) (hb : heap b) :
    Sorites (¬ heap ·) (fun x y ↦ finiteScale.AtMostMarginal (qualSize heap known size H x)
      (qualSize heap known size H y)) a b :=
  ⟨ha, fun _ _ hx h ↦ (heap_congr hH h).not.1 hx, not_not_intro hb⟩

/-- The premises of the reverse paradox (54), from a heap down, hold along finite differences. -/
theorem sorites_heap (hH : mk H < 0) (ha : ¬ heap a) (hb : heap b) :
    Sorites heap (fun x y ↦ finiteScale.AtMostMarginal (qualSize heap known size H x)
      (qualSize heap known size H y)) b a :=
  ⟨hb, fun _ _ hx h ↦ (heap_congr hH h).1 hx, ha⟩

-- (47a): the quantitative size of a heap is nobody's qualitative size
theorem natCast_size_notMem_range (hH : mk H < 0) (hs : Function.Injective size)
    (hx : heap x) : (size x : ℝ*) ∉ Set.range (qualSize heap known size H) := fun ⟨y, hy⟩ ↦ by
  have hy' : ¬ heap y := (mk_qualSize_neg_iff hH).not.1 (hy ▸ mk_natCast_nonneg _).not_gt
  rw [qualSize_of_not_heap hy', Nat.cast_inj] at hy
  exact hy' (hs hy ▸ hx)

-- (47b)
theorem add_natCast_size_notMem_range (hH : mk H < 0) (hs : Function.Injective size)
    (hx : ¬ heap x) (hpos : 0 < size x) :
    H + size x ∉ Set.range (qualSize heap known size H) := fun ⟨y, hy⟩ ↦ by
  have hy' : heap y := (mk_qualSize_neg_iff hH).1 (hy ▸ mk_add_neg hH (mk_natCast_nonneg _))
  simp only [qualSize, hy', ite_true] at hy
  split_ifs at hy
  · exact hx (hs (Nat.cast_injective (add_left_cancel hy)) ▸ hy')
  · exact hpos.ne' (Nat.cast_eq_zero.1 (add_eq_left.1 hy.symm))

end Heap

/-- When the size map is injective and every intermediate size is the size of something, so that
its inverse is total on them (44)–(46), the premises of a Sorites along steps of `d` are
inconsistent. -/
theorem not_sorites_of_forall_exists {α : Type*} {P : α → Prop} {s : α → ℝ*} {d : ℝ*} {a b : α}
    (hs : Function.Injective s) {n : ℕ} (h : ∀ m < n, ∃ x, s x = s a + m • d)
    (hb : s b = s a + n • d) : ¬ Sorites P (fun x y ↦ s y = s x + d) a b :=
  fun hP ↦ hP.not_reflTransGen (reflTransGen_of_forall_exists_eq_add hs h hb)

-- (81b): along steps of one grain a downward closed predicate of sizes satisfies the premises
-- from `a` to `b` exactly when `a` is infinitely less than `b`
theorem exists_isLowerSet_sorites_iff_largelyLT {a b : ℝ*} :
    (∃ P : ℝ* → Prop, IsLowerSet {x | P x} ∧ Sorites P (fun x y ↦ y = x + 1) a b) ↔
      finiteScale.LargelyLT a b := by
  rw [exists_isLowerSet_sorites_add_iff zero_lt_one, finiteScale_largelyLT_iff, mk_one]

/-! ### A model with one heap -/

namespace HeapModel

/-- The pluralities of `1` to `10,000` grains, one of each size. -/
abbrev De := Set.Icc (1 : ℕ) 10000

/-- Only the plurality of `10,000` grains is a heap. -/
def heap (x : De) : Prop := x.1 = 10000

instance : DecidablePred heap := fun x ↦ inferInstanceAs (Decidable (x.1 = 10000))

/-- One grain. -/
def g₁ : De := ⟨1, by simp⟩

/-- `10,000` grains. -/
def g₁₀₀₀₀ : De := ⟨10000, by simp⟩

/-- The qualitative size of the model, every size known and `H = ω`. -/
noncomputable abbrev qs : De → ℝ* := qualSize heap (fun _ ↦ True) Subtype.val ω

example : qs g₁ = 1 ∧ qs g₁₀₀₀₀ = ω + 10000 := by
  simp [qs, qualSize, heap, g₁, g₁₀₀₀₀]

-- (52)
theorem sorites_qs : Sorites (¬ heap ·) (fun x y ↦ qs y = qs x + 1) g₁ g₁₀₀₀₀ :=
  .mono (R := fun x y ↦ finiteScale.AtMostMarginal (qs x) (qs y))
    (sorites_not_heap archimedeanClassMk_omega_neg (by simp [heap, g₁]) rfl)
    fun _ _ h ↦ finiteScale_atMostMarginal_iff.2 (by simp [h])

-- (54)
theorem sorites_qs_reverse : Sorites heap (fun x y ↦ qs y = qs x - 1) g₁₀₀₀₀ g₁ :=
  .mono (R := fun x y ↦ finiteScale.AtMostMarginal (qs x) (qs y))
    (sorites_heap archimedeanClassMk_omega_neg (by simp [heap, g₁]) rfl)
    fun _ _ h ↦ finiteScale_atMostMarginal_iff.2 (by simp [h])

-- under the quantitative size the premises of the classic paradox are inconsistent
theorem not_sorites_size :
    ¬ Sorites (¬ heap ·) (fun x y : De ↦ (y.1 : ℝ*) = x.1 + 1) g₁ g₁₀₀₀₀ :=
  not_sorites_of_forall_exists (s := fun x : De ↦ (x.1 : ℝ*))
    (fun _ _ e ↦ Subtype.ext (by simpa using e)) (n := 9999)
    (fun m hm ↦ ⟨⟨m + 1, by simp, by omega⟩, by simp [g₁]; ring⟩) (by simp [g₁₀₀₀₀, g₁]; norm_num)

-- (49b)
example : ¬ ∃ y, qs y = qs g₁ + 9999 := fun ⟨y, hy⟩ ↦
  natCast_size_notMem_range (heap := heap) (known := fun _ ↦ True) (size := Subtype.val)
    (H := ω) (x := g₁₀₀₀₀) archimedeanClassMk_omega_neg Subtype.val_injective rfl
    ⟨y, hy.trans (by simp [qs, qualSize, heap, g₁, g₁₀₀₀₀]; norm_num)⟩

end HeapModel

/-! ### Gradable adjectives -/

/-- The qualitative magnitude (62) of a change `r` is `e * r` for an infinitesimal `e` when `r`
is below the smallest contextually relevant unit `U`, and `r` otherwise. -/
noncomputable def qualUnit (U : ℝ) (e : ℝ*) (r : ℝ) : ℝ* := if r < U then e * r else r

variable {S U a b r : ℝ} {e : ℝ*}

-- (62): the qualitative magnitude of a change below the relevant unit is infinitesimal
theorem mk_qualUnit_pos (he : 0 < mk e) (hr : r < U) : 0 < mk (qualUnit U e r) := by
  simp only [qualUnit, hr, ↓reduceIte, mk_mul]
  exact add_pos_of_pos_of_nonneg he (archimedeanClassMk_coe_nonneg r)

/-- The premises of the paradox for *tall* hold along infinitesimal differences between degrees,
from a height at or above the standard to one below it (64). -/
theorem sorites_le_stdPart (ha : S ≤ a) (hb : b < S) :
    Sorites (fun x : ℝ* ↦ S ≤ stdPart x) infinitesimalScale.AtMostMarginal a b where
  base := by rwa [stdPart_coe]
  tolerance _ _ hx h := stdPart_eq_of_atMostMarginal h ▸ hx
  counter := by rwa [stdPart_coe, not_le]

/-- When a change `r` is below the relevant unit, the premises of the paradox for *tall* (70) hold
along the loss of its qualitative magnitude. -/
theorem sorites_tall (he : 0 < mk e) (hr : r < U) (ha : S ≤ a) (hb : b < S) :
    Sorites (fun x : ℝ* ↦ S ≤ stdPart x) (fun x y ↦ y = x - qualUnit U e r) a b :=
  (sorites_le_stdPart ha hb).mono fun _ _ h ↦
    infinitesimalScale_atMostMarginal_iff.2 (by simpa [h] using mk_qualUnit_pos he hr)

private theorem reflTransGen_sub (u a : ℝ*) (n : ℕ) :
    ReflTransGen (fun x y : ℝ* ↦ y = x - u) a (a - n • u) := by
  simpa [sub_eq_add_neg] using reflTransGen_add_iff (d := -u) (a := a).2 ⟨n, rfl⟩

-- (70.III)
theorem conclusion_tall (he : 0 < mk e) (hr : r < U) (ha : S ≤ a) (hb : b < S) (n : ℕ) :
    S ≤ stdPart ((a : ℝ*) - n • qualUnit U e r) :=
  (sorites_tall he hr ha hb).of_reflTransGen (reflTransGen_sub ..)

/-- When a change `r` is not below the relevant unit, no predicate satisfies the premises between
heights that differ by a multiple of `r` (66). -/
theorem not_sorites_tall {P : ℝ* → Prop} (hr : U ≤ r) (n : ℕ) :
    ¬ Sorites P (fun x y ↦ y = x - qualUnit U e r) a (a - n • r : ℝ) := fun h ↦
  h.not_reflTransGen <| by
    have hn : ((n : ℝ) : ℝ*) = n := map_natCast coeRingHom n
    simpa [qualUnit, hr.not_gt, hn] using reflTransGen_sub r a n

/-- An upward closed predicate of degrees satisfies the premises of the paradox for *tall* along
steps of `u`, from one height to a lower one, exactly when `u` is infinitesimal (61). -/
theorem exists_isUpperSet_sorites_iff_mk_pos {u : ℝ*} (hu : 0 < u) (hab : b < a) :
    (∃ P : ℝ* → Prop, IsUpperSet {x | P x} ∧ Sorites P (fun x y ↦ y = x - u) a b) ↔ 0 < mk u := by
  rw [exists_isUpperSet_sorites_sub_iff hu, ← coe_sub, archimedeanClassMk_coe (sub_pos.2 hab).ne',
    coe_lt_coe, and_iff_right hab]

-- (71): heights in millimetres, the standard `1800` and the smallest relevant unit `2`
example : Sorites (fun x : ℝ* ↦ (1800 : ℝ) ≤ stdPart x) (fun x y ↦ y = x - qualUnit 2 ε 1)
    (2000 : ℝ) (1000 : ℝ) :=
  sorites_tall archimedeanClassMk_epsilon_pos (by norm_num) (by norm_num) (by norm_num)

-- (66): with a millimetre as the smallest relevant unit the premises are inconsistent
example {P : ℝ* → Prop} :
    ¬ Sorites P (fun x y ↦ y = x - qualUnit 1 ε 1) (2000 : ℝ) (1000 : ℝ) := by
  have := not_sorites_tall (P := P) (e := ε) (a := 2000) (le_refl (1 : ℝ)) 1000
  norm_num at this ⊢
  exact this

/-! ### The merged paradox -/

/-- The premises of the merged paradox (80) hold for some standard exactly when the size of the
small heap is infinitely less than that of the large one. A size is at most the standard up to a
finite difference (79) when its block in the scale of finite differences is at most that of the
standard. -/
theorem merged_iff {De : Type*} {s : De → ℝ*} {a b : De} :
    (∃ S, Sorites (fun x ↦ finiteScale.toBlock (s x) ≤ finiteScale.toBlock S)
      (fun x y ↦ s y = s x + 1) a b) ↔ finiteScale.LargelyLT (s a) (s b) :=
  ⟨fun ⟨_, h⟩ ↦ toBlock_lt_toBlock.1 (h.base.trans_lt (not_le.1 h.counter)),
    fun h ↦ ⟨s a, (sorites_toBlock_le le_rfl h).comap s fun x y hxy ↦
      finiteScale_atMostMarginal_iff.2 (by simp [hxy])⟩⟩

-- (81): of two sizes, the smaller is finitely close to the larger or infinitely less
example {a b : ℝ*} (h : a < b) : finiteScale.MarginallyLT a b ∨ finiteScale.LargelyLT a b :=
  marginallyLT_or_largelyLT_of_lt h

end Itzhaki2021
