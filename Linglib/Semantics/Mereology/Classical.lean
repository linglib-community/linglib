module

public import Linglib.Core.Order.WithBot
public import Linglib.Semantics.Mereology.Fusion
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Classical mereology

A classical mereology is a partial order in which every nonempty set has a least upper bound
and Remainder holds: if `x` is not part of `y`, something has as parts exactly the parts of `x`
that do not overlap `y`. This is `Mereology.IsClassical`, the axiom system of
[cotnoir-varzi-2021]. It is the same theory as Weak Supplementation with a Leśniewski fusion of
every nonempty set (`Mereology.isClassical_iff_weak`), the axiomatization by supplementation
and sums defined from overlap, and as the existence of exactly one Leśniewski fusion of every
nonempty set (`Mereology.isClassical_iff_existsUnique`). With least upper bounds, Remainder may be
replaced by Weak Supplementation and Filtration (`Mereology.isClassical_iff_filtration`) or by
Strong Complementation, that everything but the greatest element has a complement
(`Mereology.isClassical_iff_strongComplementation`). With Goodman fusions Strong Supplementation is
needed (`Mereology.isClassical_iff_goodman`).

A classical mereology with two elements has no least one. A complete Boolean algebra without
its least element is a classical mereology (`Mereology.isClassical_subtype_ne_bot`), and a
classical mereology with a least element adjoined is a complete Boolean algebra
(`Mereology.IsClassical.completeBooleanAlgebra`).

## Implementation notes

A null individual, one that is part of everything, is not part of a classical mereology. A carrier
that has one is treated as `WithBot X`, where two elements overlap when they are not `Disjoint`,
and its mereology is that of its other elements, `{x // x ≠ ⊥}`. Relativizing overlap to parts that
are not part of everything would instead make the only individual of a one-element domain, and `1`
among the positive natural numbers, fail to overlap itself.

Unrestricted fusion quantifies over sets. The first-order axiom schema, over formulas, has
models that are not complete Boolean algebras, and the representation theorem is for the
second-order form.

The part structure of [krifka-1989] is a complete join semilattice without bottom element with an
additive remainder, which need not be unique. These axioms do not give Remainder: three individuals
with no common part, any two of which sum to a fourth, have every least upper bound and additive
remainders (`Studies/Krifka1998.lean`). The part structure of [krifka-1998] has binary sums and a
unique additive remainder. It is a classical mereology if every nonempty set has a least upper bound
(`Mereology.isClassical_iff_uniqueAdditiveRemainder`), so in particular if it is finite. The part
structures of [champollion-krifka-2016] and [hovda-2009] are classical mereologies with no null
element.

[hovda-2009] shows that complete join semilattices satisfying Landman's decomposition
principle, that a part of `y ⊔ z` is part of `y`, part of `z`, or a sum of a part of each, need
not be classical mereologies on an infinite domain (`Studies/Hovda2009.lean`).

Strong Supplementation with Leśniewski fusions (`Mereology.isClassical_iff`) is a system that
[cotnoir-varzi-2021] note results in classical mereology, and Weak Supplementation with
Leśniewski fusions (`Mereology.isClassical_iff_weak`) is an axiomatization of [hovda-2009], as are
the ones with Filtration and with Strong Complementation.

## References

* [cotnoir-varzi-2021], [cotnoir-varzi-2019], [champollion-krifka-2016], [champollion-2017],
  [hovda-2009], [krifka-1989], [krifka-1998]
-/

@[expose] public section

namespace Mereology

variable {α : Type*}

section IsClassical

variable {X B : Type*} [PartialOrder X]

variable (X) in
/-- Classical mereology: a partial order with Unrestricted Fusion (A.5), every nonempty set
having a least upper bound, and Remainder (A.4). -/
structure IsClassical : Prop where
  exists_isLUB : ∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x
  remainder : Remainder X

/-- In a classical mereology two overlapping individuals have a product, the least upper bound
of their common parts. -/
theorem IsClassical.products (h : IsClassical X) : Products X := fun x y hxy ↦
  let ⟨p, hp⟩ := h.exists_isLUB {z | z ≤ x ∧ z ≤ y} hxy
  ⟨p, by rintro _ (rfl | rfl); exacts [hp.2 fun _ hz ↦ hz.1, hp.2 fun _ hz ↦ hz.2],
    fun _ hz ↦ hp.1 ⟨hz (.inl rfl), hz (.inr rfl)⟩⟩

/-- Strong Supplementation with unrestricted Leśniewski fusions gives Remainder. -/
theorem remainder_of_strong_of_fusion (hS : StrongSupplementation X)
    (hF : ∀ s : Set X, s.Nonempty → ∃ x, IsFusion s x) : Remainder X := fun x y hxy ↦ by
  obtain ⟨z₀, hz₀x, hz₀y⟩ := hS hxy
  obtain ⟨r, hr⟩ := hF {w | w ≤ x ∧ ¬ Overlap w y} ⟨z₀, hz₀x, hz₀y⟩
  have hlub := hr.isLUB hS
  refine ⟨r, fun w ↦ ⟨fun hw ↦ ⟨hw.trans (hlub.2 fun _ h ↦ h.1), ?_⟩, fun hw ↦ hlub.1 hw⟩⟩
  rintro ⟨c, hcw, hcy⟩
  obtain ⟨m, hm, d, hdc, hdm⟩ := hr.2 c (hcw.trans hw)
  exact hm.2 ⟨d, hdm, hdc.trans hcy⟩

/-- The axiomatization by Strong Supplementation and unrestricted Leśniewski fusion is the
same theory. -/
theorem isClassical_iff : IsClassical X ↔
    StrongSupplementation X ∧ ∀ s : Set X, s.Nonempty → ∃ x, IsFusion s x :=
  ⟨fun h ↦ ⟨h.remainder.strong, fun s hs ↦
      let ⟨x, hx⟩ := h.exists_isLUB s hs; ⟨x, hx.isFusion h.remainder.filtration hs⟩⟩,
    fun ⟨hS, hF⟩ ↦ ⟨fun s hs ↦ let ⟨x, hx⟩ := hF s hs; ⟨x, hx.isLUB hS⟩,
      remainder_of_strong_of_fusion hS hF⟩⟩

/-- Weak Supplementation with unrestricted Leśniewski fusions gives Strong Supplementation
([hovda-2009]): if `y` is not part of `x` and overlaps it, the fusion of their common parts is
a proper part of `y`, and a supplement of it in `y` does not overlap `x`. -/
theorem strong_of_weak_of_fusion (hW : WeakSupplementation X)
    (hF : ∀ s : Set X, s.Nonempty → ∃ x, IsFusion s x) : StrongSupplementation X :=
  fun x y hyx ↦ by
    by_cases ho : Overlap y x
    · obtain ⟨p, hp⟩ := hF {w | w ≤ y ∧ w ≤ x} ho
      have hlub := hp.isLUB_of_weak hW fun a b ↦ hF {a, b} (Set.insert_nonempty _ _)
      have hpy : p ≤ y := hlub.2 fun _ h ↦ h.1
      have hpx : p ≤ x := hlub.2 fun _ h ↦ h.2
      obtain ⟨z, hzy, hzp⟩ := hW (lt_of_le_of_ne hpy fun e ↦ hyx (e ▸ hpx))
      exact ⟨z, hzy, fun ⟨w, hwz, hwx⟩ ↦ hzp ⟨w, hwz, hlub.1 ⟨hwz.trans hzy, hwx⟩⟩⟩
    · exact ⟨y, le_rfl, ho⟩

/-- The axiomatization by Weak Supplementation and unrestricted Leśniewski fusion
([hovda-2009]) is the same theory. -/
theorem isClassical_iff_weak : IsClassical X ↔
    WeakSupplementation X ∧ ∀ s : Set X, s.Nonempty → ∃ x, IsFusion s x :=
  isClassical_iff.trans ⟨fun ⟨hS, hF⟩ ↦ ⟨hS.weak, hF⟩,
    fun ⟨hW, hF⟩ ↦ ⟨strong_of_weak_of_fusion hW hF, hF⟩⟩

/-- Classical mereology is the existence of exactly one fusion of every nonempty set, the axiom of
[champollion-krifka-2016]. -/
theorem isClassical_iff_existsUnique :
    IsClassical X ↔ ∀ s : Set X, s.Nonempty → ∃! x, IsFusion s x := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ isClassical_iff_weak.2 ⟨fun x y hxy ↦ ?_,
    fun s hs ↦ (h s hs).exists⟩⟩
  · obtain ⟨hS, hF⟩ := isClassical_iff.1 h
    obtain ⟨x, hx⟩ := hF s hs
    exact ⟨x, hx, fun _ hy ↦ (hy.isLUB hS).unique (hx.isLUB hS)⟩
  · by_contra! hno
    exact hxy.ne ((h {x} ⟨x, rfl⟩).unique ⟨by simp, fun z hz ↦ ⟨x, rfl, .of_le hz⟩⟩
      ⟨by simpa using hxy.le, fun z hz ↦ ⟨x, rfl, hno z hz⟩⟩)

/-- The axiomatization by Strong Supplementation and unrestricted Goodman fusion is the same
theory. -/
theorem isClassical_iff_goodman : IsClassical X ↔
    StrongSupplementation X ∧ ∀ s : Set X, s.Nonempty → ∃ x, IsGoodmanFusion s x :=
  isClassical_iff.trans <| and_congr_right fun hS ↦ by simp only [isGoodmanFusion_iff hS]

/-- The axiomatization by least upper bounds, Weak Supplementation and Filtration is the same
theory. -/
theorem isClassical_iff_filtration : IsClassical X ↔
    (∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x) ∧ WeakSupplementation X ∧ Filtration X :=
  ⟨fun h ↦ ⟨h.exists_isLUB, h.remainder.strong.weak, h.remainder.filtration⟩,
    fun ⟨hL, hW, hF⟩ ↦ isClassical_iff_weak.2
      ⟨hW, fun s hs ↦ let ⟨x, hx⟩ := hL s hs; ⟨x, hx.isFusion hF hs⟩⟩⟩

variable (X) in
/-- Strong Complementation (A.35 of [cotnoir-varzi-2021], after [hovda-2009]): for every `x` that
is not the greatest element there is a `z` such that what does not overlap `x` is part of `z`, what
does not overlap `z` is part of `x`, and the two do not overlap. -/
def StrongComplementation : Prop :=
  ∀ x : X, ¬ IsTop x → ∃ z, ¬ Overlap z x ∧ ∀ y, (¬ Overlap y x → y ≤ z) ∧ (¬ Overlap y z → y ≤ x)

theorem StrongComplementation.strong (h : StrongComplementation X) : StrongSupplementation X :=
  fun x y hyx ↦ by
    by_contra! hno
    obtain ⟨z, hzx, hz⟩ := h x fun hx ↦ hyx (hx y)
    exact hyx ((hz y).2 fun ⟨v, hvy, hvz⟩ ↦
      let ⟨w, hwv, hwx⟩ := hno v hvy; hzx ⟨w, hwv.trans hvz, hwx⟩)

theorem StrongComplementation.filtration (h : StrongComplementation X) : Filtration X :=
  fun s x ⟨a, ha⟩ hx y hyx ↦ by
    by_contra! hno
    obtain ⟨z, hzy, hz⟩ := h y fun hy ↦ hno a ha (Overlap.of_le (hy a)).symm
    exact hzy (Overlap.of_le (hyx.trans (hx.2 fun b hb ↦
      (hz b).1 fun ho ↦ hno b hb ho.symm))).symm

/-- The axiomatization by least upper bounds and Strong Complementation is the same theory. -/
theorem isClassical_iff_strongComplementation : IsClassical X ↔
    (∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x) ∧ StrongComplementation X := by
  refine ⟨fun h ↦ ⟨h.exists_isLUB, fun x hx ↦ ?_⟩, fun ⟨hL, hC⟩ ↦
    isClassical_iff_filtration.2 ⟨hL, hC.strong.weak, hC.filtration⟩⟩
  obtain ⟨u, hu⟩ := h.exists_isLUB Set.univ ⟨x, trivial⟩
  obtain ⟨z, hz⟩ := h.remainder fun hux : u ≤ x ↦ hx fun y ↦ (hu.1 trivial).trans hux
  refine ⟨z, ((hz z).1 le_rfl).2, fun y ↦ ⟨fun hy ↦ (hz y).2 ⟨hu.1 trivial, hy⟩, fun hy ↦ ?_⟩⟩
  by_contra hyx
  obtain ⟨w, hwy, hwx⟩ := h.remainder.strong hyx
  exact hy ⟨w, hwy, (hz w).2 ⟨hu.1 trivial, hwx⟩⟩

/-- A complete Boolean algebra without its least element is a classical mereology. -/
theorem isClassical_subtype_ne_bot [CompleteBooleanAlgebra B] :
    IsClassical {x : B // x ≠ ⊥} where
  exists_isLUB s hs := by
    obtain ⟨a, ha⟩ := hs
    have hne : sSup (Subtype.val '' s) ≠ ⊥ :=
      fun h ↦ a.2 (le_bot_iff.1 ((le_sSup (Set.mem_image_of_mem Subtype.val ha)).trans h.le))
    refine ⟨⟨_, hne⟩, fun x hx ↦ le_sSup (α := B) ⟨x, hx, rfl⟩, fun u hu ↦
      sSup_le (α := B) ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  remainder := remainder_subtype_ne_bot

/-! ### The Boolean representation -/

/-- Parthood with a null element adjoined: `x` is part of `y` if no individual that is part of `x`
is disjoint from `y`. -/
theorem StrongSupplementation.le_of_forall_not_disjoint (hS : StrongSupplementation X)
    {x y : WithBot X} (h : ∀ z : X, (z : WithBot X) ≤ x → ¬ Disjoint (z : WithBot X) y) :
    x ≤ y := by
  induction x with
  | bot => exact bot_le
  | coe a =>
    induction y with
    | bot => exact absurd disjoint_bot_right (h a le_rfl)
    | coe b =>
      refine WithBot.coe_le_coe.2 (hS.le_of_forall_overlap fun z hz ↦ ?_)
      exact overlap_iff_not_disjoint_coe.2 (h z (WithBot.coe_le_coe.2 hz))

theorem IsClassical.exists_isLUB_withBot (h : IsClassical X) (s : Set (WithBot X)) :
    ∃ x, IsLUB s x := by
  by_cases hne : {a : X | (a : WithBot X) ∈ s}.Nonempty
  · obtain ⟨t, ht⟩ := h.exists_isLUB _ hne
    refine ⟨t, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · induction x with
      | bot => exact bot_le
      | coe a => exact WithBot.coe_le_coe.2 (ht.1 hx)
    · obtain ⟨a, ha⟩ := hne
      induction u with
      | bot => exact absurd (hu ha) (WithBot.not_coe_le_bot a)
      | coe u => exact WithBot.coe_le_coe.2 (ht.2 fun b hb ↦ WithBot.coe_le_coe.1 (hu hb))
  · refine ⟨⊥, fun x hx ↦ ?_, fun _ _ ↦ bot_le⟩
    induction x with
    | bot => exact le_rfl
    | coe a => exact absurd ⟨a, hx⟩ hne

/-- An individual that is part of a least upper bound is not disjoint from every member. -/
theorem IsClassical.exists_not_disjoint_of_le_isLUB (h : IsClassical X) {s : Set (WithBot X)}
    {t : WithBot X} (ht : IsLUB s t) {z : X} (hz : (z : WithBot X) ≤ t) :
    ∃ x ∈ s, ¬ Disjoint (z : WithBot X) x := by
  by_contra! hno
  refine WithBot.not_coe_le_bot z (hz.trans ?_)
  induction t with
  | bot => exact le_rfl
  | coe t =>
    by_cases hle : t ≤ z
    · exact ht.2 fun x hx ↦ ((hno x hx).mono_left
        ((ht.1 hx).trans (WithBot.coe_le_coe.2 hle))).eq_bot_of_le le_rfl |>.le
    · obtain ⟨r, hr⟩ := h.remainder hle
      refine absurd (ht.2 fun x hx ↦ ?_) fun hle : (t : WithBot X) ≤ r ↦
        ((hr t).1 (WithBot.coe_le_coe.1 hle)).2 (Overlap.of_le (WithBot.coe_le_coe.1 hz)).symm
      induction x with
      | bot => exact bot_le
      | coe x => exact WithBot.coe_le_coe.2 ((hr x).2 ⟨WithBot.coe_le_coe.1 (ht.1 hx),
          fun ho ↦ overlap_iff_not_disjoint_coe.1 ho (hno x hx).symm⟩)

open Classical in
/-- A classical mereology with a least element adjoined is a complete lattice. -/
@[reducible] noncomputable def IsClassical.completeLattice (h : IsClassical X) :
    CompleteLattice (WithBot X) :=
  letI : SupSet (WithBot X) := ⟨fun s ↦ (h.exists_isLUB_withBot s).choose⟩
  completeLatticeOfSup _ fun s ↦ (h.exists_isLUB_withBot s).choose_spec

/-- A classical mereology with a least element adjoined is a complete Boolean algebra, with the
order of `WithBot`. -/
@[reducible] noncomputable def IsClassical.completeBooleanAlgebra (h : IsClassical X) :
    CompleteBooleanAlgebra (WithBot X) :=
  letI L : CompleteLattice (WithBot X) := h.completeLattice
  have hS := h.remainder.strong
  have hc (x : WithBot X) {z : X} (hz : (z : WithBot X) ≤ sSup {w | Disjoint w x}) :
      ¬ (z : WithBot X) ≤ x := fun hzx ↦
    let ⟨_, hw, ho⟩ := h.exists_not_disjoint_of_le_isLUB (isLUB_sSup _) hz
    ho (hw.mono_right hzx).symm
  have key {x u : WithBot X} {p : X} (hp : (p : WithBot X) ≤ x ⊔ u)
      (hpx : Disjoint (p : WithBot X) x) : (p : WithBot X) ≤ u :=
    hS.le_of_forall_not_disjoint fun q hq ↦ by
      obtain ⟨_, rfl | rfl, ho⟩ := h.exists_not_disjoint_of_le_isLUB isLUB_pair (hq.trans hp)
      exacts [absurd (hpx.mono_left hq) ho, ho]
  { L with
    le_sup_inf := fun x y z ↦ hS.le_of_forall_not_disjoint fun p hp hd ↦ by
      have hpx : Disjoint (p : WithBot X) x := hd.mono_right le_sup_left
      exact WithBot.not_coe_le_bot p (hd le_rfl (le_sup_of_le_right
        (le_inf (key (hp.trans inf_le_left) hpx) (key (hp.trans inf_le_right) hpx))))
    compl := fun x ↦ sSup {w | Disjoint w x}
    sdiff := fun x y ↦ x ⊓ sSup {w | Disjoint w y}
    himp := fun x y ↦ y ⊔ sSup {w | Disjoint w x}
    inf_compl_le_bot := fun x ↦ hS.le_of_forall_not_disjoint fun p hp ↦
      absurd (hp.trans inf_le_left) (hc x (hp.trans inf_le_right))
    top_le_sup_compl := fun x ↦ hS.le_of_forall_not_disjoint fun p _ hd ↦
      WithBot.not_coe_le_bot p (hd le_rfl (le_sup_of_le_right
        (le_sSup (hd.mono_right le_sup_left))))
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun _ _ ↦ rfl }

theorem IsClassical.completeBooleanAlgebra_le (h : IsClassical X) :
    h.completeBooleanAlgebra.toLE = (inferInstance : LE (WithBot X)) := rfl

end IsClassical

section UniqueAdditiveRemainder

variable {X : Type*} [SemilatticeSup X] {x y v r : X}

/-- With unique remainders and products, the remainder of `x` in `y` is part of everything that sums
with `x` to `y`. -/
theorem UniqueAdditiveRemainder.le_of_sup_eq (hU : UniqueAdditiveRemainder X) (hP : Products X)
    (hr : ¬ Overlap r x) (hry : x ⊔ r = y) (hv : x ⊔ v = y) : r ≤ v := by
  have hxy : x < y := lt_of_le_of_ne (hry ▸ le_sup_left) fun h ↦
    hr (.of_le (h ▸ hry ▸ le_sup_right))
  suffices ∃ q ≤ v, ¬ Overlap q x ∧ x ⊔ q = y by
    obtain ⟨q, hq, h⟩ := this
    exact (hU hxy).unique ⟨hr, hry⟩ h ▸ hq
  by_cases ho : Overlap x v
  · obtain ⟨s, hs⟩ := hP ho
    have hsx : s ≤ x := hs.1 (by simp)
    have hsv : s < v := lt_of_le_of_ne (hs.1 (by simp)) fun h ↦
      hxy.ne (by rw [← hv, sup_eq_left.2 (h ▸ hsx)])
    obtain ⟨q, ⟨hq, hsq⟩, -⟩ := hU hsv
    refine ⟨q, hsq ▸ le_sup_right, fun ⟨t, htq, htx⟩ ↦ hq ⟨t, htq, hs.2 ?_⟩, ?_⟩
    · rintro _ (rfl | rfl)
      exacts [htx, htq.trans (hsq ▸ le_sup_right)]
    · rw [← hv, ← hsq, ← sup_assoc, sup_eq_left.2 hsx]
  · exact ⟨v, le_rfl, fun h ↦ ho h.symm, hv⟩

theorem UniqueAdditiveRemainder.filtration (hU : UniqueAdditiveRemainder X) (hP : Products X) :
    Filtration X := fun s y ⟨a₀, ha₀⟩ hy z hzy ↦ by
  by_contra! hno
  obtain hlt | rfl := hzy.lt_or_eq
  swap
  · exact hno a₀ ha₀ (Overlap.of_le (hy.1 ha₀)).symm
  obtain ⟨z', ⟨hz', hzz'⟩, -⟩ := hU hlt
  refine hz' (Overlap.of_le ((hzy.trans (hy.2 fun a ha ↦ ?_)))).symm
  by_contra hle
  -- a part `c` of `a` that overlaps neither `z` nor its remainder `z'`
  obtain ⟨c, hca, hc⟩ : ∃ c ≤ a, ¬ Overlap c z' := by
    by_cases ho : Overlap a z'
    · obtain ⟨b, hb⟩ := hP ho
      obtain ⟨c, ⟨hc, hbc⟩, -⟩ := hU (lt_of_le_of_ne (hb.1 (by simp)) fun h ↦
        hle (h ▸ hb.1 (by simp)) : b < a)
      have hca : c ≤ a := hbc ▸ le_sup_right
      refine ⟨c, hca, fun ⟨t, htc, htz⟩ ↦ hc ⟨t, htc, hb.2 ?_⟩⟩
      rintro _ (rfl | rfl)
      exacts [htc.trans hca, htz]
    · exact ⟨a, le_rfl, ho⟩
  have hcz : ¬ Overlap c z := fun ho ↦ hno a ha (ho.mono hca le_rfl).symm
  have hcy : c ≤ y := hca.trans (hy.1 ha)
  obtain ⟨c', ⟨hc', hcc'⟩, -⟩ := hU (lt_of_le_of_ne hcy fun h ↦
    hcz ⟨z, h ▸ hzy, le_rfl⟩)
  have key {u u' : X} (hu : u ⊔ u' = y) (hcu : ¬ Overlap c u') : u ⊔ c' = y := by
    have hle : u ⊔ c' ≤ y := sup_le (hu ▸ le_sup_left) (hcc' ▸ le_sup_right)
    by_contra hne
    obtain ⟨m, ⟨hm, hum⟩, -⟩ := hU (lt_of_le_of_ne hle hne)
    refine hcu ⟨m, hU.le_of_sup_eq hP hm hum ?_, hU.le_of_sup_eq hP hm hum ?_⟩
    · rw [sup_assoc, sup_comm c', hcc', sup_eq_right.2 (hu ▸ le_sup_left)]
    · rw [sup_right_comm, hu, sup_eq_left.2 (hcc' ▸ le_sup_right)]
  have h₁ : z' ≤ c' := hU.le_of_sup_eq hP hz' hzz' (key hzz' hc)
  have h₂ : z ≤ c' := hU.le_of_sup_eq hP (fun h ↦ hz' h.symm) (sup_comm z z' ▸ hzz')
    (key (sup_comm z z' ▸ hzz') hcz)
  exact hc' (Overlap.of_le (hcy.trans (hzz' ▸ sup_le h₂ h₁))).symm

/-- With least upper bounds, the remainder principle of [krifka-1998] axiomatizes classical
mereology. -/
theorem isClassical_iff_uniqueAdditiveRemainder : IsClassical X ↔
    (∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x) ∧ UniqueAdditiveRemainder X := by
  refine ⟨fun h ↦ ⟨h.exists_isLUB, h.remainder.uniqueAdditiveRemainder⟩, fun ⟨hL, hU⟩ ↦
    isClassical_iff_filtration.2 ⟨hL, hU.additiveRemainder.weak, hU.filtration fun x y hxy ↦ ?_⟩⟩
  obtain ⟨p, hp⟩ := hL {z | z ≤ x ∧ z ≤ y} hxy
  exact ⟨p, by rintro _ (rfl | rfl); exacts [hp.2 fun _ h ↦ h.1, hp.2 fun _ h ↦ h.2],
    fun w hw ↦ hp.1 ⟨hw (by simp), hw (by simp)⟩⟩

/-- A finite join-semilattice with unique remainders is a classical mereology. -/
theorem UniqueAdditiveRemainder.isClassical [Finite X] (hU : UniqueAdditiveRemainder X) :
    IsClassical X :=
  isClassical_iff_uniqueAdditiveRemainder.2 ⟨fun s hs ↦
    have hs' : s.toFinite.toFinset.Nonempty := by simpa using hs
    ⟨s.toFinite.toFinset.sup' hs' id, fun _ hy ↦ Finset.le_sup' id (by simpa using hy),
      fun _ hu ↦ Finset.sup'_le hs' id fun _ hy ↦ hu (by simpa using hy)⟩, hU⟩

end UniqueAdditiveRemainder

end Mereology
