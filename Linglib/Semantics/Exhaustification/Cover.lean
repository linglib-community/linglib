module

public import Linglib.Semantics.Exhaustification.InnocentInclusion

/-!
# Exhaustifying a prejacent that its alternatives cover

A prejacent `φ` is covered by a family of alternatives `x i` when it entails their disjunction,
`φ ⊆ ⋃ i, x i`. The members of the family then cannot all be denied together with `φ`. When each
of them can be the only one that is true, none is innocently excludable, and when they are also
jointly consistent with `φ`, exhaustification by `exhII` conjoins them.

Free choice is the case where `φ` is a possibility modal over a disjunction and the `x i` are the
modal over each disjunct. There `φ` is equivalent to the disjunction of the `x i`, but only the
entailment is used. A conditional with a disjunctive antecedent, evaluated at the closest worlds
of a total similarity order, entails the disjunction of its simplifications without being
equivalent to it.

## Main results

* `Exhaustification.IE_insert_range_union`, `Exhaustification.II_insert_range_union`: with further
  alternatives `C`, exactly the members of `C` are innocently excludable, and the covering family
  is innocently includable.
* `Exhaustification.exhII_insert_range_union`: the family is conjoined and `C` is denied.
* `Exhaustification.exhII_insert_range`: with no further alternatives, the family is conjoined.
* `Exhaustification.exhII_pair`: the case of two covering alternatives and one further one.
* `Exhaustification.exhII_pair_inter`: when the further alternative is the conjunction of the two,
  it is denied and the two are not asserted.
* `Exhaustification.exhII_quantified`: a disjunction under a quantifier, with alternatives that
  weaken the quantifier, gives universal free choice.

## References

* [fox-2007]
* [bar-lev-fox-2020]
-/

@[expose] public section

namespace Exhaustification

variable {World ι : Type*} {φ : Set World}

/-! ### Covering families -/

section Family

variable {x : ι → Set World} {C : Set (Set World)}

theorem isMinimalCover_insert_range_union (hcov : φ ⊆ ⋃ i, x i) {v : ι → World}
    (hv : ∀ i, v i ∈ φ) (hvx : ∀ i j, v i ∈ x j → j = i) (hvC : ∀ i, ∀ c ∈ C, v i ∉ c) :
    IsMinimalCover (insert φ (Set.range x ∪ C)) φ (Set.range v) := by
  refine ⟨Set.forall_mem_range.2 hv, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hw)
    refine ⟨v i, ⟨i, rfl⟩, altLE_iff.2 ?_⟩
    rintro _ (rfl | ⟨j, rfl⟩ | hc) h
    exacts [hw, hvx i j h ▸ hi, absurd h (hvC i _ hc)]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov (hv j))
    obtain rfl := hvx j k hk
    exact hvx i k (altLE_iff.1 h _ (.inr (.inl ⟨k, rfl⟩)) hk) ▸ .refl _ _

/-- When each member of a covering family can be the only true alternative, the innocently
excludable alternatives are those outside the family. -/
theorem IE_insert_range_union (hφ : φ.Nonempty) (hcov : φ ⊆ ⋃ i, x i)
    (hsep : ∀ i, ∃ w ∈ φ, (∀ j, w ∈ x j → j = i) ∧ ∀ c ∈ C, w ∉ c) :
    IE (insert φ (Set.range x ∪ C)) φ = C := by
  choose v hv hvx hvC using hsep
  have hM := isMinimalCover_insert_range_union hcov hv hvx hvC
  have hx (i) : v i ∈ x i := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (hv i))
    exact hvx i j hj ▸ hj
  obtain ⟨w, hw⟩ := hφ
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcov hw)
  ext q
  refine ⟨fun hq ↦ ?_, fun hq ↦ (hM.mem_IE_iff (.inr (.inr hq))).2
    (Set.forall_mem_range.2 fun i ↦ hvC i q hq)⟩
  have h := Set.forall_mem_range.1 ((hM.mem_IE_iff hq.1).1 hq)
  obtain rfl | ⟨j, rfl⟩ | hc := hq.1
  exacts [absurd (hv i) (h i), absurd (hx j) (h j), hc]

variable (hcov : φ ⊆ ⋃ i, x i) (hsep : ∀ i, ∃ w ∈ φ, (∀ j, w ∈ x j → j = i) ∧ ∀ c ∈ C, w ∉ c)
  (h : ((φ ∩ ⋂ i, x i) \ ⋃₀ C).Nonempty)
include hcov hsep h

theorem cell_insert_range_union :
    cell (insert φ (Set.range x ∪ C)) φ = (φ ∩ ⋂ i, x i) \ ⋃₀ C := by
  have hIE := IE_insert_range_union (h.mono (Set.sdiff_subset.trans Set.inter_subset_left))
    hcov hsep
  obtain ⟨w₀, ⟨hw₀, hw₀x⟩, hw₀C⟩ := h
  ext w
  rw [mem_cell, hIE]
  constructor
  · rintro ⟨hw, hC, hx⟩
    exact ⟨⟨hw, Set.mem_iInter.2 fun i ↦ hx _ (.inr (.inl ⟨i, rfl⟩))
      fun hi ↦ hw₀C ⟨_, hi, Set.mem_iInter.1 hw₀x i⟩⟩, fun ⟨c, hc, hwc⟩ ↦ hC c hc hwc⟩
  · rintro ⟨⟨hw, hx⟩, hC⟩
    refine ⟨hw, fun c hc hwc ↦ hC ⟨c, hc, hwc⟩, ?_⟩
    rintro _ (rfl | ⟨i, rfl⟩ | hc) hn
    exacts [hw, Set.mem_iInter.1 hx i, absurd hc hn]

/-- When the covering family is jointly consistent with the prejacent and the denial of `C`, its
members and the prejacent are the innocently includable alternatives. -/
theorem II_insert_range_union :
    II (insert φ (Set.range x ∪ C)) φ = insert φ (Set.range x) := by
  have hIE := IE_insert_range_union (h.mono (Set.sdiff_subset.trans Set.inter_subset_left))
    hcov hsep
  ext r
  rw [mem_II_iff_of_cell_nonempty (cell_insert_range_union hcov hsep h ▸ h), hIE]
  obtain ⟨w₀, ⟨hw₀, hw₀x⟩, hw₀C⟩ := h
  refine ⟨fun ⟨hr, hn⟩ ↦ hr.imp_right fun hr ↦ hr.resolve_right hn, ?_⟩
  rintro (rfl | ⟨i, rfl⟩)
  · exact ⟨.inl rfl, fun hr ↦ hw₀C ⟨_, hr, hw₀⟩⟩
  · exact ⟨.inr (.inl ⟨i, rfl⟩), fun hr ↦ hw₀C ⟨_, hr, Set.mem_iInter.1 hw₀x i⟩⟩

/-- A covering family of alternatives is conjoined and the other alternatives are denied. -/
theorem exhII_insert_range_union :
    exhᴵᴱ⁺ᴵᴵ (insert φ (Set.range x ∪ C)) φ = (φ ∩ ⋂ i, x i) \ ⋃₀ C := by
  have hcell := cell_insert_range_union hcov hsep h
  rw [exhII_eq_cell_of_cell_nonempty _ _ (hcell ▸ h), hcell]

omit hsep h in
/-- A covering family of alternatives is conjoined. -/
theorem exhII_insert_range (hsep : ∀ i, ∃ w ∈ φ, ∀ j, w ∈ x j → j = i)
    (h : (φ ∩ ⋂ i, x i).Nonempty) : exhᴵᴱ⁺ᴵᴵ (insert φ (Set.range x)) φ = φ ∩ ⋂ i, x i := by
  simpa using exhII_insert_range_union (C := ∅) hcov (by simpa using hsep) (by simpa using h)

end Family

/-! ### Two covering alternatives -/

section Pair

variable {p q c : Set World}

private theorem range_cond : Set.range (cond · p q) = {p, q} := by
  rw [Bool.range_eq]; exact Set.pair_comm q p

private theorem insert_pair_eq :
    ({φ, p, q, c} : Set (Set World)) = insert φ (Set.range (cond · p q) ∪ {c}) := by
  rw [range_cond, Set.insert_union, Set.singleton_union]

private theorem exists_cond (hq : (φ \ (q ∪ c)).Nonempty) (hp : (φ \ (p ∪ c)).Nonempty)
    (b : Bool) : ∃ w ∈ φ, (∀ b', w ∈ cond b' p q → b' = b) ∧
      ∀ a ∈ ({c} : Set (Set World)), w ∉ a := by
  obtain ⟨u, hu, hu'⟩ := hq
  obtain ⟨v, hv, hv'⟩ := hp
  cases b
  · exact ⟨v, hv, by simp_all⟩
  · exact ⟨u, hu, by simp_all⟩

/-- With two alternatives that cover the prejacent, only the further alternative is innocently
excludable. -/
theorem IE_pair (hcov : φ ⊆ p ∪ q) (hq : (φ \ (q ∪ c)).Nonempty) (hp : (φ \ (p ∪ c)).Nonempty) :
    IE {φ, p, q, c} φ = {c} := by
  rw [insert_pair_eq]
  exact IE_insert_range_union (hq.mono Set.sdiff_subset) (Set.union_eq_iUnion ▸ hcov)
    (exists_cond hq hp)

theorem II_pair (hcov : φ ⊆ p ∪ q) (hq : (φ \ (q ∪ c)).Nonempty) (hp : (φ \ (p ∪ c)).Nonempty)
    (h : ((φ ∩ p ∩ q) \ c).Nonempty) : II {φ, p, q, c} φ = {φ, p, q} := by
  rw [insert_pair_eq, II_insert_range_union (Set.union_eq_iUnion ▸ hcov) (exists_cond hq hp)
    (by rwa [← Set.inter_eq_iInter, Set.sUnion_singleton, ← Set.inter_assoc]), range_cond]

/-- Two alternatives that cover the prejacent are conjoined, and the further one is denied. -/
theorem exhII_pair (hcov : φ ⊆ p ∪ q) (hq : (φ \ (q ∪ c)).Nonempty)
    (hp : (φ \ (p ∪ c)).Nonempty) (h : ((φ ∩ p ∩ q) \ c).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {φ, p, q, c} φ = (φ ∩ p ∩ q) \ c := by
  have h' : (φ ∩ ⋂ b, cond b p q) \ ⋃₀ {c} = (φ ∩ p ∩ q) \ c := by
    rw [← Set.inter_eq_iInter, Set.sUnion_singleton, ← Set.inter_assoc]
  rw [insert_pair_eq, exhII_insert_range_union (Set.union_eq_iUnion ▸ hcov) (exists_cond hq hp)
    (h' ▸ h), h']

/-- Two alternatives that cover the prejacent, neither entailed by it, are conjoined when they are
jointly consistent with it. -/
theorem exhII_eq_inter_of_subset_union (hcov : φ ⊆ p ∪ q) (hp : (φ \ p).Nonempty)
    (hq : (φ \ q).Nonempty) (hpq : (φ ∩ p ∩ q).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {φ, p, q} φ = φ ∩ p ∩ q := by
  have h' : φ ∩ ⋂ b, cond b p q = φ ∩ p ∩ q := by
    rw [← Set.inter_eq_iInter, ← Set.inter_assoc]
  have hA : ({φ, p, q} : Set (Set World)) = insert φ (Set.range (cond · p q)) := by
    rw [range_cond]
  obtain ⟨u, hu, hu'⟩ := hq
  obtain ⟨v, hv, hv'⟩ := hp
  rw [hA, exhII_insert_range (Set.union_eq_iUnion ▸ hcov) ?_ (h' ▸ hpq), h']
  rintro (_ | _)
  · exact ⟨v, hv, by simp_all⟩
  · exact ⟨u, hu, by simp_all⟩

/-- A prejacent that entails the disjunction of two alternatives, is entailed by their
conjunction, and entails neither strengthens to their conjunction. -/
theorem exhII_eq_inter_of_inter_subset (hcov : φ ⊆ p ∪ q) (hsub : p ∩ q ⊆ φ) (hp : ¬ φ ⊆ p)
    (hq : ¬ φ ⊆ q) (hpq : (p ∩ q).Nonempty) : exhᴵᴱ⁺ᴵᴵ {φ, p, q} φ = p ∩ q := by
  have h : φ ∩ p ∩ q = p ∩ q := by rw [Set.inter_assoc, Set.inter_eq_right.2 hsub]
  rw [exhII_eq_inter_of_subset_union hcov (Set.sdiff_nonempty.2 hp) (Set.sdiff_nonempty.2 hq)
    (h ▸ hpq), h]

section Inter

variable (hcov : φ ⊆ p ∪ q) (hp : (φ \ p).Nonempty) (hq : (φ \ q).Nonempty)
include hcov hp hq

private theorem IE_pair_inter : IE {φ, p, q, p ∩ q} φ = {p ∩ q} :=
  IE_pair hcov (by rwa [Set.union_eq_left.2 Set.inter_subset_right])
    (by rwa [Set.union_eq_left.2 Set.inter_subset_left])

/-- When the further alternative is the conjunction of the two that cover the prejacent, it is
denied and neither of the two is asserted. -/
theorem exhII_pair_inter : exhᴵᴱ⁺ᴵᴵ {φ, p, q, p ∩ q} φ = φ \ (p ∩ q) := by
  have hIE : exhᴵᴱ {φ, p, q, p ∩ q} φ = φ \ (p ∩ q) := by
    ext w; simp [mem_exhIE_iff, IE_pair_inter hcov hp hq]
  obtain ⟨u, hu, hup⟩ := hp
  obtain ⟨v, hv, hvq⟩ := hq
  have hfin : (compl '' ({φ, p, q, p ∩ q} : Set (Set World))).Finite := Set.toFinite _
  have hcov' : φ \ (p ∩ q) ⊆ pᶜ ∪ qᶜ := fun w hw ↦ Set.compl_inter p q ▸ hw.2
  rw [exhII_eq_exhIE_compl, hIE, exhIE_eq_self_iff]
  rintro _ ha
  obtain ⟨a, rfl | rfl | rfl | rfl, rfl⟩ := ha.1
  · exact Set.disjoint_compl_right_iff_subset.2 Set.sdiff_subset
  · exact absurd ha (notMem_IE_of_subset_union _ _ hfin (by simp) (by simp) hcov'
      ⟨u, ⟨hu, fun h ↦ hup h.1⟩, not_not.2 ((hcov hu).resolve_left hup)⟩)
  · exact absurd ha (notMem_IE_of_subset_union _ _ hfin (by simp) (by simp)
      (Set.union_comm _ _ ▸ hcov')
      ⟨v, ⟨hv, fun h ↦ hvq h.2⟩, not_not.2 ((hcov hv).resolve_right hvq)⟩)
  · exact absurd ha (notMem_IE_of_phi_subset hfin (φ := φ \ (p ∩ q))
      ⟨u, hu, fun h ↦ hup h.1⟩ fun _ h ↦ h.2)

theorem cell_pair_inter : cell {φ, p, q, p ∩ q} φ = ∅ := by
  have hIE := IE_pair_inter hcov hp hq
  obtain ⟨u, hu, hup⟩ := hp
  obtain ⟨v, hv, hvq⟩ := hq
  refine Set.eq_empty_of_forall_notMem fun w ⟨_, hn, hi⟩ ↦ hn (p ∩ q) (by simp [hIE])
    ⟨hi p (by simp) fun h ↦ hvq ?_, hi q (by simp) fun h ↦ hup ?_⟩
  · exact Set.inter_eq_left.1 (hIE ▸ h : p ∈ ({p ∩ q} : Set (Set World))).symm
      ((hcov hv).resolve_right hvq)
  · exact Set.inter_eq_right.1 (hIE ▸ h : q ∈ ({p ∩ q} : Set (Set World))).symm
      ((hcov hu).resolve_left hup)

end Inter

end Pair

/-! ### Disjunction under a quantifier -/

section Quantified

variable {s₁ s₂ sb e e₁ e₂ eb : Set World}

/-- Exhaustifying a disjunction under a quantifier yields universal free choice. The alternatives
replace the disjunction by its disjuncts and their conjunction (`₁`, `₂`, and `b`) and the
quantifier by a weaker one (`e` for `s`), so that each strong alternative entails its weak
counterpart. The prejacent need not follow from `s₁`, but where only one weak disjunct alternative
holds it entails the strong one. -/
theorem exhII_quantified (hse₁ : s₁ ⊆ e₁) (hse₂ : s₂ ⊆ e₂) (hseb : sb ⊆ eb) (he₁ : e₁ ⊆ e)
    (he₂ : e₂ ⊆ e) (heb : eb ⊆ e₁ ∩ e₂) (hφ₁ : φ \ e₂ ⊆ s₁) (hφ₂ : φ \ e₁ ⊆ s₂)
    (h₁ : (φ \ e₂).Nonempty) (h₂ : (φ \ e₁).Nonempty)
    (h₃ : ((φ ∩ e₁ ∩ e₂) \ (s₁ ∪ s₂ ∪ eb)).Nonempty) (h : ((φ ∩ s₁ ∩ s₂) \ eb).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {φ, s₁, s₂, sb, e, e₁, e₂, eb} φ = (φ ∩ s₁ ∩ s₂) \ eb := by
  obtain ⟨w₁, h₁⟩ := h₁
  obtain ⟨w₂, h₂⟩ := h₂
  obtain ⟨w₃, h₃⟩ := h₃
  obtain ⟨w₀, h₀⟩ := h
  have hM : IsMinimalCover {φ, s₁, s₂, sb, e, e₁, e₂, eb} φ {w₁, w₂, w₃} := by
    refine ⟨?_, fun w hw ↦ ?_, ?_⟩ <;>
      simp only [altLE_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
        exists_eq_or_imp, exists_eq_left] <;> grind
  have hmem (w : World) : (∀ a ∈ ({φ, s₁, s₂, sb, e, e₁, e₂, eb} : Set (Set World)),
      (w ∈ a ↔ ∃ v ∈ ({w₁, w₂, w₃} : Set World), v ∈ a)) ↔ w ∈ (φ ∩ s₁ ∩ s₂) \ eb := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left]
    grind
  rw [hM.exhII_eq ⟨w₀, h₀.1.1.1, (hmem w₀).2 h₀⟩]
  ext w
  simp only [Set.mem_ofPred_eq, hmem]
  exact and_iff_right_of_imp fun h ↦ h.1.1.1

end Quantified

end Exhaustification
