module

public import Linglib.Semantics.Exhaustification.InnocentInclusion
public import Linglib.Semantics.Exhaustification.Family

/-!
# Exhaustifying a disjunction

Let `⋃ k, x k` be a disjunction whose disjuncts can each be exhaustified consistently, and suppose
that no disjunct entails strictly more of the alternatives than another. An alternative is then
innocently excludable exactly when no disjunct entails it. If it is consistent to assert the
alternatives that some disjunct entails and to deny the rest, that is what exhaustification by
`exhII` does.

We apply this to two sets of alternatives. The first is drawn from the closure of a finite family
of propositions under disjunction. When each member of the family can hold alone, a disjunction of
some of them strengthens to its minterm, affirming its own disjuncts and denying the others, and
the disjunction of all of them strengthens to their conjunction. Against the disjunctions of a
fixed size `m` it strengthens to the proposition that at least `|I| + 1 - m` disjuncts hold.

The second is a family of alternatives `x i` that covers the prejacent, `φ ⊆ ⋃ i, x i`, so that
`φ` is the disjunction of the propositions `φ ∩ x i`. When each `x i` can be the only one that is
true, exhaustification conjoins them. Free choice is the case where `φ` is a possibility modal over
a disjunction and the `x i` are the modal over each disjunct. There `φ` is equivalent to the
disjunction of the `x i`, but only the entailment is used. A conditional with a disjunctive
antecedent, evaluated at the closest worlds of a total similarity order, entails the disjunction of
its simplifications without being equivalent to it.

## Main results

* `Exhaustification.mem_IE_iUnion_iff`, `Exhaustification.mem_II_iUnion_iff`: the innocently
  excludable alternatives to a disjunction are those no disjunct entails, and the innocently
  includable ones those some disjunct entails.
* `Exhaustification.exhII_iUnion`: the exhaustification of a disjunction.
* `Exhaustification.mem_IE_iUnion_iff_of_finite`: for finitely many disjuncts, with no condition on
  which alternatives they entail, only the disjuncts that entail the fewest matter.
* `Exhaustification.exhII_biUnion`: a disjunction of some members of a family strengthens to its
  minterm.
* `Exhaustification.exhII_supClosure`: against the closure of its disjuncts under disjunction, a
  disjunction strengthens to their conjunction.
* `Exhaustification.exhII_subDisjsOfCard`: against the disjunctions of `m` disjuncts it
  strengthens to at least `|I| + 1 - m` of them holding.
* `Exhaustification.iInter_subset_exhII_iff`: for alternatives within the closure, the
  conjunction of the disjuncts entails the exhaustification exactly when nothing is innocently
  excludable.
* `Exhaustification.mem_IE_iInter_of_insert`: once the conjunction of the disjuncts is added to
  the alternatives, it is innocently excludable.
* `Exhaustification.exhII_insert_range_union`: a covering family is conjoined, and the further
  alternatives are denied.
* `Exhaustification.exhII_pair`: the case of two covering alternatives and one further one.
* `Exhaustification.exhII_pair_inter`: when the further alternative is the conjunction of the two,
  it is denied and the two are not asserted.
* `Exhaustification.exhII_quantified`: a disjunction under a quantifier, with alternatives that
  weaken the quantifier, gives universal free choice.

## References

* [fox-2007]
* [bar-lev-fox-2020]
* [bar-lev-2021]
-/

@[expose] public section

namespace Exhaustification

variable {World ι κ : Type*} {A : Set (Set World)} {φ q : Set World}

/-! ### Disjunctions of exhaustifiable disjuncts -/

section Union

variable {x : κ → Set World}

private theorem isMinimalCover_image {v : κ → World} (hv : ∀ k, v k ∈ exh A (x k)) {s : Set κ}
    (hs : ∀ k, ∃ l ∈ s, ∀ a ∈ A, x l ⊆ a → x k ⊆ a)
    (hmin : ∀ k ∈ s, ∀ l ∈ s, (∀ a ∈ A, x k ⊆ a → x l ⊆ a) → ∀ a ∈ A, x l ⊆ a → x k ⊆ a) :
    IsMinimalCover A (⋃ k, x k) (v '' s) := by
  have hle (k l) : (v k ≤ₐ[A] v l) ↔ ∀ a ∈ A, x k ⊆ a → x l ⊆ a := altLE_iff.trans <|
    forall₂_congr fun a ha ↦ by
      rw [subset_iff_mem_of_mem_exh (hv k) ha, subset_iff_mem_of_mem_exh (hv l) ha]
  refine ⟨?_, fun w hw ↦ ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    exact Set.mem_iUnion.2 ⟨k, (hv k).1⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hw
    obtain ⟨l, hl, hlk⟩ := hs k
    exact ⟨v l, ⟨l, hl, rfl⟩, ((hle l k).2 hlk).trans ((mem_exh_iff_forall_le.1 (hv k)).2 w hk)⟩
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ h
    exact (hle k l).2 (hmin l hl k hk ((hle l k).1 h))

/-- For finitely many disjuncts, each consistently exhaustifiable, an alternative is innocently
excludable exactly when it is not entailed by any of the disjuncts that entail the fewest
alternatives. -/
theorem mem_IE_iUnion_iff_of_finite [Finite κ] (hx : ∀ k, (exh A (x k)).Nonempty) (hq : q ∈ A) :
    q ∈ IE A (⋃ k, x k) ↔
      ∀ k, MinimalFor (fun _ ↦ True) (fun k ↦ {a ∈ A | x k ⊆ a}) k → ¬ x k ⊆ q := by
  choose v hv using hx
  have hent (k l) : ({a ∈ A | x k ⊆ a} ≤ {a ∈ A | x l ⊆ a}) ↔ ∀ a ∈ A, x k ⊆ a → x l ⊆ a :=
    ⟨fun h a ha hk ↦ (h ⟨ha, hk⟩).2, fun h a ha ↦ ⟨ha.1, h a ha.1 ha.2⟩⟩
  have hM := isMinimalCover_image hv
    (s := {k | MinimalFor (fun _ ↦ True) (fun k ↦ {a ∈ A | x k ⊆ a}) k})
    (fun k ↦ by
      obtain ⟨l, hlk, hl⟩ := (Set.toFinite {l | ∀ a ∈ A, x l ⊆ a → x k ⊆ a}).exists_minimalFor
        (fun k ↦ {a ∈ A | x k ⊆ a}) _ ⟨k, fun _ _ ↦ id⟩
      exact ⟨l, ⟨trivial, fun j _ hj ↦
        hl (fun a ha h ↦ hlk a ha ((hent j l).1 hj a ha h)) hj⟩, hlk⟩)
    (fun k _ l hl h ↦ (hent l k).1 (hl.2 trivial ((hent k l).2 h)))
  rw [hM.mem_IE_iff hq, Set.forall_mem_image]
  exact forall₂_congr fun k _ ↦ not_congr (subset_iff_mem_of_mem_exh (hv k) hq).symm

/-- If nothing in `A` is innocently excludable from a disjunction of finitely many exhaustifiable
disjuncts, then nothing in `A` is once further alternatives are added. -/
theorem notMem_IE_union_iUnion [Finite κ] {B : Set (Set World)}
    (hx : ∀ k, (exh (A ∪ B) (x k)).Nonempty) (h : ∀ a, a ∉ IE A (⋃ k, x k)) (hq : q ∈ A) :
    q ∉ IE (A ∪ B) (⋃ k, x k) := by
  have hA (k) : (exh A (x k)).Nonempty :=
    let ⟨w, hw, hwA⟩ := hx k
    ⟨w, hw, fun a ha ↦ hwA a (.inl ha)⟩
  have h' := h q
  rw [mem_IE_iUnion_iff_of_finite hA hq] at h'
  rw [mem_IE_iUnion_iff_of_finite hx (.inl hq)]
  push Not at h' ⊢
  obtain ⟨k, hk, hkq⟩ := h'
  let F (k : κ) : Set (Set World) := {a ∈ A ∪ B | x k ⊆ a}
  obtain ⟨l, hlk, hl⟩ := (Set.toFinite {l | F l ≤ F k}).exists_minimalFor F _ ⟨k, le_refl (F k)⟩
  exact ⟨l, ⟨trivial, fun j _ hj ↦ hl (hj.trans hlk) hj⟩,
    (hk.2 trivial (fun a ha ↦ ⟨ha.1, (hlk ⟨.inl ha.1, ha.2⟩).2⟩) ⟨hq, hkq⟩).2⟩

variable (hx : ∀ k, (exh A (x k)).Nonempty)
  (hmin : ∀ k l, (∀ a ∈ A, x k ⊆ a → x l ⊆ a) → ∀ a ∈ A, x l ⊆ a → x k ⊆ a)
include hx hmin

/-- An alternative to a disjunction is innocently excludable exactly when no disjunct entails it,
provided that each disjunct is consistently exhaustifiable and none entails strictly more
alternatives than another. -/
theorem mem_IE_iUnion_iff (hq : q ∈ A) : q ∈ IE A (⋃ k, x k) ↔ ∀ k, ¬ x k ⊆ q := by
  choose v hv using hx
  have hM := isMinimalCover_image (s := Set.univ) hv (fun k ↦ ⟨k, trivial, fun _ _ ↦ id⟩)
    fun k _ l _ ↦ hmin k l
  rw [hM.mem_IE_iff hq, Set.image_univ, Set.forall_mem_range]
  exact forall_congr' fun k ↦ not_congr (subset_iff_mem_of_mem_exh (hv k) hq).symm

theorem cell_iUnion :
    cell A (⋃ k, x k) = {w | w ∈ ⋃ k, x k ∧ ∀ a ∈ A, (w ∈ a ↔ ∃ k, x k ⊆ a)} := by
  rw [cell_eq_of_iff A _ fun a ha ↦ mem_IE_iUnion_iff hx hmin ha]
  simp

variable (hne : ∃ w ∈ ⋃ k, x k, ∀ a ∈ A, (w ∈ a ↔ ∃ k, x k ⊆ a))
include hne

/-- The innocently includable alternatives to a disjunction are those some disjunct entails, when
they can be true together with the others false. -/
theorem mem_II_iUnion_iff : q ∈ II A (⋃ k, x k) ↔ q ∈ A ∧ ∃ k, x k ⊆ q := by
  rw [mem_II_iff_of_cell_nonempty (cell_iUnion hx hmin ▸ hne)]
  exact and_congr_right fun hq ↦ by rw [mem_IE_iUnion_iff hx hmin hq]; push Not; rfl

/-- Exhaustifying a disjunction asserts the alternatives some disjunct entails and denies the
others. -/
theorem exhII_iUnion :
    exhᴵᴱ⁺ᴵᴵ A (⋃ k, x k) = {w | w ∈ ⋃ k, x k ∧ ∀ a ∈ A, (w ∈ a ↔ ∃ k, x k ⊆ a)} := by
  rw [exhII_eq_cell_of_cell_nonempty _ _ (cell_iUnion hx hmin ▸ hne), cell_iUnion hx hmin]

end Union

/-! ### Alternatives among the disjunctions of a family -/

section Family

variable {I S T : Finset ι} {p : ι → Set World}

/-- A disjunct that can hold alone is consistently exhaustifiable against the disjunctions. -/
theorem IrredundantOn.exh_nonempty (h : IrredundantOn ↑I p) (hA : A ⊆ supClosure (p '' I)) {i : ι}
    (hi : i ∈ I) : (exh A (p i)).Nonempty := by
  obtain ⟨w, hw⟩ := irredundantOn_iff.1 h i hi
  refine ⟨w, (hw i hi).2 rfl, fun a ha hwa ↦ ?_⟩
  obtain ⟨S, -, hS, rfl⟩ := Set.mem_supClosure_image.1 (hA ha)
  obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.1 hwa
  exact (hw j (hS hj)).1 hwj ▸ Set.subset_biUnion_of_mem (u := p) hj

section Disjuncts

variable (h : IrredundantOn ↑I p) (hA : A ⊆ supClosure (p '' I)) (hp : ∀ i ∈ I, p i ∈ A)
  (hT : T ⊆ I)
include h hp hT

private theorem entails_of_entails (k l : T) (hkl : ∀ a ∈ A, p k ⊆ a → p l ⊆ a) :
    ∀ a ∈ A, p l ⊆ a → p k ⊆ a := by
  have := (h.subset_biUnion_iff (hT l.2) (Finset.singleton_subset_iff.2 (hT k.2))).1
    (by simpa using hkl _ (hp k (hT k.2)) subset_rfl)
  rw [Finset.mem_singleton] at this
  exact fun _ _ ha ↦ this ▸ ha

include hA

/-- A disjunction is innocently excludable against another exactly when the two share no
disjunct. -/
theorem mem_IE_biUnion_iff (hS : S ⊆ I) (hSA : ⋃ i ∈ S, p i ∈ A) :
    (⋃ i ∈ S, p i) ∈ IE A (⋃ i ∈ T, p i) ↔ Disjoint S T := by
  have := mem_IE_iUnion_iff (fun k : T ↦ h.exh_nonempty hA (hT k.2))
    (entails_of_entails h hp hT) hSA
  rw [Set.iUnion_subtype (· ∈ T) fun i ↦ p i] at this
  rw [this, disjoint_comm, Finset.disjoint_left, Subtype.forall]
  exact forall₂_congr fun i hi ↦ not_congr (h.subset_biUnion_iff (hT hi) hS)

/-- Exhaustifying a disjunction of some members of a family affirms its disjuncts and denies the
others. -/
theorem exhII_biUnion (hne : T.Nonempty) (hw : (minterm I p T).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ A (⋃ i ∈ T, p i) = minterm I p T := by
  have key : {w | w ∈ ⋃ k : T, p k ∧ ∀ a ∈ A, (w ∈ a ↔ ∃ k : T, p k ⊆ a)} = minterm I p T := by
    ext w
    refine ⟨fun ⟨_, hwA⟩ i hi ↦ ?_, fun hwT ↦ ⟨?_, fun a ha ↦ ?_⟩⟩
    · have := fun k : T ↦ h.subset_biUnion_iff (hT k.2) (Finset.singleton_subset_iff.2 hi)
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at this
      simp [hwA _ (hp i hi), this]
    · obtain ⟨i, hi⟩ := hne
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, (hwT i (hT hi)).2 hi⟩
    · obtain ⟨S, -, hS, rfl⟩ := Set.mem_supClosure_image.1 (hA ha)
      simp only [h.subset_biUnion_iff (hT (Subtype.prop _)) hS, Set.mem_iUnion₂, Subtype.exists]
      exact ⟨fun ⟨j, hj, hwj⟩ ↦ ⟨j, (hwT j (hS hj)).1 hwj, hj⟩,
        fun ⟨j, hjT, hj⟩ ↦ ⟨j, hj, (hwT j (hT hjT)).2 hjT⟩⟩
  have := exhII_iUnion (fun k : T ↦ h.exh_nonempty hA (hT k.2)) (entails_of_entails h hp hT)
    (key ▸ hw :)
  rwa [key, Set.iUnion_subtype (· ∈ T) fun i ↦ p i] at this

end Disjuncts

/-- In an independent family, exhaustifying a disjunction over the closure of all the disjuncts
under disjunction gives its minterm. -/
theorem IsIndependentFamily.exhII_supClosure_biUnion (h : IsIndependentFamily I p) (hT : T ⊆ I)
    (hne : T.Nonempty) : exhᴵᴱ⁺ᴵᴵ (supClosure (p '' I)) (⋃ i ∈ T, p i) = minterm I p T :=
  exhII_biUnion (h.separating (hne.mono hT)).single subset_rfl
    (fun _ hi ↦ subset_supClosure (Set.mem_image_of_mem p hi)) hT hne (h T hT)

theorem notMem_IE_supClosure (h : IrredundantOn ↑I p) :
    q ∉ IE (supClosure (p '' I)) (⋃ i ∈ I, p i) := by
  intro hq
  obtain ⟨S, hne, hS, rfl⟩ := Set.mem_supClosure_image.1 hq.1
  have := (mem_IE_biUnion_iff h subset_rfl
    (fun _ hi ↦ subset_supClosure (Set.mem_image_of_mem p hi)) subset_rfl hS hq.1).1 hq
  exact hne.ne_empty (Finset.disjoint_self_iff_empty S |>.1 (this.mono_right hS))

/-- Exhaustifying a disjunction of separated disjuncts over its closure under disjunction gives
their conjunction. -/
theorem exhII_supClosure (h : Separating I p) (hI : I.Nonempty) :
    exhᴵᴱ⁺ᴵᴵ (supClosure (p '' I)) (⋃ i ∈ I, p i) = ⋂ i ∈ I, p i := by
  obtain ⟨w, hw⟩ := h.all
  rw [exhII_biUnion h.single subset_rfl (fun _ hi ↦ subset_supClosure (Set.mem_image_of_mem p hi))
    subset_rfl hI ⟨w, fun i hi ↦ iff_of_true (hw i hi) hi⟩, minterm_self]

section NoExclusion

variable (hA : A ⊆ supClosure (p '' I)) (hI : I.Nonempty) (hall : ∃ w, ∀ i ∈ I, w ∈ p i)
include hA hI hall

theorem cell_nonempty_of_forall_notMem_IE
    (hIE : ∀ a, a ∉ IE A (⋃ i ∈ I, p i)) : (cell A (⋃ i ∈ I, p i)).Nonempty :=
  let ⟨w, hw⟩ := hall
  let ⟨i, hi⟩ := hI
  ⟨w, Set.mem_biUnion hi (hw i hi), fun a ha ↦ absurd ha (hIE a),
    fun _ hr _ ↦ mem_of_mem_supClosure_image hw (hA hr)⟩

theorem mem_II_iff_of_forall_notMem_IE (hIE : ∀ a, a ∉ IE A (⋃ i ∈ I, p i)) :
    q ∈ II A (⋃ i ∈ I, p i) ↔ q ∈ A := by
  rw [mem_II_iff_of_cell_nonempty (cell_nonempty_of_forall_notMem_IE hA hI hall hIE)]
  exact and_iff_left (hIE q)

/-- When no alternative among the disjunctions is innocently excludable, exhaustification
asserts them all. -/
theorem exhII_eq_inter_sInter (hIE : ∀ q, q ∉ IE A (⋃ i ∈ I, p i)) :
    exhᴵᴱ⁺ᴵᴵ A (⋃ i ∈ I, p i) = (⋃ i ∈ I, p i) ∩ ⋂₀ A := by
  rw [exhII_eq_cell_of_cell_nonempty _ _
    (cell_nonempty_of_forall_notMem_IE hA hI hall hIE)]
  ext w
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Set.mem_sInter.2 fun r hr ↦ h.2 r hr (hIE r),
    fun h ↦ ⟨fun q hq ↦ absurd hq (hIE q), fun r hr _ ↦ Set.mem_sInter.1 h r hr⟩⟩

/-- Exhaustifying over some of the disjunctions is entailed by the conjunction of the disjuncts
exactly when none of them is innocently excludable. -/
theorem iInter_subset_exhII_iff :
    ⋂ i ∈ I, p i ⊆ exhᴵᴱ⁺ᴵᴵ A (⋃ i ∈ I, p i) ↔
      ∀ q, q ∉ IE A (⋃ i ∈ I, p i) := by
  refine ⟨fun h q hq ↦ ?_, fun hIE ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hall
    exact (h (Set.mem_iInter₂.2 hw)).2.1 q hq (mem_of_mem_supClosure_image hw (hA hq.1))
  · rw [exhII_eq_inter_sInter hA hI hall hIE]
    obtain ⟨i, hi⟩ := hI
    exact fun w hw ↦ ⟨Set.mem_biUnion hi (Set.mem_iInter₂.1 hw i hi), Set.mem_sInter.2 fun r hr ↦
      mem_of_mem_supClosure_image (fun i hi ↦ Set.mem_iInter₂.1 hw i hi) (hA hr)⟩

end NoExclusion

/-- Two sets of sub-disjunctions that each make nothing innocently excludable make nothing
innocently excludable together. -/
theorem notMem_IE_union {B : Set (Set World)} (h : IrredundantOn ↑I p)
    (hA : A ⊆ supClosure (p '' I)) (hB : B ⊆ supClosure (p '' I))
    (hIEA : ∀ a, a ∉ IE A (⋃ i ∈ I, p i)) (hIEB : ∀ a, a ∉ IE B (⋃ i ∈ I, p i)) (q : Set World) :
    q ∉ IE (A ∪ B) (⋃ i ∈ I, p i) := by
  have hx (k : I) : (exh (A ∪ B) (p k)).Nonempty := h.exh_nonempty (Set.union_subset hA hB) k.2
  rw [← Set.iUnion_subtype (· ∈ I) fun i ↦ p i] at hIEA hIEB ⊢
  intro hq
  rcases hq.1 with hqA | hqB
  · exact notMem_IE_union_iUnion hx hIEA hqA hq
  · rw [Set.union_comm] at hx hq
    exact notMem_IE_union_iUnion hx hIEB hqB hq

/-- Exhaustifying over the disjunctions of `m` disjuncts gives "at least `|I| + 1 - m` of them
hold". -/
theorem exhII_subDisjsOfCard [DecidableEq ι] [∀ w i, Decidable (w ∈ p i)] (h : Separating I p)
    {m : ℕ} (hm : 0 < m) (hmI : m ≤ I.card) :
    exhᴵᴱ⁺ᴵᴵ (subDisjsOfCard I p m) (⋃ i ∈ I, p i) = atLeastTrue I p (I.card + 1 - m) := by
  have hI : I.Nonempty := Finset.card_pos.1 (by omega)
  have hA := subDisjsOfCard_subset_supClosure (p := p) hI hm
  have hmin (k l : I) (hkl : ∀ a ∈ subDisjsOfCard I p m, p k ⊆ a → p l ⊆ a) :
      ∀ a ∈ subDisjsOfCard I p m, p l ⊆ a → p k ⊆ a := by
    rintro _ (rfl | ⟨S, hS, hcard, rfl⟩) hl
    · exact Set.subset_biUnion_of_mem (u := p) k.2
    rw [h.single.subset_biUnion_iff l.2 hS] at hl
    rw [h.single.subset_biUnion_iff k.2 hS]
    by_contra hk
    obtain ⟨R, hkR, hR, hRcard⟩ := Finset.exists_subsuperset_card_eq (n := m)
      (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨fun he ↦ hk (he ▸ hl), k.2⟩) :
        {(k : ι)} ⊆ I.erase l) (by rwa [Finset.card_singleton]) (by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS, fun he ↦ hk (he ▸ k.2)⟩)
          rw [Finset.card_erase_of_mem l.2]; omega)
    have hRI := hR.trans (Finset.erase_subset _ _)
    exact Finset.notMem_erase _ _ (hR ((h.single.subset_biUnion_iff l.2 hRI).1
      (hkl _ (.inr ⟨R, hRI, hRcard, rfl⟩)
        (Set.subset_biUnion_of_mem (u := p) (by simpa using hkR)))))
  have hent (a) (ha : a ∈ subDisjsOfCard I p m) : ∃ k : I, p k ⊆ a := by
    obtain ⟨S, ⟨i, hi⟩, hS, rfl⟩ := Set.mem_supClosure_image.1 (hA ha)
    exact ⟨⟨i, hS hi⟩, Set.subset_biUnion_of_mem (u := p) hi⟩
  have key : {w | w ∈ ⋃ k : I, p k ∧ ∀ a ∈ subDisjsOfCard I p m, (w ∈ a ↔ ∃ k : I, p k ⊆ a)} =
      atLeastTrue I p (I.card + 1 - m) := by
    ext w
    have hc := forall_card_eq_exists_mem_iff (m := m) (Finset.filter_subset (w ∈ p ·) I)
    have h2 : w ∈ atLeastTrue I p (I.card + 1 - m) ↔ I.card < m + (I.filter (w ∈ p ·)).card := by
      change _ ≤ (I.filter (w ∈ p ·)).card ↔ _; omega
    rw [h2, ← hc]
    simp only [Set.mem_ofPred_eq, Finset.mem_filter]
    refine ⟨fun ⟨_, hw⟩ S hS hcard ↦ ?_, fun hw ↦ ?_⟩
    · have hSA : ⋃ i ∈ S, p i ∈ subDisjsOfCard I p m := .inr ⟨S, hS, hcard, rfl⟩
      obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 ((hw _ hSA).2 (hent _ hSA))
      exact ⟨i, hi, hS hi, hwi⟩
    · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := I) (n := m) hmI
      obtain ⟨i, hi, hiI, hwi⟩ := hw S hS hcard
      refine ⟨Set.mem_iUnion.2 ⟨⟨i, hiI⟩, hwi⟩, fun a ha ↦ iff_of_true ?_ (hent a ha)⟩
      obtain rfl | ⟨S', hS', hcard', rfl⟩ := ha
      · exact Set.mem_biUnion hiI hwi
      · obtain ⟨j, hj, _, hwj⟩ := hw S' hS' hcard'
        exact Set.mem_biUnion hj hwj
  obtain ⟨w, hw⟩ := h.all
  have hwn : w ∈ atLeastTrue I p (I.card + 1 - m) := by
    change _ ≤ (I.filter (w ∈ p ·)).card
    rw [Finset.filter_true_of_mem hw]; omega
  have := exhII_iUnion (fun k : I ↦ h.single.exh_nonempty hA k.2) hmin
    (key.symm ▸ ⟨w, hwn⟩ : Set.Nonempty {w | w ∈ ⋃ k : I, p k ∧ _})
  rwa [key, Set.iUnion_subtype (· ∈ I) fun i ↦ p i] at this

/-- Once the conjunction of the disjuncts joins their closure under disjunction, it is innocently
excludable. -/
theorem mem_IE_iInter_of_insert (h : IrredundantOn ↑I p) (h2 : 2 ≤ I.card) :
    (⋂ i ∈ I, p i) ∈ IE (insert (⋂ i ∈ I, p i) (supClosure (p '' I))) (⋃ i ∈ I, p i) := by
  have hnot (k : I) {w : World} (hw : ∀ j ∈ I, w ∈ p j ↔ j = k) : w ∉ ⋂ i ∈ I, p i := fun hall ↦ by
    obtain ⟨j, hj, hjk⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) k
    exact hjk ((hw j hj).1 (Set.mem_iInter₂.1 hall j hj))
  have hsub (k : I) : ¬ p k ⊆ ⋂ i ∈ I, p i := fun hk ↦
    let ⟨_, hw⟩ := irredundantOn_iff.1 h k k.2
    hnot k hw (hk ((hw k k.2).2 rfl))
  have hmem (i) (hi : i ∈ I) : p i ∈ insert (⋂ i ∈ I, p i) (supClosure (p '' I)) :=
    .inr (subset_supClosure (Set.mem_image_of_mem p hi))
  have hx (k : I) : (exh (insert (⋂ i ∈ I, p i) (supClosure (p '' I))) (p k)).Nonempty := by
    obtain ⟨w, hw⟩ := irredundantOn_iff.1 h k k.2
    refine ⟨w, (hw k k.2).2 rfl, ?_⟩
    rintro a (rfl | ha) hwa
    · exact absurd hwa (hnot k hw)
    · obtain ⟨S, -, hS, rfl⟩ := Set.mem_supClosure_image.1 ha
      obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.1 hwa
      exact (hw j (hS hj)).1 hwj ▸ Set.subset_biUnion_of_mem (u := p) hj
  have := (mem_IE_iUnion_iff hx (entails_of_entails h hmem subset_rfl) (.inl rfl)).2 hsub
  rwa [Set.iUnion_subtype (· ∈ I) fun i ↦ p i] at this

end Family

/-! ### Covering families -/

section Cover

variable {x : ι → Set World} {C : Set (Set World)}
  (hcov : φ ⊆ ⋃ i, x i) (hsep : ∀ i, ∃ w ∈ φ, (∀ j, w ∈ x j → j = i) ∧ ∀ c ∈ C, w ∉ c)
include hcov hsep

/-- The prejacent restricted to a member of the family entails that member only. -/
private theorem inter_subset_iff (i j : ι) : φ ∩ x i ⊆ x j ↔ i = j := by
  obtain ⟨w, hw, hwx, -⟩ := hsep i
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov hw)
  exact ⟨fun hs ↦ (hwx j (hs ⟨hw, hwx k hk ▸ hk⟩)).symm, fun h ↦ h ▸ Set.inter_subset_right⟩

private theorem not_inter_subset (i : ι) {c : Set World} (hc : c ∈ C) : ¬ φ ∩ x i ⊆ c := by
  obtain ⟨w, hw, hwx, hwC⟩ := hsep i
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov hw)
  exact fun hs ↦ hwC c hc (hs ⟨hw, hwx k hk ▸ hk⟩)

private theorem exh_inter_nonempty (i : ι) :
    (exh (insert φ (Set.range x ∪ C)) (φ ∩ x i)).Nonempty := by
  obtain ⟨w, hw, hwx, hwC⟩ := hsep i
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov hw)
  refine ⟨w, ⟨hw, hwx k hk ▸ hk⟩, ?_⟩
  rintro _ (rfl | ⟨j, rfl⟩ | hc) hwa
  exacts [Set.inter_subset_left, hwx j hwa ▸ Set.inter_subset_right, absurd hwa (hwC _ hc)]

private theorem inter_entails (i j : ι)
    (hij : ∀ a ∈ insert φ (Set.range x ∪ C), φ ∩ x i ⊆ a → φ ∩ x j ⊆ a) :
    ∀ a ∈ insert φ (Set.range x ∪ C), φ ∩ x j ⊆ a → φ ∩ x i ⊆ a := by
  obtain rfl := (inter_subset_iff hcov hsep j i).1
    (hij _ (.inr (.inl ⟨i, rfl⟩)) Set.inter_subset_right)
  exact hij

/-- When each member of a covering family can be the only true alternative, the innocently
excludable alternatives are those outside the family. -/
theorem IE_insert_range_union (hφ : φ.Nonempty) : IE (insert φ (Set.range x ∪ C)) φ = C := by
  obtain ⟨w, hw⟩ := hφ
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcov hw)
  have hIE {q} (hq : q ∈ insert φ (Set.range x ∪ C)) :=
    mem_IE_iUnion_iff (exh_inter_nonempty hcov hsep) (inter_entails hcov hsep) hq
  rw [← Set.inter_iUnion, Set.inter_eq_left.2 hcov] at hIE
  ext q
  refine ⟨fun hq ↦ ?_, fun hq ↦ (hIE (.inr (.inr hq))).2 fun i ↦ not_inter_subset hcov hsep i hq⟩
  have h := (hIE hq.1).1 hq
  obtain rfl | ⟨j, rfl⟩ | hc := hq.1
  exacts [absurd Set.inter_subset_left (h i), absurd Set.inter_subset_right (h j), hc]

variable (h : ((φ ∩ ⋂ i, x i) \ ⋃₀ C).Nonempty)
include h

private theorem setOf_entailed_eq :
    {w | w ∈ ⋃ i, φ ∩ x i ∧ ∀ a ∈ insert φ (Set.range x ∪ C), (w ∈ a ↔ ∃ i, φ ∩ x i ⊆ a)} =
      (φ ∩ ⋂ i, x i) \ ⋃₀ C := by
  obtain ⟨w₀, ⟨hw₀, -⟩, -⟩ := h
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.1 (hcov hw₀)
  ext w
  simp only [← Set.inter_iUnion, Set.inter_eq_left.2 hcov, Set.mem_ofPred_eq,
    Set.forall_mem_insert, Set.mem_union, or_imp, forall_and, Set.forall_mem_range,
    inter_subset_iff hcov hsep, exists_eq, iff_true, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_sUnion, not_exists, not_and]
  refine ⟨fun ⟨hw, _, hx, hc⟩ ↦ ⟨⟨hw, hx⟩, fun c hc' hwc ↦ ?_⟩,
    fun ⟨⟨hw, hx⟩, hc⟩ ↦ ⟨hw, iff_of_true hw ⟨i₀, Set.inter_subset_left⟩, hx,
      fun c hc' ↦ iff_of_false (hc c hc') fun ⟨i, hi⟩ ↦ not_inter_subset hcov hsep i hc' hi⟩⟩
  obtain ⟨i, hi⟩ := (hc c hc').1 hwc
  exact not_inter_subset hcov hsep i hc' hi

/-- When the covering family is jointly consistent with the prejacent and the denial of `C`, its
members and the prejacent are the innocently includable alternatives. -/
theorem II_insert_range_union :
    II (insert φ (Set.range x ∪ C)) φ = insert φ (Set.range x) := by
  have hII {q} := mem_II_iUnion_iff (q := q) (exh_inter_nonempty hcov hsep)
    (inter_entails hcov hsep) (setOf_entailed_eq hcov hsep h ▸ h :)
  rw [← Set.inter_iUnion, Set.inter_eq_left.2 hcov] at hII
  obtain ⟨w₀, ⟨hw₀, -⟩, -⟩ := h
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.1 (hcov hw₀)
  ext q
  rw [hII]
  constructor
  · rintro ⟨rfl | hq | hc, i, hi⟩
    exacts [.inl rfl, .inr hq, absurd hi (not_inter_subset hcov hsep i hc)]
  · rintro (rfl | ⟨i, rfl⟩)
    exacts [⟨.inl rfl, i₀, Set.inter_subset_left⟩,
      ⟨.inr (.inl ⟨i, rfl⟩), i, Set.inter_subset_right⟩]

/-- A covering family of alternatives is conjoined and the other alternatives are denied. -/
theorem exhII_insert_range_union :
    exhᴵᴱ⁺ᴵᴵ (insert φ (Set.range x ∪ C)) φ = (φ ∩ ⋂ i, x i) \ ⋃₀ C := by
  have := exhII_iUnion (exh_inter_nonempty hcov hsep) (inter_entails hcov hsep)
    (setOf_entailed_eq hcov hsep h ▸ h :)
  rwa [setOf_entailed_eq hcov hsep h, ← Set.inter_iUnion, Set.inter_eq_left.2 hcov] at this

omit hsep h in
/-- A covering family of alternatives is conjoined. -/
theorem exhII_insert_range (hsep : ∀ i, ∃ w ∈ φ, ∀ j, w ∈ x j → j = i)
    (h : (φ ∩ ⋂ i, x i).Nonempty) : exhᴵᴱ⁺ᴵᴵ (insert φ (Set.range x)) φ = φ ∩ ⋂ i, x i := by
  simpa using exhII_insert_range_union (C := ∅) hcov (by simpa using hsep) (by simpa using h)

end Cover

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
  exact IE_insert_range_union (Set.union_eq_iUnion ▸ hcov) (exists_cond hq hp)
    (hq.mono Set.sdiff_subset)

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
