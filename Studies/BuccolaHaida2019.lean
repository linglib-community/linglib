module

public import Linglib.Pragmatics.OptimalAssertion.Basic
public import Linglib.Semantics.Exhaustification.Environment.Modal
public import Linglib.Semantics.Questions.Hamblin.Exhaustification

/-!
# Buccola and Haida (2019): Obligatory irrelevance and the computation of ignorance inferences

The Maxim of Quantity asks for a sentence that entails every relevant proposition the speaker
believes. If the negation of a relevant proposition is relevant, a sentence that does not settle a
relevant proposition conveys that the speaker is ignorant about it. Following Fox, Buccola and Haida
assume that relevance is also closed under belief: if `φ` is relevant, so is whether the speaker
believes `φ`. A speaker who is ignorant about `φ` believes that she does not believe it, so the
sentence must itself entail her ignorance. Ignorance inferences are then derived by the grammar, by
exhaustifying above a covert belief operator, and Quantity only restricts what can be relevant. A
proposition that a sentence neither settles nor entails ignorance about is *obligatorily irrelevant*
to it.

*Some* on its own leaves *all* obligatorily irrelevant. If *all* is relevant the sentence has to be
exhaustified below the belief operator, and conveys that the speaker believes *not all*. *A or B*
and *some or all* have alternatives that exclude one another and exhaust the assertion, and
exhaustification above the belief operator gives ignorance about both.

## Main results

* `BuccolaHaida2019.quantity_iff_isOptimal`: when relevance is closed under conjunction, Quantity
  for a relevant sentence is the pairwise maxim of [fox-2007].
* `BuccolaHaida2019.Quantity.transparent`: a sentence that obeys Quantity settles, or entails
  ignorance about, every relevant proposition.
* `BuccolaHaida2019.obligatorilyIrrelevant_iff`: the obligatorily irrelevant propositions are those
  a sentence neither settles nor entails ignorance about.
* `BuccolaHaida2019.subset_ignorance_of_disjoint`: exhaustification over belief gives ignorance
  about two alternatives that exclude one another and exhaust the assertion.
* `BuccolaHaida2019.not_transparent_inter`: a sentence can entail ignorance about each of two
  propositions and not be transparent about their conjunction.

## Implementation notes

* Belief is necessity along an equivalence relation `Dox` on points, an S5 modality. For the
  logical forms a point is a world together with the set of worlds the speaker considers possible
  there.
* The appendix claims that when a sentence settles, or entails ignorance about, every
  member of a set, the same holds of the closure of the set under conjunction, negation, and belief.
  `not_transparent_inter` is a counterexample to the case of conjunction. The closure result is
  proved here for a single proposition, `isRelevanceClosed_decidedBy`, which is enough for the
  characterization of obligatory irrelevance and for the examples.
* Numbers of examples and definitions follow the final manuscript, not the journal pages.

## References

* [buccola-haida-2019]
* [fox-2007]
* [meyer-2013]
-/

@[expose] public section

namespace BuccolaHaida2019

open Set SetRel Question Exhaustification OptimalAssertion

/-! ### Quantity and relevance -/

section Relevance

variable {Ω : Type*} {Dox : SetRel Ω Ω} {R : Set (Set Ω)} {S φ ψ : Set Ω} {w : Ω}

/-- The Maxim of Quantity, (5): the sentence `S` entails every relevant proposition that the speaker
believes at `w`. -/
def Quantity (Dox : SetRel Ω Ω) (R : Set (Set Ω)) (S : Set Ω) (w : Ω) : Prop :=
  S ∈ lowerBounds (supported R {v | w ~[Dox] v})

theorem quantity_iff : Quantity Dox R S w ↔ ∀ φ ∈ R, w ∈ Dox.core φ → S ⊆ φ :=
  ⟨fun h _ hφ hw ↦ h ⟨hφ, fun _ hv ↦ hw hv⟩, fun h _ hφ ↦ h _ hφ.1 fun _ hv ↦ hφ.2 hv⟩

theorem Quantity.isOptimal (h : Quantity Dox R S w) (hS : w ∈ Dox.core S) :
    IsOptimal R S {v | w ~[Dox] v} :=
  ⟨fun _ hv ↦ hS hv, fun _ hψ hw hlt ↦ hlt.2 (h ⟨hψ, hw⟩)⟩

/-- The maxim generalizes that of [fox-2007], which asks only that no relevant proposition the
speaker believes be stronger than the sentence. The two agree on a relevant sentence when relevance
is closed under conjunction. -/
theorem quantity_iff_isOptimal (hR : InfClosed R) (hSR : S ∈ R) (hS : w ∈ Dox.core S) :
    Quantity Dox R S w ↔ IsOptimal R S {v | w ~[Dox] v} :=
  ⟨fun h ↦ h.isOptimal hS, fun h ↦ ((isOptimal_iff_isLeast hR hSR).1 h).2⟩

/-- The speaker is ignorant about `φ` when she believes neither `φ` nor its negation, (7). -/
def ignorance (Dox : SetRel Ω Ω) (φ : Set Ω) : Set Ω := (Dox.core φ)ᶜ ∩ (Dox.core φᶜ)ᶜ

/-- The closure conditions on relevance, (16). -/
structure IsRelevanceClosed (Dox : SetRel Ω Ω) (R : Set (Set Ω)) : Prop where
  inter_mem : ∀ φ ∈ R, ∀ ψ ∈ R, φ ∩ ψ ∈ R
  compl_mem : ∀ φ ∈ R, φᶜ ∈ R
  /-- If `φ` is relevant, so is whether the speaker believes it. -/
  core_mem : ∀ φ ∈ R, Dox.core φ ∈ R

/-- A sentence is transparent about `φ` when it settles `φ` or entails that the speaker is ignorant
about it. -/
def Transparent (Dox : SetRel Ω Ω) (S φ : Set Ω) : Prop := S ⊆ φ ∨ S ⊆ φᶜ ∨ S ⊆ ignorance Dox φ

-- (13), (15): without closure under belief, ignorance is inferred and need not be entailed
theorem Quantity.mem_ignorance (h : Quantity Dox R S w) (hR : ∀ φ ∈ R, φᶜ ∈ R) (hφ : φ ∈ R)
    (h₁ : ¬ S ⊆ φ) (h₂ : ¬ S ⊆ φᶜ) : w ∈ ignorance Dox φ :=
  ⟨fun hw ↦ h₁ (quantity_iff.1 h _ hφ hw), fun hw ↦ h₂ (quantity_iff.1 h _ (hR _ hφ) hw)⟩

theorem mem_core_compl_core [Dox.IsSymm] [Dox.IsTrans] (h : w ∉ Dox.core φ) :
    w ∈ Dox.core (Dox.core φ)ᶜ :=
  fun _ hv hvφ ↦ h fun _ hu ↦ hvφ (Dox.trans (Dox.symm hv) hu)

/-- (19): with relevance closed under belief, a sentence that obeys Quantity settles each relevant
proposition or entails ignorance about it. -/
theorem Quantity.transparent [Dox.IsSymm] [Dox.IsTrans] (h : Quantity Dox R S w)
    (hR : IsRelevanceClosed Dox R) (hφ : φ ∈ R) : Transparent Dox S φ := by
  have key {ψ : Set Ω} (hψ : ψ ∈ R) : S ⊆ ψ ∨ S ⊆ (Dox.core ψ)ᶜ := by
    by_cases hw : w ∈ Dox.core ψ
    · exact .inl (quantity_iff.1 h _ hψ hw)
    · exact .inr (quantity_iff.1 h _ (hR.compl_mem _ (hR.core_mem _ hψ)) (mem_core_compl_core hw))
  rcases key hφ with h₁ | h₁
  · exact .inl h₁
  rcases key (hR.compl_mem _ hφ) with h₂ | h₂
  · exact .inr (.inl h₂)
  · exact .inr (.inr (subset_inter h₁ h₂))

/-- A true sentence that is transparent about every relevant proposition obeys Quantity. -/
theorem quantity_of_forall_transparent [Dox.IsRefl] (hw : w ∈ S)
    (h : ∀ φ ∈ R, Transparent Dox S φ) : Quantity Dox R S w :=
  quantity_iff.2 fun φ hφ hwφ ↦ (h φ hφ).resolve_right fun h' ↦
    h'.elim (fun h' ↦ h' hw (hwφ Dox.rfl)) fun h' ↦ (h' hw).1 hwφ

/-- Whether a true sentence obeys Quantity depends on what is relevant, and not on what the speaker
believes. -/
theorem quantity_iff_forall_transparent [Dox.IsRefl] [Dox.IsSymm] [Dox.IsTrans]
    (hR : IsRelevanceClosed Dox R) (hw : w ∈ S) :
    Quantity Dox R S w ↔ ∀ φ ∈ R, Transparent Dox S φ :=
  ⟨fun h _ hφ ↦ h.transparent hR hφ, quantity_of_forall_transparent hw⟩

/-- A proposition is obligatorily irrelevant to `S` when it is not relevant in any context in which
`S` is true and obeys Quantity, (21), (22). -/
def ObligatorilyIrrelevant (Dox : SetRel Ω Ω) (S φ : Set Ω) : Prop :=
  ∀ R, IsRelevanceClosed Dox R → ∀ w ∈ S, Quantity Dox R S w → φ ∉ R

/-- The propositions that, given `S`, are trivial or equivalent to `φ` or to its negation. -/
def decidedBy (S φ : Set Ω) : Set (Set Ω) :=
  {χ | S ⊆ χ ∨ S ⊆ χᶜ ∨ (∀ w ∈ S, w ∈ χ ↔ w ∈ φ) ∨ ∀ w ∈ S, w ∈ χ ↔ w ∉ φ}

theorem self_mem_decidedBy : φ ∈ decidedBy S φ := .inr (.inr (.inl fun _ _ ↦ .rfl))

section Closure

variable [Dox.IsRefl] (hS : S ⊆ Dox.core S)
include hS

omit [Dox.IsRefl] in
private theorem mem_core_congr (h : ∀ w ∈ S, w ∈ φ ↔ w ∈ ψ) (hw : w ∈ S) :
    w ∈ Dox.core φ ↔ w ∈ Dox.core ψ :=
  ⟨fun h' _ hv ↦ (h _ (hS hw hv)).1 (h' hv), fun h' _ hv ↦ (h _ (hS hw hv)).2 (h' hv)⟩

private theorem Transparent.settles_core (h : Transparent Dox S φ) :
    S ⊆ Dox.core φ ∨ S ⊆ (Dox.core φ)ᶜ :=
  h.imp (fun h _ hw _ hv ↦ h (hS hw hv)) fun h ↦
    h.elim (fun h _ hw hwφ ↦ h hw (hwφ Dox.rfl)) fun h _ hw ↦ (h hw).1

omit hS [Dox.IsRefl] in
theorem Transparent.compl (h : Transparent Dox S φ) : Transparent Dox S φᶜ := by
  rw [Transparent, ignorance, compl_compl, inter_comm]
  exact or_left_comm.1 h

omit [Dox.IsRefl] in
theorem Transparent.of_mem_decidedBy (h : Transparent Dox S φ) (hψ : ψ ∈ decidedBy S φ) :
    Transparent Dox S ψ := by
  have key {χ : Set Ω} (h : Transparent Dox S χ) (hχ : ∀ w ∈ S, w ∈ ψ ↔ w ∈ χ) :
      Transparent Dox S ψ :=
    h.imp (fun h _ hw ↦ (hχ _ hw).2 (h hw)) <| Or.imp (fun h _ hw hwψ ↦ h hw ((hχ _ hw).1 hwψ))
      fun h _ hw ↦ ⟨fun h' ↦ (h hw).1 ((mem_core_congr hS hχ hw).1 h'), fun h' ↦
        (h hw).2 ((mem_core_congr hS (fun _ hv ↦ not_congr (hχ _ hv)) hw).1 h')⟩
  rcases hψ with hψ | hψ | hψ | hψ
  exacts [.inl hψ, .inr (.inl hψ), key h hψ, key h.compl hψ]

/-- If a sentence is transparent about `φ`, what it makes trivial or equivalent to `φ` or its
negation is closed as relevance is. -/
theorem isRelevanceClosed_decidedBy (h : Transparent Dox S φ) :
    IsRelevanceClosed Dox (decidedBy S φ) where
  inter_mem := by
    rintro χ hχ ψ hψ
    simp only [decidedBy, mem_ofPred_eq, subset_def, mem_inter_iff, mem_compl_iff] at *
    grind
  compl_mem := by
    rintro χ hχ
    simp only [decidedBy, mem_ofPred_eq, subset_def, mem_compl_iff] at *
    grind
  core_mem χ hχ := (Transparent.settles_core hS (h.of_mem_decidedBy hS hχ)).imp_right .inl

/-- What is obligatorily irrelevant to a sentence about the speaker's beliefs is what it neither
settles nor entails ignorance about. -/
theorem obligatorilyIrrelevant_iff [Dox.IsSymm] [Dox.IsTrans] (hne : S.Nonempty) :
    ObligatorilyIrrelevant Dox S φ ↔ ¬ Transparent Dox S φ := by
  refine ⟨fun h ht ↦ ?_, fun h R hR w _ hq hφ ↦ h (hq.transparent hR hφ)⟩
  obtain ⟨w, hw⟩ := hne
  exact h _ (isRelevanceClosed_decidedBy hS ht) w hw (quantity_of_forall_transparent hw fun _ hψ ↦
    ht.of_mem_decidedBy hS hψ) self_mem_decidedBy

end Closure

end Relevance

/-! ### Points of evaluation -/

section Point

variable {W : Type*} {p q : Set W} {C : Set (Set W)}

/-- A point is a world with the set of worlds the speaker considers possible there, which contains
the world. -/
def Point (W : Type*) := {x : W × Set W // x.1 ∈ x.2}

/-- The point of a world and an information state. -/
def Point.mk {v : W} {s : Set W} (h : v ∈ s) : Point W := ⟨(v, s), h⟩

/-- The worlds the speaker considers possible at a point. -/
def Point.info (x : Point W) : Set W := x.1.2

/-- A proposition about the world, as a proposition about points. -/
def fact (p : Set W) : Set (Point W) := {x | x.1.1 ∈ p}

/-- The relation of a point to the worlds the speaker considers possible there. -/
def bel : SetRel (Point W) W := {y | y.2 ∈ y.1.info}

/-- The relation between points at which the speaker has the same information. -/
def dox : SetRel (Point W) (Point W) := {y | y.1.info = y.2.info}

instance : (dox (W := W)).IsRefl := ⟨fun _ ↦ rfl⟩
instance : (dox (W := W)).IsSymm := ⟨fun _ _ h ↦ Eq.symm h⟩
instance : (dox (W := W)).IsTrans := ⟨fun _ _ _ h h' ↦ Eq.trans h h'⟩

theorem mem_core_bel {x : Point W} : x ∈ bel.core p ↔ x.info ⊆ p := Iff.rfl

theorem core_dox_fact (p : Set W) : dox.core (fact p) = bel.core p := by
  ext x
  refine ⟨fun h v hv ↦ h (show x ~[dox] Point.mk (show v ∈ x.info from hv) from rfl),
    fun h y hy ↦ h ?_⟩
  change y.1.1 ∈ x.info
  rw [show x.info = y.info from hy]
  exact y.2

theorem mem_ignorance_fact {x : Point W} :
    x ∈ ignorance dox (fact p) ↔ ¬ x.info ⊆ p ∧ ¬ x.info ⊆ pᶜ :=
  and_congr (not_congr (core_dox_fact p ▸ .rfl)) (not_congr (core_dox_fact pᶜ ▸ .rfl))

/-- What a sentence says when it depends only on the speaker's information is something she
believes. -/
theorem subset_core_dox {S : Set (Point W)} (h : ∀ x y : Point W, x.info = y.info → x ∈ S → y ∈ S) :
    S ⊆ dox.core S :=
  fun x hx y hy ↦ h x y hy hx

theorem core_bel_subset_core_dox : bel.core p ⊆ dox.core (bel.core p) :=
  subset_core_dox fun _ _ h hx ↦ mem_core_bel.2 (h ▸ mem_core_bel.1 hx)

theorem exists_bel_iff (hp : p.Nonempty) : ∃ y : Point W, ∀ v, y ~[bel] v ↔ v ∈ p :=
  ⟨.mk hp.some_mem, fun _ ↦ .rfl⟩

/-- Exhaustification above belief excludes every alternative that the assertion does not entail, and
says that the assertion is the least alternative the speaker's information supports. -/
theorem mem_exhIE_bel_iff (hp : p.Nonempty) (hpC : p ∈ C) {x : Point W} :
    x ∈ exhᴵᴱ (bel.core '' C) (bel.core p) ↔ IsLeast (supported C x.info) p := by
  obtain ⟨y, hy⟩ := exists_bel_iff hp
  rw [exhIE_image_core _ hy]
  exact mem_exh_image_core_iff_isLeast ⟨y, hy⟩ hpC

theorem exhIE_bel_subset_core (hp : p.Nonempty) (hpC : p ∈ C) :
    exhᴵᴱ (bel.core '' C) (bel.core p) ⊆ dox.core (exhᴵᴱ (bel.core '' C) (bel.core p)) :=
  subset_core_dox fun x y h hx ↦ by
    rw [mem_exhIE_bel_iff hp hpC] at hx ⊢
    exact h ▸ hx

end Point

/-! ### Alternatives that exclude one another -/

section Disjoint

variable {W : Type*} {p q : Set W} {C : Set (Set W)}

/-- If `p` and `q` are alternatives that exclude one another, exhaustifying the belief that `p` or
`q` entails ignorance about each of them. -/
theorem subset_ignorance_of_disjoint (hp : p.Nonempty) (hq : q.Nonempty) (hpq : Disjoint p q)
    (h : p ∪ q ∈ C) (hpC : p ∈ C) (hqC : q ∈ C) :
    exhᴵᴱ (bel.core '' C) (bel.core (p ∪ q)) ⊆
      ignorance dox (fact p) ∩ ignorance dox (fact q) := by
  intro x hx
  have hopt := (isOptimal_iff_minimal h).2 ((mem_exhIE_bel_iff (hp.inl) h).1 hx).minimal
  obtain ⟨u, hu, hup, huq⟩ := hopt.nonempty_inter_sdiff hqC
    fun h' ↦ hp.ne_empty (hpq.eq_bot_of_le h')
  obtain ⟨v, hv, hvq, hvp⟩ := (union_comm p q ▸ hopt).nonempty_inter_sdiff hpC
    fun h' ↦ hq.ne_empty (hpq.symm.eq_bot_of_le h')
  exact ⟨mem_ignorance_fact.2 ⟨fun h' ↦ hvp (h' hv), fun h' ↦ h' hu hup⟩,
    mem_ignorance_fact.2 ⟨fun h' ↦ huq (h' hu), fun h' ↦ h' hv hvq⟩⟩

/-- Against the assertion and two alternatives that exclude one another and exhaust it, the speaker
believes the assertion and is ignorant about both. -/
theorem exhIE_bel_eq_of_disjoint (hp : p.Nonempty) (hq : q.Nonempty) (hpq : Disjoint p q) :
    exhᴵᴱ (bel.core '' {p ∪ q, p, q}) (bel.core (p ∪ q)) =
      bel.core (p ∪ q) ∩ (ignorance dox (fact p) ∩ ignorance dox (fact q)) := by
  refine (subset_inter (exhIE_subset _ _) (subset_ignorance_of_disjoint hp hq hpq (by simp)
    (by simp) (by simp))).antisymm fun x ⟨hx, h₁, h₂⟩ ↦ ?_
  rw [mem_ignorance_fact] at h₁ h₂
  refine (mem_exhIE_bel_iff hp.inl (by simp)).2 ⟨⟨by simp, hx⟩, ?_⟩
  rintro _ ⟨rfl | rfl | rfl, h⟩
  exacts [subset_rfl, (h₁.1 h).elim, (h₂.1 h).elim]

end Disjoint

/-! ### *Some* -/

section Some

variable {W : Type*} {some all : Set W}

/-- (27a), (27b): exhaustified above belief or not at all, *some* leaves *all* obligatorily
irrelevant. -/
theorem obligatorilyIrrelevant_all (h : all ⊂ some) (hall : all.Nonempty) :
    ObligatorilyIrrelevant dox (bel.core some) (fact all) ∧
      ObligatorilyIrrelevant dox (exhᴵᴱ (bel.core '' {some, all}) (bel.core some)) (fact all) := by
  obtain ⟨a, ha⟩ := hall
  obtain ⟨b, hb, hba⟩ := exists_of_ssubset h
  have hne : some.Nonempty := ⟨b, hb⟩
  have mem {v : W} {s : Set W} (hv : v ∈ s) (hs : s ⊆ some) (hbs : b ∈ s) :
      Point.mk hv ∈ exhᴵᴱ (bel.core '' {some, all}) (bel.core some) := by
    refine (mem_exhIE_bel_iff hne (by simp)).2 ⟨⟨by simp, hs⟩, ?_⟩
    rintro _ ⟨rfl | rfl, h'⟩
    exacts [subset_rfl, (hba (h' hbs)).elim]
  have key {S : Set (Point W)} (hS : exhᴵᴱ (bel.core '' {some, all}) (bel.core some) ⊆ S) :
      ¬ Transparent dox S (fact all) := by
    have hab : ({a, b} : Set W) ⊆ some := by rintro _ (rfl | rfl); exacts [h.1 ha, hb]
    rintro (h' | h' | h')
    · exact hba (h' (hS (mem (v := b) (s := {b}) rfl (singleton_subset_iff.2 hb) rfl)))
    · exact h' (hS (mem (v := a) (s := {a, b}) (.inl rfl) hab (.inr rfl))) ha
    · exact (mem_ignorance_fact.1 (h' (hS (mem (v := b) (s := {b}) rfl
        (singleton_subset_iff.2 hb) rfl)))).2 (singleton_subset_iff.2 hba)
  have hS := mem (v := b) (s := {b}) rfl (singleton_subset_iff.2 hb) rfl
  exact ⟨(obligatorilyIrrelevant_iff core_bel_subset_core_dox ⟨_, exhIE_subset _ _ hS⟩).2
      (key (exhIE_subset _ _)),
    (obligatorilyIrrelevant_iff (exhIE_bel_subset_core hne (by simp)) ⟨_, hS⟩).2 (key subset_rfl)⟩

/-- (27c): exhaustified below belief, *some* conveys that the speaker believes *not all*. -/
theorem core_exhIE_some (h : all ⊂ some) :
    bel.core (exhᴵᴱ {some, all} some) = bel.core some ∩ dox.core (fact all)ᶜ := by
  rw [exhIE_pair_sdiff _ (sdiff_nonempty.2 h.2)]
  change _ = _ ∩ dox.core (fact allᶜ)
  rw [core_dox_fact, sdiff_eq, core_inter]

/-- (27d): exhaustifying above belief as well adds nothing. -/
theorem exhIE_core_exhIE_some (h : all ⊂ some) :
    exhᴵᴱ {bel.core (exhᴵᴱ {some, all} some), bel.core all} (bel.core (exhᴵᴱ {some, all} some)) =
      bel.core (exhᴵᴱ {some, all} some) := by
  refine exhIE_eq_self_of_forall _ _ ?_
  rintro _ (rfl | rfl) ⟨x, hx, hx'⟩
  · exact subset_rfl
  · rw [exhIE_pair_sdiff _ (sdiff_nonempty.2 h.2)] at hx
    exact ((hx x.2).2 (hx' x.2)).elim

/-- (30), (33): *some or all* and *at least some*, with *only some* and *all* as alternatives,
convey ignorance about *all*, which can therefore be relevant. -/
theorem some_or_all (h : all ⊂ some) (hall : all.Nonempty) :
    exhᴵᴱ (bel.core '' {some, some \ all, all}) (bel.core some) =
      bel.core some ∩ (ignorance dox (fact (some \ all)) ∩ ignorance dox (fact all)) := by
  have := exhIE_bel_eq_of_disjoint (sdiff_nonempty.2 h.2) hall disjoint_sdiff_left
  rwa [sdiff_union_of_subset h.1] at this

end Some

/-! ### Disjunction -/

section Disjunction

variable {W : Type*} {b c : Set W}

/-- The logical form of *B or C*, exhaustified above and below belief, against the exhaustified
alternatives (23). -/
def orForm (b c : Set W) : Set (Point W) :=
  exhᴵᴱ (bel.core '' {b \ c ∪ c \ b, b \ c, c \ b, b ∩ c}) (bel.core (b \ c ∪ c \ b))

theorem mem_orForm_iff (hb : (b \ c).Nonempty) (hc : (c \ b).Nonempty) {x : Point W} :
    x ∈ orForm b c ↔ x.info ⊆ b \ c ∪ c \ b ∧ ¬ x.info ⊆ b ∧ ¬ x.info ⊆ c := by
  obtain ⟨u, hu⟩ := hb
  obtain ⟨v, hv⟩ := hc
  rw [orForm, mem_exhIE_bel_iff ⟨u, Or.inl hu⟩ (by simp)]
  constructor
  · rintro ⟨⟨-, h⟩, hle⟩
    refine ⟨h, fun h' ↦ hv.2 ?_, fun h' ↦ hu.2 ?_⟩
    · exact (hle (a := b \ c) ⟨by simp, fun w hw ↦ (h hw).resolve_right fun hw' ↦ hw'.2 (h' hw)⟩
        (.inr hv)).1
    · exact (hle (a := c \ b) ⟨by simp, fun w hw ↦ (h hw).resolve_left fun hw' ↦ hw'.2 (h' hw)⟩
        (.inl hu)).1
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨⟨by simp, h⟩, ?_⟩
    rintro _ ⟨rfl | rfl | rfl | rfl, h'⟩
    exacts [subset_rfl, (h₁ (h'.trans sdiff_subset)).elim, (h₂ (h'.trans sdiff_subset)).elim,
      (h₁ (h'.trans inter_subset_left)).elim]

/-- (25): the speaker believes that one of the disjuncts holds and not both, and is ignorant about
each. -/
theorem orForm_eq (hb : (b \ c).Nonempty) (hc : (c \ b).Nonempty) :
    orForm b c =
      bel.core (b \ c ∪ c \ b) ∩ (ignorance dox (fact b) ∩ ignorance dox (fact c)) := by
  ext x
  simp only [mem_orForm_iff hb hc, mem_inter_iff, mem_ignorance_fact, mem_core_bel]
  refine and_congr_right fun h ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, fun h' ↦ h₂ fun v hv ↦ ?_⟩, h₂, fun h' ↦
    h₁ fun v hv ↦ ?_⟩, fun h' ↦ ⟨h'.1.1, h'.2.1⟩⟩
  · exact ((h hv).resolve_left fun hv' ↦ h' hv hv'.1).1
  · exact ((h hv).resolve_right fun hv' ↦ h' hv hv'.1).1

/-- Both disjuncts can be relevant to a disjunction exhaustified above and below belief: some
relevance set contains them, and the sentence obeys Quantity for it wherever it is true. -/
theorem exists_quantity_orForm (hb : (b \ c).Nonempty) (hc : (c \ b).Nonempty) :
    ∃ R, IsRelevanceClosed dox R ∧ fact b ∈ R ∧ fact c ∈ R ∧
      ∀ w ∈ orForm b c, Quantity dox R (orForm b c) w := by
  have hS : orForm b c ⊆ dox.core (orForm b c) :=
    exhIE_bel_subset_core hb.inl (by simp)
  have ht : Transparent dox (orForm b c) (fact b) :=
    .inr (.inr fun _ hx ↦ ((orForm_eq hb hc).subset hx).2.1)
  refine ⟨_, isRelevanceClosed_decidedBy hS ht, self_mem_decidedBy,
    .inr (.inr (.inr fun x hx ↦ ?_)),
    fun w hw ↦ quantity_of_forall_transparent hw fun _ hψ ↦ ht.of_mem_decidedBy hS hψ⟩
  exact (((mem_orForm_iff hb hc).1 hx).1 x.2).elim (fun h ↦ iff_of_false h.2 (not_not.2 h.1))
    fun h ↦ iff_of_true h.1 h.2

/-- Exhaustified above belief only, against its disjuncts, a disjunction whose disjuncts can hold
together entails ignorance about each, but is not transparent about their conjunction: the speaker
may exclude that both hold or leave it open. The conjunction case of the appendix fails here. -/
theorem not_transparent_inter (hb : (b \ c).Nonempty) (hc : (c \ b).Nonempty)
    (hbc : (b ∩ c).Nonempty) :
    let S := exhᴵᴱ (bel.core '' {b ∪ c, b, c}) (bel.core (b ∪ c))
    S ⊆ ignorance dox (fact b) ∧ S ⊆ ignorance dox (fact c) ∧
      ¬ Transparent dox S (fact b ∩ fact c) := by
  intro S
  obtain ⟨u, hu⟩ := hb
  obtain ⟨v, hv⟩ := hc
  obtain ⟨t, ht⟩ := hbc
  have hne : (b ∪ c).Nonempty := ⟨u, .inl hu.1⟩
  have mem {w : W} {s : Set W} (hw : w ∈ s) (hs : s ⊆ b ∪ c) (hus : u ∈ s) (hvs : v ∈ s) :
      Point.mk hw ∈ S := by
    refine (mem_exhIE_bel_iff hne (by simp)).2 ⟨⟨by simp, hs⟩, ?_⟩
    rintro _ ⟨rfl | rfl | rfl, h⟩
    exacts [subset_rfl, (hv.2 (h hvs)).elim, (hu.2 (h hus)).elim]
  have hopt {x : Point W} (hx : x ∈ S) : IsOptimal {b ∪ c, b, c} (b ∪ c) x.info :=
    (isOptimal_iff_minimal (by simp)).2 ((mem_exhIE_bel_iff hne (by simp)).1 hx).minimal
  have h₁ {x : Point W} (hx : x ∈ S) : (x.info ∩ (b \ c)).Nonempty :=
    (hopt hx).nonempty_inter_sdiff (by simp) fun h ↦ hu.2 (h hu.1)
  have h₂ {x : Point W} (hx : x ∈ S) : (x.info ∩ (c \ b)).Nonempty :=
    (union_comm b c ▸ hopt hx).nonempty_inter_sdiff (by simp) fun h ↦ hv.2 (h hv.1)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hyb⟩ := h₁ hx
    obtain ⟨z, hz, hzc⟩ := h₂ hx
    exact mem_ignorance_fact.2 ⟨fun h ↦ hzc.2 (h hz), fun h ↦ h hy hyb.1⟩
  · obtain ⟨y, hy, hyb⟩ := h₁ hx
    obtain ⟨z, hz, hzc⟩ := h₂ hx
    exact mem_ignorance_fact.2 ⟨fun h ↦ hyb.2 (h hy), fun h ↦ h hz hzc.1⟩
  · have huv : ({u, v} : Set W) ⊆ b ∪ c := by rintro _ (rfl | rfl); exacts [.inl hu.1, .inr hv.1]
    rintro (h | h | h)
    · exact hu.2 (h (mem (w := u) (s := {u, v}) (.inl rfl) huv (.inl rfl) (.inr rfl))).2
    · exact h (mem (w := t) (s := b ∪ c) (.inl ht.1) subset_rfl (.inl hu.1) (.inr hv.1)) ht
    · refine (mem_ignorance_fact (p := b ∩ c).1 (h (mem (w := u) (s := {u, v}) (.inl rfl) huv
        (.inl rfl) (.inr rfl)))).2 ?_
      rintro _ (rfl | rfl) ht'
      exacts [hu.2 ht'.2, hv.2 ht'.1]

/-- So on that logical form the two disjuncts are not both relevant where the sentence obeys
Quantity. Exhaustification below belief, as in `orForm`, is what lets them be. -/
theorem not_relevant_both (hb : (b \ c).Nonempty) (hc : (c \ b).Nonempty) (hbc : (b ∩ c).Nonempty)
    {R : Set (Set (Point W))} (hR : IsRelevanceClosed dox R) {w : Point W}
    (h : Quantity dox R (exhᴵᴱ (bel.core '' {b ∪ c, b, c}) (bel.core (b ∪ c))) w) :
    ¬ (fact b ∈ R ∧ fact c ∈ R) := fun ⟨h₁, h₂⟩ ↦
  (not_transparent_inter hb hc hbc).2.2 (h.transparent hR (hR.inter_mem _ h₁ _ h₂))

end Disjunction

end BuccolaHaida2019
