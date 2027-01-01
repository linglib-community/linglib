module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Prod

/-!
# Order-connected sets and contiguous maps

A set is *order-connected* if it contains every point between two of its points. A map is
*contiguous* if its fibres are order-connected. Over a linear order with finite lower intervals, a
map is contiguous if and only if some monotone map to `ℕ` has the same kernel.

## Main definitions

* `Set.ordConnectedHull`: the least order-connected set containing a set, as a closure operator.
* `IsContiguous`: a map whose fibres are order-connected.
* `Set.OrdConnectedAlong`: a set that is the preimage under a map of an order-connected set.

## Implementation notes

`[UPSTREAM]` candidate for `Mathlib/Order/Interval/Set/OrdConnected.lean` and
`Mathlib/Order/Interval/Finset/Basic.lean`.

## Main statements

* `isContiguous_iff_ordConnected_preimage`: contiguity in terms of fibres.
* `Monotone.isContiguous`: monotone maps are contiguous.
* `isContiguous_iff_exists_monotone`: contiguous maps are those with the kernel of a monotone map to
  `ℕ`.
* `Set.ordConnectedHull_eq_Icc`: the hull of a set with a least and a greatest element is the
  interval between them.
* `isLowerSet_iff_ordConnected_and_bot_mem`: the nonempty lower sets are the order-connected sets
  containing `⊥`.
* `Set.strictMono_or_strictAnti_iff_ordConnectedAlong`: the maps along which every covering pair is
  order-connected are the strictly monotone and the strictly antitone ones.
* `Set.forall_ordConnectedAlong_Ici_iff`: the injections from a linear order with a greatest element
  along which every `Set.Ici a` is order-connected.
* `Set.lt_of_forall_ordConnectedAlong_Ici`: the order such an injection induces is determined by the
  elements it puts above `⊤`.
* `Set.not_ordConnectedAlong_of_surjective`: two Boolean maps whose values combine freely do not
  both have fibres order-connected along a map to a linear order.
-/

@[expose] public section

/-- The order-connected hull of a set is the least order-connected set containing it. -/
def Set.ordConnectedHull {α : Type*} [Preorder α] : ClosureOperator (Set α) :=
  .ofCompletePred Set.OrdConnected fun _ ↦ Set.ordConnected_sInter

theorem Set.ordConnected_ordConnectedHull {α : Type*} [Preorder α] (s : Set α) :
    (Set.ordConnectedHull s).OrdConnected :=
  Set.ordConnectedHull.isClosed_closure s

/-- A point is in the hull of `s` when it lies between two points of `s`. -/
theorem Set.mem_ordConnectedHull {α : Type*} [Preorder α] {s : Set α} {a : α} :
    a ∈ Set.ordConnectedHull s ↔ ∃ x ∈ s, ∃ y ∈ s, x ≤ a ∧ a ≤ y := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, y, hy, hxa, hay⟩ ↦ ?_⟩
  · have hc : Set.ordConnectedHull.IsClosed {a | ∃ x ∈ s, ∃ y ∈ s, x ≤ a ∧ a ≤ y} :=
      ⟨fun a ⟨x, hx, _, _, hxa, _⟩ b ⟨_, _, y, hy, _, hby⟩ c hc ↦
        ⟨x, hx, y, hy, hxa.trans hc.1, hc.2.trans hby⟩⟩
    exact ClosureOperator.closure_min (fun a ha ↦ ⟨a, ha, a, ha, le_rfl, le_rfl⟩) hc h
  · exact (s.ordConnected_ordConnectedHull).out (Set.ordConnectedHull.le_closure s hx)
      (Set.ordConnectedHull.le_closure s hy) ⟨hxa, hay⟩

theorem Set.ordConnectedHull_eq_self_iff {α : Type*} [Preorder α] {s : Set α} :
    Set.ordConnectedHull s = s ↔ s.OrdConnected :=
  Set.ordConnectedHull.isClosed_iff.symm

theorem Set.subset_ordConnectedHull {α : Type*} [Preorder α] (s : Set α) :
    s ⊆ Set.ordConnectedHull s :=
  Set.ordConnectedHull.le_closure s

theorem Set.ordConnectedHull_min {α : Type*} [Preorder α] {s t : Set α} (h : s ⊆ t)
    (ht : t.OrdConnected) : Set.ordConnectedHull s ⊆ t :=
  Set.ordConnectedHull.closure_min h ht

@[gcongr]
theorem Set.ordConnectedHull_mono {α : Type*} [Preorder α] {s t : Set α} (h : s ⊆ t) :
    Set.ordConnectedHull s ⊆ Set.ordConnectedHull t :=
  Set.ordConnectedHull.monotone h

@[simp] theorem Set.ordConnectedHull_empty {α : Type*} [Preorder α] :
    Set.ordConnectedHull (∅ : Set α) = ∅ :=
  Set.ordConnectedHull_eq_self_iff.2 Set.ordConnected_empty

@[simp] theorem Set.ordConnectedHull_singleton {α : Type*} [PartialOrder α] (a : α) :
    Set.ordConnectedHull ({a} : Set α) = {a} :=
  Set.ordConnectedHull_eq_self_iff.2 Set.ordConnected_singleton

/-- The hull of a set with a least and a greatest element is the closed interval between them. -/
theorem Set.ordConnectedHull_eq_Icc {α : Type*} [Preorder α] {s : Set α} {a b : α}
    (ha : IsLeast s a) (hb : IsGreatest s b) : Set.ordConnectedHull s = Set.Icc a b := by
  ext x
  rw [Set.mem_ordConnectedHull]
  exact ⟨fun ⟨_, hy, _, hz, hyx, hxz⟩ ↦ ⟨(ha.2 hy).trans hyx, hxz.trans (hb.2 hz)⟩,
    fun h ↦ ⟨a, ha.1, b, hb.1, h.1, h.2⟩⟩

/-- A nonempty set is a lower set exactly when it is order-connected and contains the bottom
element. -/
theorem isLowerSet_iff_ordConnected_and_bot_mem {α : Type*} [Preorder α] [OrderBot α]
    {s : Set α} (hne : s.Nonempty) : IsLowerSet s ↔ s.OrdConnected ∧ ⊥ ∈ s :=
  ⟨fun h ↦ ⟨h.ordConnected, h bot_le hne.some_mem⟩,
    fun ⟨hc, hb⟩ _ _ hba ha ↦ hc.out hb ha ⟨bot_le, hba⟩⟩

namespace Finset

variable {α : Type*}

/-- Order-connectedness of a finset is decided on its closed intervals. -/
instance decidableOrdConnectedCoe [Preorder α] [DecidableEq α] [LocallyFiniteOrder α]
    (s : Finset α) : Decidable (s : Set α).OrdConnected :=
  decidable_of_iff (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ Icc x y, z ∈ s) <| by
    simp only [Set.ordConnected_iff, Set.subset_def, Set.mem_Icc, mem_coe, mem_Icc, and_imp]
    exact ⟨fun h x hx y hy _ z hxz hzy ↦ h x hx y hy z hxz hzy,
      fun h x hx y hy z hxz hzy ↦ h x hx y hy (hxz.trans hzy) z hxz hzy⟩

end Finset

/-! ### Contiguous maps -/

section Preorder

variable {ι F : Type*} [Preorder ι]

/-- A map `p` is contiguous if `p i = p k` implies `p i = p j` whenever `i ≤ j ≤ k`. -/
def IsContiguous (p : ι → F) : Prop :=
  ∀ ⦃i j k : ι⦄, i ≤ j → j ≤ k → p i = p k → p i = p j

instance [Fintype ι] [DecidableLE ι] [DecidableEq F] (p : ι → F) :
    Decidable (IsContiguous p) :=
  inferInstanceAs (Decidable (∀ i j k : ι, i ≤ j → j ≤ k → p i = p k → p i = p j))

/-- A map is contiguous iff its fibres are order-connected. -/
theorem isContiguous_iff_ordConnected_preimage (p : ι → F) :
    IsContiguous p ↔ ∀ y, (p ⁻¹' {y}).OrdConnected := by
  refine ⟨fun hp y ↦ ⟨fun i hi k hk j hj ↦ ?_⟩, fun h i j k hij hjk hik ↦ ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi hk ⊢
    exact (hp hj.1 hj.2 (hi.trans hk.symm)).symm.trans hi
  · exact ((h (p i)).out (Set.mem_singleton _) hik.symm ⟨hij, hjk⟩).symm

theorem isContiguous_iff_ordConnected_preimage_apply (p : ι → F) :
    IsContiguous p ↔ ∀ i, (p ⁻¹' {p i}).OrdConnected :=
  ⟨fun hp _ ↦ (isContiguous_iff_ordConnected_preimage p).1 hp _,
    fun h i _ _ hij hjk hik ↦ ((h i).out rfl hik.symm ⟨hij, hjk⟩).symm⟩

/-- A monotone map into a partial order is contiguous. -/
theorem Monotone.isContiguous [PartialOrder F] {f : ι → F} (hf : Monotone f) :
    IsContiguous f :=
  fun _ _ _ hij hjk he ↦ le_antisymm (hf hij) ((hf hjk).trans_eq he.symm)

theorem isContiguous_comp_iff {G : Type*} {h : F → G} (hh : Function.Injective h) {p : ι → F} :
    IsContiguous (h ∘ p) ↔ IsContiguous p :=
  ⟨fun hp _ _ _ hij hjk he ↦ hh (hp hij hjk (congrArg h he)),
    fun hp _ _ _ hij hjk he ↦ congrArg h (hp hij hjk (hh he))⟩

theorem IsContiguous.comp_monotone {κ : Type*} [Preorder κ] {p : ι → F} (hp : IsContiguous p)
    {f : κ → ι} (hf : Monotone f) : IsContiguous (p ∘ f) :=
  fun _ _ _ hij hjk heq ↦ hp (hf hij) (hf hjk) heq

theorem IsContiguous.comp_antitone {κ : Type*} [Preorder κ] {p : ι → F} (hp : IsContiguous p)
    {f : κ → ι} (hf : Antitone f) : IsContiguous (p ∘ f) :=
  fun _ _ _ hij hjk heq ↦ heq.trans (hp (hf hjk) (hf hij) heq.symm)

end Preorder

section LinearOrder

variable {ι F : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] {p : ι → F} {i j : ι}

/-- The number of values `p` takes on `Iic i`. -/
private def score [DecidableEq F] (p : ι → F) (i : ι) : ℕ := ((Finset.Iic i).image p).card

private theorem score_mono [DecidableEq F] : Monotone (score p) :=
  fun _ _ hij ↦ Finset.card_le_card (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hij))

private theorem score_eq_of_eq [DecidableEq F] (hp : IsContiguous p) (hij : i ≤ j)
    (hpij : p i = p j) : score p i = score p j := by
  unfold score
  congr 1
  refine Finset.Subset.antisymm
    (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hij)) (fun x hx ↦ ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Iic] at hl
  rcases le_total l i with hli | hil
  · exact Finset.mem_image_of_mem p (Finset.mem_Iic.mpr hli)
  · rw [← hp hil hl hpij]
    exact Finset.mem_image_of_mem p (Finset.mem_Iic.mpr le_rfl)

private theorem eq_of_score_eq [DecidableEq F] (hp : IsContiguous p) (hij : i ≤ j)
    (hs : score p i = score p j) : p i = p j := by
  have heq : (Finset.Iic i).image p = (Finset.Iic j).image p :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hij)) (le_of_eq hs.symm)
  have hj : p j ∈ (Finset.Iic i).image p :=
    heq ▸ Finset.mem_image_of_mem p (Finset.mem_Iic.mpr le_rfl)
  obtain ⟨l, hl, hpl⟩ := Finset.mem_image.mp hj
  rw [Finset.mem_Iic] at hl
  exact (hp hl hij hpl).symm.trans hpl

/-- Over a linear order with finite lower intervals, a map is contiguous iff some monotone map to
`ℕ` has the same kernel. -/
theorem isContiguous_iff_exists_monotone (p : ι → F) :
    IsContiguous p ↔ ∃ g : ι → ℕ, Monotone g ∧ ∀ i j, p i = p j ↔ g i = g j := by
  classical
  refine ⟨fun hp ↦ ⟨score p, score_mono, fun i j ↦ ⟨fun hpij ↦ ?_, fun hs ↦ ?_⟩⟩, ?_⟩
  · rcases le_total i j with h | h
    exacts [score_eq_of_eq hp h hpij, (score_eq_of_eq hp h hpij.symm).symm]
  · rcases le_total i j with h | h
    exacts [eq_of_score_eq hp h hs, (eq_of_score_eq hp h hs.symm).symm]
  · rintro ⟨g, hg, hker⟩ i j k hij hjk heq
    exact (hker i j).mpr (hg.isContiguous hij hjk ((hker i k).mp heq))

end LinearOrder

/-- Over a linear order with no infinite ascending chain, a contiguous map has the kernel of a
closure operator, which sends an index to the greatest index with the same value. -/
theorem IsContiguous.exists_closureOperator {ι F : Type*} [LinearOrder ι] [WellFoundedGT ι]
    {p : ι → F} (hp : IsContiguous p) :
    ∃ k : ClosureOperator ι, ∀ i j, p i = p j ↔ k i = k j := by
  choose k hle hmax using fun i ↦ exists_maximal_ge_of_wellFoundedGT (p · = p i) i rfl
  have hk (i : ι) : p (k i) = p i := (hmax i).prop
  have hge (i j : ι) (h : p j = p i) : j ≤ k i :=
    (le_total j (k i)).elim id fun hkj ↦ (hmax i).le_of_ge h hkj
  have hker (i j : ι) : p i = p j ↔ k i = k j :=
    ⟨fun h ↦ (hge j _ ((hk i).trans h)).antisymm (hge i _ ((hk j).trans h.symm)),
      fun h ↦ (hk i).symm.trans ((congrArg p h).trans (hk j))⟩
  refine ⟨.mk' k (fun i j hij ↦ ?_) hle fun i ↦ ((hker _ _).1 (hk i)).le, hker⟩
  rcases le_total j (k i) with h | h
  · exact ((hker i j).1 (hp hij h (hk i).symm)).le
  · exact h.trans (hle j)

/-! ### Sets order-connected along a map -/

namespace Set

variable {α β γ : Type*} {S : Set α}

section Preorder

variable [Preorder β] [Preorder γ] {f : α → β} {g : α → γ}

/-- A set is order-connected along `f` when it is the preimage under `f` of an order-connected
set. -/
def OrdConnectedAlong (S : Set α) (f : α → β) : Prop := ∃ I : Set β, I.OrdConnected ∧ S = f ⁻¹' I

theorem ordConnectedAlong_iff :
    S.OrdConnectedAlong f ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c, f a ≤ f c → f c ≤ f b → c ∈ S := by
  refine ⟨?_, fun h ↦ ⟨{x | ∃ a ∈ S, ∃ b ∈ S, f a ≤ x ∧ x ≤ f b}, ⟨?_⟩, ?_⟩⟩
  · rintro ⟨I, hI, rfl⟩ a ha b hb c hac hcb
    exact hI.out ha hb ⟨hac, hcb⟩
  · rintro x ⟨a, ha, -, -, hax, -⟩ y ⟨-, -, b, hb, -, hyb⟩ z ⟨hxz, hzy⟩
    exact ⟨a, ha, b, hb, hax.trans hxz, hzy.trans hyb⟩
  · ext c
    exact ⟨fun hc ↦ ⟨c, hc, c, hc, le_rfl, le_rfl⟩,
      fun ⟨a, ha, b, hb, hac, hcb⟩ ↦ h a ha b hb c hac hcb⟩

instance [Fintype α] [DecidableLE β] [DecidablePred (· ∈ S)] :
    Decidable (S.OrdConnectedAlong f) :=
  decidable_of_iff _ ordConnectedAlong_iff.symm

@[simp] theorem ordConnectedAlong_id {S : Set β} : S.OrdConnectedAlong id ↔ S.OrdConnected :=
  ⟨fun ⟨_, hI, h⟩ ↦ h ▸ hI, fun h ↦ ⟨S, h, rfl⟩⟩

/-- A set order-connected along `g` is order-connected along any `f` whose order `g` preserves. -/
theorem OrdConnectedAlong.of_le_imp_le (h : ∀ a b, f a ≤ f b → g a ≤ g b)
    (hS : S.OrdConnectedAlong g) : S.OrdConnectedAlong f :=
  ordConnectedAlong_iff.2 fun a ha b hb c hac hcb ↦
    ordConnectedAlong_iff.1 hS a ha b hb c (h a c hac) (h c b hcb)

/-- Maps that induce the same order have the same order-connected sets along them. -/
theorem ordConnectedAlong_congr (h : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    S.OrdConnectedAlong f ↔ S.OrdConnectedAlong g := by
  simp only [ordConnectedAlong_iff, h]

end Preorder

theorem ordConnectedAlong_comp_equiv {γ : Type*} [Preorder β] (e : γ ≃ α) {f : α → β}
    {S : Set γ} : S.OrdConnectedAlong (f ∘ e) ↔ (e '' S).OrdConnectedAlong f := by
  simp [ordConnectedAlong_iff, e.forall_congr_left, e.image_eq_preimage_symm]

theorem ordConnectedAlong_equiv_iff [Preorder β] (e : α ≃ β) :
    S.OrdConnectedAlong e ↔ (e '' S).OrdConnected :=
  (ordConnectedAlong_comp_equiv e (f := id)).trans ordConnectedAlong_id

section LinearOrder

variable [LinearOrder α] [LinearOrder β] {f : α → β}

theorem ordConnectedAlong_iff_of_strictMono (hf : StrictMono f) :
    S.OrdConnectedAlong f ↔ S.OrdConnected :=
  (ordConnectedAlong_congr (g := id) fun _ _ ↦ hf.le_iff_le).trans ordConnectedAlong_id

theorem ordConnectedAlong_iff_of_strictAnti (hf : StrictAnti f) :
    S.OrdConnectedAlong f ↔ S.OrdConnected := by
  simp only [ordConnectedAlong_iff, hf.le_iff_ge]
  exact ⟨fun h ↦ ⟨fun a ha b hb c hc ↦ h b hb a ha c hc.2 hc.1⟩,
    fun h a ha b hb c hac hcb ↦ h.out hb ha ⟨hcb, hac⟩⟩

/-- An injective map between linear orders is strictly monotone or strictly antitone exactly when
every covering pair is order-connected along it, so the covering pairs of a locally finite linear
order determine it up to reversal. -/
theorem strictMono_or_strictAnti_iff_ordConnectedAlong [LocallyFiniteOrder α]
    (hf : Function.Injective f) :
    StrictMono f ∨ StrictAnti f ↔ ∀ a b, a ⋖ b → ({a, b} : Set α).OrdConnectedAlong f := by
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ ?_⟩
  · have : ({a, b} : Set α).OrdConnected := hab.Icc_eq ▸ ordConnected_Icc
    exact h.elim (fun h ↦ (ordConnectedAlong_iff_of_strictMono h).2 this)
      fun h ↦ (ordConnectedAlong_iff_of_strictAnti h).2 this
  -- no value lies between those of a covering pair, so a point compares alike with all points
  -- above it, and with all points below it
  have step {a b c : α} (hab : a ⋖ b) (ha : c ≠ a) (hb : c ≠ b) : f c < f a ↔ f c < f b := by
    have h₁ := ordConnectedAlong_iff.1 (h a b hab) a (.inl rfl) b (.inr rfl) c
    have h₂ := ordConnectedAlong_iff.1 (h a b hab) b (.inr rfl) a (.inl rfl) c
    simp only [mem_insert_iff, mem_singleton_iff, ha, hb, or_self, imp_false, not_le] at h₁ h₂
    exact ⟨fun h ↦ lt_of_not_ge fun h' ↦ (h₂ h').not_gt h,
      fun h ↦ lt_of_not_ge fun h' ↦ (h₁ h').not_gt h⟩
  have up {a b c : α} (hc : c < a) (hab : a ≤ b) : f c < f a ↔ f c < f b := by
    induction le_iff_reflTransGen_covBy.1 hab with
    | refl => rfl
    | tail hx hxy ih =>
      have hcx := hc.trans_le (le_iff_reflTransGen_covBy.2 hx)
      exact (ih (le_iff_reflTransGen_covBy.2 hx)).trans (step hxy hcx.ne (hcx.trans hxy.lt).ne)
  have down {a b c : α} (hc : b < c) (hab : a ≤ b) : f c < f a ↔ f c < f b := by
    induction le_iff_reflTransGen_covBy.1 hab with
    | refl => rfl
    | tail hx hxy ih =>
      exact (ih (hxy.lt.trans hc) (le_iff_reflTransGen_covBy.2 hx)).trans
        (step hxy (hxy.lt.trans hc).ne' hc.ne')
  have sign {a b c d : α} (hab : a < b) (hcd : c < d) (h : f a < f b) : f c < f d := by
    have ha := hab.trans_le (le_max_left b d)
    have hc := hcd.trans_le (le_max_right b d)
    refine (up hcd (le_max_right b d)).2 (lt_of_le_of_ne (not_lt.1 fun h' ↦ ?_) (hf.ne hc.ne))
    refine ((up hab (le_max_left b d)).1 h).not_gt ?_
    exact (le_total a c).elim (fun hac ↦ (down hc hac).2 h') fun hca ↦ (down ha hca).1 h'
  by_cases hm : ∃ a b, a < b ∧ f a < f b
  · obtain ⟨a, b, hab, h⟩ := hm
    exact .inl fun c d hcd ↦ sign hab hcd h
  · push Not at hm
    exact .inr fun a b hab ↦ lt_of_le_of_ne (hm a b hab) (hf.ne hab.ne')

end LinearOrder

/-- Two Boolean maps whose values combine freely do not both have fibres order-connected along a
map to a linear order. -/
theorem not_ordConnectedAlong_of_surjective [LinearOrder β] (f : α → β) {φ ψ : α → Bool}
    (h : Function.Surjective fun a ↦ (φ a, ψ a)) :
    ¬ ((∀ v, {a | φ a = v}.OrdConnectedAlong f) ∧ ∀ v, {a | ψ a = v}.OrdConnectedAlong f) := by
  rintro ⟨hφ, hψ⟩
  -- the lower of the two neighbours of a least combination lies between it and the other
  have h' : ∀ x y, ∃ a, φ a = x ∧ ψ a = y := fun x y ↦
    (h (x, y)).imp fun a ha ↦ ⟨congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  choose w hw using h'
  obtain ⟨⟨x, y⟩, hm⟩ := Finite.exists_min fun p : Bool × Bool ↦ f (w p.1 p.2)
  rcases le_total (f (w (!x) y)) (f (w x (!y))) with hle | hle
  · have := ordConnectedAlong_iff.1 (hφ x) (w x y) (hw x y).1 (w x (!y)) (hw x (!y)).1 (w (!x) y)
      (hm (!x, y)) hle
    simp [(hw (!x) y).1] at this
  · have := ordConnectedAlong_iff.1 (hψ y) (w x y) (hw x y).2 (w (!x) y) (hw (!x) y).2 (w x (!y))
      (hm (x, !y)) hle
    simp [(hw x (!y)).2] at this

/-! ### Upper sets of a linear order along a map -/

section OrderTop

variable {α β γ : Type*} [LinearOrder α] [OrderTop α] [LinearOrder β] [LinearOrder γ] {f : α → β}
  {g : α → γ}

/-- The sets `Set.Ici a` of a linear order with a greatest element are order-connected along an
injection exactly when, on each side of the value of `⊤`, greater elements have nearer values. -/
theorem forall_ordConnectedAlong_Ici_iff (hf : Function.Injective f) :
    (∀ a, (Ici a).OrdConnectedAlong f) ↔ ∀ ⦃a b⦄, a < b →
      (f a < f ⊤ → f b < f ⊤ → f a < f b) ∧ (f ⊤ < f a → f ⊤ < f b → f b < f a) := by
  simp only [ordConnectedAlong_iff, mem_Ici]
  refine ⟨fun h a b hab ↦ ⟨fun ha _ ↦ ?_, fun ha _ ↦ ?_⟩, fun h a x hx y hy z h₁ h₂ ↦ ?_⟩
  · by_contra hc
    exact hab.not_ge (h b b le_rfl ⊤ le_top a (not_lt.1 hc) ha.le)
  · by_contra hc
    exact hab.not_ge (h b ⊤ le_top b le_rfl a ha.le (not_lt.1 hc))
  · by_contra hz
    have hzx := (not_le.1 hz).trans_le hx
    have hzy := (not_le.1 hz).trans_le hy
    rcases lt_or_gt_of_ne (hf.ne (ne_top_of_lt hzx)) with hc | hc
    · exact h₁.not_gt ((h hzx).1 hc (h₁.trans_lt hc))
    · exact h₂.not_gt ((h hzy).2 hc (hc.trans_le h₂))

/-- Two injections along which the sets `Set.Ici a` are order-connected induce the same order if
they put the same elements above `⊤`. -/
theorem lt_of_forall_ordConnectedAlong_Ici (hf : Function.Injective f)
    (hg : Function.Injective g) (hf' : ∀ a, (Ici a).OrdConnectedAlong f)
    (hg' : ∀ a, (Ici a).OrdConnectedAlong g) (h : ∀ a, f ⊤ < f a ↔ g ⊤ < g a) {x y : α}
    (hxy : f x < f y) : g x < g y := by
  have h' : ∀ a, f a < f ⊤ → g a < g ⊤ := fun a ha ↦
    (not_lt.1 ((h a).not.1 ha.not_gt)).lt_of_ne (hg.ne fun e ↦ ha.ne (congrArg f e))
  rw [forall_ordConnectedAlong_Ici_iff hf] at hf'
  rw [forall_ordConnectedAlong_Ici_iff hg] at hg'
  have hne : x ≠ y := fun e ↦ hxy.ne (congrArg f e)
  rcases lt_trichotomy (f x) (f ⊤) with hx | hx | hx
  · rcases lt_trichotomy (f y) (f ⊤) with hy | hy | hy
    · exact (hg' ((lt_or_gt_of_ne hne).resolve_right fun e ↦ hxy.not_gt ((hf' e).1 hy hx))).1
        (h' x hx) (h' y hy)
    · exact hf hy ▸ h' x hx
    · exact (h' x hx).trans ((h y).1 hy)
  · rw [hf hx] at hxy ⊢
    exact (h y).1 hxy
  · have hy := hx.trans hxy
    exact (hg' ((lt_or_gt_of_ne hne).resolve_left fun e ↦ hxy.not_gt ((hf' e).2 hx hy))).2
      ((h y).1 hy) ((h x).1 hx)

end OrderTop

end Set
