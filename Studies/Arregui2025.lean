module

public import Linglib.Data.Examples.Arregui2025
public import Linglib.Semantics.Focus.Particles
public import Linglib.Pragmatics.OptimalAssertion.Basic
public import Linglib.Semantics.Questions.Inquisitive.OfPartition
public import Linglib.Semantics.Questions.Partition.Answer
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Arregui (2025): At least, at most revisited

The modifiers *at least* and *at most* are focus particles over ranked alternatives,
`Focus.atLeast` and `Focus.atMost`, and a numeral means *exactly `n`*. A modal quantifies over a
domain, and what matters about the domain at a world is the set `S w` of the amounts found in it.
*Must have at least `n`* says that `n` is a lower bound of `S w`, and *can have at most `n`* that it
is an upper bound. *Can have at least `n`* says only that some amount from `n` up is in `S w`.

An assertion is meant to resolve the question under discussion. Here the question is the value of a
function `f`, such as the least amount permitted, and a state resolves it when it leaves one value
of `f` open. *At least* and *at most* leave several open, and the hearer concludes that the speaker
is ignorant. A hearer who takes the speaker to be authoritative instead adds the assumption that
some amount is among those permitted, if there is just one amount for which this resolves the
question. When `n` is a bound of `S w`, adding that `n` is permitted makes it the least or the
greatest element.

So *must* with *at least* and *can* with *at most* have an authoritative reading and *can* with
*at least* has none. The two modifiers are order duals, and the difference is between bounding a set
and meeting it. When a single amount is permitted, a sentence that leaves two amounts open has no
authoritative reading.

## Implementation notes

* The domain of the quantifier is an arbitrary set for each world. With accessible worlds as the
  domain it is a modal, and with the linguists of a world it is *every linguist*.
* A context that leaves open which range of amounts is permitted is one where every nonempty finite
  set is the set of permitted amounts at some world. The paper's toy contexts show finitely many
  cells of it.
* The assumption the hearer adds ranges over the propositions that an amount is permitted, which
  are the ones the paper considers.

## References

* [arregui-2025]
-/

@[expose] public section

namespace Arregui2025

open Set Focus Inquisitive.Proposition
open Examples (Modal Modifier)

variable {W V α : Type*} [LinearOrder α]

/-! ### Truth conditions -/

/-- The two scope orders of a modal and a superlative modifier. -/
inductive Scope
  | modalWide
  | modifierWide

/-- The focus particle a superlative modifier denotes, over alternatives ranked by amount
((10), (12)). -/
def particle : Modifier → (α → Set W) → α → Set W
  | .atLeast => atLeast (· ≥ ·) univ
  | .atMost => atMost (· ≥ ·) univ

/-- A modal quantifies over the domain `R w`. -/
def quantify (R : W → Set V) : Modal → (W → Set V) → Set W
  | .can, p => {w | ∃ v ∈ R w, v ∈ p w}
  | .must, p => {w | ∀ v ∈ R w, v ∈ p w}

/-- A sentence with a modal and a modified numeral, on either scope, where `μ w v` is the amount of
`v` at `w`. -/
def denote (R : W → Set V) (μ : W → V → α) (q : Modal) (m : Modifier) : Scope → α → Set W
  | .modalWide, n => quantify R q fun w ↦ particle m (fun i ↦ μ w ⁻¹' {i}) n
  | .modifierWide, n => particle m (fun i ↦ quantify R q fun w ↦ μ w ⁻¹' {i}) n

/-- The amounts found in the domain at a world. -/
def amounts (R : W → Set V) (μ : W → V → α) (w : W) : Set α := μ w '' R w

section Denote

variable {R : W → Set V} {μ : W → V → α} {n : α} {w : W}

-- (47a)
theorem denote_must_atLeast :
    denote R μ .must .atLeast .modalWide n = {w | n ∈ lowerBounds (amounts R μ w)} := by
  ext w; simp [denote, quantify, particle, amounts, mem_lowerBounds]

-- (49b)
theorem denote_must_atMost :
    denote R μ .must .atMost .modalWide n = {w | n ∈ upperBounds (amounts R μ w)} := by
  ext w; simp [denote, quantify, particle, amounts, mem_upperBounds]

-- (38a)
theorem denote_can_atMost :
    denote R μ .can .atMost .modifierWide n = {w | n ∈ upperBounds (amounts R μ w)} := by
  ext w; simp [denote, quantify, particle, amounts, mem_upperBounds]

-- (42a), (43b)
theorem denote_can_atLeast (s : Scope) :
    denote R μ .can .atLeast s n = {w | (amounts R μ w ∩ Ici n).Nonempty} := by
  ext w
  cases s <;> simp [denote, quantify, particle, amounts, Set.Nonempty]

-- (51b)
theorem denote_can_atMost_modalWide :
    denote R μ .can .atMost .modalWide n = {w | (amounts R μ w ∩ Iic n).Nonempty} := by
  ext w; simp [denote, quantify, particle, amounts, Set.Nonempty]

-- (55b)
theorem denote_must_atLeast_modifierWide :
    denote R μ .must .atLeast .modifierWide n = {w | ∃ i ∈ Ici n, amounts R μ w ⊆ {i}} := by
  ext w; simp [denote, quantify, particle, amounts, and_comm, subset_def]

-- (56b)
theorem denote_must_atMost_modifierWide :
    denote R μ .must .atMost .modifierWide n = {w | ∀ i, amounts R μ w ⊆ {i} → i ≤ n} := by
  ext w; simp [denote, quantify, particle, amounts, subset_def]

end Denote

/-! ### Authority-driven strengthening -/

variable {S : W → Set α} {f : W → α} {C p : Set W} {n : α}

/-- In the context `C`, an assertion of `p` has an authoritative reading for the question of the
value of `f` when it is a partial answer, ruling out some value, and there is just one amount whose
presence in `S w`, added to `p`, resolves the question. -/
structure IsAuthoritative (S : W → Set α) (f : W → α) (C p : Set W) : Prop where
  addresses : (Setoid.ker f).CloserToAnswer (C ∩ p) C
  existsUnique : ∃! m, (C ∩ p ∩ {w | m ∈ S w}).Nonempty ∧
    C ∩ p ∩ {w | m ∈ S w} ∈ fromSetoid (Setoid.ker f)

/-- A context is varied when any nonempty finite set of amounts may be the
set of those permitted. -/
def IsVaried (S : W → Set α) (C : Set W) : Prop :=
  ∀ T : Set α, T.Finite → T.Nonempty → ∃ w ∈ C, S w = T

/-- In a varied context, asserting that `n` is a lower bound of them has an authoritative
reading for the question of the least one: the added assumption makes `n` the least. -/
theorem isAuthoritative_lowerBounds (hf : ∀ w, IsLeast (S w) (f w)) (hC : IsVaried S C)
    (hn : ¬ IsBot n) : IsAuthoritative S f C {w | n ∈ lowerBounds (S w)} := by
  have val {w T k} (hw : S w = T) (hk : IsLeast T k) : f w = k := (hf w).unique (hw ▸ hk)
  constructor
  · obtain ⟨k, hk⟩ := not_forall.1 hn
    obtain ⟨w, hwC, hw⟩ := hC {k} (finite_singleton k) (singleton_nonempty k)
    refine Setoid.closerToAnswer_ker.2 ⟨inter_subset_left, image_mono inter_subset_left, fun h ↦ ?_⟩
    obtain ⟨v, ⟨-, hv⟩, hvk⟩ := h (mem_image_of_mem f hwC)
    exact hk ((hv (hf v).1).trans_eq (hvk.trans (val hw isLeast_singleton)))
  · refine ⟨n, ⟨?_, ?_⟩, fun m ⟨⟨w, ⟨_, hwn⟩, hwm⟩, hm⟩ ↦ ?_⟩
    · obtain ⟨w, hwC, hw⟩ := hC {n} (finite_singleton n) (singleton_nonempty n)
      exact ⟨w, ⟨hwC, by simp [hw]⟩, by simp [hw]⟩
    · refine mem_fromSetoid_ker.2 ?_
      rintro _ ⟨w, ⟨⟨-, hw⟩, hw'⟩, rfl⟩ _ ⟨v, ⟨⟨-, hv⟩, hv'⟩, rfl⟩
      rw [(hf w).unique ⟨hw', hw⟩, (hf v).unique ⟨hv', hv⟩]
    · have hnm : n ≤ m := hwn hwm
      obtain ⟨u, huC, hu⟩ := hC {n, m} (toFinite _) (insert_nonempty _ _)
      obtain ⟨v, hvC, hv⟩ := hC {m} (finite_singleton m) (singleton_nonempty m)
      have := mem_fromSetoid_ker.1 hm
        (mem_image_of_mem f ⟨⟨huC, by simp [hu, lowerBounds, hnm]⟩, by simp [hu]⟩)
        (mem_image_of_mem f ⟨⟨hvC, by simp [hv, hnm]⟩, by simp [hv]⟩)
      rw [val hu (k := n) (by simp [IsLeast, lowerBounds, hnm]), val hv isLeast_singleton] at this
      exact this.symm

theorem isAuthoritative_upperBounds (hf : ∀ w, IsGreatest (S w) (f w)) (hC : IsVaried S C)
    (hn : ¬ IsTop n) : IsAuthoritative S f C {w | n ∈ upperBounds (S w)} :=
  isAuthoritative_lowerBounds (α := αᵒᵈ) hf hC hn

omit [LinearOrder α] in
theorem not_isAuthoritative_of_ne {m k : α} (hmk : m ≠ k)
    (hm : (C ∩ p ∩ {w | m ∈ S w}).Nonempty ∧ (f '' (C ∩ p ∩ {w | m ∈ S w})).Subsingleton)
    (hk : (C ∩ p ∩ {w | k ∈ S w}).Nonempty ∧ (f '' (C ∩ p ∩ {w | k ∈ S w})).Subsingleton) :
    ¬ IsAuthoritative S f C p :=
  fun h ↦ hmk (h.existsUnique.unique ⟨hm.1, mem_fromSetoid_ker.2 hm.2⟩
    ⟨hk.1, mem_fromSetoid_ker.2 hk.2⟩)

omit [LinearOrder α] in
/-- Where a single amount is at issue, as in *Alma had at least two churros*, a sentence that leaves
two amounts open has no authoritative reading. -/
theorem not_isAuthoritative_of_singleton (hS : ∀ w ∈ C ∩ p, S w = {f w})
    (hp : (f '' (C ∩ p)).Nontrivial) : ¬ IsAuthoritative S f C p := by
  obtain ⟨_, ⟨w, hw, rfl⟩, _, ⟨v, hv, rfl⟩, hne⟩ := hp
  have key {u} (hu : u ∈ C ∩ p) : (C ∩ p ∩ {w | f u ∈ S w}).Nonempty ∧
      (f '' (C ∩ p ∩ {w | f u ∈ S w})).Subsingleton := by
    refine ⟨⟨u, hu, by simp [hS u hu]⟩, ?_⟩
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    simp only [mem_ofPred_eq, hS x hx, hS y hy, mem_singleton_iff] at hx' hy'
    exact hx'.symm.trans hy'
  exact not_isAuthoritative_of_ne hne (key hw) (key hv)

theorem image_inter_nonempty_Ici (hf : ∀ w, IsLeast (S w) (f w)) (hC : IsVaried S C) :
    f '' (C ∩ {w | (S w ∩ Ici n).Nonempty}) = f '' C := by
  refine (image_mono inter_subset_left).antisymm ?_
  rintro _ ⟨w, -, rfl⟩
  obtain ⟨v, hvC, hv⟩ := hC {f w, max (f w) n} (toFinite _) (insert_nonempty _ _)
  exact ⟨v, ⟨hvC, max (f w) n, by simp [hv], le_max_right _ _⟩,
    (hf v).unique (by simp [hv, IsLeast, lowerBounds])⟩

theorem image_inter_nonempty_Iic (hf : ∀ w, IsGreatest (S w) (f w)) (hC : IsVaried S C) :
    f '' (C ∩ {w | (S w ∩ Iic n).Nonempty}) = f '' C :=
  image_inter_nonempty_Ici (α := αᵒᵈ) hf hC

theorem not_isAuthoritative_nonempty_Ici [NoMaxOrder α] (hf : ∀ w, IsGreatest (S w) (f w))
    (hC : IsVaried S C) : ¬ IsAuthoritative S f C {w | (S w ∩ Ici n).Nonempty} := by
  rintro ⟨-, m, ⟨-, hm⟩, -⟩
  obtain ⟨k, hk⟩ := exists_gt (max m n)
  have key (i) (hi : max m n ≤ i) :
      i ∈ f '' (C ∩ {w | (S w ∩ Ici n).Nonempty} ∩ {w | m ∈ S w}) := by
    obtain ⟨w, hwC, hw⟩ := hC {m, i} (toFinite _) (insert_nonempty _ _)
    exact ⟨w, ⟨⟨hwC, i, by simp [hw], (le_max_right _ _).trans hi⟩, by simp [hw]⟩,
      (hf w).unique (by simp [hw, IsGreatest, upperBounds, (le_max_left _ _).trans hi])⟩
  exact hk.ne (mem_fromSetoid_ker.1 hm (key _ le_rfl) (key _ hk.le))

-- The hypotheses on contexts hold together where each world is a set of permitted amounts.
example : IsVaried (fun T : {T : Set ℕ // T.Finite ∧ T.Nonempty} ↦ T.1) univ ∧
    ∀ T : {T : Set ℕ // T.Finite ∧ T.Nonempty}, (∃ a, IsLeast T.1 a) ∧ ∃ b, IsGreatest T.1 b :=
  ⟨fun T h h' ↦ ⟨⟨T, h, h'⟩, mem_univ _, rfl⟩, fun T ↦
    ⟨exists_min_image _ id T.2.1 T.2.2, exists_max_image _ id T.2.1 T.2.2⟩⟩

/-! ### Predictions -/

section Predictions

variable {R : W → Set V} {μ : W → V → α} {lo hi : W → α}

-- (46), (48)
theorem must_atLeast (hlo : ∀ w, IsLeast (amounts R μ w) (lo w)) (hC : IsVaried (amounts R μ) C)
    (hn : ¬ IsBot n) :
    IsAuthoritative (amounts R μ) lo C (denote R μ .must .atLeast .modalWide n) := by
  rw [denote_must_atLeast]
  exact isAuthoritative_lowerBounds hlo hC hn

-- (61), (64): *must have more than `n`* bounds the options from below by the next amount
theorem must_moreThan [SuccOrder α] [NoMaxOrder α]
    (hlo : ∀ w, IsLeast (amounts R μ w) (lo w)) (hC : IsVaried (amounts R μ) C) :
    IsAuthoritative (amounts R μ) lo C (quantify R .must fun w ↦ {v | n < μ w v}) := by
  have : quantify R .must (fun w ↦ {v | n < μ w v}) =
      {w | Order.succ n ∈ lowerBounds (amounts R μ w)} := by
    ext w; simp [quantify, amounts, mem_lowerBounds, Order.succ_le_iff]
  rw [this]
  exact isAuthoritative_lowerBounds hlo hC fun h ↦ (Order.lt_succ n).not_ge (h n)

-- (49), (50)
theorem must_atMost (hhi : ∀ w, IsGreatest (amounts R μ w) (hi w)) (hC : IsVaried (amounts R μ) C)
    (hn : ¬ IsTop n) :
    IsAuthoritative (amounts R μ) hi C (denote R μ .must .atMost .modalWide n) := by
  rw [denote_must_atMost]
  exact isAuthoritative_upperBounds hhi hC hn

-- (37), (39)
theorem can_atMost (hhi : ∀ w, IsGreatest (amounts R μ w) (hi w)) (hC : IsVaried (amounts R μ) C)
    (hn : ¬ IsTop n) :
    IsAuthoritative (amounts R μ) hi C (denote R μ .can .atMost .modifierWide n) := by
  rw [denote_can_atMost]
  exact isAuthoritative_upperBounds hhi hC hn

/-- *Can have at least `n`* has no authoritative reading on either scope, whether the question is
the least amount permitted or the greatest. -/
theorem can_atLeast [NoMaxOrder α] (hlo : ∀ w, IsLeast (amounts R μ w) (lo w))
    (hhi : ∀ w, IsGreatest (amounts R μ w) (hi w)) (hC : IsVaried (amounts R μ) C) (s : Scope) :
    ¬ IsAuthoritative (amounts R μ) lo C (denote R μ .can .atLeast s n) ∧
      ¬ IsAuthoritative (amounts R μ) hi C (denote R μ .can .atLeast s n) := by
  rw [denote_can_atLeast]
  exact ⟨fun h ↦ (Setoid.closerToAnswer_ker.1 h.addresses).2.ne (image_inter_nonempty_Ici hlo hC),
    not_isAuthoritative_nonempty_Ici hhi hC⟩

-- (51), (52)
theorem can_atMost_modalWide (hhi : ∀ w, IsGreatest (amounts R μ w) (hi w))
    (hC : IsVaried (amounts R μ) C) :
    ¬ IsAuthoritative (amounts R μ) hi C (denote R μ .can .atMost .modalWide n) := by
  rw [denote_can_atMost_modalWide]
  exact fun h ↦ (Setoid.closerToAnswer_ker.1 h.addresses).2.ne (image_inter_nonempty_Iic hhi hC)

-- (54), (55)
theorem must_atLeast_modifierWide [NoMaxOrder α] (hlo : ∀ w, IsLeast (amounts R μ w) (lo w))
    (hC : IsVaried (amounts R μ) C) :
    ¬ IsAuthoritative (amounts R μ) lo C (denote R μ .must .atLeast .modifierWide n) := by
  rw [denote_must_atLeast_modifierWide]
  have hS : ∀ w ∈ C ∩ {w | ∃ i ∈ Ici n, amounts R μ w ⊆ {i}}, amounts R μ w = {lo w} := by
    rintro w ⟨-, i, -, hi⟩
    exact (subset_singleton_iff_eq.1 hi).elim (fun h ↦ absurd (h ▸ (hlo w).1) (notMem_empty _))
      fun h ↦ by rw [h, (hlo w).unique (h ▸ isLeast_singleton)]
  obtain ⟨k, hk⟩ := exists_gt n
  have key (i) (hi : n ≤ i) : i ∈ lo '' (C ∩ {w | ∃ i ∈ Ici n, amounts R μ w ⊆ {i}}) := by
    obtain ⟨w, hwC, hw⟩ := hC {i} (finite_singleton i) (singleton_nonempty i)
    exact ⟨w, ⟨hwC, i, hi, hw.subset⟩, (hlo w).unique (hw ▸ isLeast_singleton)⟩
  exact not_isAuthoritative_of_singleton hS ⟨n, key n le_rfl, k, key k hk.le, hk.ne⟩

-- (44), (45)
theorem mem_denote_atLeast_of_singleton {w : W} {a : α} (h : amounts R μ w = {a}) (q : Modal)
    (s : Scope) : w ∈ denote R μ q .atLeast s n ↔ n ≤ a := by
  cases q <;> cases s <;>
    simp [denote_can_atLeast, denote_must_atLeast, denote_must_atLeast_modifierWide, h]

theorem mem_denote_atMost_of_singleton {w : W} {a : α} (h : amounts R μ w = {a}) (q : Modal)
    (s : Scope) : w ∈ denote R μ q .atMost s n ↔ a ≤ n := by
  cases q <;> cases s <;>
    simp [denote_can_atMost, denote_can_atMost_modalWide, denote_must_atMost,
      denote_must_atMost_modifierWide, h]

/-- In a varied context, a sentence of the paper is judged to have an authoritative reading just in
case some scope of it has one, for the question of the least or of the greatest amount. -/
theorem authoritative_judgment {R : W → Set V} {μ : W → V → ℕ} {lo hi : W → ℕ} {n : ℕ}
    (hlo : ∀ w, IsLeast (amounts R μ w) (lo w)) (hhi : ∀ w, IsGreatest (amounts R μ w) (hi w))
    (hC : IsVaried (amounts R μ) C) (hn : 0 < n) (x : Examples.Example) :
    ∀ q ∈ x.modal, ∀ m ∈ x.modifier,
      ((∃ s, IsAuthoritative (amounts R μ) lo C (denote R μ q m s n) ∨
          IsAuthoritative (amounts R μ) hi C (denote R μ q m s n)) ↔
        x.reading .authoritative = some .acceptable) := by
  rintro q hq m hm
  cases x <;> obtain rfl := Option.some.inj hq <;> obtain rfl := Option.some.inj hm
  · exact iff_of_true
      ⟨.modifierWide, .inr (can_atMost hhi hC fun h ↦ (h (n + 1)).not_gt n.lt_succ_self)⟩ rfl
  · exact iff_of_true ⟨.modalWide, .inl (must_atLeast hlo hC fun h ↦ (h 0).not_gt hn)⟩ rfl
  · exact iff_of_false (fun ⟨s, h⟩ ↦ h.elim (can_atLeast hlo hhi hC s).1
      (can_atLeast hlo hhi hC s).2) (by decide)

end Predictions

/-! ### Comparison with the scalar alternatives of a disjunction -/

/-- On the neo-Gricean account, a speaker with information `k` who says *at least `n`* is certain of
neither of its alternatives, *exactly `n`* and *more than `n`* ((35)): the sentence is an optimal
assertion. This holds just in case `n` is the least amount the speaker leaves open and not the only
one. -/
theorem isOptimal_atLeast_iff {k : Set W} (hn : (f ⁻¹' {n}).Nonempty)
    (hn' : (f ⁻¹' Ioi n).Nonempty) :
    OptimalAssertion.IsOptimal {f ⁻¹' {n}, f ⁻¹' Ioi n} (f ⁻¹' Ici n) k ↔
      IsLeast (f '' k) n ∧ (f '' k).Nontrivial := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hn'
  have h₁ : f ⁻¹' {n} ⊂ f ⁻¹' Ici n :=
    ⟨fun _ hw ↦ ge_of_eq hw, fun h ↦ hb.ne' (h (le_of_lt hb))⟩
  have h₂ : f ⁻¹' Ioi n ⊂ f ⁻¹' Ici n :=
    ⟨fun _ hw ↦ le_of_lt hw, fun h ↦ lt_irrefl n ((h (ge_of_eq ha)).trans_eq ha)⟩
  simp only [OptimalAssertion.isOptimal_iff, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp,
    forall_eq, h₁, h₂, not_true_eq_false, imp_false]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    obtain ⟨w, hw, hwn⟩ := not_subset.1 h₁
    obtain ⟨v, hv, hvn⟩ := not_subset.1 h₂
    have hv' : f v = n := (not_lt.1 hvn).antisymm (h hv)
    exact ⟨⟨⟨v, hv, hv'⟩, forall_mem_image.2 h⟩,
      ⟨_, mem_image_of_mem f hv, _, mem_image_of_mem f hw, fun he ↦ hwn (he.symm.trans hv')⟩⟩
  · rintro ⟨⟨⟨v, hv, rfl⟩, h⟩, hnt⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hne⟩ := hnt.exists_ne (f v)
    exact ⟨fun u hu ↦ h (mem_image_of_mem f hu), fun h' ↦ hne (h' hw), fun h' ↦ lt_irrefl _ (h' hv)⟩

end Arregui2025
