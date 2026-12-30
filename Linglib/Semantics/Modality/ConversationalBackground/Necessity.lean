module

public import Linglib.Semantics.Modality.ConversationalBackground.Basic
public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Logic.Modal.Defs

/-!
# Necessity and possibility relative to conversational backgrounds

A modal base `f` and an ordering source `g` determine, at each point `a`, which propositions are
necessities there. The points `a` are worlds, or events or other things a modal is anchored to. In
Kratzer's definition a proposition is a necessity if every accessible world
`u` has an accessible world `v` at least as good, `v ≤[g w] u`, such that the proposition is true
at every accessible world at least as good as `v`.

## Main definitions

* `ConversationalBackground.necessity f g a`: the filter of necessities at `a`.
* `ConversationalBackground.possibility f g a p`: `pᶜ` is not a necessity at `a`.
* `ConversationalBackground.goodPossibility f g a p`: some accessible world `u` is such that `p` is
  true at every accessible world at least as good as `u`.
* `ConversationalBackground.atLeastAsGoodPossibility f g a p q`: every accessible world of `q` has
  an accessible world of `p` at least as good.
* `ConversationalBackground.betterPossibility f g a p q`: `p` is at least as good a possibility as
  `q` and not conversely.
* `ConversationalBackground.weakNecessity f g w p`: `p` is a better possibility than `pᶜ`.
* `ConversationalBackground.slightPossibility f g a p`: `p` is a possibility and `pᶜ` a weak
  necessity.
* `f.LimitAssumption g a`: every world accessible from `a` has a best world at least as good.
* `ConversationalBackground.simpleNecessity f w`: the filter of propositions true at every world
  accessible from `a`.

## Main statements

* `ConversationalBackground.necessity_neBot_iff`: the necessities at `a` are consistent if and only
  if some world is accessible from `a`.
* `ConversationalBackground.weakNecessity_of_mem_necessity`,
  `ConversationalBackground.goodPossibility_of_weakNecessity`: where some world is accessible a
  necessity is a weak necessity, and a weak necessity is a good possibility.
* `ConversationalBackground.weakNecessity_iff_goodPossibility`: when any two accessible worlds
  compare, weak necessity is good possibility.
* `ConversationalBackground.necessity_eq_principal`: under the Limit Assumption, a proposition is a
  necessity if and only if it is true at every best world.
* `ConversationalBackground.necessity_bot`: over the empty ordering source, necessity is simple
  necessity.
* `ConversationalBackground.box_accessible_iff`: simple necessity is `□` along the accessibility
  relation of the modal base.
* `ConversationalBackground.necessity_eq_simpleNecessity_sup`: if some accessible world verifies
  every premise of the ordering source, a proposition is a necessity if and only if it is true at
  every such world.

## Implementation notes

The necessities at a world are a filter, and membership in it unfolds to Kratzer's definition by
`rfl`. Closure of necessity under consequence and conjunction, consistency, and truth of what is
necessary are then statements about a filter, as for the neighbourhoods of a point. Good
possibility need not be closed under conjunction, so it is a proposition and not a filter.

Kratzer's earlier name for necessity and possibility is human necessity and human possibility.
Comparative possibility says that the accessible worlds of one proposition are coinitial for
those of the other under the ordering at the world; the revised notion of [kratzer-2012] is not
stated relative to backgrounds here.

## References

* [kratzer-1977]
* [kratzer-1981]
* [kratzer-1991]
* [kratzer-2012]
* [portner-rubinstein-2020]
-/

@[expose] public section

open scoped Preorder

open Filter ModalLogic SetRel

variable {α W : Type*}

variable {f g : ConversationalBackground α W} {a : α} {s : Set W}

/-! ### Necessity

Kratzer's definition does not suppose that there are best worlds: it asks each accessible world to
have an accessible world at least as good, at and below which the proposition holds throughout. -/

/-- The necessities at `a` under a modal base `f` and an ordering source `g`. `s` is a necessity
when every accessible world `u` has an accessible world `v` at least as good as `u` such that `s`
is true at every accessible world at least as good as `v`, Definition 6 of [kratzer-1991]. -/
def ConversationalBackground.necessity (f g : ConversationalBackground α W) (a : α) : Filter W :=
  atBotOn[Preorder.ofLowerSets (g a)] (f.accessibleWorlds a)

theorem ConversationalBackground.mem_necessity : s ∈ f.necessity g a ↔ ∀ u ∈ f.accessibleWorlds a,
    ∃ v ∈ f.accessibleWorlds a, (v ≤[g a] u) ∧ ∀ z ∈ f.accessibleWorlds a, (z ≤[g a] v) → z ∈ s :=
  .rfl

/-- The necessities at `a` are consistent if and only if some world is accessible from `a`: axiom
**D**, whatever the ordering source. -/
theorem ConversationalBackground.necessity_neBot_iff :
    (f.necessity g a).NeBot ↔ (f.accessibleWorlds a).Nonempty :=
  atBotOn_neBot_iff

/-- `s` is a possibility at `a` when its negation is not a necessity there,
Definition 8 of [kratzer-1991]. -/
def ConversationalBackground.possibility (f g : ConversationalBackground α W) (a : α) (s : Set W) :
    Prop :=
  ∃ᶠ v in f.necessity g a, v ∈ s

theorem ConversationalBackground.possibility_iff_compl_notMem :
    f.possibility g a s ↔ sᶜ ∉ f.necessity g a :=
  .rfl

/-- `s` is a good possibility at `a` when some accessible world `u` is such that `s` is true at
every accessible world at least as good as `u`, Definition 7 of [kratzer-1991]. -/
def ConversationalBackground.goodPossibility (f g : ConversationalBackground α W) (a : α)
    (s : Set W) : Prop :=
  ∃ u ∈ f.accessibleWorlds a, ∀ v ∈ f.accessibleWorlds a, (v ≤[g a] u) → v ∈ s

theorem ConversationalBackground.goodPossibility_iff : f.goodPossibility g a s ↔
    ∃ u ∈ f.accessibleWorlds a, ∀ v ∈ f.accessibleWorlds a, (v ≤[g a] u) → v ∈ s :=
  .rfl

theorem ConversationalBackground.goodPossibility_of_mem_necessity
    (hne : (f.accessibleWorlds a).Nonempty)
    (h : s ∈ f.necessity g a) : f.goodPossibility g a s :=
  exists_of_mem_atBotOn h hne

/-- A good possibility is a possibility. -/
theorem ConversationalBackground.possibility_of_goodPossibility (h : f.goodPossibility g a s) :
    f.possibility g a s := fun hN ↦
  let ⟨u, hu, hs⟩ := h
  let ⟨v, hv, hvu, hz⟩ := ConversationalBackground.mem_necessity.1 hN u hu
  hz v hv (@le_refl _ (≤[g a]) v) (hs v hv hvu)

/-! ### Comparative possibility and the graded notions -/

/-- `p` is at least as good a possibility as `q` at `a` when every accessible world of `q` has an
accessible world of `p` at least as good, Definition 9 of [kratzer-1991]. -/
def ConversationalBackground.atLeastAsGoodPossibility (f g : ConversationalBackground α W) (a : α)
    (p q : Set W) : Prop :=
  @IsCoinitialFor W (≤[g a]).toLE (f.accessibleWorlds a ∩ q) (f.accessibleWorlds a ∩ p)

theorem ConversationalBackground.atLeastAsGoodPossibility_iff {p q : Set W} :
    f.atLeastAsGoodPossibility g a p q ↔ ∀ u ∈ f.accessibleWorlds a, u ∈ q →
      ∃ v ∈ f.accessibleWorlds a, (v ≤[g a] u) ∧ v ∈ p :=
  ⟨fun h _ hu huq ↦ let ⟨v, hv, hvu⟩ := h ⟨hu, huq⟩; ⟨v, hv.1, hvu, hv.2⟩,
    fun h u hu ↦ let ⟨v, hv, hvu, hvp⟩ := h u hu.1 hu.2; ⟨v, ⟨hv, hvp⟩, hvu⟩⟩

/-- `p` is a better possibility than `q` at `a` when it is at least as good a possibility as `q`
and `q` is not at least as good a possibility as `p`, Definition 10 of [kratzer-1991]. -/
def ConversationalBackground.betterPossibility (f g : ConversationalBackground α W) (a : α)
    (p q : Set W) : Prop :=
  f.atLeastAsGoodPossibility g a p q ∧ ¬ f.atLeastAsGoodPossibility g a q p

/-- `s` is a weak necessity at `a` when it is a better possibility than its negation,
Definition 11 of [kratzer-1991]. -/
def ConversationalBackground.weakNecessity (f g : ConversationalBackground α W) (a : α)
    (s : Set W) :
    Prop :=
  f.betterPossibility g a s sᶜ

/-- `s` is a slight possibility at `a` when it is a possibility and its negation is a weak
necessity, Definition 12 of [kratzer-1991]. -/
def ConversationalBackground.slightPossibility (f g : ConversationalBackground α W) (a : α)
    (s : Set W) : Prop :=
  f.possibility g a s ∧ f.weakNecessity g a sᶜ

/-- Where some world is accessible, a necessity is a weak necessity. -/
theorem ConversationalBackground.weakNecessity_of_mem_necessity
    (hne : (f.accessibleWorlds a).Nonempty)
    (h : s ∈ f.necessity g a) : f.weakNecessity g a s := by
  refine ⟨fun b hb ↦ ?_, fun h' ↦ ?_⟩
  · obtain ⟨v, hv, hvb, hz⟩ := ConversationalBackground.mem_necessity.1 h b hb.1
    exact ⟨v, ⟨hv, hz v hv (@le_refl _ (≤[g a]) v)⟩, hvb⟩
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨v, hv, -, hz⟩ := ConversationalBackground.mem_necessity.1 h u hu
    obtain ⟨b, hb, hbv⟩ := h' ⟨hv, hz v hv (@le_refl _ (≤[g a]) v)⟩
    exact hb.2 (hz b hb.1 hbv)

/-- A weak necessity is a good possibility. -/
theorem ConversationalBackground.goodPossibility_of_weakNecessity (h : f.weakNecessity g a s) :
    f.goodPossibility g a s :=
  by_contra fun hg ↦ h.2 fun a ha ↦ by_contra fun hna ↦
    hg ⟨a, ha.1, fun v hv hva ↦ by_contra fun hvs ↦ hna ⟨v, ⟨hv, hvs⟩, hva⟩⟩

/-- When any two accessible worlds compare, weak necessity is good possibility. -/
theorem ConversationalBackground.weakNecessity_iff_goodPossibility
    (htot : ∀ u ∈ f.accessibleWorlds a, ∀ v ∈ f.accessibleWorlds a, (u ≤[g a] v) ∨ (v ≤[g a] u)) :
    f.weakNecessity g a s ↔ f.goodPossibility g a s := by
  refine ⟨ConversationalBackground.goodPossibility_of_weakNecessity, fun ⟨u, hu, hs⟩ ↦ ?_⟩
  have hus : u ∈ s := hs u hu (@le_refl _ (≤[g a]) u)
  exact ⟨fun b hb ↦ ⟨u, ⟨hu, hus⟩, (htot u hu b hb.1).resolve_right fun hbu ↦ hb.2 (hs b hb.1 hbu)⟩,
    fun h' ↦ let ⟨b, hb, hbu⟩ := h' ⟨hu, hus⟩; hb.2 (hs b hb.1 hbu)⟩

theorem ConversationalBackground.weakNecessity.not_compl (h : f.weakNecessity g a s) :
    ¬ f.weakNecessity g a sᶜ := fun h' ↦ h.2 (by simpa only [compl_compl] using h'.1)

theorem ConversationalBackground.slightPossibility.not_weakNecessity (h : f.slightPossibility g a s)
    :
    ¬ f.weakNecessity g a s := fun h' ↦ h'.not_compl h.2

/-! ### The Limit Assumption -/

/-- A necessity holds at every best world. -/
theorem ConversationalBackground.principal_bestWorlds_le_necessity : 𝓟 (f.bestWorlds g a) ≤
    f.necessity g a :=
  fun _ h ↦ setOf_minimalFor_subset_of_mem_atBotOn h

/-- The Limit Assumption holds at `a` when every accessible world has a best world at least as
good as it. -/
def ConversationalBackground.LimitAssumption (f g : ConversationalBackground α W) (a : α) : Prop :=
  @IsCoinitialFor W (≤[g a]).toLE (f.accessibleWorlds a) (f.bestWorlds g a)

theorem ConversationalBackground.LimitAssumption.of_finite [Finite W]
    (f g : ConversationalBackground α W) (a : α) :
    f.LimitAssumption g a := fun _ hu ↦
  Preorder.exists_le_mem_minimals (letI := ≤[g a]; wellFounded_lt) hu

/-- An empty ordering source satisfies the Limit Assumption, every accessible world being best. -/
theorem ConversationalBackground.LimitAssumption.bot (f : ConversationalBackground α W) (a : α) :
    f.LimitAssumption ⊥ a :=
  fun u hu ↦ ⟨u, (ConversationalBackground.bestWorlds_bot f a).symm ▸ hu,
    (Preorder.ofLowerSets_le_iff _ _ _).2 fun _ _ ↦ id⟩

/-- Under the Limit Assumption the necessities are the propositions true at every best
world. -/
theorem ConversationalBackground.necessity_eq_principal (hlim : f.LimitAssumption g a) :
    f.necessity g a = 𝓟 (f.bestWorlds g a) :=
  atBotOn_eq_principal hlim

theorem ConversationalBackground.necessity_eq_principal_of_finite [Finite W] :
    f.necessity g a = 𝓟 (f.bestWorlds g a) :=
  ConversationalBackground.necessity_eq_principal (.of_finite f g a)

theorem ConversationalBackground.possibility_iff_exists_bestWorlds (hlim : f.LimitAssumption g a) :
    f.possibility g a s ↔ ∃ v ∈ f.bestWorlds g a, v ∈ s := by
  rw [ConversationalBackground.possibility, ConversationalBackground.necessity_eq_principal hlim,
      frequently_principal]

/-- Under the Limit Assumption, every necessity at `a` is true at a world `v` if and only if `v` is
one of the best worlds at `a`. Where `v` is `a` itself this is axiom **T**. -/
theorem ConversationalBackground.pure_le_necessity_iff (hlim : f.LimitAssumption g a)
    {v : W} : pure v ≤ f.necessity g a ↔ v ∈ f.bestWorlds g a := by
  rw [ConversationalBackground.necessity_eq_principal hlim, pure_le_principal]

/-- Under a modal base and an ordering source, `v` is best-accessible from `a` when it is among
the best worlds accessible from `a`. -/
def ConversationalBackground.bestAccessible (f g : ConversationalBackground α W) : SetRel α W :=
  {p | p.2 ∈ f.bestWorlds g p.1}

@[simp] theorem ConversationalBackground.mem_bestAccessible {f g : ConversationalBackground α W}
    {a : α} {v : W} :
    a ~[f.bestAccessible g] v ↔ v ∈ f.bestWorlds g a := .rfl

@[simp] theorem ConversationalBackground.bestAccessible_bot (f : ConversationalBackground α W) :
    f.bestAccessible ⊥ = f.accessible := by
  simp [ConversationalBackground.bestAccessible, ConversationalBackground.accessible]

/-- Under the Limit Assumption, necessity is `□` along the best-accessible relation. -/
theorem ConversationalBackground.box_bestAccessible_iff (hlim : f.LimitAssumption g a)
    (p : W → Prop) :
    □[f.bestAccessible g] p a ↔ ∀ᶠ v in f.necessity g a, p v := by
  rw [ConversationalBackground.necessity_eq_principal hlim, eventually_principal]; rfl

/-! ### The empty ordering source

Over the empty ordering source every accessible world is best, and the necessities are the
propositions true at every accessible world. -/

/-- The simple necessities at `a` under a modal base `f` are the propositions that follow from its
premises there, `⋂f(a) ⊆ s`, Definition 5 of [kratzer-1977]. -/
def ConversationalBackground.simpleNecessity (f : ConversationalBackground α W)
    (a : α) : Filter W :=
  𝓟 (f.accessibleWorlds a)

@[simp] theorem ConversationalBackground.mem_simpleNecessity :
    s ∈ f.simpleNecessity a ↔ f.accessibleWorlds a ⊆ s :=
  .rfl

/-- `s` is a simple possibility at `a` when its negation is not a simple necessity there. -/
def ConversationalBackground.simplePossibility (f : ConversationalBackground α W) (a : α)
    (s : Set W) : Prop :=
  ∃ᶠ v in f.simpleNecessity a, v ∈ s

/-- Simple possibility is compatibility with the premises, `⋂f(a) ∩ s ≠ ∅`, Definition 6 of
[kratzer-1977]. -/
@[simp] theorem ConversationalBackground.simplePossibility_iff :
    f.simplePossibility a s ↔ ∃ v ∈ f.accessibleWorlds a, v ∈ s :=
  frequently_principal

/-- A modal base is realistic if and only if every simple necessity at `a` is true at the world of
`a`: axiom **T**. -/
theorem ConversationalBackground.isRealistic_iff_pure_le_simpleNecessity {c : α → W} :
    f.IsRealistic c ↔ ∀ a, pure (c a) ≤ f.simpleNecessity a :=
  forall_congr' fun a ↦ (pure_le_principal (c a)).symm

@[simp] theorem ConversationalBackground.necessity_bot (f : ConversationalBackground α W) (a : α) :
    f.necessity ⊥ a = f.simpleNecessity a := by
  rw [ConversationalBackground.necessity_eq_principal (.bot f a),
      ConversationalBackground.bestWorlds_bot,
    ConversationalBackground.simpleNecessity]

theorem ConversationalBackground.goodPossibility_bot_iff :
    f.goodPossibility ⊥ a s ↔ (f.accessibleWorlds a).Nonempty ∧ s ∈ f.simpleNecessity a :=
  ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, fun v hv ↦
      h v hv ((Preorder.ofLowerSets_le_iff _ _ _).2 fun _ h ↦ h.elim)⟩,
    fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨u, hu, fun _ hv _ ↦ h hv⟩⟩

/-- Every simple necessity is a necessity. -/
theorem ConversationalBackground.necessity_le_simpleNecessity (f g : ConversationalBackground α W)
    (a : α) :
    f.necessity g a ≤ f.simpleNecessity a := fun _ hs ↦
  mem_of_superset self_mem_atBotOn hs

/-- Simple necessity is `□` along the accessibility relation of the modal base. -/
theorem ConversationalBackground.box_accessible_iff (p : W → Prop) :
    □[f.accessible] p a ↔ ∀ᶠ v in f.simpleNecessity a, p v := by
  rw [ConversationalBackground.simpleNecessity, eventually_principal]; rfl

/-! ### Totally realistic modal bases -/

/-- Over a totally realistic modal base the only best world at `a` is the world of `a`. -/
theorem ConversationalBackground.IsTotallyRealistic.bestWorlds_eq_singleton {c : α → W}
    (hf : f.IsTotallyRealistic c)
    (g : ConversationalBackground α W) (a : α) : f.bestWorlds g a = {c a} := by
  refine Set.ext fun v ↦ ?_
  rw [ConversationalBackground.mem_bestWorlds, hf a]
  refine ⟨And.left, fun hv ↦ ⟨hv, fun u hu _ ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  exact (Preorder.ofLowerSets_le_iff _ _ _).2 fun _ _ ↦ id

/-! ### Unified backgrounds

When some accessible world verifies every premise of the ordering source, it is at least as good
as every accessible world, the worlds at least as good as it are those accessible under the
unified background `f ⊔ g`, and the forces that read the ordering collapse to simple necessity
over the unified background. -/

theorem ConversationalBackground.mem_simpleNecessity_sup_of_goodPossibility
    (h : f.goodPossibility g a s) :
    s ∈ (f ⊔ g).simpleNecessity a := fun v hv ↦
  let ⟨u, _, hp⟩ := h
  let hv := (ConversationalBackground.accessibleWorlds_sup f g a).subset hv
  hp v hv.1 (ConversationalBackground.le_of_mem_accessibleWorlds hv.2 u)

private theorem mem_simpleNecessity_sup_iff {b : W} (hb : b ∈ g.accessibleWorlds a) :
    s ∈ (f ⊔ g).simpleNecessity a ↔ ∀ v ∈ f.accessibleWorlds a, (v ≤[g a] b) → v ∈ s := by
  simp only [ConversationalBackground.mem_simpleNecessity,
      ConversationalBackground.accessibleWorlds_sup, Set.subset_def,
    Set.mem_inter_iff, and_imp, ConversationalBackground.mem_accessibleWorlds_iff_le hb]

section

variable (h : ((f ⊔ g).accessibleWorlds a).Nonempty)
include h

/-- When the ordering source is consistent with the modal base, good possibility is simple
necessity over the unified backgrounds. -/
theorem ConversationalBackground.goodPossibility_iff_mem_simpleNecessity_sup :
    f.goodPossibility g a s ↔ s ∈ (f ⊔ g).simpleNecessity a :=
  let ⟨b, hb⟩ := h
  let hb := (ConversationalBackground.accessibleWorlds_sup f g a).subset hb
  (mem_simpleNecessity_sup_iff hb.2).trans ⟨fun hs ↦ ⟨b, hb.1, hs⟩, fun ⟨u, _, hp⟩ v hv hvb ↦
    hp v hv ((≤[g a]).le_trans _ _ _ hvb (ConversationalBackground.le_of_mem_accessibleWorlds hb.2
      u))⟩
    |>.symm

/-- When the ordering source is consistent with the modal base, the necessities are the
simple necessities of the unified backgrounds. -/
theorem ConversationalBackground.necessity_eq_simpleNecessity_sup :
    f.necessity g a = (f ⊔ g).simpleNecessity a :=
  letI := ≤[g a]
  let ⟨_, hb⟩ := h
  let hb := (ConversationalBackground.accessibleWorlds_sup f g a).subset hb
  Filter.ext fun _ ↦ (mem_atBotOn_iff_of_least hb.1
    fun v _ ↦ ConversationalBackground.le_of_mem_accessibleWorlds hb.2 v).trans
      (mem_simpleNecessity_sup_iff hb.2).symm

theorem ConversationalBackground.goodPossibility_iff_mem_necessity :
    f.goodPossibility g a s ↔ s ∈ f.necessity g a := by
  rw [ConversationalBackground.goodPossibility_iff_mem_simpleNecessity_sup h,
    ConversationalBackground.necessity_eq_simpleNecessity_sup h]

end
