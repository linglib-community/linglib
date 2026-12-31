/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Situation.Exemplification
public import Linglib.Semantics.Situation.Lumping
public import Linglib.Semantics.Situation.World

/-!
# Universal quantification over situations

A universally quantified sentence has a restrictor and a scope, here two families of propositions
`α` and `β` indexed by individuals. In a possible-worlds semantics it is true in the worlds where
every individual that satisfies the restrictor satisfies the scope. Asking the same of a situation
gives a proposition that need not be persistent, since a situation may be part of one with more
individuals that satisfy the restrictor. Two persistent propositions agree with it in the worlds.

The *accidental* universal is true in a situation `s` when every individual that satisfies the
restrictor in the world of `s` satisfies the restrictor and the scope in `s` itself. So *every tree
is laden* is true only in situations that contain all the trees of their world. The *generic*
universal is true in `s` when, in every situation of which `s` is part, whatever satisfies the
restrictor satisfies the scope in some larger situation. For persistent restrictors and scopes it is
the conjunction, over the individuals, of the implications from the restrictor to the double
negation of the scope. It is true in all the situations of a world or in none.

The two differ in what they lump. In a world where it is true, the accidental universal lumps each
of its instances, while the generic universal lumps only what is true in every situation of the
world.

The *resource* universal takes its restrictor from a situation of its own, the *resource situation*
`r`. It is true in `s` when every situation in `r` that exemplifies the restrictor of an individual
is part of a situation in `s` in which the individual satisfies the scope. Quantifying over
exemplifying situations gives *every farmer who owns a donkey beats it* one case for each donkey.
The universal compares `r` with `s` by parthood, which holds only within a world. If `r` and `s` are
in different worlds, it is true in `s` only if nothing in `r` exemplifies the restrictor.

## Main definitions

* `Situation.accidentalUniversal`, `Situation.genericUniversal`: the universals
  relative to the world of a situation.
* `Situation.resourceUniversal`: the universal relative to a resource situation.

## Main results

* `Situation.accidentalUniversal_inter_worlds`: the two universals are true in the same worlds.
* `Situation.lumps_accidentalUniversal`: the accidental universal lumps its instances.
* `Situation.lumps_genericUniversal_iff`: the generic universal lumps only what is true throughout
  the world.
* `Situation.mem_resourceUniversal_iff_of_le`: with a persistent scope and a resource situation in
  `s`, the resource universal is true in `s` when what satisfies the restrictor somewhere in the
  resource situation satisfies the scope in `s`.
* `Situation.mem_resourceUniversal_the_iff`: the truth conditions of a universal with a definite in
  its scope.
* `Situation.mem_resourceUniversal_iff_of_apply_ne`: with a resource situation in another world, it
  is true only if nothing there exemplifies the restrictor.

## Implementation notes

The accidental universal refers to the world of a situation, so it takes the world map as an
argument, a closure operator that satisfies `Situation.IsWorldMap`. The generic universal is stated
for persistent restrictors and scopes. Kratzer adopts tentatively the constraint that sentences
express persistent propositions.

## References

* [kratzer-1989]
* [schwarz-2012]
-/

@[expose] public section

namespace Situation

open Set OrderDual

variable {S X : Type*}

section Preorder

variable [Preorder S] {c : ClosureOperator S} {α β : X → Set S} {P Q : X → PersistentProposition S}
  {s w : S}

/-- The accidental universal with restrictor `α` and scope `β`, true in `s` when every individual
that satisfies `α` in the world `c s` satisfies `α` and `β` in `s`. -/
def accidentalUniversal (c : ClosureOperator S) (α β : X → Set S) : Set S :=
  {s | ∀ x, c s ∈ α x → s ∈ α x ∧ s ∈ β x}

/-- The generic universal with restrictor `P` and scope `Q`: each individual that satisfies `P`
satisfies the double negation of `Q`. -/
def genericUniversal (P Q : X → PersistentProposition S) : PersistentProposition S :=
  ⨅ x, P x ⇨ (Q x)ᶜᶜ

theorem mem_accidentalUniversal :
    s ∈ accidentalUniversal c α β ↔ ∀ x, c s ∈ α x → s ∈ α x ∧ s ∈ β x := Iff.rfl

/-- The generic universal is true in `s` when an individual that satisfies the restrictor in a
situation of which `s` is part satisfies the scope in a larger one. -/
theorem mem_genericUniversal : toDual s ∈ genericUniversal P Q ↔
    ∀ t, s ≤ t → ∀ x, toDual t ∈ P x → ∃ u, t ≤ u ∧ toDual u ∈ Q x := by
  simp only [genericUniversal, LowerSet.mem_iInf_iff, LowerSet.mem_himp_iff,
    LowerSet.mem_compl_iff_forall, OrderDual.forall, toDual_le_toDual, not_forall, not_not,
    exists_prop]
  exact ⟨fun h t hst x ht ↦ h x t hst ht t le_rfl,
    fun h x t hst ht u htu ↦ h u (hst.trans htu) x ((P x).lower htu ht)⟩

theorem mem_genericUniversal_of_mem_worlds (hw : w ∈ worlds S) :
    toDual w ∈ genericUniversal P Q ↔ ∀ x, toDual w ∈ P x → toDual w ∈ Q x := by
  refine mem_genericUniversal.trans ⟨fun h x hx ↦ ?_, fun h t ht x hx ↦ ?_⟩
  · obtain ⟨u, hu, hb⟩ := h w le_rfl x hx
    exact (Q x).lower (mem_worlds.1 hw hu) hb
  · exact ⟨w, mem_worlds.1 hw ht, h x ((P x).lower (mem_worlds.1 hw ht) hx)⟩

end Preorder

variable [PartialOrder S] {c : ClosureOperator S} {α β : X → Set S} {q : Set S}
  {P Q : X → PersistentProposition S} {s t w : S} {x : X}

/-! ### Persistence -/

theorem isUpperSet_accidentalUniversal (hc : IsWorldMap c) (hα : ∀ x, IsUpperSet (α x))
    (hβ : ∀ x, IsUpperSet (β x)) : IsUpperSet (accidentalUniversal c α β) := fun _ _ h hs x hx ↦
  (hs x (hc.eq_of_le h ▸ hx)).imp (hα x h) (hβ x h)

/-! ### Truth in a world -/

theorem mem_accidentalUniversal_of_mem_worlds (hc : IsWorldMap c) (hw : w ∈ worlds S) :
    w ∈ accidentalUniversal c α β ↔ ∀ x, w ∈ α x → w ∈ β x := by
  rw [mem_accidentalUniversal, hc.apply_eq_self hw]
  exact forall_congr' fun x ↦ ⟨fun h hx ↦ (h hx).2, fun h hx ↦ ⟨hx, h hx⟩⟩

/-- The accidental and the generic universal are true in the same worlds. -/
theorem accidentalUniversal_inter_worlds (hc : IsWorldMap c) :
    accidentalUniversal c (fun x ↦ toDual ⁻¹' (P x : Set Sᵒᵈ))
        (fun x ↦ toDual ⁻¹' (Q x : Set Sᵒᵈ)) ∩ worlds S =
      toDual ⁻¹' (genericUniversal P Q : Set Sᵒᵈ) ∩ worlds S :=
  Set.ext fun _ ↦ and_congr_left fun hw ↦ (mem_accidentalUniversal_of_mem_worlds hc hw).trans
    (mem_genericUniversal_of_mem_worlds hw).symm

/-- The generic universal is true in a situation exactly when it is true in the world of the
situation. -/
theorem apply_mem_genericUniversal_iff (hc : IsWorldMap c) :
    toDual (c s) ∈ genericUniversal P Q ↔ toDual s ∈ genericUniversal P Q := by
  refine ⟨fun h ↦ mem_genericUniversal.2 fun t ht x hx ↦ ?_,
    fun h ↦ (genericUniversal P Q).lower (c.le_closure s) h⟩
  have hts : t ≤ c s := hc.eq_of_le ht ▸ c.le_closure t
  obtain ⟨u, hu, hb⟩ := mem_genericUniversal.1 h (c s) le_rfl x ((P x).lower hts hx)
  exact ⟨u, hts.trans hu, hb⟩

/-! ### Lumping -/

theorem lumps_accidentalUniversal_restrictor (hc : IsWorldMap c) (hw : w ∈ worlds S)
    (h : w ∈ accidentalUniversal c α β) (hx : w ∈ α x) :
    Lumps (accidentalUniversal c α β) (α x) w :=
  ⟨h, fun _ hs hsp ↦ (hsp x (hc.eq_of_mem_worlds hw hs ▸ hx)).1⟩

/-- In a world where it is true, the accidental universal lumps the scope of each individual that
satisfies the restrictor. -/
theorem lumps_accidentalUniversal (hc : IsWorldMap c) (hw : w ∈ worlds S)
    (h : w ∈ accidentalUniversal c α β) (hx : w ∈ α x) :
    Lumps (accidentalUniversal c α β) (β x) w :=
  ⟨h, fun _ hs hsp ↦ (hsp x (hc.eq_of_mem_worlds hw hs ▸ hx)).2⟩

/-- In a world where it is true, the generic universal lumps exactly the propositions true in every
part of the world. -/
theorem lumps_genericUniversal_iff (hc : IsWorldMap c) (hw : w ∈ worlds S)
    (h : toDual w ∈ genericUniversal P Q) :
    Lumps (toDual ⁻¹' (genericUniversal P Q : Set Sᵒᵈ)) q w ↔ Iic w ⊆ q :=
  ⟨fun hl _ hs ↦ hl.localImpl hs <|
      (apply_mem_genericUniversal_iff hc).1 (hc.eq_of_mem_worlds hw hs ▸ h),
    fun hq ↦ ⟨h, fun _ hs _ ↦ hq hs⟩⟩

/-! ### Resource situations -/

section Resource

variable [TopologicalSpace S] {r r' : S}

/-- The universal with restrictor `α` and scope `β` relative to the resource situation `r`, true in
`s` when every situation in `r` that exemplifies the restrictor of an individual is part of a
situation in `s` where the individual satisfies the scope. -/
def resourceUniversal (r : S) (α β : X → Set S) : Set S :=
  {s | ∀ x, ∀ s₁ ≤ r, Exemplifies (α x) s₁ → ∃ s₂, s₁ ≤ s₂ ∧ s₂ ≤ s ∧ s₂ ∈ β x}

theorem mem_resourceUniversal : s ∈ resourceUniversal r α β ↔
    ∀ x, ∀ s₁ ≤ r, Exemplifies (α x) s₁ → ∃ s₂, s₁ ≤ s₂ ∧ s₂ ≤ s ∧ s₂ ∈ β x := Iff.rfl

/-- The universal relative to a fixed resource situation is persistent, whatever its scope. -/
theorem isUpperSet_resourceUniversal : IsUpperSet (resourceUniversal r α β) :=
  fun _ _ h hs x s₁ h₁ he ↦
    let ⟨s₂, h₂, h₃, hb⟩ := hs x s₁ h₁ he
    ⟨s₂, h₂, h₃.trans h, hb⟩

theorem resourceUniversal_anti (h : r ≤ r') :
    resourceUniversal r' α β ⊆ resourceUniversal r α β :=
  fun _ hs x s₁ h₁ ↦ hs x s₁ (h₁.trans h)

/-- Where the universal is true, whatever exemplifies its restrictor in the resource situation is
part of the situation of evaluation. -/
theorem le_of_mem_resourceUniversal (hs : s ∈ resourceUniversal r α β) (ht : t ≤ r)
    (he : Exemplifies (α x) t) : t ≤ s :=
  let ⟨_, h₂, h₃, _⟩ := hs x t ht he
  h₂.trans h₃

/-- Relative to a resource situation in another world, the universal is true only if nothing there
exemplifies the restrictor. -/
theorem mem_resourceUniversal_iff_of_apply_ne (hc : IsWorldMap c) (h : c r ≠ c s) :
    s ∈ resourceUniversal r α β ↔ ∀ x, ∀ t ≤ r, ¬ Exemplifies (α x) t :=
  ⟨fun hs _ _ ht he ↦ h <| (hc.eq_of_le ht).symm.trans <|
      hc.eq_of_le (le_of_mem_resourceUniversal hs ht he),
    fun hr x t ht he ↦ (hr x t ht he).elim⟩

variable [Topology.IsLowerSet S] [WellFoundedLT S]

/-- With a persistent scope and a resource situation that is part of `s`, the resource universal is
true in `s` exactly when every individual that satisfies the restrictor somewhere in the resource
situation satisfies the scope in `s`. -/
theorem mem_resourceUniversal_iff_of_le (hr : r ≤ s) (hβ : ∀ x, IsUpperSet (β x)) :
    s ∈ resourceUniversal r α β ↔ ∀ x, (∃ t ≤ r, t ∈ α x) → s ∈ β x := by
  refine ⟨fun hs x ⟨t, ht, ha⟩ ↦ ?_, fun hs x t ht he ↦
    ⟨s, ht.trans hr, le_rfl, hs x ⟨t, ht, he.mem⟩⟩⟩
  obtain ⟨m, hmt, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ α x) t ha
  obtain ⟨u, -, hus, hu⟩ := hs x m (hmt.trans ht) hm.exemplifies
  exact hβ x hus hu

/-- A universal whose scope has a definite, relative to a situation in which at most one individual
satisfies the description: whatever satisfies the restrictor there bears the relation to the
individual that satisfies the description. -/
theorem mem_resourceUniversal_the_iff {Y : Type*} {δ : Y → Set S} {κ : X → Y → Set S}
    (hα : ∀ x, IsUpperSet (α x)) (hδ : ∀ y, IsUpperSet (δ y)) (hκ : ∀ x y, IsUpperSet (κ x y))
    (hu : {y | w ∈ δ y}.Subsingleton) :
    w ∈ resourceUniversal w α (fun x ↦ {t | Quantifier.Det.the {y | t ∈ δ y} {y | t ∈ κ x y}}) ↔
      ∀ x, w ∈ α x → ∃ y, w ∈ δ y ∧ w ∈ κ x y := by
  refine ⟨fun h x hx ↦ ?_, fun h x s₁ hs₁ hx ↦ ?_⟩
  · obtain ⟨s₁, hs₁, he⟩ := (hα x).mem_iff_exists_exemplifies_le.1 hx
    obtain ⟨s₂, -, hs₂, y, hy, hk⟩ := h x s₁ hs₁ he
    exact ⟨y, hδ y hs₂ ((hy y).2 rfl), hκ x y hs₂ hk⟩
  · obtain ⟨y, hy, hk⟩ := h x (hα x hs₁ hx.mem)
    exact ⟨w, hs₁, le_rfl, y, fun z ↦ ⟨fun hz ↦ hu hz hy, fun hz ↦ hz ▸ hy⟩, hk⟩

/-- With a persistent restrictor and scope, the universal relative to the world of `s` implies the
accidental universal in `s`. -/
theorem mem_accidentalUniversal_of_mem_resourceUniversal (hα : ∀ x, IsUpperSet (α x))
    (hβ : ∀ x, IsUpperSet (β x)) (hs : s ∈ resourceUniversal (c s) α β) :
    s ∈ accidentalUniversal c α β := fun x hx ↦ by
  obtain ⟨t, ht, he⟩ := (hα x).mem_iff_exists_exemplifies_le.1 hx
  obtain ⟨u, htu, hus, hu⟩ := hs x t ht he
  exact ⟨hα x (htu.trans hus) he.mem, hβ x hus hu⟩

end Resource

end Situation
