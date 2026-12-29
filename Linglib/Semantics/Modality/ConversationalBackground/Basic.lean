module

public import Linglib.Core.Order.Minimals
public import Linglib.Core.Order.OfLowerSets.Lattice
public import Linglib.Core.Order.OfLowerSets.Minimals
public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# Conversational backgrounds

A *premise set* is a set of propositions. A proposition follows from it if it holds in every world
that verifies all the premises. A premise set also ranks worlds, with one world at least as good as
another if it verifies every premise that the other does. The *best* worlds of a domain are the
minimal ones in this preorder, which need not be total.

A *conversational background* assigns a premise set to each world, or to each event or other thing
that a modal is anchored to. Kratzer's *modal base* and *ordering source* are both conversational
backgrounds. The premises of the modal base fix the accessible worlds, and those of the ordering
source rank them.

## Main definitions

* `ConversationalBackground`: the conversational backgrounds, a complete lattice.
* `ConversationalBackground.accessibleWorlds`: the worlds that verify every premise at a point.
* `ConversationalBackground.IsRealistic`, `ConversationalBackground.IsTotallyRealistic`,
  `ConversationalBackground.IsConsistent`: the kinds of background.
* `ConversationalBackground.restrict`: a background with a premise added everywhere.
* `ConversationalBackground.bestWorlds`: the best accessible worlds.

## Implementation notes

* The ordering a premise set induces is the ordering `Preorder.ofLowerSets` of a family of sets,
  written `≤[A]` in the scope `Preorder`: `w ≤[A] z` says that `w` is at least as good as `z`, and
  `w <[A] z` that it is strictly better. It is the ordering of Kratzer, which Lewis compares with
  orderings given outright.
  A `DecidableRel` instance on that order would be keyed on every `≤`-goal downstream, so a study
  that decides a premise ordering supplies a local instance for its own ordering source.

* In Kratzer's definition a background is a function of worlds, the case `α = W`. Hacquard makes the
  modal base and the ordering source functions of events. Only realism mentions the world that an
  `a : α` belongs to.

## References

* [kratzer-1977]
* [kratzer-1981]
* [kratzer-2012]
* [lewis-1981]
* [hacquard-2010]
-/

@[expose] public section

open scoped Preorder SetRel

variable {α W : Type*}

/-- A **conversational background** assigns a premise set to each `a : α`, a world or a thing that a
modal is anchored to. -/
abbrev ConversationalBackground (α W : Type*) := α → Set (Set W)

namespace ConversationalBackground

variable {f f' : ConversationalBackground α W} {c : α → W} {a : α} {v : W}

/-- The worlds **accessible** from `a` under `f` are those that verify every premise of `f a`,
Kratzer's `⋂f(a)`. -/
def accessibleWorlds (f : ConversationalBackground α W) (a : α) : Set W := ⋂₀ f a

@[simp] theorem mem_accessibleWorlds : v ∈ f.accessibleWorlds a ↔ ∀ p ∈ f a, v ∈ p :=
  Set.mem_sInter

theorem accessibleWorlds_anti (h : f a ⊆ f' a) : f'.accessibleWorlds a ⊆ f.accessibleWorlds a :=
  Set.sInter_subset_sInter h

@[simp] theorem accessibleWorlds_bot (a : α) :
    (⊥ : ConversationalBackground α W).accessibleWorlds a = .univ :=
  Set.sInter_empty

theorem accessibleWorlds_sup (f g : ConversationalBackground α W) (a : α) :
    (f ⊔ g).accessibleWorlds a = f.accessibleWorlds a ∩ g.accessibleWorlds a :=
  Set.sInter_union (f a) (g a)

/-- The **accessibility relation** of a background relates `a` to the worlds that verify every
premise of `f a`. -/
def accessible (f : ConversationalBackground α W) : SetRel α W :=
  {p | p.2 ∈ f.accessibleWorlds p.1}

@[simp] theorem mem_accessible : a ~[f.accessible] v ↔ v ∈ f.accessibleWorlds a := .rfl

theorem accessible_bot (a : α) (v : W) : a ~[(⊥ : ConversationalBackground α W).accessible] v := by
  simp

/-- The **background of a relation** has as its one premise at `a` the set of worlds that `R`
relates `a` to. -/
def ofRel (R : SetRel α W) : ConversationalBackground α W := fun a ↦ {{v | a ~[R] v}}

@[simp] theorem accessibleWorlds_ofRel (R : SetRel α W) (a : α) :
    (ofRel R).accessibleWorlds a = {v | a ~[R] v} :=
  Set.sInter_singleton _

@[simp] theorem accessible_ofRel (R : SetRel α W) : (ofRel R).accessible = R := by
  ext ⟨a, v⟩
  exact Set.ext_iff.1 (accessibleWorlds_ofRel R a) v

/-- A background is **realistic** if the world `c a` that each `a` belongs to verifies the premises
at `a`. For a background on worlds, `c` is the identity. -/
def IsRealistic (f : ConversationalBackground α W) (c : α → W) : Prop :=
  ∀ a, c a ∈ f.accessibleWorlds a

/-- A background is **totally realistic** if the world of `a` is the only world that verifies the
premises at `a`. -/
def IsTotallyRealistic (f : ConversationalBackground α W) (c : α → W) : Prop :=
  ∀ a, f.accessibleWorlds a = {c a}

/-- A background is **consistent** if, for every `a`, some world verifies all the premises at
`a`. -/
def IsConsistent (f : ConversationalBackground α W) : Prop := ∀ a, (f.accessibleWorlds a).Nonempty

@[simp] theorem isRealistic_bot : (⊥ : ConversationalBackground α W).IsRealistic c := by
  simp [IsRealistic]

theorem IsRealistic.isConsistent (h : f.IsRealistic c) : f.IsConsistent := fun a ↦ ⟨c a, h a⟩

theorem isRealistic_iff_graph_subset : f.IsRealistic c ↔ c.graph ⊆ f.accessible :=
  ⟨fun h ⟨a, _⟩ ha ↦ ha ▸ h a, fun h a ↦ h (show (a, c a) ∈ c.graph from rfl)⟩

theorem isRealistic_id_iff {f : ConversationalBackground W W} :
    f.IsRealistic id ↔ f.accessible.IsRefl :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.refl⟩

/-- The **restriction** of `f` by `p` adds the premise `p` everywhere, as a conditional antecedent
does. -/
def restrict (f : ConversationalBackground α W) (p : Set W) : ConversationalBackground α W :=
  fun a ↦ insert p (f a)

@[simp] theorem mem_restrict {p q : Set W} : q ∈ f.restrict p a ↔ q = p ∨ q ∈ f a := .rfl

theorem accessibleWorlds_restrict (f : ConversationalBackground α W) (p : Set W) (a : α) :
    (f.restrict p).accessibleWorlds a = f.accessibleWorlds a ∩ p :=
  (Set.sInter_insert p (f a)).trans (Set.inter_comm _ _)

@[simp] theorem mem_accessibleWorlds_restrict {p : Set W} :
    v ∈ (f.restrict p).accessibleWorlds a ↔ v ∈ f.accessibleWorlds a ∧ v ∈ p := by
  rw [accessibleWorlds_restrict, Set.mem_inter_iff]

theorem accessibleWorlds_restrict_mono {p₁ p₂ : Set W} (h : p₂ ⊆ p₁) :
    (f.restrict p₂).accessibleWorlds a ⊆ (f.restrict p₁).accessibleWorlds a := by
  rw [accessibleWorlds_restrict, accessibleWorlds_restrict]
  exact Set.inter_subset_inter_right _ h

end ConversationalBackground

/-! ### The ordering -/

section Accessible

variable {g : ConversationalBackground α W} {a : α} {b v : W}

theorem ConversationalBackground.le_of_mem_accessibleWorlds (hb : b ∈ g.accessibleWorlds a)
    (v : W) : b ≤[g a] v :=
  (Preorder.ofLowerSets_le_iff _ _ _).2 fun _ hr _ ↦ ConversationalBackground.mem_accessibleWorlds.1
      hb _ hr

theorem ConversationalBackground.mem_accessibleWorlds_iff_le (hb : b ∈ g.accessibleWorlds a) :
    v ∈ g.accessibleWorlds a ↔ (v ≤[g a] b) :=
  ⟨fun hv ↦ le_of_mem_accessibleWorlds hv b, fun hvb ↦
      ConversationalBackground.mem_accessibleWorlds.2
    fun _ hr ↦ (Preorder.ofLowerSets_le_iff _ _ _).1 hvb _ hr
      (ConversationalBackground.mem_accessibleWorlds.1 hb _ hr)⟩

end Accessible

/-! ### Best worlds -/

/-- The **best** accessible worlds from `a` are the minimal accessible worlds under the ordering
source at `a`, those that no other accessible world strictly betters. -/
def ConversationalBackground.bestWorlds (f g : ConversationalBackground α W) (a : α) : Set W :=
  (≤[g a]).minimals (f.accessibleWorlds a)

theorem ConversationalBackground.mem_bestWorlds {f g : ConversationalBackground α W} {a : α}
    {u : W} : u ∈ f.bestWorlds g a ↔
      u ∈ f.accessibleWorlds a ∧ ∀ v ∈ f.accessibleWorlds a, (v ≤[g a] u) → (u ≤[g a] v) :=
  Iff.rfl

@[simp] theorem ConversationalBackground.bestWorlds_bot (f : ConversationalBackground α W) (a : α) :
    f.bestWorlds ⊥ a = f.accessibleWorlds a := by
  simp [ConversationalBackground.bestWorlds]

theorem ConversationalBackground.bestWorlds_eq_accessibleWorlds_sup
    {f g : ConversationalBackground α W} {a : α}
    (h : ((f ⊔ g).accessibleWorlds a).Nonempty) :
    f.bestWorlds g a = (f ⊔ g).accessibleWorlds a := by
  rw [ConversationalBackground.accessibleWorlds_sup] at h ⊢
  obtain ⟨b, hbf, hbg⟩ := h
  rw [ConversationalBackground.bestWorlds, Preorder.minimals_ofLowerSets_eq ⟨b, hbf,
    ConversationalBackground.mem_accessibleWorlds.1 hbg⟩]
  exact Set.ext fun _ ↦ and_congr_right' ConversationalBackground.mem_accessibleWorlds.symm

theorem ConversationalBackground.mem_bestWorlds_insert {f g : ConversationalBackground α W}
    {p q : Set W} {a : α} {u : W}
    (hq : q ∈ g a) (hpq : ∀ v ∈ q, v ∉ p) (hu : u ∈ f.bestWorlds g a) (huq : u ∈ q) :
    u ∈ f.bestWorlds (fun v ↦ insert p (g v)) a := by
  refine ⟨hu.1, fun v hv hvu ↦ ?_⟩
  rw [Preorder.ofLowerSets_le_iff] at hvu ⊢
  have hvq : v ∈ q := hvu q (Set.mem_insert_of_mem p hq) huq
  intro r hr
  rcases hr with rfl | hr
  · exact fun hrv ↦ absurd hrv (hpq v hvq)
  · exact (Preorder.ofLowerSets_le_iff _ _ _).1 (hu.2 hv
      ((Preorder.ofLowerSets_le_iff _ _ _).2 fun r' hr' ↦ hvu r' (Set.mem_insert_of_mem p hr')))
      r hr

theorem ConversationalBackground.mem_bestWorlds_of_subset {f f' g : ConversationalBackground α W}
    {a : α} {u : W}
    (h : f'.accessibleWorlds a ⊆ f.accessibleWorlds a) (hu : u ∈ f.bestWorlds g a)
    (hu' : u ∈ f'.accessibleWorlds a) : u ∈ f'.bestWorlds g a :=
  Preorder.mem_minimals_of_subset h hu hu'
