module

public import Linglib.Core.Order.Minimals
public import Linglib.Core.Order.OfLowerSets.Lattice
public import Linglib.Core.Order.OfLowerSets.Minimals
public import Linglib.Core.Relation.SetRel
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# Conversational backgrounds

A premise set is a set of propositions `A : Set (Set W)`. Its intersection `⋂₀ A` is the set of
worlds verifying every premise, so `p` follows from `A` when `⋂₀ A ⊆ p`, and `A` is consistent
when `⋂₀ A` is nonempty. A premise set also ranks worlds:
`w` is at least as good as `z` when `w` verifies every premise `z` does, a preorder that is in
general not total, whose minimal elements in a domain are its best worlds.

A conversational background assigns premise sets. A modal is evaluated at a world, or relative to
an event or another thing that it is anchored to, and a background `f : α → Set (Set W)` gives a
premise set for each `a : α` of the relevant kind. Kratzer's modal base and ordering source are both
conversational backgrounds, told apart only by their role: the premises of a modal base at `a` fix
the worlds accessible from `a`, and those of an ordering source rank them.

## Main definitions

* `ConversationalBackground α W`: the backgrounds from `α` over `W`, a complete lattice pointwise,
  with `⊥` the empty background.
* `ConversationalBackground.accessibleWorlds f a`: the worlds verifying every premise of `f a`.
* `ConversationalBackground.accessible`, `ConversationalBackground.ofRel`: the accessibility
  relation of a background, and the background of a relation.
* `ConversationalBackground.IsRealistic f c`, `ConversationalBackground.IsTotallyRealistic f c`,
  `ConversationalBackground.IsConsistent f`: `c a` is the world that `a` belongs to.
* `ConversationalBackground.restrict f p`: `f` with the premise `p` added everywhere.
* `f.bestWorlds g a`: the minimal worlds accessible under `f` ranked by `g`.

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

/-- A conversational background assigns a premise set to each `a : α`, a world or a thing that a
modal is anchored to. -/
abbrev ConversationalBackground (α W : Type*) := α → Set (Set W)

namespace ConversationalBackground

variable {f f' : ConversationalBackground α W} {c : α → W} {a : α} {v : W}

/-- The worlds accessible from `a` under `f` are those verifying every premise of `f a`,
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

/-- The relation from `a` to the worlds that verify every premise of `f a`. -/
def accessible (f : ConversationalBackground α W) : SetRel α W := .cgraph f.accessibleWorlds

@[simp] theorem mem_accessible : a ~[f.accessible] v ↔ v ∈ f.accessibleWorlds a := .rfl

theorem accessible_bot (a : α) (v : W) : a ~[(⊥ : ConversationalBackground α W).accessible] v := by
  simp

/-- The background of a relation, whose one premise at `a` is the set of worlds `R` relates `a`
to. -/
def ofRel (R : SetRel α W) : ConversationalBackground α W := fun a ↦ {{v | a ~[R] v}}

@[simp] theorem accessibleWorlds_ofRel (R : SetRel α W) (a : α) :
    (ofRel R).accessibleWorlds a = {v | a ~[R] v} :=
  Set.sInter_singleton _

@[simp] theorem accessible_ofRel (R : SetRel α W) : (ofRel R).accessible = R := by
  ext ⟨a, v⟩
  exact Set.ext_iff.1 (accessibleWorlds_ofRel R a) v

/-- A background is realistic when the world `c a` that each `a` belongs to verifies the premises at
`a`. For a background on worlds, `c` is the identity. -/
def IsRealistic (f : ConversationalBackground α W) (c : α → W) : Prop :=
  ∀ a, c a ∈ f.accessibleWorlds a

/-- A background is totally realistic when the premises at `a` single out the world of `a`. -/
def IsTotallyRealistic (f : ConversationalBackground α W) (c : α → W) : Prop :=
  ∀ a, f.accessibleWorlds a = {c a}

/-- A background is consistent when the premises at every `a` are jointly satisfiable, some world
verifying them all. -/
def IsConsistent (f : ConversationalBackground α W) : Prop := ∀ a, (f.accessibleWorlds a).Nonempty

@[simp] theorem isRealistic_bot : (⊥ : ConversationalBackground α W).IsRealistic c := by
  simp [IsRealistic]

theorem IsRealistic.isConsistent (h : f.IsRealistic c) : f.IsConsistent := fun a ↦ ⟨c a, h a⟩

theorem isRealistic_iff_graph_subset : f.IsRealistic c ↔ c.graph ⊆ f.accessible :=
  ⟨fun h ⟨a, _⟩ ha ↦ ha ▸ h a, fun h a ↦ h (show (a, c a) ∈ c.graph from rfl)⟩

theorem isRealistic_id_iff {f : ConversationalBackground W W} :
    f.IsRealistic id ↔ f.accessible.IsRefl :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.refl⟩

theorem isConsistent_iff_isSerial : f.IsConsistent ↔ f.accessible.IsSerial :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.serial⟩

/-- The background `f` restricted by `p`, the premise a conditional antecedent adds, so that
*if p, must β* is `must_{f + p} β`. -/
def restrict (f : ConversationalBackground α W) (p : Set W) : ConversationalBackground α W :=
  fun a ↦ insert p (f a)

@[simp] theorem mem_restrict {p q : Set W} : q ∈ f.restrict p a ↔ q = p ∨ q ∈ f a := .rfl

theorem accessibleWorlds_restrict (f : ConversationalBackground α W) (p : Set W) (a : α) :
    (f.restrict p).accessibleWorlds a = f.accessibleWorlds a ∩ p :=
  (Set.sInter_insert p (f a)).trans (Set.inter_comm _ _)

@[simp] theorem mem_accessibleWorlds_restrict {p : Set W} :
    v ∈ (f.restrict p).accessibleWorlds a ↔ v ∈ f.accessibleWorlds a ∧ v ∈ p := by
  rw [accessibleWorlds_restrict, Set.mem_inter_iff]

/-- A stronger antecedent leaves fewer accessible worlds. -/
theorem accessibleWorlds_restrict_mono {p₁ p₂ : Set W} (h : p₂ ⊆ p₁) :
    (f.restrict p₂).accessibleWorlds a ⊆ (f.restrict p₁).accessibleWorlds a := by
  rw [accessibleWorlds_restrict, accessibleWorlds_restrict]
  exact Set.inter_subset_inter_right _ h

end ConversationalBackground

/-! ### The ordering -/

section Accessible

variable {g : ConversationalBackground α W} {a : α} {b v : W}

/-- A world verifying every premise of an ordering source is at least as good as every world. -/
theorem ConversationalBackground.le_of_mem_accessibleWorlds (hb : b ∈ g.accessibleWorlds a)
    (v : W) : b ≤[g a] v :=
  (Preorder.ofLowerSets_le_iff _ _ _).2 fun _ hr _ ↦ ConversationalBackground.mem_accessibleWorlds.1
      hb _ hr

/-- The worlds verifying every premise of an ordering source are those at least as good as one of
them. -/
theorem ConversationalBackground.mem_accessibleWorlds_iff_le (hb : b ∈ g.accessibleWorlds a) :
    v ∈ g.accessibleWorlds a ↔ (v ≤[g a] b) :=
  ⟨fun hv ↦ le_of_mem_accessibleWorlds hv b, fun hvb ↦
      ConversationalBackground.mem_accessibleWorlds.2
    fun _ hr ↦ (Preorder.ofLowerSets_le_iff _ _ _).1 hvb _ hr
      (ConversationalBackground.mem_accessibleWorlds.1 hb _ hr)⟩

end Accessible

/-! ### Best worlds -/

/-- The best accessible worlds from `a` are the minimal accessible worlds under the ordering source
at `a`, the members that no other member strictly betters. The dominance form, at least as good as
every member, is empty on an ordering that is not total, such as Kratzer's practical-inference
example, so minimality is the faithful reading. Kratzer's official necessity is the limit-free
`ConversationalBackground.necessity`, the principal filter of this set exactly under the Limit
Assumption (`ConversationalBackground.necessity_eq_principal`). -/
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
