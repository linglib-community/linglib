module

public import Linglib.Core.Data.Part
public import Linglib.Core.Order.ForestOrder.Part
public import Mathlib.Data.PFun

/-!
# Possibilities

An information state is a set of possibilities, the ones still open given what has been said. A
discourse carries two kinds of information, about the world and about the items it has introduced,
and a **possibility** settles both: it pairs a world with an assignment of values to discourse
referents.

The assignment may be total or partial. Two total possibilities are *equal on* a set of referents
when they share their world and give each referent in the set the same value. A partial possibility
gives values to the referents in its **domain** only. One partial possibility **extends** another,
written `p ≤ q`, when they share their world and `q` gives each referent in the domain of `p` the
value that `p` gives it. So the order is the extension order of partial functions at each world,
and possibilities at different worlds are incomparable.

Restricting a possibility to a set `X` of referents forgets its values outside `X`. A total
possibility restricts to a partial one with domain `X`, and two total possibilities have the same
restriction exactly when they are equal on `X`. The restriction of a partial possibility is the
largest possibility below it whose domain lies in `X`. Two partial possibilities with a common
extension have a least one, their join, whose domain is the union of theirs.

## Main definitions

* `Possibility`: a world paired with an assignment.
* `Possibility.EqOn`: two possibilities share their world and agree on a set of referents.
* `Possibility.domain`, `Possibility.domainHom`: the referents a partial possibility gives a value.
* `Possibility.restrict`, `Possibility.restrictHom`: the restriction of a partial possibility.
* `Possibility.res`: the restriction of a total possibility, a partial one.

## Main results

* `Possibility.le_restrict_iff`: the universal property of restriction.
* `Possibility.res_eq_res_iff`: equality on a set is equality of restrictions to it.
* `Possibility.isLUB_pair_iff`: a join is a common extension with no referents of its own.
* `Possibility.domainEquiv`: the possibilities with domain `X` are the pairs of a world and a total
  assignment to `X`.

## Implementation notes

A partial assignment is a family `V → Part M`, a partial function in the sense of mathlib's `PFun`,
so `domain` is `PFun.Dom` and `res` is `PFun.res`. `PFun.restrict` asks for a set inside the domain;
`restrict` takes any set, since a state is restricted at all of its points at once and their domains
may differ.

Groenendijk, Stokhof and Veltman factor the assignment through *pegs*, a referent system followed
by a function on its range. The composition is the assignment used here.

## References

* [groenendijk-stokhof-veltman-1996]
* [kamp-vangenabith-reyle-2011]
* [heim-1982]
* [elliott-2023]
-/

@[expose] public section

namespace DynamicSemantics

/-- A **possibility** is a world paired with an assignment of values to discourse referents. -/
@[ext] structure Possibility (W V M : Type*) where
  /-- The world coordinate. -/
  world : W
  /-- The assignment of discourse referents. -/
  assignment : V → M

namespace Possibility

variable {W V M : Type*} (p : Possibility W V M)

section Update

variable [DecidableEq V] (x : V) (e : M)

/-- The **update** of a possibility at a referent gives that referent a new value and changes
nothing else. -/
def update : Possibility W V M :=
  { p with assignment := Function.update p.assignment x e }

@[simp] theorem update_world : (p.update x e).world = p.world := rfl

@[simp] theorem update_assignment :
    (p.update x e).assignment = Function.update p.assignment x e := rfl

end Update

/-!
### Equality on a set of referents

A formula looks at some referents only, so what matters is whether two possibilities agree on those.
Agreement on a set of referents is an equivalence relation, and it passes to smaller sets.
-/

section EqOn

variable {X Y : Set V} {p q r : Possibility W V M}

/-- Two possibilities are **equal on** a set of referents when they share their world and their
assignments give each referent of the set the same value. -/
structure EqOn (p q : Possibility W V M) (X : Set V) : Prop where
  /-- The possibilities share their world. -/
  world_eq : p.world = q.world
  /-- The assignments take the same values on `X`. -/
  assignment_eqOn : Set.EqOn p.assignment q.assignment X

theorem EqOn.refl (p : Possibility W V M) (X : Set V) : p.EqOn p X :=
  ⟨rfl, Set.eqOn_refl _ _⟩

@[symm] theorem EqOn.symm (h : p.EqOn q X) : q.EqOn p X := ⟨h.world_eq.symm, h.assignment_eqOn.symm⟩

theorem EqOn.trans (h : p.EqOn q X) (h' : q.EqOn r X) : p.EqOn r X :=
  ⟨h.world_eq.trans h'.world_eq, h.assignment_eqOn.trans h'.assignment_eqOn⟩

theorem EqOn.mono (hXY : X ⊆ Y) (h : p.EqOn q Y) : p.EqOn q X :=
  ⟨h.world_eq, h.assignment_eqOn.mono hXY⟩

theorem eqOn_comm : p.EqOn q X ↔ q.EqOn p X := ⟨.symm, .symm⟩

@[simp] theorem eqOn_empty : p.EqOn q ∅ ↔ p.world = q.world :=
  ⟨EqOn.world_eq, fun h ↦ ⟨h, Set.eqOn_empty _ _⟩⟩

@[simp] theorem eqOn_univ : p.EqOn q Set.univ ↔ p = q :=
  ⟨fun h ↦ Possibility.ext h.world_eq (funext fun v ↦ h.assignment_eqOn (Set.mem_univ v)),
    fun h ↦ h ▸ .refl _ _⟩

theorem eqOn_update [DecidableEq V] {x : V} (hx : x ∉ X) (m : M) : p.EqOn (p.update x m) X :=
  ⟨rfl, fun _ hv ↦ (Function.update_of_ne (ne_of_mem_of_not_mem hv hx) _ _).symm⟩

end EqOn

/-!
### Partial possibilities

A partial possibility gives values to some referents only, and one such possibility can extend
another. A possibility that extends another has the larger domain.
-/

variable {p q r u : Possibility W V (Part M)}

/-- One partial possibility **extends** another when they share their world and it agrees with the
other wherever the other is defined. This is the order on partial possibilities, written `p ≤ q`
when `q` extends `p`. -/
instance : PartialOrder (Possibility W V (Part M)) where
  le p q := p.world = q.world ∧ ∀ x, p.assignment x ≤ q.assignment x
  le_refl _ := ⟨rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, fun x ↦ (hpq.2 x).trans (hqr.2 x)⟩
  le_antisymm _ _ hpq hqp :=
    Possibility.ext hpq.1 (funext fun x ↦ (hpq.2 x).antisymm (hqp.2 x))

theorem le_def : p ≤ q ↔ p.world = q.world ∧ ∀ x, p.assignment x ≤ q.assignment x :=
  Iff.rfl

/-- The **domain** of a partial possibility is the set of referents to which it gives a value. -/
def domain (p : Possibility W V (Part M)) : Set V :=
  PFun.Dom p.assignment

@[simp] theorem mem_domain {v : V} : v ∈ p.domain ↔ (p.assignment v).Dom := Iff.rfl

@[gcongr] theorem domain_mono (h : p ≤ q) : p.domain ⊆ q.domain := PFun.dom_mono h.2

/-- The domain, as a monotone map to sets of referents. -/
def domainHom : Possibility W V (Part M) →o Set V := ⟨domain, fun _ _ ↦ domain_mono⟩

@[simp] theorem domainHom_apply (p : Possibility W V (Part M)) : domainHom p = p.domain := rfl

theorem eq_of_le_of_domain_eq (h : p ≤ q) (hdom : p.domain = q.domain) : p = q :=
  Possibility.ext h.1 (PFun.eq_of_le_of_dom_subset h.2 hdom.superset)

theorem domain_eq_empty_iff : p.domain = ∅ ↔ ∀ v, p.assignment v = ⊥ := by
  simp [Set.eq_empty_iff_forall_notMem, Part.eq_bot_iff_not_dom]

section Update

variable [DecidableEq V] {x : V} {m : M}

theorem domain_update_some : (p.update x (.some m)).domain = insert x p.domain :=
  PFun.dom_update_some _ _ _

theorem le_update_iff {e : Part M} : p ≤ p.update x e ↔ p.assignment x ≤ e :=
  (and_iff_right rfl).trans le_update_self_iff

theorem le_update_of_notMem (h : x ∉ p.domain) (e : Part M) : p ≤ p.update x e :=
  le_update_iff.2 fun _ ha ↦ absurd ha.fst h

theorem eq_update_of_le (hpr : p ≤ r) (hdom : r.domain = insert x p.domain)
    (hm : r.assignment x = .some m) : r = p.update x (.some m) :=
  Possibility.ext hpr.1.symm <| Function.eq_update_iff.2 ⟨hm, fun v hv ↦
    (Part.eq_of_le (hpr.2 v) fun hd ↦ (hdom.subset hd).resolve_left hv).symm⟩

end Update

/-!
### The empty possibility

At each world there is a possibility that defines no referent, the one before any referent has been
introduced. It lies below the possibilities at its own world.
-/

/-- The **empty possibility** at a world is the one with that world that gives no referent a
value. -/
def bot (w : W) : Possibility W V (Part M) :=
  ⟨w, ⊥⟩

theorem bot_le_iff {w : W} : bot w ≤ p ↔ w = p.world :=
  and_iff_left fun _ ↦ _root_.bot_le

theorem bot_le : bot p.world ≤ p := bot_le_iff.2 rfl

@[simp] theorem domain_bot {w : W} : (bot w : Possibility W V (Part M)).domain = ∅ :=
  domain_eq_empty_iff.mpr fun _ ↦ rfl

/-!
### Restriction

Restricting a possibility to a set of referents forgets its values outside the set. The result is
the largest possibility below the given one whose domain lies in the set.
-/

section Restrict

variable {X Y : Set V} {v : V} {m : M}

/-- The **restriction** of a partial possibility to a set of referents keeps its values on the set
and forgets the rest. -/
def restrict (X : Set V) (p : Possibility W V (Part M)) : Possibility W V (Part M) :=
  ⟨p.world, fun v ↦ Part.assert (v ∈ X) fun _ ↦ p.assignment v⟩

@[simp] theorem restrict_world : (p.restrict X).world = p.world := rfl

@[simp] theorem mem_restrict_assignment :
    m ∈ (p.restrict X).assignment v ↔ v ∈ X ∧ m ∈ p.assignment v :=
  Part.mem_assert_iff.trans exists_prop

@[simp] theorem domain_restrict : (p.restrict X).domain = X ∩ p.domain :=
  Set.ext fun _ ↦ exists_prop

/-- A possibility lies below the restriction of another to a set exactly when it lies below the
other and its domain lies in the set. -/
theorem le_restrict_iff : p ≤ q.restrict X ↔ p ≤ q ∧ p.domain ⊆ X :=
  ⟨fun h ↦ ⟨⟨h.1, fun v a ha ↦ (mem_restrict_assignment.1 (h.2 v a ha)).2⟩,
      fun _ hv ↦ (domain_mono h hv).fst⟩,
    fun ⟨h, hX⟩ ↦ ⟨h.1, fun v a ha ↦ mem_restrict_assignment.2 ⟨hX ha.fst, h.2 v a ha⟩⟩⟩

theorem restrict_le : p.restrict X ≤ p := (le_restrict_iff.1 le_rfl).1

theorem le_restrict (h : p ≤ q) (hX : p.domain ⊆ X) : p ≤ q.restrict X := le_restrict_iff.2 ⟨h, hX⟩

@[gcongr] theorem restrict_mono (h : p ≤ q) : p.restrict X ≤ q.restrict X :=
  le_restrict_iff.2 ⟨restrict_le.trans h, domain_restrict.trans_subset Set.inter_subset_left⟩

/-- Restriction to a set of referents, as a monotone map. -/
def restrictHom (X : Set V) : Possibility W V (Part M) →o Possibility W V (Part M) :=
  ⟨restrict X, fun _ _ ↦ restrict_mono⟩

@[simp] theorem restrictHom_apply (X : Set V) (p : Possibility W V (Part M)) :
    restrictHom X p = p.restrict X := rfl

@[simp] theorem restrict_eq_self_iff : p.restrict X = p ↔ p.domain ⊆ X :=
  ⟨fun h ↦ (le_restrict_iff.1 h.ge).2, fun h ↦ restrict_le.antisymm (le_restrict le_rfl h)⟩

theorem le_iff_eq_restrict (hp : p.domain = X) : p ≤ q ↔ p = q.restrict X :=
  ⟨fun h ↦ eq_of_le_of_domain_eq (le_restrict h hp.subset) <| by
      rw [domain_restrict, ← hp, Set.inter_eq_left.2 (domain_mono h)],
    fun h ↦ h ▸ restrict_le⟩

theorem restrict_restrict : (p.restrict Y).restrict X = p.restrict (X ∩ Y) :=
  Possibility.ext rfl <| funext fun _ ↦ Part.ext fun _ ↦ by
    simp only [mem_restrict_assignment, Set.mem_inter_iff, and_assoc]

/-- The partial possibilities whose domain is a given set of referents correspond one to one to the
pairs of a world and a total assignment on that set. -/
def domainEquiv (X : Set V) :
    {p : Possibility W V (Part M) // p.domain = X} ≃ W × (X → M) where
  toFun p := (p.1.world, fun v ↦ (p.1.assignment v).get (p.2.symm.subset v.2))
  invFun e := ⟨⟨e.1, fun v ↦ ⟨v ∈ X, fun h ↦ e.2 ⟨v, h⟩⟩⟩, rfl⟩
  left_inv p := Subtype.ext <| Possibility.ext rfl <| funext fun v ↦
    Part.ext' (Set.ext_iff.mp p.2 v).symm fun _ _ ↦ rfl
  right_inv _ := rfl

end Restrict

/-!
### Restricting a total possibility

A total possibility restricted to a set of referents is a partial one with that set as its domain.
Where there is a value to give the other referents, every partial possibility arises in this way.
-/

section Res

variable {p q : Possibility W V M} {r : Possibility W V (Part M)} {X Y : Set V} {v : V} {m : M}

/-- The **restriction** of a total possibility to a set of referents is the partial possibility that
gives the referents in the set their values and no other referent a value. -/
def res (p : Possibility W V M) (X : Set V) : Possibility W V (Part M) :=
  ⟨p.world, PFun.res p.assignment X⟩

@[simp] theorem res_world : (p.res X).world = p.world := rfl

@[simp] theorem mem_res_assignment : m ∈ (p.res X).assignment v ↔ v ∈ X ∧ p.assignment v = m :=
  PFun.mem_res _ _ _ _

@[simp] theorem domain_res : (p.res X).domain = X := rfl

theorem res_le_iff :
    p.res X ≤ r ↔ p.world = r.world ∧ ∀ v ∈ X, p.assignment v ∈ r.assignment v :=
  and_congr_right fun _ ↦ ⟨fun h v hv ↦ h v _ (mem_res_assignment.2 ⟨hv, rfl⟩),
    fun h v _ hm ↦ have ⟨hv, hm⟩ := mem_res_assignment.1 hm; hm ▸ h v hv⟩

theorem res_le_res_iff : p.res X ≤ q.res Y ↔ X ⊆ Y ∧ p.EqOn q X := by
  simp only [res_le_iff, mem_res_assignment, res_world]
  exact ⟨fun ⟨hw, h⟩ ↦ ⟨fun v hv ↦ (h v hv).1, hw, fun v hv ↦ (h v hv).2.symm⟩,
    fun ⟨hXY, hw, h⟩ ↦ ⟨hw, fun v hv ↦ ⟨hXY hv, (h hv).symm⟩⟩⟩

/-- Two total possibilities have the same restriction to a set of referents exactly when they are
equal on it. -/
theorem res_eq_res_iff : p.res X = q.res X ↔ p.EqOn q X :=
  ⟨fun h ↦ (res_le_res_iff.1 h.le).2,
    fun h ↦ eq_of_le_of_domain_eq (res_le_res_iff.2 ⟨subset_rfl, h⟩) rfl⟩

@[simp] theorem restrict_res : (p.res Y).restrict X = p.res (X ∩ Y) :=
  Possibility.ext rfl <| funext fun _ ↦ Part.ext fun _ ↦ by simp [and_assoc]

theorem res_insert [DecidableEq V] {x : V} :
    p.res (insert x X) = (p.res X).update x (.some (p.assignment x)) :=
  eq_update_of_le (res_le_res_iff.2 ⟨Set.subset_insert _ _, .refl _ _⟩) rfl <|
    Part.eq_some_iff.2 <| mem_res_assignment.2 ⟨Set.mem_insert _ _, rfl⟩

theorem exists_res_eq [Nonempty M] (r : Possibility W V (Part M)) :
    ∃ p : Possibility W V M, p.res r.domain = r := by
  classical
  refine ⟨⟨r.world, fun v ↦ if h : (r.assignment v).Dom then (r.assignment v).get h else
    Classical.arbitrary M⟩, eq_of_le_of_domain_eq (res_le_iff.2 ⟨rfl, fun v hv ↦ ?_⟩) rfl⟩
  simp [mem_domain.1 hv]

end Res

/-!
### Joins

Two possibilities are compatible when some possibility extends both, that is, when they share their
world and never give a referent different values. Compatible possibilities have a join, the least
one extending both. Merging two information states takes the joins of their points.
-/

theorem compat_iff_assignment :
    Compat p q ↔ p.world = q.world ∧ Compat p.assignment q.assignment :=
  ⟨fun ⟨_, hu⟩ ↦
    have ⟨hp, hq⟩ := mem_upperBounds_pair.mp hu
    ⟨hp.1.trans hq.1.symm, .of_le hp.2 hq.2⟩,
   fun ⟨hw, u, hu⟩ ↦
    have ⟨hp, hq⟩ := mem_upperBounds_pair.mp hu
    .of_le (u := ⟨p.world, u⟩) ⟨rfl, hp⟩ ⟨hw.symm, hq⟩⟩

/-- Two partial possibilities are compatible exactly when they share their world and agree wherever
both are defined. -/
theorem compat_iff : Compat p q ↔ p.world = q.world ∧
    ∀ v, ∀ e ∈ p.assignment v, ∀ e' ∈ q.assignment v, e = e' := by
  simp only [compat_iff_assignment, compat_pi_iff, Compat, Part.bddAbove_pair_iff]

instance : IsBoundedComplete (Possibility W V (Part M)) where
  exists_isLUB_of_bddAbove p q h := by
    obtain ⟨hw, hc⟩ := compat_iff_assignment.1 h
    obtain ⟨u, hu⟩ := IsBoundedComplete.exists_isLUB_of_bddAbove _ _ hc
    obtain ⟨hp, hq, hle⟩ := isLUB_pair_iff_forall_le.1 hu
    exact ⟨⟨p.world, u⟩, isLUB_pair_iff_forall_le.2
      ⟨⟨rfl, hp⟩, ⟨hw.symm, hq⟩, fun r hpr hqr ↦ ⟨hpr.1, hle _ hpr.2 hqr.2⟩⟩⟩

/-- A partial possibility is the join of two others exactly when it extends both and defines only
referents that one of them defines. -/
theorem isLUB_pair_iff : IsLUB {p, q} u ↔ p ≤ u ∧ q ≤ u ∧ u.domain ⊆ p.domain ∪ q.domain := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq, hdom⟩ ↦ ⟨mem_upperBounds_pair.mpr ⟨hp, hq⟩, fun u' hu' ↦ ?_⟩⟩
  · obtain ⟨hp, hq⟩ := mem_upperBounds_pair.mp h.1
    have hu := h.2 <| mem_upperBounds_pair.mpr
      ⟨le_restrict hp Set.subset_union_left, le_restrict hq Set.subset_union_right⟩
    exact ⟨hp, hq, fun v hv ↦ (domain_mono hu hv).fst⟩
  · obtain ⟨hp', hq'⟩ := mem_upperBounds_pair.mp hu'
    refine ⟨hp.1.symm.trans hp'.1, fun v e he ↦ ?_⟩
    rcases hdom he.fst with hv | hv
    · exact hp'.2 v e ((Part.eq_of_le (hp.2 v) fun _ ↦ hv).symm ▸ he)
    · exact hq'.2 v e ((Part.eq_of_le (hq.2 v) fun _ ↦ hv).symm ▸ he)

theorem domain_eq_of_isLUB (h : IsLUB {p, q} u) : u.domain = p.domain ∪ q.domain :=
  have ⟨hp, hq, hdom⟩ := isLUB_pair_iff.mp h
  hdom.antisymm (Set.union_subset (domain_mono hp) (domain_mono hq))

/-- A possibility that extends another, and defines exactly the other's referents together with
those of a given set, is the join of the other and its own restriction to the set. -/
theorem isLUB_restrict {X : Set V} (hpr : p ≤ r) (hdom : r.domain = p.domain ∪ X) :
    IsLUB {p, r.restrict X} r :=
  isLUB_pair_iff.mpr ⟨hpr, restrict_le, fun v hv ↦ (hdom ▸ hv : v ∈ p.domain ∪ X).imp_right
    fun hx ↦ ⟨hx, hv⟩⟩

/-! ### No referents -/

/-- Where there are no referents, a possibility is just a world, as in propositional update
semantics. -/
def worldEquiv (W M : Type*) : Possibility W Empty M ≃ W where
  toFun p := p.world
  invFun w := ⟨w, Empty.elim⟩
  left_inv _ := Possibility.ext rfl (funext fun v ↦ v.elim)
  right_inv _ := rfl

end Possibility

end DynamicSemantics
