module

public import Linglib.Semantics.Reference.Definite.Description
public import Linglib.Core.Data.Part.Iota
public import Mathlib.Order.SupClosed
public import Mathlib.Order.UpperLower.Closure

/-!
# Kinds

Chierchia models a *kind*, such as the kind of dogs, as an individual concept that picks out at each
situation the sum of its instances, and has no value where there is none. The operator 'down', ∩,
takes a property to its kind, and the operator 'up', ∪, takes a kind to the property of being one of
its instances.

Both operators act on the value at one situation. For a set `s` of individuals ordered by part-of,
`Kind.down s` is the largest member of `s`, and for a partial individual `k`, `Kind.up k` is the set
of parts of `k`. The two are inverse to each other on the lower sets that have a largest member.

## Main definitions

* `Kind.up`: the parts of a partial individual.
* `Kind.down`: the largest member of a set.
* `Kind.upEquiv`: the bijection between partial individuals and the lower sets with a largest
  member, if nonempty.

## Main results

* `Kind.down_up`, `Kind.up_down_eq_iff`: the two operators as inverses.
* `Kind.up_down_eq_lowerClosure`: where ∩ is defined, ∪∩ is the lower closure.
* `Kind.le_iff_subset_up`: ∩ is left adjoint to ∪ on the sets with a largest member.
* `Kind.down_dom_iff_sSup_mem`: ∩ is defined if and only if the set contains its sum.
* `Kind.down_comp_notMem_of_isMin`: a singular property has no kind if no kind is singular wherever
  it has a value.

## Implementation notes

The operators take the extension and the value at one situation, since the value of ∩ at a situation
depends on the property's extension there alone. The operator ∩ of a property `P : S → Set E` is
`Kind.down ∘ P`, and ∪ of a kind `k : S → Part E` is `Kind.up ∘ k`. The set of kinds is a parameter
`K : Set (S → Part E)` of the theorems that need it, primitive as in Chierchia.

Derived kind predication, which applies a predicate of objects to a kind by quantifying
existentially over its instances, is `Quantifier.Det.some (Kind.up (k s))`.

Chierchia states (17c) with AT_P "the set that generates P under PL", which is read here as the
atoms beneath members of `P`. Read as the singular property whose plural is `P`, (17c) fails at a
situation with exactly one instance, where the plural has no member and ∩ no value.

## References

* [chierchia-1998]
-/

@[expose] public section

namespace Kind

variable {S E : Type*} {s t : Set E} {k : Part E} {d x : E}

section Preorder

variable [Preorder E]

/-- ∪: the instances of a kind at a situation are the parts of its value there, and there are none
where it has no value. -/
def up (k : Part E) : Set E := {x | ∃ d ∈ k, x ≤ d}

@[simp] theorem mem_up : x ∈ up k ↔ ∃ d ∈ k, x ≤ d := Iff.rfl

theorem up_of_mem (h : d ∈ k) : up k = Set.Iic d :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hd, hx⟩ ↦ Part.mem_unique hd h ▸ hx, fun hx ↦ ⟨d, h, hx⟩⟩

@[simp] theorem up_some (d : E) : up (Part.some d) = Set.Iic d := up_of_mem (Part.mem_some d)

theorem up_of_not_dom (h : ¬ k.Dom) : up k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hd, _⟩ ↦ h (Part.dom_iff_mem.2 ⟨_, hd⟩)

@[simp] theorem up_none : up (Part.none : Part E) = ∅ := up_of_not_dom id

theorem isLowerSet_up : IsLowerSet (up k) :=
  fun _ _ hba ⟨d, hd, had⟩ ↦ ⟨d, hd, hba.trans had⟩

/-- A set has a member among the instances of a kind iff the value of the kind is in its upper
closure: derived kind predication extends a predicate of objects to its upper closure. -/
theorem inter_up_nonempty_iff {V : Set E} :
    (up k ∩ V).Nonempty ↔ ∃ d ∈ k, d ∈ upperClosure V :=
  ⟨fun ⟨x, ⟨d, hd, hx⟩, hV⟩ ↦ ⟨d, hd, mem_upperClosure.2 ⟨x, hV, hx⟩⟩,
    fun ⟨d, hd, h⟩ ↦ let ⟨x, hV, hx⟩ := mem_upperClosure.1 h; ⟨x, ⟨d, hd, hx⟩, hV⟩⟩

end Preorder

/-- ∩: the largest member of the extension of a property at a situation, the value there of the
property's kind where it has one. -/
noncomputable def down [LE E] (s : Set E) : Part E :=
  greatest s

section PartialOrder

variable [PartialOrder E]

@[simp] theorem mem_down : d ∈ down s ↔ IsGreatest s d :=
  mem_greatest

theorem down_dom : (down s).Dom ↔ ∃ d, IsGreatest s d :=
  greatest_dom

theorem down_eq_none_iff : down s = Part.none ↔ ¬ ∃ d, IsGreatest s d :=
  greatest_eq_none_iff

/-- ∩∪d = d, Chierchia's (17a). -/
@[simp] theorem down_up (k : Part E) : down (up k) = k :=
  Part.ext fun d ↦ mem_down.trans
    ⟨fun ⟨⟨d', hd', hle⟩, hub⟩ ↦ hle.antisymm (hub ⟨d', hd', le_rfl⟩) ▸ hd',
      fun h ↦ ⟨⟨d, h, le_rfl⟩, fun _ ⟨_, hd', hx⟩ ↦ Part.mem_unique hd' h ▸ hx⟩⟩

theorem up_injective : Function.Injective (up : Part E → Set E) :=
  Function.LeftInverse.injective down_up

/-- ∪∩P = P at a situation where the extension is closed downward and ∩P is defined if there
are instances, Chierchia's (17b). -/
theorem up_down (hs : IsLowerSet s) (hdef : s.Nonempty → (down s).Dom) : up (down s) = s :=
  Set.ext fun x ↦
    ⟨fun ⟨_, hd, hx⟩ ↦ hs hx (mem_down.1 hd).1, fun hx ↦
      have ⟨d, hd⟩ := Part.dom_iff_mem.1 (hdef ⟨x, hx⟩)
      ⟨d, hd, (mem_down.1 hd).2 hx⟩⟩

/-- ∩ is left adjoint to ∪ on the sets with a largest member: the value of ∩ is part of `e` iff
every member of the set is. -/
theorem le_iff_subset_up {e : E} (hd : d ∈ down s) : d ≤ e ↔ s ⊆ up (Part.some e) := by
  rw [up_some]
  exact isLUB_le_iff (mem_down.1 hd).isLUB

/-- The value of ∩ is the generator of the lower closure of the set. -/
theorem mem_down_iff_lowerClosure : d ∈ down s ↔ lowerClosure s = LowerSet.Iic d := by
  refine mem_down.trans ⟨fun h ↦ le_antisymm (lowerClosure_le.2 h.2)
    (LowerSet.Iic_le.2 (subset_lowerClosure h.1)), fun h ↦ ?_⟩
  have hs : s ⊆ Set.Iic d := lowerClosure_le.1 h.le
  obtain ⟨a, ha, hda⟩ : d ∈ lowerClosure s := h ▸ LowerSet.mem_Iic_iff.2 le_rfl
  exact ⟨hda.antisymm (hs ha) ▸ ha, hs⟩

/-- ∪∩ is the lower closure wherever ∩ is defined. -/
theorem up_down_eq_lowerClosure (h : (down s).Dom) : up (down s) = lowerClosure s := by
  obtain ⟨d, hd⟩ := Part.dom_iff_mem.1 h
  rw [up_of_mem hd, mem_down_iff_lowerClosure.1 hd, LowerSet.coe_Iic]

/-- A set with a largest member is included in ∪∩ of it, the lower set its largest member
generates. -/
theorem subset_up_down (h : (down s).Dom) : s ⊆ up (down s) := fun _ hx ↦
  let ⟨d, hd⟩ := Part.dom_iff_mem.1 h
  ⟨d, hd, (mem_down.1 hd).2 hx⟩

/-- ∪∩ fixes exactly the sets closed downward that have a largest member if they have a
member. -/
theorem up_down_eq_iff : up (down s) = s ↔ IsLowerSet s ∧ (s.Nonempty → (down s).Dom) :=
  ⟨fun h ↦ ⟨h ▸ isLowerSet_up (k := down s), fun ⟨x, hx⟩ ↦ by
      rw [← h] at hx
      obtain ⟨d, hd, -⟩ := hx
      exact Part.dom_iff_mem.2 ⟨d, hd⟩⟩,
    fun h ↦ up_down h.1 h.2⟩

/-- On the plural `s` of a singular property with extension `t`, true of what is not in `t` and
has only atoms of `t`, ∪∩ adds the atoms beneath the pluralities where ∩ is defined, Chierchia's
(17c). -/
theorem up_down_of_forall_isMin (ht : ∀ x ∈ t, IsMin x)
    (hs : ∀ x, x ∈ s ↔ x ∉ t ∧ ∀ y ≤ x, IsMin y → y ∈ t)
    (hdef : s.Nonempty → (down s).Dom) :
    up (down s) = s ∪ {a | IsMin a ∧ ∃ x ∈ s, a ≤ x} := by
  rcases s.eq_empty_or_nonempty with h0 | hne
  · rw [up_of_not_dom fun h ↦ (down_dom.1 h).elim fun _ hd ↦ h0.subset hd.1, h0]
    simp
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdef hne)
  have hgm := mem_down.1 hm
  rw [up_of_mem hm]
  ext y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_cases ha : IsMin y
    · exact .inr ⟨ha, m, hgm.1, hy⟩
    · exact .inl ((hs y).2 ⟨fun hyt ↦ ha (ht y hyt),
        fun z hz hza ↦ ((hs m).1 hgm.1).2 z (hz.trans hy) hza⟩)
  · rintro (hy | ⟨-, x, hx, hyx⟩)
    exacts [hgm.2 hy, hyx.trans (hgm.2 hx)]

/-- ∩ of a singular property is no kind when no kind is singular in every situation where it
has a value: the concept of a singular property is singular wherever it has one. -/
theorem down_comp_notMem_of_isMin {K : Set (S → Part E)} {P : S → Set E}
    (hK : ∀ k ∈ K, ¬ ∀ s, ∀ d ∈ k s, IsMin d) (hP : ∀ s, ∀ x ∈ P s, IsMin x) : down ∘ P ∉ K :=
  fun h ↦ hK _ h fun s _ hd ↦ hP s _ (mem_down.1 hd).1

end PartialOrder

theorem down_dom_of_supClosed [SemilatticeSup E] (hcum : SupClosed s) (hfin : s.Finite)
    (hne : s.Nonempty) : (down s).Dom :=
  hcum.directedOn.greatest_dom hfin hne

section CompleteSemilatticeSup

variable {L : Type*} [CompleteSemilatticeSup L] {s : Set L} {d : L}

/-- Where every set has a sum, ∩ is defined on the sets that contain their sum. -/
theorem down_dom_iff_sSup_mem : (down s).Dom ↔ sSup s ∈ s :=
  down_dom.trans ⟨fun ⟨_, hd⟩ ↦ hd.isLUB.sSup_eq ▸ hd.1, fun h ↦ ⟨_, h, fun _ ↦ le_sSup⟩⟩

/-- The value of ∩ is the sum of the set. -/
theorem eq_sSup_of_mem_down (h : d ∈ down s) : d = sSup s :=
  (mem_down.1 h).isLUB.sSup_eq.symm

end CompleteSemilatticeSup

/-! ### ∪ and ∩ as inverse bijections -/

section Equiv

variable [PartialOrder E]

/-- ∪ and ∩ are inverse bijections between the partial individuals and the sets closed downward
that have a largest member if they have a member, Chierchia's (17a) and (17b). -/
noncomputable def upEquiv :
    Part E ≃ {s : Set E // IsLowerSet s ∧ (s.Nonempty → ∃ d, IsGreatest s d)} where
  toFun k := ⟨up k, isLowerSet_up, fun ⟨_, d, hd, _⟩ ↦
    ⟨d, ⟨d, hd, le_rfl⟩, fun _ ⟨_, hd', h⟩ ↦ Part.mem_unique hd' hd ▸ h⟩⟩
  invFun s := down s.1
  left_inv := down_up
  right_inv s := Subtype.ext (up_down s.2.1 fun h ↦ down_dom.2 (s.2.2 h))

@[simp] theorem coe_upEquiv (k : Part E) : (upEquiv k : Set E) = up k := rfl

@[simp] theorem upEquiv_symm_apply
    (s : {s : Set E // IsLowerSet s ∧ (s.Nonempty → ∃ d, IsGreatest s d)}) :
    upEquiv.symm s = down s.1 := rfl

/-- ∩ at a situation is the maximal definite at that situation. -/
theorem down_eq_maximal {Ctx W : Type*} (R : Ctx → W → Set E) (c : Ctx) (s : W) :
    down (R c s) = Definite.maximal R c s := rfl

end Equiv

end Kind
