module

public import Mathlib.Data.Part
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.UpperLower.Basic

/-!
# Iota

The iota operator takes a set of individuals to its only member, when it has exactly one: it is
[the partial inverse](##mem_iota_iff_eq_singleton) of the singleton map, Partee's *ident*, which
sends an individual to the property of being it, so `iota s` is [the unique member of
`s`](##mem_iota) and is undefined when `s` is empty or has several members. Among an individual
and a set of others, the only member of `s` is that individual exactly when [it is in `s` and
none of the others is](##mem_iota_inter_insert), the two conditions of Dale and Reiter's
distinguishing description of a referent against its contrast set.

On individuals ordered by part-of, the definite picks out the largest member of a set, `greatest X =
iota {d | IsGreatest X d}`. On an antichain, such as a set of atoms, [the largest member is the
only member](##IsAntichain.greatest_eq_iota). On a lower set, such as the extension of a mass noun,
taking the largest member is [the partial inverse of `Set.Iic`](##IsLowerSet.mem_greatest), which
sends an individual to its parts, and a finite nonempty directed set [has a largest
member](##DirectedOn.greatest_dom).

## Implementation notes

Partee pairs *ident*, total and injective, with *iota*, its partial surjective inverse. A partial
individual is a `Part`, whose domain is the proposition that the individual exists, so the
definedness of `iota s` is unique existence by definition (`iota_dom`): the existence and
uniqueness of a member, which Coppock and Beaver separate, the article presupposing uniqueness and
existence coming from the type shift that makes a description an argument. Her properties are
sets, as are the restrictors and scopes of `Quantifier`, so *ident* is the singleton `{j}` and
needs no name of its own. Sharvy generalizes the article to individuals ordered by part-of, and
Chierchia adopts the generalization; Krifka, following Link, writes σ for the largest member and
defines it as ιx[S(x) ∧ ∀x′[S(x′) → x′ ⊑ x]], which is `iota {d | IsGreatest X d}`. Winter factors
σ the same way, as a choice function on singletons, here `iota`, after *sup*, which sends a set to
its members that bound it, `{d | IsGreatest X d}`, that is `X ∩ upperBounds X`; Bale and Khanjian
put the two on different heads.

## References

* [russell-1905]
* [dale-reiter-1995]
* [partee-1987]
* [coppock-beaver-2015]
* [sharvy-1980]
* [chierchia-1998]
* [link-1983]
* [krifka-2026]
* [rullmann-1995]
* [winter-2001b]
* [bale-khanjian-2014]
-/

@[expose] public section

variable {E : Type*} {s : Set E} {e : E}

/-- `iota s` is the only member of `s`, defined when `s` has exactly one. -/
noncomputable def iota (s : Set E) : Part E := ⟨∃! x, x ∈ s, fun h ↦ h.choose⟩

theorem iota_dom : (iota s).Dom ↔ ∃! x, x ∈ s := Iff.rfl

@[simp] theorem mem_iota : e ∈ iota s ↔ e ∈ s ∧ ∀ x ∈ s, x = e :=
  ⟨fun ⟨h, he⟩ ↦ he ▸ h.choose_spec, fun h ↦
    have hu : ∃! x, x ∈ s := ⟨e, h⟩
    ⟨hu, h.2 _ hu.choose_spec.1⟩⟩

/-- `iota` is the partial inverse of the singleton map: it denotes `e` exactly at `{e}`. -/
theorem mem_iota_iff_eq_singleton : e ∈ iota s ↔ s = {e} :=
  mem_iota.trans Set.eq_singleton_iff_unique_mem.symm

/-- Among `e` and the members of `t`, the only member of `s` is `e` exactly when `e` is in `s`
and no member of `t` is. -/
theorem mem_iota_inter_insert {t : Set E} (he : e ∉ t) :
    e ∈ iota (s ∩ insert e t) ↔ e ∈ s ∧ ∀ x ∈ t, x ∉ s :=
  mem_iota.trans
    ⟨fun h ↦ ⟨h.1.1, fun x hx hxs ↦ he (h.2 x ⟨hxs, .inr hx⟩ ▸ hx)⟩,
      fun h ↦ ⟨⟨h.1, .inl rfl⟩, fun x ⟨hxs, hx⟩ ↦ hx.elim id fun hxt ↦ (h.2 x hxt hxs).elim⟩⟩

@[simp] theorem iota_singleton (j : E) : iota {j} = Part.some j :=
  Part.eq_some_iff.2 (mem_iota_iff_eq_singleton.2 rfl)

/-- Where a set and a larger one each have one member, it is the same one. -/
theorem eq_of_mem_iota_of_subset {t : Set E} {e' : E} (h : s ⊆ t) (he : e ∈ iota s)
    (he' : e' ∈ iota t) : e = e' :=
  (mem_iota.1 he').2 e (h (mem_iota.1 he).1)

theorem iota_eq_none_iff : iota s = Part.none ↔ ¬ ∃! x, x ∈ s := Part.eq_none_iff'

theorem iota_eq_none_of_ne {e' : E} (he : e ∈ s) (he' : e' ∈ s) (hne : e ≠ e') :
    iota s = Part.none :=
  iota_eq_none_iff.2 fun h ↦ hne (h.unique he he')

/-! ### Sets with at most one member -/

section Subsingleton

theorem Set.Subsingleton.mem_iota (h : s.Subsingleton) : e ∈ iota s ↔ e ∈ s :=
  _root_.mem_iota.trans ⟨And.left, fun he ↦ ⟨he, fun _ hx ↦ h hx he⟩⟩

theorem Set.Subsingleton.iota_dom (h : s.Subsingleton) : (iota s).Dom ↔ s.Nonempty :=
  _root_.iota_dom.trans
    ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx, fun _ hy ↦ h hy hx⟩⟩

/-- The only member of `s` that is `a` is `a`, where `a` is in `s`. -/
@[simp] theorem mem_iota_inter_singleton {a : E} : e ∈ iota (s ∩ {a}) ↔ a ∈ s ∧ e = a :=
  (Set.Subsingleton.mem_iota (s := s ∩ {a}) fun _ ha _ hb ↦ ha.2.trans hb.2.symm).trans
    ⟨fun ⟨h, he⟩ ↦ ⟨he ▸ h, he⟩, fun ⟨h, he⟩ ↦ ⟨he ▸ h, he⟩⟩

theorem iota_inter_singleton_dom {a : E} : (iota (s ∩ {a})).Dom ↔ a ∈ s :=
  Part.dom_iff_mem.trans <| by simp only [mem_iota_inter_singleton, exists_eq_right]

theorem iota_dom_iff_nonempty_and_subsingleton : (iota s).Dom ↔ s.Nonempty ∧ s.Subsingleton :=
  ⟨fun ⟨x, hx, hu⟩ ↦ ⟨⟨x, hx⟩, fun a ha b hb ↦ (hu a ha).trans (hu b hb).symm⟩,
    fun ⟨hn, hs⟩ ↦ hs.iota_dom.2 hn⟩

end Subsingleton

/-! ### The order of information

Partial individuals are ordered by definedness. The only member of a nonempty set is the most
informative partial individual that every member extends. -/

section Information

theorem le_iota_iff (hs : s.Nonempty) {p : Part E} : p ≤ iota s ↔ ∀ e ∈ s, p ≤ Part.some e := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨fun h e he x hx ↦ Part.mem_some_iff.2 ((mem_iota.1 (h x hx)).2 e he).symm,
    fun h x hx ↦ ?_⟩
  have hu : ∀ e ∈ s, e = x := fun e he ↦ (Part.mem_some_iff.1 (h e he x hx)).symm
  exact mem_iota.2 ⟨hu a ha ▸ ha, hu⟩

/-- `iota s` is the infimum of the members of `s`, as partial individuals. -/
theorem isGLB_iota (hs : s.Nonempty) : IsGLB (Part.some '' s) (iota s) :=
  isGLB_iff_le_iff.2 fun _ ↦ (le_iota_iff hs).trans (by simp [mem_lowerBounds])

end Information

/-! ### The only value of a function on a set -/

section Image

variable {α : Type*} {f : α → E} {P : Set α} {a : α}

/-- The definite of an image is defined when the set is nonempty and the function is constant on
it. -/
theorem iota_image_dom : (iota (f '' P)).Dom ↔ P.Nonempty ∧ ∀ x ∈ P, ∀ y ∈ P, f x = f y := by
  rw [iota_dom_iff_nonempty_and_subsingleton, Set.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy ↦ h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩, ?_⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact h x hx y hy

theorem apply_mem_iota_image (ha : a ∈ P) : f a ∈ iota (f '' P) ↔ ∀ x ∈ P, f x = f a := by
  simp only [mem_iota, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact and_iff_right ⟨a, ha, rfl⟩

end Image

/-! ### The largest member -/

section Order

/-- The largest member of a set of individuals ordered by part-of, where it has one: the σ of
[krifka-2026] and, on degrees, the maximality operator of [rullmann-1995]. -/
noncomputable def greatest [LE E] (X : Set E) : Part E :=
  iota {x | IsGreatest X x}

variable [PartialOrder E] {X : Set E} {d : E}

@[simp] theorem mem_greatest : d ∈ greatest X ↔ IsGreatest X d :=
  Set.Subsingleton.mem_iota fun _ ha _ hb ↦ ha.unique hb

theorem greatest_dom : (greatest X).Dom ↔ ∃ d, IsGreatest X d :=
  Set.Subsingleton.iota_dom fun _ ha _ hb ↦ ha.unique hb

theorem greatest_eq_none_iff :
    greatest X = Part.none ↔ ¬ ∃ d, IsGreatest X d := by
  rw [Part.eq_none_iff', greatest_dom]

theorem greatest_Iic : greatest (Set.Iic d) = Part.some d :=
  Part.eq_some_iff.2 (mem_greatest.2 isGreatest_Iic)

theorem greatest_empty : greatest (∅ : Set E) = Part.none :=
  greatest_eq_none_iff.2 fun ⟨_, h, _⟩ ↦ h

/-- On a lower set, the largest member is the partial inverse of `Set.Iic`. -/
theorem IsLowerSet.mem_greatest (hX : IsLowerSet X) :
    d ∈ greatest X ↔ Set.Iic d = X :=
  _root_.mem_greatest.trans
    ⟨fun h ↦ (hX.Iic_subset h.1).antisymm h.2, (· ▸ isGreatest_Iic)⟩

theorem IsAntichain.greatest_eq_iota (hs : IsAntichain (· ≤ ·) X) :
    greatest X = iota X :=
  Part.ext fun _ ↦ (_root_.mem_greatest.trans <|
    hs.greatest_iff.trans Set.eq_singleton_iff_unique_mem).trans _root_.mem_iota.symm

theorem IsAntichain.greatest_eq_none (hs : IsAntichain (· ≤ ·) X) {a b : E}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) : greatest X = Part.none :=
  greatest_eq_none_iff.2 fun ⟨_, hd⟩ ↦ by
    rw [hs.greatest_iff.1 hd] at ha hb
    exact hab (ha.trans hb.symm)

theorem DirectedOn.greatest_dom (hs : DirectedOn (· ≤ ·) X) (hfin : X.Finite)
    (hne : X.Nonempty) : (greatest X).Dom :=
  let ⟨m, hm⟩ := hfin.exists_maximal hne
  _root_.greatest_dom.2
    ⟨m, hm.prop, hs.is_top_of_is_max hm.prop fun _ ha ↦ hm.le_of_ge ha⟩

end Order
