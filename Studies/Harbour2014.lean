module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Tactic.IntervalCases
public import Linglib.Semantics.Plurality.Number
public import Linglib.Syntax.Number.Basic
public import Mathlib.Order.Concept
public import Studies.Corbett2000
public import Linglib.Data.Examples.Readers

/-!
# Harbour (2014): Paucity, Abundance, and the Theory of Number

Harbour characterizes the approximative numbers, paucal and greater plural, by a feature
`[±additive]` of additive closure, beside the `[±atomic]` and `[±minimal]` that give the exact
numbers. Each feature acts on a lattice of atoms and their sums, and the same two parameters govern
all three, whether a feature is active on Number⁰ (22) and whether its two values may cooccur (23).
A sociosemantic convention fixes the height of the cut `[±additive]` induces (14). A parameter
setting generates a number system, the feature bundles with nonempty denotation, and the typology of
Table 3 is a claim about these systems. Without `[±additive]`, a setting with `[±atomic]` gives a
referent a value fixed by its cardinality, so conjoined noun phrases resolve to the value of the sum
of their cardinalities. An approximative value rules such resolution out.

In the lattice of a person with participants `[+additive]` selects the participants alone together
with what lies above the cut, since a referent contained in all the others is additive. That region
is not convex, which keeps `[±additive]` from being the only feature of a system. The singular of a
first or second person is `[+additive]` where a third person's is `[−additive]`.

The features of a bundle compose in a fixed order. In another order a setting yields the numbers of
a setting no richer, as Harbour observes of the reverse order, unless `[−atomic]` applies between
the two values of `[±minimal]`.

A bundle is used where no more specific bundle of the system is true, and on the person lattices
the more specific bundles true of a referent are those with the smaller regions.

## Main definitions

* `Harbour2014.Convention`: the placement of the cuts.
* `Harbour2014.Setting.number`: the value a setting gives a third-person referent of `k`
  individuals.
* `Harbour2014.cuts`: the horizontal cuts of a person lattice at two heights.
* `Harbour2014.Bundle.grades`, `Harbour2014.Setting.grades`: the strata of a bundle's region and of
  its cell.
* `Harbour2014.Setting.system`: the number system a setting generates.
* `Harbour2014.Setting.regions`: the inhabited regions of a setting under a given order of
  composition.
* `Harbour2014.universals`, `Harbour2014.SatisfiesUniversals`: the implicational universals of
  number, and the sets of values that satisfy them.
* `Harbour2014.Generates`, `Harbour2014.Requires`: the legitimate settings as a formal context, and
  the order of its attribute concepts that (34) reads off them, one number requiring another.

## Main results

* `Harbour2014.Setting.number_eq_ofCard`: without `[±additive]` the value of a referent is fixed by
  its cardinality.
* `Harbour2014.Setting.factorsThrough_number_iff`: when conjoined noun phrases resolve by their
  values.

## Implementation notes

* A `Number.Bundle` is a `Finset` of signed features, so the axiom of extension (27) is built in,
  and it is interpreted in the order (28). Its cell is its region less the smaller regions of the
  setting's other bundles, as the plural of Figure 7 is `Q+ \ Q′`.
* `card` carries `[±atomic]` and `[±minimal]` from a person lattice to its strata, where they leave
  one stratum or every stratum from one up. It does not carry `[±additive]`, every element of `ℕ`
  being additive in every region that holds it, so the strata the feature selects are derived from
  its action on the lattice, given infinitely many atoms.
* The strata above four only matter through the cuts, so `collapse` reduces every placement of the
  cuts to the cuts at five and six, where `Setting.system` is computed. The labels (p. 201) follow
  Table 3 and its note b.

## TODO

* Banyun's greater and greatest plurals (Table 3, (18)) have no `Number` value, (24) omitting the
  greatest plural.

## References

* [harbour-2014]
* [harbour-2011]
* [corbett-2000]
* [gardenfors-2004]
-/

@[expose] public section

namespace Harbour2014

open Mereology
open Number (Activation Bundle Feature Setting restrictAtomic restrictMinimal
  restrictAdditive additiveIn)

/-! ### Person lattices and their strata (§2, (12)) -/

section Region

variable {α : Type*}

/-- A region of the person lattice over `B` consists of the sums containing `B` whose number of
atoms lies in `S`, a union of strata (12). -/
def region (B : Finset α) (S : Set ℕ) : Set (Finset α) := {s | B ⊆ s ∧ s.card ∈ S}

variable {B : Finset α} {S : Set ℕ}

@[simp] theorem mem_region {s : Finset α} : s ∈ region B S ↔ B ⊆ s ∧ s.card ∈ S := Iff.rfl

theorem atom_iff_card {s : Finset α} : IsAtom s ↔ IsAtom s.card := by
  rw [isAtom_finset_iff_card_eq_one, Nat.isAtom_iff_eq_one]

theorem restrictAtomic_region (v : Bool) (B : Finset α) (S : Set ℕ) :
    restrictAtomic v (region B S) = region B (restrictAtomic v S) :=
  Number.restrictAtomic_inter_preimage (R := {s | B ⊆ s}) (fun _ _ ↦ atom_iff_card) v

private theorem exists_card_eq (hS : ∀ k ∈ S, B.card ≤ k) :
    ∀ s ∈ {s | B ⊆ s}, ∀ j ∈ S, j ≤ s.card → ∃ t ∈ {s | B ⊆ s}, t ≤ s ∧ t.card = j :=
  fun _ hs j hj hle ↦ Finset.exists_subsuperset_card_eq hs (hS j hj) hle

theorem restrictMinimal_region (v : Bool) (hS : ∀ k ∈ S, B.card ≤ k) :
    restrictMinimal v (region B S) = region B (restrictMinimal v S) :=
  Number.restrictMinimal_inter_preimage (R := {s | B ⊆ s})
    (Finset.card_strictMono.strictMonoOn _) (exists_card_eq hS) v

/-- `card` carries composed values of `[±atomic]` and `[±minimal]` from the region over `B` to its
strata. -/
theorem compose_region [DecidableEq α] {l : List (Feature × Bool)}
    (hl : ∀ v ∈ l, v.1 ≠ .additive) (hS : ∀ k ∈ S, B.card ≤ k) (cut : ℕ → Set (Finset α))
    (cut' : ℕ → Set ℕ) :
    Feature.compose cut l (region B S) = region B (Feature.compose cut' l S) :=
  Feature.compose_inter_preimage (R := {s | B ⊆ s}) (Finset.card_strictMono.strictMonoOn _)
    (fun _ _ ↦ atom_iff_card) (exists_card_eq hS) cut' hl

theorem atomize_region (hS : ∀ k ∈ S, B.card ≤ k) :
    atomize (region B S) = region B (atomize S) :=
  restrictMinimal_region true hS

end Region

/-! ### The successor-like function (§4.4) -/

section Successor

variable {α : Type*} [DecidableEq α]

private theorem restrictMinimal_false_iterate (n : ℕ) :
    (restrictMinimal false)^[n] (Set.Ici 2) = Set.Ici (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext j
    simp only [Number.mem_restrictMinimal_false, atomize_Ici, Set.mem_Ici,
      Set.mem_singleton_iff]
    omega

omit [DecidableEq α] in
private theorem restrictMinimal_false_iterate_region (n : ℕ) (S : Set ℕ) :
    (restrictMinimal false)^[n] (region (∅ : Finset α) S) =
      region ∅ ((restrictMinimal false)^[n] S) :=
  (Function.Semiconj.iterate_right (f := region (∅ : Finset α))
    (fun _ ↦ (restrictMinimal_region false fun _ _ ↦ Nat.zero_le _).symm) n S).symm

omit [DecidableEq α] in
private theorem nonempty_eq_region : {t : Finset α | t.Nonempty} = region ∅ (Set.Ici 1) := by
  ext t; simp [Finset.one_le_card]

omit [DecidableEq α] in
/-- `(+minimal(−minimalⁿ(−atomic(P))))` holds of exactly the sums of `n + 2` atoms (31), the dual of
(30) at `n = 0` and the trial at `n = 1`. -/
theorem atomize_restrict_iterate (n : ℕ) (s : Finset α) :
    s ∈ atomize ((restrictMinimal false)^[n]
      (restrictAtomic false {t | t.Nonempty})) ↔ s.card = n + 2 := by
  have hna : restrictAtomic false (Set.Ici 1) = Set.Ici 2 := by
    ext j; simp only [Number.mem_restrictAtomic_false, Nat.isAtom_iff_eq_one, Set.mem_Ici]; omega
  rw [nonempty_eq_region, restrictAtomic_region, hna,
    restrictMinimal_false_iterate_region, restrictMinimal_false_iterate,
    atomize_region fun _ _ ↦ Nat.zero_le _, atomize_Ici]
  simp

-- (30)
omit [DecidableEq α] in
theorem atomize_restrictAtomic_true (s : Finset α) :
    s ∈ atomize (restrictAtomic true {t | t.Nonempty}) ↔ s.card = 1 := by
  have ha : restrictAtomic true (Set.Ici 1) = ({1} : Set ℕ) := by
    ext j
    simp only [Number.mem_restrictAtomic_true, Nat.isAtom_iff_eq_one, Set.mem_Ici,
      Set.mem_singleton_iff]
    omega
  rw [nonempty_eq_region, restrictAtomic_region, ha,
    atomize_region fun _ _ ↦ Nat.zero_le _]
  simp only [mem_region, Finset.empty_subset, true_and]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hj _ ↦ Set.mem_singleton_iff.1 hj ▸ h.le⟩⟩

end Successor

/-! ### Recursion on `[±atomic]` (§§4.1, 4.3) -/

section Orders

variable {D : Type*} [PartialOrder D] [OrderBot D]

/-- Recursion on `[±atomic]` selects nothing (§4.1), as for any intersective modifier: the feature
characterizes the atoms, whatever region it applies to. -/
theorem restrictAtomic_restrictAtomic_not (v : Bool) (P : Set D) :
    restrictAtomic v (restrictAtomic (!v) P) = ∅ := by
  convert (Number.isIntersective_restrictAtomic (D := D) v).map_sdiff_map P using 2
  cases v <;> ext x <;> simp [restrictAtomic]

-- §4.1: `[±minimal]` does operate on the region, or there would be no unit augmented
theorem not_isIntersective_restrictMinimal :
    ¬ Modifier.IsIntersective (restrictMinimal true : Set ℕ → Set ℕ) := fun h ↦ by
  have hs := h.map_sdiff_map (Set.Ici 1)
  have h2 : Set.Ici 1 \ restrictMinimal true (Set.Ici 1) = Set.Ici 2 := by
    ext k
    simp only [Number.restrictMinimal_true, atomize_Ici, Set.mem_sdiff, Set.mem_Ici,
      Set.mem_singleton_iff]
    omega
  rw [h2, Number.restrictMinimal_true, atomize_Ici] at hs
  exact (Set.singleton_nonempty 2).ne_empty hs

-- §4.3
theorem restrictAtomic_restrictMinimal_false {P : Set D} (hP : ∀ y ∈ P, y ≠ ⊥) (v : Bool) :
    restrictAtomic v (restrictMinimal false P) =
      if v then ∅ else restrictMinimal false P := by
  have h (x) (hx : x ∈ restrictMinimal false P) : ¬ IsAtom x := fun ha ↦
    hx.2 (Number.singular_subset_minimal hP ⟨hx.1, ha⟩)
  cases v
  · exact Set.ext fun x ↦ ⟨(·.1), fun hx ↦ ⟨hx, h x hx⟩⟩
  · exact Set.eq_empty_of_forall_notMem fun x hx ↦ h x hx.1 hx.2

end Orders

/-! ### `[±additive]` and horizontal cuts (§§3.1, 3.3)

The cuts of a person lattice are horizontal (12). Below one, joining two referents that differ may
lead out of the region, so that only a referent contained in all the others is additive. -/

section Additive

variable {α : Type*} [DecidableEq α] {B : Finset α} {S : Set ℕ}

/-- The cuts at `lo` and at `hi`, above which lie the sums of at least `lo` and of at least `hi`
atoms. -/
def cuts (lo hi n : ℕ) : Set (Finset α) := {x | (if n = 0 then lo else hi) ≤ x.card}

theorem cum_region (hS : IsUpperSet S) : CUM (region B S) := fun _ hx _ _ ↦
  ⟨hx.1.trans Finset.subset_union_left, hS (Finset.card_le_card Finset.subset_union_left) hx.2⟩

theorem additiveIn_region_of_bddAbove [Infinite α] (hS : ∀ k ∈ S, B.card ≤ k)
    (hb : BddAbove S) : additiveIn (region B S) = region B (S ∩ {B.card}) := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx.1, hx.2, (hS _ hx.2).antisymm' ?_⟩
    have hj := Nat.sSup_mem ⟨_, hx.2⟩ hb
    have hBj := hS _ hj
    obtain ⟨u, hxu, hu⟩ :=
      Infinite.exists_superset_card_eq x (x.card + (sSup S - B.card)) (by omega)
    have hy : B ∪ u \ x ∈ region B S := ⟨Finset.subset_union_left, by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left hx.1),
        Finset.card_sdiff_of_subset hxu, hu, Nat.add_sub_cancel_left, Nat.add_sub_cancel' hBj]
      exact hj⟩
    have hs : x ∪ (B ∪ u \ x) = u := by
      rw [← Finset.union_assoc, Finset.union_eq_left.2 hx.1, Finset.union_sdiff_of_subset hxu]
    have := le_csSup hb (hs ▸ (h _ hy).2)
    omega
  · rintro ⟨hB, hk, hc⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hB (Set.mem_singleton_iff.1 hc).le
    exact ⟨⟨hB, hk⟩, fun y hy ↦ by rwa [sup_eq_right.2 hy.1]⟩

/-- With the cut of a person lattice at `c`, `[+additive]` selects the base and what lies above the
cut, and `[−additive]` the rest. -/
theorem restrictAdditive_region [Infinite α] (hS : ∀ k ∈ S, B.card ≤ k) {c : ℕ}
    (hU : IsUpperSet (S ∩ Set.Ici c)) (v : Bool) :
    restrictAdditive {x | c ≤ x.card} v (region B S) =
      region B {k ∈ S | (k = B.card ∨ c ≤ k) ↔ v = true} := by
  have h₁ : region B S \ {x | c ≤ x.card} = region B (S ∩ Set.Iio c) := by
    ext x; simp [and_assoc]
  have h₂ : region B S ∩ {x | c ≤ x.card} = region B (S ∩ Set.Ici c) := by
    ext x; simp [and_assoc]
  have hb : BddAbove (S ∩ Set.Iio c) := ⟨c, fun _ hk ↦ (Set.mem_Iio.1 hk.2).le⟩
  have key : additiveIn (region B S \ {x | c ≤ x.card}) ∪
      additiveIn (region B S ∩ {x | c ≤ x.card}) = region B {k ∈ S | k = B.card ∨ c ≤ k} := by
    rw [h₁, h₂, Number.additiveIn_eq_self_iff.2 (cum_region hU),
      additiveIn_region_of_bddAbove (S := S ∩ Set.Iio c) (fun k hk ↦ hS k hk.1) hb]
    ext x
    simp only [Set.mem_union, mem_region, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    grind
  cases v
  · rw [restrictAdditive, key]; ext x; simp; tauto
  · rw [restrictAdditive, key]; ext x; simp

-- §3.3
theorem restrictAdditive_true_restrictAdditive_false [Infinite α] (hS : ∀ k ∈ S, B.card ≤ k)
    {c : ℕ} (hU : IsUpperSet (S ∩ Set.Ici c)) (c' : ℕ) :
    restrictAdditive {x | c' ≤ x.card} true
      (restrictAdditive {x | c ≤ x.card} false (region B S)) = ∅ := by
  rw [restrictAdditive_region hS hU]
  have h (I : Set ℕ) : additiveIn (region B ({k ∈ S | (k = B.card ∨ c ≤ k) ↔ false = true} ∩ I)) =
      ∅ := by
    have hT : ∀ k ∈ {k ∈ S | (k = B.card ∨ c ≤ k) ↔ false = true} ∩ I,
        k ∈ S ∧ k ≠ B.card ∧ k < c := by
      rintro k ⟨⟨hk, h⟩, -⟩
      exact ⟨hk, by grind⟩
    rw [additiveIn_region_of_bddAbove (fun k hk ↦ hS k (hT k hk).1)
      ⟨c, fun k hk ↦ (hT k hk).2.2.le⟩]
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ (hT _ hx.2.1).2.1 hx.2.2
  rw [restrictAdditive, Set.union_empty_iff]
  exact ⟨(congrArg additiveIn (by ext x; simp [and_assoc])).trans (h (Set.Iio c')),
    (congrArg additiveIn (by ext x; simp [and_assoc])).trans (h (Set.Ici c'))⟩

end Additive

/-! ### Convexity (§4.5) -/

section Convexity

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem superset_eq_region (B : Finset α) : {t | B ⊆ t} = region B (Set.Ici B.card) := by
  ext t; simpa using Finset.card_le_card

theorem restrictAdditive_superset [Infinite α] (B : Finset α) (c : ℕ) :
    restrictAdditive {x | c ≤ x.card} true {t | B ⊆ t} = {t | B ⊆ t ∧ (t = B ∨ c ≤ t.card)} := by
  rw [superset_eq_region, restrictAdditive_region (fun _ h ↦ h)
    ((IsUpperSet.Ici _).inter (IsUpperSet.Ici c))]
  ext t
  simp only [mem_region, Set.mem_ofPred_eq, Set.mem_Ici, iff_true]
  exact ⟨fun ⟨h, _, hk⟩ ↦ ⟨h, hk.imp_left fun e ↦ (Finset.eq_of_subset_of_card_le h e.le).symm⟩,
    fun ⟨h, hk⟩ ↦ ⟨h, Finset.card_le_card h, hk.imp_left fun e ↦ by rw [e]⟩⟩

-- (33)
theorem ordConnected_restrictAdditive_nonempty [Infinite α] {c : ℕ} (hc : 1 ≤ c) :
    (restrictAdditive {x | c ≤ x.card} true {t : Finset α | t.Nonempty}).OrdConnected := by
  have h : restrictAdditive {x | c ≤ x.card} true {t : Finset α | t.Nonempty} =
      {t | c ≤ t.card} := by
    rw [nonempty_eq_region, restrictAdditive_region (fun _ _ ↦ Nat.zero_le _)
      ((IsUpperSet.Ici _).inter (IsUpperSet.Ici c))]
    ext t
    simp only [mem_region, Finset.empty_subset, Finset.card_empty, Set.mem_ofPred_eq, Set.mem_Ici]
    grind
  rw [h]
  exact IsUpperSet.ordConnected fun _ _ hst h ↦ h.trans (Finset.card_le_card hst)

/-- `[±additive]` cuts the lattice over a base nonconvexly (p. 212), so by (32), after
[gardenfors-2004], it is never a language's sole number feature. -/
theorem not_ordConnected_restrictAdditive_superset [Infinite α] {B : Finset α} {c : ℕ}
    (hc : B.card + 2 ≤ c) :
    ¬ (restrictAdditive {x | c ≤ x.card} true {t | B ⊆ t}).OrdConnected := by
  intro h
  rw [restrictAdditive_superset] at h
  obtain ⟨o, ho⟩ := Infinite.exists_notMem_finset B
  have hco := Finset.card_insert_of_notMem ho
  obtain ⟨u, hu, huc⟩ := Infinite.exists_superset_card_eq (insert o B) c (by omega)
  have hmid := h.out (x := B) (y := u) ⟨subset_rfl, .inl rfl⟩
    ⟨(Finset.subset_insert o B).trans hu, .inr huc.ge⟩ ⟨Finset.subset_insert o B, hu⟩
  rcases hmid.2 with e | e
  · exact ho (e ▸ Finset.mem_insert_self o B)
  · omega

/-- `[−atomic]` leaves a base of two atoms in its region, so on the lattice over the speaker and the
addressee `[±additive]` cuts that region nonconvexly too. -/
theorem not_ordConnected_restrictAdditive_restrictAtomic [Infinite α] {B : Finset α}
    (hB : B.card = 2) {c : ℕ} (hc : 4 ≤ c) :
    ¬ (restrictAdditive {x | c ≤ x.card} true
      (restrictAtomic false {t | B ⊆ t})).OrdConnected := by
  have h : restrictAtomic false {t | B ⊆ t} = {t | B ⊆ t} := by
    ext t
    simp only [Number.mem_restrictAtomic_false, isAtom_finset_iff_card_eq_one, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    exact fun ht h1 ↦ by have := Finset.card_le_card ht; omega
  rw [h]
  exact not_ordConnected_restrictAdditive_superset (by omega)

end Convexity

/-! ### Parameters (§§4.1–4.3) -/

namespace Setting

/-- A setting is legitimate unless `[±additive]` is its sole feature, which the convexity
condition (32) rules out (§4.5, `not_ordConnected_restrictAdditive_superset`). -/
def Legitimate (σ : Setting) : Prop :=
  σ.additive ≠ .inactive → σ.atomic ≠ .inactive ∨ σ.minimal ≠ .inactive

instance (σ : Setting) : Decidable (Legitimate σ) := by unfold Legitimate; infer_instance

end Setting

/-- A conventionalized cut (14) is low, bounding paucals, or high, bounding greater plurals. -/
inductive Height where
  | low
  | high
  deriving DecidableEq, Fintype, Repr

/-- The sociosemantic convention (14) places no cut without `[±additive]`, one cut with it, and
under recursion a low cut and a second cut above it (§3.3). Two high cuts, Banyun's greater and
greatest plurals, are left out. -/
inductive Convention where
  | none
  | one (h : Height)
  | two (h : Height)
  deriving DecidableEq, Fintype, Repr

/-- A convention fits an activation of `[±additive]` when it has as many cuts. -/
def Convention.Fits : Convention → Activation → Prop
  | .none, .inactive | .one _, .active | .two _, .recursive => True
  | _, _ => False

instance : ∀ c a, Decidable (Convention.Fits c a)
  | .none, .inactive | .one _, .active | .two _, .recursive => isTrue trivial
  | .none, .active | .none, .recursive | .one _, .inactive | .one _, .recursive
  | .two _, .inactive | .two _, .active => isFalse id

/-- A bundle is labelled with the descriptive name of its number (p. 201), after Table 3. -/
def Bundle.label (c : Convention) (b : Bundle) : Number :=
  if (.atomic, true) ∈ b then .singular
  else if b.CarriesBoth .minimal then (if (.atomic, false) ∈ b then .trial else .unitAugmented)
  else if (.minimal, true) ∈ b then (if (.atomic, false) ∈ b then .dual else .minimal)
  else if b.CarriesBoth .additive then (if c = .two .low then .greaterPaucal else .plural)
  else if (.additive, false) ∈ b then (if c = .one .high then .plural else .paucal)
  else if (.additive, true) ∈ b then
    (if c = .one .high ∨ c = .two .high then .greaterPlural else .plural)
  else if (.minimal, false) ∈ b ∧ (.atomic, false) ∉ b then .augmented
  else if b = ∅ then .general else .plural

/-- A bundle is labelled singular exactly when it carries `[+atomic]`. -/
theorem Bundle.label_eq_singular_iff {c : Convention} {b : Bundle} :
    Bundle.label c b = .singular ↔ (.atomic, true) ∈ b := by
  unfold Bundle.label
  split_ifs <;> simp_all

/-! ### The strata of a bundle (§§2.2, 4.3) -/

/-- A region of strata is empty, the stratum `n`, or every positive stratum from `n` up. -/
inductive Strata where
  | empty
  | point (n : ℕ)
  | ray (n : ℕ)
  deriving DecidableEq, Repr

namespace Strata

/-- `s.toSet` is the set of the strata of `s`. -/
def toSet : Strata → Set ℕ
  | empty => ∅
  | point n => {n}
  | ray n => Set.Ici (max n 1)

instance : ∀ (s : Strata) (k : ℕ), Decidable (k ∈ s.toSet)
  | empty, _ => inferInstanceAs (Decidable False)
  | point n, k => inferInstanceAs (Decidable (k = n))
  | ray n, k => inferInstanceAs (Decidable (max n 1 ≤ k))

/-- The strata a value of `[±atomic]` or `[±minimal]` selects: `[+atomic]` keeps the stratum one and
`[−atomic]` drops it, `[+minimal]` keeps the least stratum and `[−minimal]` drops it. What
`[±additive]` selects need not be a region of this kind (`Bundle.grades`). -/
def restrict : Feature → Bool → Strata → Strata
  | .atomic, _, empty => empty
  | .atomic, true, point n => if n = 1 then point 1 else empty
  | .atomic, true, ray n => if n ≤ 1 then point 1 else empty
  | .atomic, false, point n => if n = 1 then empty else point n
  | .atomic, false, ray n => ray (max n 2)
  | .minimal, true, empty => empty
  | .minimal, true, point n => point n
  | .minimal, true, ray n => point (max n 1)
  | .minimal, false, empty => empty
  | .minimal, false, point _ => empty
  | .minimal, false, ray n => ray (max n 1 + 1)
  | .additive, _, s => s

/-- Membership in a region of strata is constant from its bound on. -/
def bound : Strata → ℕ
  | empty => 0
  | point n => n + 1
  | ray n => max n 1

theorem atomize_toSet (s : Strata) : atomize s.toSet = (s.restrict .minimal true).toSet := by
  cases s with
  | empty => exact (atomize_subset _).antisymm (Set.empty_subset _)
  | point n => exact Set.ext fun _ ↦ (Set.subsingleton_singleton.isAntichain _).minimal_mem_iff
  | ray n => exact atomize_Ici _

theorem restrict_toSet (U : Set ℕ) {f : Feature} (hf : f ≠ .additive) (v : Bool) (s : Strata) :
    f.restrict U v s.toSet = (s.restrict f v).toSet := by
  match f, v with
  | .atomic, true =>
    ext k
    cases s with
    | empty => simp [toSet, restrict]
    | point n =>
      by_cases h : n = 1 <;> simp [toSet, restrict, Nat.isAtom_iff_eq_one, h]
      omega
    | ray n =>
      by_cases h : n ≤ 1 <;> simp [toSet, restrict, Nat.isAtom_iff_eq_one, h]
      all_goals omega
  | .atomic, false =>
    ext k
    cases s with
    | empty => simp [toSet, restrict]
    | point n =>
      by_cases h : n = 1 <;> simp [toSet, restrict, Nat.isAtom_iff_eq_one, h]
      omega
    | ray n => simp [toSet, restrict, Nat.isAtom_iff_eq_one]; omega
  | .minimal, true => exact atomize_toSet s
  | .minimal, false =>
    ext k
    rw [Feature.restrict_minimal, Number.mem_restrictMinimal_false, atomize_toSet]
    cases s <;> simp [toSet, restrict]
    omega
  | .additive, _ => exact absurd rfl hf

theorem mem_iff_of_bound_le {s : Strata} (hs : s.bound ≤ 4) {k : ℕ} (hk : 4 ≤ k) :
    k ∈ s.toSet ↔ 4 ∈ s.toSet := by
  cases s <;> simp only [bound] at hs <;>
    simp only [toSet, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_Ici] <;> omega

end Strata

/-- `Strata.compose l s` applies the valued features of `l` to `s`, the last first. -/
def Strata.compose (l : List (Feature × Bool)) (s : Strata) : Strata :=
  l.foldr (fun v ↦ Strata.restrict v.1 v.2) s

theorem Strata.compose_toSet (cut : ℕ → Set ℕ) {l : List (Feature × Bool)}
    (hl : ∀ v ∈ l, v.1 ≠ .additive) (s : Strata) :
    Feature.compose cut l s.toSet = (Strata.compose l s).toSet := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [Feature.compose_cons, ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw),
      Strata.restrict_toSet _ (hl v List.mem_cons_self)]
    rfl

/-- The order (28) of the features of the exact numbers, listed from the last to apply. -/
def exactOrder : List (Feature × Bool) :=
  [(.minimal, true), (.minimal, false), (.atomic, true), (.atomic, false)]

theorem compositionOrder_eq :
    Number.compositionOrder = [(.additive, false), (.additive, true)] ++ exactOrder := rfl

theorem ne_additive_of_mem_filter {l : List (Feature × Bool)} (hl : l.Perm exactOrder)
    (q : Feature × Bool → Bool) : ∀ v ∈ l.filter q, v.1 ≠ .additive := fun v hv ↦
  (by decide : ∀ v ∈ exactOrder, v.1 ≠ .additive) v (hl.subset (List.mem_of_mem_filter hv))

/-- The strata a bundle's `[±atomic]` and `[±minimal]` values select from `s`, in the order
(28). -/
def Bundle.strata (b : Bundle) (s : Strata) : Strata :=
  Strata.compose (exactOrder.filter (· ∈ b)) s

theorem compose_exactOrder_region {α : Type*} [DecidableEq α] {B : Finset α} (b : Bundle)
    {s : Strata} (hs : ∀ k ∈ s.toSet, B.card ≤ k) (cut : ℕ → Set (Finset α)) :
    Feature.compose cut (exactOrder.filter (· ∈ b)) (region B s.toSet) =
      region B (Bundle.strata b s).toSet := by
  have hl := ne_additive_of_mem_filter (.refl exactOrder) (· ∈ b)
  rw [compose_region hl hs cut fun _ ↦ ∅, Strata.compose_toSet _ hl]
  rfl

theorem strata_toSet_subset (b : Bundle) (s : Strata) : (Bundle.strata b s).toSet ⊆ s.toSet := by
  rw [Bundle.strata, ← Strata.compose_toSet (fun _ ↦ ∅)
    (ne_additive_of_mem_filter (.refl exactOrder) (· ∈ b))]
  exact Feature.compose_subset _ _

theorem bound_strata_le : ∀ b : Bundle, ∀ p ≤ 2, (Bundle.strata b (.ray p)).bound ≤ 4 := by decide

-- §4.2
theorem le_three_of_strata_eq_point (b : Bundle) {p : ℕ} (hp : p ≤ 2) {n : ℕ}
    (h : Bundle.strata b (.ray p) = .point n) : n ≤ 3 := by
  have := bound_strata_le b p hp
  rw [h, Strata.bound] at this
  omega

/-! ### Other orders of composition (§4.3) -/

section Reordering

/-- The inhabited strata that the bundles of a setting select from `s` when their values compose in
the order `l`. -/
def Setting.strata (l : List (Feature × Bool)) (σ : Setting) (s : Strata) : Finset Strata :=
  (σ.bundles.map fun b ↦ Strata.compose (l.filter (· ∈ b)) s).toFinset.erase .empty

/-- The inhabited regions that the bundles of a setting select from `P` when their values compose
in the order `l`. -/
def Setting.regions {D : Type*} [SemilatticeSup D] [OrderBot D] (σ : Setting)
    (cut : ℕ → Set D) (l : List (Feature × Bool)) (P : Set D) : Set (Set D) :=
  {R | R.Nonempty ∧ ∃ b ∈ σ.bundles, Feature.compose cut (l.filter (· ∈ b)) P = R}

theorem Strata.toSet_nonempty_iff {s : Strata} : s.toSet.Nonempty ↔ s ≠ .empty := by
  cases s <;> simp [Strata.toSet, Set.nonempty_Ici]

theorem Setting.regions_region {α : Type*} [DecidableEq α] [Infinite α] {B : Finset α}
    {l : List (Feature × Bool)} (hl : l.Perm exactOrder) (cut : ℕ → Set (Finset α)) (σ : Setting)
    {s : Strata} (hs : ∀ k ∈ s.toSet, B.card ≤ k) :
    Setting.regions σ cut l (region B s.toSet) =
      (fun t : Strata ↦ region B t.toSet) '' Setting.strata l σ s := by
  have hl' (b : Bundle) := ne_additive_of_mem_filter hl (· ∈ b)
  have hne (b : Bundle) : (region B (Strata.compose (l.filter (· ∈ b)) s).toSet).Nonempty ↔
      Strata.compose (l.filter (· ∈ b)) s ≠ .empty := by
    rw [← Strata.toSet_nonempty_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx.2⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    obtain ⟨x, hBx, rfl⟩ := Infinite.exists_superset_card_eq B k
      (hs k (Feature.compose_subset (cut := fun _ ↦ ∅) _ _
        (Strata.compose_toSet _ (hl' b) s ▸ hk)))
    exact ⟨x, hBx, hk⟩
  have hc (b : Bundle) : Feature.compose cut (l.filter (· ∈ b)) (region B s.toSet) =
      region B (Strata.compose (l.filter (· ∈ b)) s).toSet := by
    rw [compose_region (hl' b) hs cut fun _ ↦ ∅, Strata.compose_toSet _ (hl' b)]
  ext R
  simp only [Setting.regions, hc, Set.mem_ofPred_eq, Setting.strata, Finset.coe_erase,
    List.coe_toFinset, Set.mem_image, Set.mem_sdiff, List.mem_map, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, b, hb, rfl⟩
    exact ⟨_, ⟨⟨b, hb, rfl⟩, (hne _).1 hR⟩, rfl⟩
  · rintro ⟨_, ⟨⟨b, hb, rfl⟩, ht⟩, rfl⟩
    exact ⟨(hne _).2 ht, b, hb, rfl⟩

/-- In a given order of composition, every setting of `[±atomic]` and `[±minimal]` yields the strata
of a setting at most as rich in the order (28), for every person, exactly when `[−atomic]` does not
stand between the two values of `[±minimal]`. The uniform orders of n. 17 are among these. -/
theorem forall_exists_strata_eq_iff : ∀ l ∈ exactOrder.permutations',
    (∀ a m, ∃ a' ≤ a, ∃ m' ≤ m, ∀ p ≤ 2, Setting.strata l ⟨a, m, .inactive⟩ (.ray p) =
        Setting.strata exactOrder ⟨a', m', .inactive⟩ (.ray p)) ↔
      ∀ v, ¬ [(.minimal, v), (.atomic, false), (.minimal, !v)].Sublist l := by
  decide +kernel

/-- No unattested system arises from another order of composition (§4.3): if `[−atomic]` does not
stand between the two values of `[±minimal]`, a setting yields on every person lattice the regions
that a setting at most as rich yields in the order (28). -/
theorem exists_regions_eq {l : List (Feature × Bool)} (hl : l.Perm exactOrder)
    (h : ∀ v, ¬ [(.minimal, v), (.atomic, false), (.minimal, !v)].Sublist l) (a m : Activation) :
    ∃ a' ≤ a, ∃ m' ≤ m, ∀ {α : Type*} [DecidableEq α] [Infinite α] {B : Finset α}
      (cut : ℕ → Set (Finset α)), B.card ≤ 2 →
      Setting.regions (Setting.mk a m .inactive) cut l (region B (Strata.ray B.card).toSet) =
        Setting.regions (Setting.mk a' m' .inactive) cut exactOrder
          (region B (Strata.ray B.card).toSet) := by
  obtain ⟨a', ha, m', hm, he⟩ :=
    (forall_exists_strata_eq_iff l (List.mem_permutations'.2 hl)).2 h a m
  refine ⟨a', ha, m', hm, fun {α} _ _ B cut hB ↦ ?_⟩
  have hs : ∀ k ∈ (Strata.ray B.card).toSet, B.card ≤ k := fun k hk ↦ le_of_max_le_left hk
  rw [Setting.regions_region hl _ _ hs, Setting.regions_region (.refl _) _ _ hs, he _ hB]

end Reordering

/-! ### Cells and number systems (§5.1) -/

/-- `Bundle.Cut p lo hi b k` holds when the stratum `k` of the lattice over a base of `p` atoms
survives the `[±additive]` values of `b`. The value that applies first cuts at `lo` and a second at
`hi`; `[+additive]` keeps the base and what lies above its cut, and `[−additive]` the rest. -/
def Bundle.Cut (p lo hi : ℕ) (b : Bundle) (k : ℕ) : Prop :=
  ((.additive, true) ∈ b → k = p ∨ lo ≤ k) ∧
    ((.additive, false) ∈ b → k ≠ p ∧ k < if (.additive, true) ∈ b then hi else lo)

instance (p lo hi : ℕ) (b : Bundle) : DecidablePred (Bundle.Cut p lo hi b) := fun _ ↦ by
  unfold Bundle.Cut; infer_instance

/-- The strata that make up the region of a bundle on the lattice over a base of `p` atoms
(`region_region`). -/
def Bundle.grades (p lo hi : ℕ) (b : Bundle) : Set ℕ :=
  {k | k ∈ (Bundle.strata b (.ray p)).toSet ∧ Bundle.Cut p lo hi b k}

/-- The strata that make up the cell of a bundle on the lattice over a base of `p` atoms
(`cell_region`). -/
def Setting.grades (σ : Setting) (p lo hi : ℕ) (b : Bundle) : Set ℕ :=
  {k | k ∈ Bundle.grades p lo hi b ∧ ∀ b' ∈ σ.bundles, b ⊂ b' → k ∉ Bundle.grades p lo hi b'}

instance (p lo hi : ℕ) (b : Bundle) : DecidablePred (· ∈ Bundle.grades p lo hi b) := fun k ↦
  inferInstanceAs (Decidable (k ∈ (Bundle.strata b (.ray p)).toSet ∧ Bundle.Cut p lo hi b k))

instance (σ : Setting) (p lo hi : ℕ) (b : Bundle) :
    DecidablePred (· ∈ Setting.grades σ p lo hi b) :=
  fun k ↦ inferInstanceAs (Decidable (k ∈ Bundle.grades p lo hi b ∧
    ∀ b' ∈ σ.bundles, b ⊂ b' → k ∉ Bundle.grades p lo hi b'))

/-- `collapse lo hi` keeps the strata up to four and sends those below `lo`, those from `lo` below
`hi`, and those from `hi` up to four, five, and six. -/
def collapse (lo hi k : ℕ) : ℕ :=
  if k ≤ 4 then k else if k < lo then 4 else if k < hi then 5 else 6

theorem cut_collapse {p lo hi : ℕ} (h : 4 < lo) (hp : p ≤ 2) (b : Bundle) (k : ℕ) :
    Bundle.Cut p lo hi b k ↔ Bundle.Cut p 5 6 b (collapse lo hi k) := by
  unfold Bundle.Cut collapse
  by_cases ha : (.additive, true) ∈ b <;> by_cases hb : (.additive, false) ∈ b <;>
    simp only [ha, hb, ite_true, ite_false, forall_const, false_implies, and_true, true_and] <;>
    split_ifs <;> omega

theorem mem_strata_collapse {lo hi p : ℕ} (hp : p ≤ 2) (b : Bundle) (k : ℕ) :
    k ∈ (Bundle.strata b (.ray p)).toSet ↔ collapse lo hi k ∈ (Bundle.strata b (.ray p)).toSet := by
  have h4 := fun j (hj : 4 ≤ j) ↦ Strata.mem_iff_of_bound_le (bound_strata_le b p hp) hj
  unfold collapse
  split_ifs
  · rfl
  · exact h4 k (by omega)
  · rw [h4 k (by omega), h4 5 (by omega)]
  · rw [h4 k (by omega), h4 6 (by omega)]

theorem collapse_le (lo hi k : ℕ) : collapse lo hi k ≤ 6 := by
  unfold collapse; split_ifs <;> omega

theorem exists_collapse_eq {lo hi : ℕ} (h₁ : 4 < lo) (h₂ : lo < hi) {j : ℕ} (hj : j ≤ 6) :
    ∃ k, collapse lo hi k = j := by
  by_cases h4 : j ≤ 4
  · exact ⟨j, by simp [collapse, h4]⟩
  · by_cases h5 : j = 5
    · exact ⟨lo, by unfold collapse; split_ifs <;> omega⟩
    · exact ⟨hi, by unfold collapse; split_ifs <;> omega⟩

theorem grades_collapse {lo hi p : ℕ} (h : 4 < lo) (hp : p ≤ 2) (b : Bundle) (k : ℕ) :
    k ∈ Bundle.grades p lo hi b ↔ collapse lo hi k ∈ Bundle.grades p 5 6 b :=
  and_congr (mem_strata_collapse hp b k) (cut_collapse h hp b k)

theorem Setting.grades_collapse {lo hi p : ℕ} (h : 4 < lo) (hp : p ≤ 2) (σ : Setting) (b : Bundle)
    (k : ℕ) : k ∈ Setting.grades σ p lo hi b ↔ collapse lo hi k ∈ Setting.grades σ p 5 6 b := by
  simp only [Setting.grades, Set.mem_ofPred_eq, Harbour2014.grades_collapse h hp _ k]

theorem grades_nonempty_iff {lo hi p : ℕ} (h₁ : 4 < lo) (h₂ : lo < hi) (hp : p ≤ 2) (σ : Setting)
    (b : Bundle) :
    (Setting.grades σ p lo hi b).Nonempty ↔ ∃ k, k ≤ 6 ∧ k ∈ Setting.grades σ p 5 6 b := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨_, collapse_le lo hi k, (Setting.grades_collapse h₁ hp σ b k).mp hk⟩,
    fun ⟨j, hj, hc⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := exists_collapse_eq h₁ h₂ hj
  exact ⟨k, (Setting.grades_collapse h₁ hp σ b k).mpr hc⟩

namespace Setting

/-- The number system of a setting on the person lattice over a base of `p` atoms consists of its
bundles with nonempty cells, computed with the cuts at five and six (`filter_cell_eq_system`). -/
def system (σ : Setting) (p : ℕ) : List Bundle :=
  σ.bundles.filter fun b ↦
    decide (∃ k : ℕ, k ≤ 6 ∧ k ∈ Setting.grades σ p 5 6 b)

theorem mem_system {σ : Setting} {p : ℕ} {b : Bundle} :
    b ∈ Setting.system σ p ↔ b ∈ σ.bundles ∧ ∃ k, k ≤ 6 ∧ k ∈ Setting.grades σ p 5 6 b := by
  simp [system]

/-- The values of a setting's system are its bundles' labels. -/
def values (σ : Setting) (c : Convention) (p : ℕ) : List Number :=
  (Setting.system σ p).map (Bundle.label c)

/-- A setting's third-person system, general number lying outside it. -/
def toSystem (σ : Setting) (c : Convention) : Finset Number :=
  ((Setting.values σ c 0).filter (· ≠ .general)).toFinset

end Setting

section Lattice

variable {α : Type*} [DecidableEq α]

private theorem isUpperSet_strata {b : Bundle} {p c : ℕ} (hp : p ≤ 2) (hc : 4 ≤ c) :
    IsUpperSet ((Bundle.strata b (.ray p)).toSet ∩ Set.Ici c) := fun j k hjk ⟨hj, hcj⟩ ↦ by
  have h {i : ℕ} (hi : c ≤ i) := Strata.mem_iff_of_bound_le (bound_strata_le b p hp) (hc.trans hi)
  exact ⟨(h (hcj.trans hjk)).2 ((h hcj).1 hj), hcj.trans hjk⟩

/-- On the person lattice over a base of at most two atoms, given infinitely many atoms and with the
cuts above four atoms, the region of a bundle consists of the strata `Bundle.grades` computes. -/
theorem region_region [Infinite α] {B : Finset α} (hB : B.card ≤ 2) {lo hi : ℕ} (h₁ : 4 < lo)
    (h₂ : lo < hi) (b : Bundle) :
    b.region (cuts lo hi) (region B (Strata.ray B.card).toSet) =
      region B (Bundle.grades B.card lo hi b) := by
  have hs : ∀ k ∈ (Strata.ray B.card).toSet, B.card ≤ k := fun k hk ↦ le_of_max_le_left hk
  have hS : ∀ k ∈ (Bundle.strata b (.ray B.card)).toSet, B.card ≤ k := fun k hk ↦
    hs k (strata_toSet_subset b _ hk)
  have h0 : (exactOrder.filter (· ∈ b)).countP (·.1 = .additive) = 0 := by
    simpa [List.countP_eq_zero] using ne_additive_of_mem_filter (.refl exactOrder) (· ∈ b)
  have hlo := isUpperSet_strata (b := b) hB (c := lo) (by omega)
  have hhi := isUpperSet_strata (b := b) hB (c := hi) (by omega)
  have hc0 : (cuts lo hi 0 : Set (Finset α)) = {x | lo ≤ x.card} := rfl
  have hc1 : (cuts lo hi 1 : Set (Finset α)) = {x | hi ≤ x.card} := rfl
  rw [Bundle.region, compositionOrder_eq, List.filter_append]
  by_cases ha : (.additive, true) ∈ b <;> by_cases hb : (.additive, false) ∈ b <;>
    simp only [List.filter_cons, ha, hb, decide_true, decide_false, ite_true, Bool.false_eq_true,
      ite_false, List.filter_nil, List.cons_append, List.nil_append, Feature.compose_cons,
      List.countP_cons, h0, Feature.restrict_additive, compose_exactOrder_region b hs, hc0, hc1,
      zero_add]
  · let T := {k ∈ (Bundle.strata b (.ray B.card)).toSet | (k = B.card ∨ lo ≤ k) ↔ true = true}
    have hT : ∀ k ∈ T, B.card ≤ k := fun k hk ↦ hS k hk.1
    have hU : IsUpperSet (T ∩ Set.Ici hi) := by
      convert hhi using 1; ext k; simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici]
      grind
    rw [restrictAdditive_region hS hlo, restrictAdditive_region hT hU]
    congr 1; ext k
    simp only [Bundle.grades, Bundle.Cut, ha, hb, Set.mem_ofPred_eq]
    grind
  · rw [restrictAdditive_region hS hlo]
    congr 1; ext k
    simp only [Bundle.grades, Bundle.Cut, ha, hb, Set.mem_ofPred_eq]
    grind
  · rw [restrictAdditive_region hS hlo]
    congr 1; ext k
    simp only [Bundle.grades, Bundle.Cut, ha, hb, Set.mem_ofPred_eq]
    grind
  · congr 1; ext k
    simp only [Bundle.grades, Bundle.Cut, ha, hb, Set.mem_ofPred_eq]
    grind

/-- Within the first six strata, with the cuts at five and six, `b'` denotes no more than `b`. -/
private def Below (p : ℕ) (b' b : Bundle) : Prop :=
  ∀ j ≤ 6, j ∈ Bundle.grades p 5 6 b' → j ∈ Bundle.grades p 5 6 b

private instance (p : ℕ) (b' b : Bundle) : Decidable (Below p b' b) := by
  unfold Below; infer_instance

/-- Within the first six strata, with the cuts at five and six, `b` and `b'` share one. -/
private def Overlap (p : ℕ) (b b' : Bundle) : Prop :=
  ∃ k ≤ 6, k ∈ Bundle.grades p 5 6 b ∧ k ∈ Bundle.grades p 5 6 b'

private instance (p : ℕ) (b b' : Bundle) : Decidable (Overlap p b b') := by
  unfold Overlap; infer_instance

private theorem ssubset_iff_below : ∀ σ : Setting, ∀ p ∈ [0, 1, 2], ∀ b ∈ σ.bundles,
    ∀ b' ∈ σ.bundles, Overlap p b b' → (b ⊂ b' ↔ Below p b' b ∧ ¬ Below p b b') := by
  decide +kernel

private theorem region_subset_iff [Infinite α] {B : Finset α} (hB : B.card ≤ 2) {lo hi : ℕ}
    (h₁ : 4 < lo) (h₂ : lo < hi) (b b' : Bundle) :
    b'.region (cuts lo hi) (region B (Strata.ray B.card).toSet) ⊆
      b.region (cuts lo hi) (region B (Strata.ray B.card).toSet) ↔ Below B.card b' b := by
  rw [region_region hB h₁ h₂, region_region hB h₁ h₂]
  refine ⟨fun h j hj hd ↦ ?_, fun h x hx ↦ ⟨hx.1, (grades_collapse h₁ hB b _).2
    (h _ (collapse_le _ _ _) ((grades_collapse h₁ hB b' _).1 hx.2))⟩⟩
  obtain ⟨k, rfl⟩ := exists_collapse_eq h₁ h₂ hj
  have hk := (grades_collapse h₁ hB b' k).2 hd
  obtain ⟨x, hBx, rfl⟩ := Infinite.exists_superset_card_eq B k
    (le_of_max_le_left (strata_toSet_subset b' _ hk.1))
  exact (grades_collapse h₁ hB b _).1 (h (show x ∈ region B _ from ⟨hBx, hk⟩)).2

/-- On the person lattice over a base of at most two atoms, the bundles with smaller regions that
are true of a referent are the more specific ones, so the cell of a bundle consists of the strata
`Setting.grades` computes. -/
theorem cell_region [Infinite α] {B : Finset α} (hB : B.card ≤ 2) {lo hi : ℕ} (h₁ : 4 < lo)
    (h₂ : lo < hi) (σ : Setting) {b : Bundle} (hb : b ∈ σ.bundles) :
    σ.cell (cuts lo hi) (region B (Strata.ray B.card).toSet) ⟨b, hb⟩ =
      region B (Setting.grades σ B.card lo hi b) := by
  ext x
  have hr (c : Bundle) := Set.ext_iff.1 (region_region hB h₁ h₂ c) x
  have at56 {c : Bundle} (hc : x ∈ c.region (cuts lo hi) (region B (Strata.ray B.card).toSet)) :=
    (grades_collapse h₁ hB c _).1 ((hr c).1 hc).2
  have key {b' : Bundle} (hb' : b' ∈ σ.bundles)
      (hx : x ∈ b.region (cuts lo hi) (region B (Strata.ray B.card).toSet))
      (hx' : x ∈ b'.region (cuts lo hi) (region B (Strata.ray B.card).toSet)) :=
    (ssubset_iff_below σ _ (by interval_cases B.card <;> simp) b hb b' hb'
      ⟨_, collapse_le lo hi _, at56 hx, at56 hx'⟩).trans
      (and_congr (region_subset_iff hB h₁ h₂ b b')
        (not_congr (region_subset_iff hB h₁ h₂ b' b))).symm
  rw [Setting.mem_cell_iff]
  constructor
  · rintro ⟨hx, h⟩
    have hx₀ := (hr b).1 hx
    refine ⟨hx₀.1, hx₀.2, fun b' hb' hs hg ↦ ?_⟩
    have hx' := (hr b').2 ⟨hx₀.1, hg⟩
    exact h b' hb' ((key hb' hx hx').1 hs) hx'
  · rintro ⟨hBx, hg, h⟩
    have hx := (hr b).2 ⟨hBx, hg⟩
    exact ⟨hx, fun b' hb' hs hx' ↦ h b' hb' ((key hb' hx hx').2 hs) ((hr b').1 hx').2⟩

open Classical in
/-- On the person lattice over any base of at most two atoms, given infinitely many atoms, and
for every placement of the cuts above four atoms, the bundles of a setting with nonempty cells
form its system. -/
theorem filter_cell_eq_system [Infinite α] {B : Finset α} (hB : B.card ≤ 2) {lo hi : ℕ}
    (h₁ : 4 < lo) (h₂ : lo < hi) (σ : Setting) :
    (σ.bundles.attach.filter fun b ↦
      (σ.cell (cuts lo hi) (region B (Strata.ray B.card).toSet) b).Nonempty).map Subtype.val =
        Setting.system σ B.card := by
  conv_rhs => rw [Setting.system, ← List.attach_map_subtype_val σ.bundles, List.filter_map]
  refine congrArg _ (List.filter_congr fun ⟨b, hb⟩ _ ↦ decide_eq_decide.mpr ?_)
  rw [← grades_nonempty_iff h₁ h₂ hB, cell_region hB h₁ h₂ σ hb]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.card, hx.2⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨x, hBx, rfl⟩ := Infinite.exists_superset_card_eq B k
    (le_of_max_le_left (strata_toSet_subset b _ hk.1.1))
  exact ⟨x, hBx, hk⟩

end Lattice

/-! ### The typology (§5.1)

By `filter_cell_eq_system`, the following hold of every person lattice and every placement of
the cuts above four atoms. -/

theorem exists_mem_grades {lo hi p : ℕ} (h : 4 < lo) (hp : p ≤ 2) (σ : Setting) {k : ℕ}
    (hk : max p 1 ≤ k) : ∃ b ∈ σ.bundles, k ∈ Setting.grades σ p lo hi b := by
  have ref : ∀ σ : Setting, ∀ p ≤ 2, ∀ j ≤ 6, max p 1 ≤ j →
      ∃ b ∈ σ.bundles, j ∈ Setting.grades σ p 5 6 b := by
    decide +kernel
  obtain ⟨b, hb, hc⟩ := ref σ p hp (collapse lo hi k) (collapse_le _ _ _)
    (by unfold collapse; split_ifs <;> omega)
  exact ⟨b, hb, (Setting.grades_collapse h hp σ b k).mpr hc⟩

theorem disjoint_grades {lo hi p : ℕ} (h : 4 < lo) (hp : p ≤ 2) (σ : Setting) {b b' : Bundle}
    (hb : b ∈ σ.bundles) (hb' : b' ∈ σ.bundles) (hne : b ≠ b') :
    Disjoint (Setting.grades σ p lo hi b) (Setting.grades σ p lo hi b') := by
  have ref : ∀ σ : Setting, ∀ p ∈ [0, 1, 2], ∀ b ∈ Setting.system σ p,
      ∀ b' ∈ Setting.system σ p, b ≠ b' →
      ∀ j ≤ 6, j ∈ Setting.grades σ p 5 6 b → j ∉ Setting.grades σ p 5 6 b' := by
    decide +kernel
  refine Set.disjoint_left.2 fun k h₁ h₂ ↦ ?_
  rw [Setting.grades_collapse h hp σ] at h₁ h₂
  have hj := collapse_le lo hi k
  exact ref σ p (by interval_cases p <;> simp) b (Setting.mem_system.mpr ⟨hb, _, hj, h₁⟩) b'
    (Setting.mem_system.mpr ⟨hb', _, hj, h₂⟩) hne _ hj h₁ h₂

theorem nodup_values : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive →
    (Setting.values σ c 0).Nodup := by
  decide +kernel

-- §4.1
theorem values_atomic_recursive : ∀ m d : Activation, ∀ c : Convention,
    Setting.values (Setting.mk .recursive m d) c 0 =
      Setting.values (Setting.mk .active m d) c 0 := by
  decide +kernel

-- p. 203
theorem system_atomic_minimal :
    Setting.system ⟨.active, .inactive, .inactive⟩ 0 = [{(.atomic, true)}, {(.atomic, false)}] ∧
      Setting.system ⟨.inactive, .active, .inactive⟩ 0 =
        [{(.minimal, true)}, {(.minimal, false)}] ∧
      Setting.system ⟨.active, .inactive, .inactive⟩ 2 = [{(.atomic, false)}] ∧
      Setting.system ⟨.inactive, .active, .inactive⟩ 2 =
        [{(.minimal, true)}, {(.minimal, false)}] := by
  decide +kernel

-- n. 23: the third person's atoms are many and `[−additive]`, the one atom of a first or second
-- person `[+additive]`
theorem system_singular_additive :
    (Setting.system ⟨.active, .inactive, .active⟩ 0).filter ((.atomic, true) ∈ ·) =
        [{(.atomic, true), (.additive, false)}] ∧
      (Setting.system ⟨.active, .inactive, .active⟩ 1).filter ((.atomic, true) ∈ ·) =
        [{(.atomic, true), (.additive, true)}] := by
  decide +kernel

/-- (26)'s quadral `[+minimal −minimal −minimal −atomic]` is the trial bundle. -/
example : ({(.minimal, true), (.minimal, false), (.minimal, false), (.atomic, false)} : Bundle) =
    {(.minimal, true), (.minimal, false), (.atomic, false)} := by
  decide

-- p. 205
theorem length_approximative_le_two : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive →
    ((Setting.values σ c 0).filter (· ∈ [.paucal, .greaterPaucal, .greaterPlural])).length ≤ 2 := by
  decide +kernel

theorem length_values_le_six : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive →
    (Setting.values σ c 0).length ≤ 6 := by
  decide +kernel

/-! ### The implicational universals

Not every set of values is a number system: a value may require another, as the dual requires the
singular and the paucal the plural. -/

/-- An implication says that a system with its antecedent has one of its consequents. -/
structure Implication where
  /-- The number that requires another. -/
  antecedent : Number
  /-- The numbers one of which it requires. -/
  consequents : Finset Number
  deriving DecidableEq

/-- A system satisfies an implication when, with its antecedent, it has one of its
consequents. -/
def Implication.Holds (u : Implication) (s : Finset Number) : Prop :=
  u.antecedent ∈ s → ∃ v ∈ u.consequents, v ∈ s

instance (u : Implication) (s : Finset Number) : Decidable (u.Holds s) :=
  inferInstanceAs (Decidable (u.antecedent ∈ s → ∃ v ∈ u.consequents, v ∈ s))

/-- Table 1: the implicational universals of number; the greater and the
global plural have an implication each. -/
def universals : List Implication :=
  [⟨.trial, {.dual}⟩, ⟨.dual, {.singular}⟩, ⟨.singular, {.plural}⟩,
    ⟨.plural, {.singular, .minimal}⟩, ⟨.unitAugmented, {.augmented}⟩,
    ⟨.minimal, {.augmented, .plural}⟩, ⟨.augmented, {.minimal}⟩, ⟨.greaterPaucal, {.paucal}⟩,
    ⟨.paucal, {.plural}⟩, ⟨.greaterPlural, {.plural, .augmented}⟩,
    ⟨.globalPlural, {.plural, .augmented}⟩]

/-- A system satisfies the universals when it satisfies each implication. -/
def SatisfiesUniversals (s : Finset Number) : Prop := ∀ u ∈ universals, u.Holds s

instance (s : Finset Number) : Decidable (SatisfiesUniversals s) :=
  inferInstanceAs (Decidable (∀ u ∈ universals, u.Holds s))

/-- Every legitimate setting satisfies Table 1 except `{±additive(*), ±minimal*}`, two lacunae of
Table 3 whose unit augmented has no augmented. -/
theorem satisfiesUniversals_toSystem_iff : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive →
    Setting.Legitimate σ → (SatisfiesUniversals (Setting.toSystem σ c) ↔
      ¬ (σ.atomic = .inactive ∧ σ.minimal = .recursive ∧ σ.additive ≠ .inactive)) := by
  decide +kernel

-- Table 1 [corbett-2000]
theorem satisfiesUniversals_corbett (c : Corbett2000.Choices) : SatisfiesUniversals c.toSystem := by
  obtain ⟨⟨d, p, gp⟩, g, f⟩ := c
  change SatisfiesUniversals (Corbett2000.Choices.mk ⟨d, p, gp⟩ .none 0).toSystem
  fin_cases d <;> fin_cases p <;> cases gp <;> decide


section Table3

/-- Table 3 pairs each setting and convention with the system of its example language, as
[corbett-2000] records it where it does, or of a lacuna; Banyun's row is left out. -/
def table3 : List (Setting × Convention × Finset Number) :=
  [(⟨.inactive, .inactive, .inactive⟩, .none, Corbett2000.piraha),
   (⟨.active, .inactive, .inactive⟩, .none, {.singular, .plural}),  -- Svan
   (⟨.inactive, .active, .inactive⟩, .none, {.minimal, .augmented}),  -- Winnebago
   (⟨.inactive, .recursive, .inactive⟩, .none, Corbett2000.rembarrnga),
   (⟨.active, .active, .inactive⟩, .none, {.singular, .dual, .plural}),  -- Kiowa
   (⟨.active, .inactive, .active⟩, .one .low, Corbett2000.bayso.toSystem),
   (⟨.active, .inactive, .active⟩, .one .high, {.singular, .plural, .greaterPlural}),  -- Fula
   (⟨.inactive, .active, .active⟩, .one .low, {.minimal, .paucal, .plural}),  -- Mebengokre
   (⟨.active, .recursive, .inactive⟩, .none, Corbett2000.larike.toSystem),
   (⟨.inactive, .recursive, .active⟩, .one .low, {.minimal, .unitAugmented, .paucal, .plural}),
   (⟨.inactive, .active, .recursive⟩, .two .low, {.minimal, .paucal, .greaterPaucal, .plural}),
   (⟨.inactive, .recursive, .recursive⟩, .two .low,
     {.minimal, .unitAugmented, .paucal, .greaterPaucal, .plural}),
   (⟨.active, .active, .active⟩, .one .low, Corbett2000.yimas.toSystem),
   (⟨.active, .active, .active⟩, .one .high, Corbett2000.mokilese.toSystem),
   (⟨.active, .recursive, .active⟩, .one .low, Corbett2000.marshallese.toSystem),
   (⟨.active, .active, .recursive⟩, .two .low, Corbett2000.sursurunga.toSystem),
   (⟨.active, .active, .recursive⟩, .two .high, Corbett2000.meleFila.toSystem),
   (⟨.active, .recursive, .recursive⟩, .two .low,
     {.singular, .dual, .trial, .paucal, .greaterPaucal, .plural})]

-- The rows carry `Finset Number`, itself finite, so `decide` would otherwise range over every
-- triple rather than the eighteen rows.
attribute [local instance high] List.decidableBAll

/-- Every row of Table 3 is generated. -/
theorem table3_generated : ∀ r ∈ table3, Setting.toSystem r.1 r.2.1 = r.2.2 := by
  decide +kernel

-- Table 3
theorem table3_legitimate : ∀ r ∈ table3, r.2.1.Fits r.1.additive ∧ Setting.Legitimate r.1 := by
  decide

/-! ### The order the settings induce

By (34) a number requires another when the settings that generate the first generate the second.
With the legitimate settings as a formal context, requirement is the order of the numbers'
attribute concepts, the markedness order of number derived from the features. -/

/-- The legitimate settings, under the conventions that fit them, form a formal context in which
a setting generates the numbers of its system. -/
def Generates (p : {p : Setting × Convention // p.2.Fits p.1.additive ∧ Setting.Legitimate p.1})
    (v : Number) : Prop :=
  v ∈ Setting.toSystem p.1.1 p.1.2

/-- A number requires another when its attribute concept lies below the other's, the implication
schema (34). -/
abbrev Requires (b a : Number) : Prop :=
  Concept.ofAttribute Generates b ≤ Concept.ofAttribute Generates a

theorem requires_iff {b a : Number} : Requires b a ↔ ∀ σ : Setting, ∀ c : Convention,
    c.Fits σ.additive → Setting.Legitimate σ →
      b ∈ Setting.toSystem σ c → a ∈ Setting.toSystem σ c := by
  rw [Requires, Concept.le_ofAttributes_iff, Set.singleton_subset_iff,
    Concept.intent_ofAttributes, mem_upperPolar_iff]
  simp only [mem_lowerPolar_singleton]
  exact ⟨fun h σ c hc hσ ↦ h (a := ⟨(σ, c), hc, hσ⟩), fun h ⦃p⦄ ↦ h p.1.1 p.1.2 p.2.1 p.2.2⟩

/-- Implications with one consequent that the settings derive, Table 1's but the unit
augmented's, which requires the minimal instead, with the greater plural's strengthened to the
plural, since no setting generates the greater plural with the augmented. -/
def derivedImplications : List (Number × Number) :=
  [(.trial, .dual), (.dual, .singular), (.singular, .plural), (.unitAugmented, .minimal),
    (.augmented, .minimal), (.greaterPaucal, .paucal), (.paucal, .plural),
    (.greaterPlural, .plural)]

/-- The settings derive each implication of `derivedImplications`. -/
theorem requires_of_mem_derivedImplications : ∀ e ∈ derivedImplications, Requires e.1 e.2 := by
  have h : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive → Setting.Legitimate σ →
      ∀ e ∈ derivedImplications, e.1 ∈ Setting.toSystem σ c → e.2 ∈ Setting.toSystem σ c := by
    decide +kernel
  exact fun e he ↦ requires_iff.2 fun σ c hc hσ ↦ h σ c hc hσ e he

/-- The unit augmented does not require the augmented, since `{±additive, ±minimal*}` generates
it without. -/
theorem not_requires_unitAugmented_augmented : ¬ Requires .unitAugmented .augmented := fun h ↦
  absurd (requires_iff.1 h ⟨.inactive, .recursive, .active⟩ (.one .low) trivial (by decide)
    (by decide)) (by decide)

-- Table 3
theorem mem_table3_of_requires {b a : Number} (h : Requires b a) {r} (hr : r ∈ table3)
    (hb : b ∈ r.2.2) : a ∈ r.2.2 := by
  rw [← table3_generated r hr] at hb ⊢
  exact requires_iff.1 h _ _ (table3_legitimate r hr).1 (table3_legitimate r hr).2 hb

/-- Every system of [corbett-2000]'s sequences of choices is a lower set of the order the settings
induce, having with a number every number that number requires. -/
theorem mem_of_requires_corbett (c : Corbett2000.Choices) {b a : Number} (h : Requires b a)
    (hb : b ∈ c.toSystem) : a ∈ c.toSystem := by
  have key : ∀ b a : Number, (∀ r ∈ table3, b ∈ r.2.2 → a ∈ r.2.2) →
      ∀ s : Corbett2000.Shape, b ∈ s.values → a ∈ s.values := by
    decide +kernel
  simp only [Corbett2000.Choices.toSystem, List.mem_toFinset] at hb ⊢
  exact key b a (fun _ hr ↦ mem_table3_of_requires h hr) c.toShape hb

theorem mem_of_requires_minimalAugmented {b a : Number} (h : Requires b a) :
    ∀ ns ∈ [Corbett2000.piraha, Corbett2000.rembarrnga, Corbett2000.ilocano],
      b ∈ ns → a ∈ ns := by
  have key : ∀ b a : Number, (∀ r ∈ table3, b ∈ r.2.2 → a ∈ r.2.2) →
      ∀ ns ∈ [Corbett2000.piraha, Corbett2000.rembarrnga, Corbett2000.ilocano],
        b ∈ ns → a ∈ ns := by
    decide +kernel
  exact key b a fun _ hr ↦ mem_table3_of_requires h hr

end Table3

/-! ### Composed number (§5.2) -/

-- (38), (40), (44), (45)
theorem yimas_system :
    ((Setting.system ⟨.active, .active, .active⟩ 0).map
      fun b ↦ (Bundle.label (.one .low) b, b)).Perm
    [(.singular, {(.atomic, true), (.minimal, true), (.additive, false)}),
     (.dual, {(.atomic, false), (.minimal, true), (.additive, false)}),
     (.paucal, {(.atomic, false), (.minimal, false), (.additive, false)}),
     (.plural, {(.atomic, false), (.minimal, false), (.additive, true)})] := by
  decide +kernel

/-- Mele-Fila's setting is `{±additive*, ±minimal, ±atomic}`, with a low and a high cut. -/
abbrev meleFila : Setting := ⟨.active, .active, .recursive⟩

-- Table 4
theorem meleFila_system :
    ((Setting.system meleFila 0).map fun b ↦ (Bundle.label (.two .high) b, b)).Perm
    [(.singular, {(.atomic, true), (.minimal, true), (.additive, false)}),
     (.dual, {(.atomic, false), (.minimal, true), (.additive, false)}),
     (.paucal, {(.atomic, false), (.minimal, false), (.additive, false)}),
     (.plural, {(.atomic, false), (.minimal, false), (.additive, false), (.additive, true)}),
     (.greaterPlural, {(.atomic, false), (.minimal, false), (.additive, true)})] := by
  decide +kernel

/-- On every third-person lattice the plural holds of the sums from the lower cut up to the
upper, `[+additive]` relative to the one and `[−additive]` relative to the other. -/
theorem meleFila_cell_plural {α : Type*} [DecidableEq α] [Infinite α] {lo hi : ℕ} (h₁ : 4 < lo)
    (h₂ : lo < hi) :
    meleFila.cell (cuts lo hi) {t : Finset α | t.Nonempty}
      ⟨{(.atomic, false), (.minimal, false), (.additive, false), (.additive, true)}, by decide⟩ =
        {x | lo ≤ x.card ∧ x.card < hi} := by
  have ref : ∀ j ≤ 6, j ∈ Setting.grades meleFila 0 5 6
      {(.atomic, false), (.minimal, false), (.additive, false), (.additive, true)} ↔ j = 5 := by
    decide +kernel
  have hP : {t : Finset α | t.Nonempty} = region ∅ (Strata.ray (∅ : Finset α).card).toSet := by
    ext t; simp [Strata.toSet, Finset.one_le_card]
  rw [hP, cell_region (B := (∅ : Finset α)) (Nat.zero_le 2) h₁ h₂ _ (by decide)]
  ext x
  rw [mem_region, Finset.card_empty, Setting.grades_collapse h₁ (Nat.zero_le 2) meleFila,
    ref _ (collapse_le _ _ _)]
  simp only [Finset.empty_subset, true_and, Set.mem_ofPred_eq]
  unfold collapse; split_ifs <;> omega

/-- The plural belongs to two natural classes, `[+additive]` with the greater plural and `[−minimal
−additive]` with the paucal (Table 4). -/
theorem meleFila_classes :
    (((Setting.system meleFila 0).filter ((.additive, true) ∈ ·)).map
        (Bundle.label (.two .high))).Perm [.plural, .greaterPlural] ∧
      (((Setting.system meleFila 0).filter
        fun b ↦ (.minimal, false) ∈ b ∧ (.additive, false) ∈ b).map
          (Bundle.label (.two .high))).Perm [.paucal, .plural] := by
  decide +kernel

/-! ### The value of a cardinality and resolution

The third-person cells partition the positive cardinalities, so a referent of `k` individuals
takes the label of the bundle whose cell holds it. -/

namespace Setting

/-- The value a setting gives a third-person referent of `k` individuals, the label of the bundle
whose cell holds `k`; the cells are disjoint (`disjoint_grades`). -/
def number (σ : Setting) (c : Convention) (lo hi : ℕ) (k : ℕ+) : Number :=
  ((σ.bundles.find? fun b ↦ decide ((k : ℕ) ∈ Setting.grades σ 0 lo hi b)).map
    (Bundle.label c)).getD .general

theorem number_eq_of_collapse {lo hi : ℕ} (h : 4 < lo) (σ : Setting) (c : Convention)
    {k j : ℕ+} (hj : (j : ℕ) = collapse lo hi k) :
    Setting.number σ c lo hi k = Setting.number σ c 5 6 j := by
  have e : (fun b ↦ decide ((k : ℕ) ∈ Setting.grades σ 0 lo hi b)) =
      fun b ↦ decide ((j : ℕ) ∈ Setting.grades σ 0 5 6 b) :=
    funext fun b ↦ decide_eq_decide.2
      ((Setting.grades_collapse h (Nat.zero_le 2) σ b k).trans (by rw [hj]))
  simp only [number, e]

-- p. 213
/-- The settings derive Table 1's trial requiring the dual and dual the singular: the
determinate values of every system are an initial segment. -/
theorem toSystem_determinateInitial : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive →
    Number.DeterminateInitial (Setting.toSystem σ c) := by
  decide +kernel

-- p. 213
/-- Without `[±additive]` and with `[±atomic]`, a setting gives a referent of `k` individuals the
determinate value of `k` if its system has one and the plural otherwise, the value
`Number.ofCard` gives. -/
theorem number_eq_ofCard (σ : Setting) (hd : σ.additive = .inactive)
    (ha : σ.atomic ≠ .inactive) {lo hi : ℕ} (h : 4 < lo) (k : ℕ+) :
    Setting.number σ .none lo hi k = Number.ofCard (Setting.toSystem σ .none) k := by
  have ref : ∀ σ : Setting, σ.additive = .inactive → σ.atomic ≠ .inactive → ∀ j < 6,
      Setting.number σ .none 5 6 j.succPNat =
        Number.ofCard (Setting.toSystem σ .none) j.succPNat := by
    decide +kernel
  have hk := k.pos
  have hc6 : collapse lo hi k ≤ 6 := by unfold collapse; split_ifs <;> omega
  have hc1 : 1 ≤ collapse lo hi k := by unfold collapse; split_ifs <;> omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + 1 = collapse lo hi k := ⟨collapse lo hi k - 1, by omega⟩
  rw [number_eq_of_collapse h σ .none (j := j.succPNat) (by rw [Nat.succPNat_coe]; exact hj),
    ref σ hd ha j (by omega)]
  by_cases hk4 : (k : ℕ) ≤ 4
  · congr 1
    exact PNat.eq (by rw [Nat.succPNat_coe, Nat.succ_eq_add_one, hj, collapse, ite_eq_left hk4])
  · have : 4 ≤ collapse lo hi k := by unfold collapse; split_ifs <;> omega
    rw [Number.ofCard_of_three_lt (show 3 < (k : ℕ) by omega),
      Number.ofCard_of_three_lt (show 3 < j + 1 by omega)]

/-- With `[±additive]` and a cut above five, no function of the conjuncts' values gives a
coordination's: two cardinalities just below the cut share a cell, but adding one individual
to each puts one on either side of it. -/
theorem not_factorsThrough_number (σ : Setting) (c : Convention) (hc : c.Fits σ.additive)
    (hσ : Setting.Legitimate σ) (hd : σ.additive ≠ .inactive) {lo hi : ℕ} (h₁ : 5 < lo)
    (h₂ : lo < hi) :
    ¬ (fun p : ℕ+ × ℕ+ ↦ Setting.number σ c lo hi (p.1 + p.2)).FactorsThrough
      (Prod.map (Setting.number σ c lo hi) (Setting.number σ c lo hi)) := by
  have ref : ∀ σ : Setting, ∀ c : Convention, c.Fits σ.additive → Setting.Legitimate σ →
      σ.additive ≠ .inactive → Setting.number σ c 5 6 4 ≠ Setting.number σ c 5 6 5 := by
    decide +kernel
  have below (x : ℕ+) (hx : lo - 2 ≤ (x : ℕ)) (hx' : (x : ℕ) < lo) :
      Setting.number σ c lo hi x = Setting.number σ c 5 6 4 :=
    number_eq_of_collapse (by omega) σ c (show 4 = collapse lo hi x by
      unfold collapse; split_ifs <;> omega)
  have atLo : Setting.number σ c lo hi ⟨lo, by omega⟩ = Setting.number σ c 5 6 5 :=
    number_eq_of_collapse (by omega) σ c (show 5 = collapse lo hi lo by
      unfold collapse; split_ifs <;> omega)
  intro H
  have e := @H (⟨lo - 2, by omega⟩, 1) (⟨lo - 1, by omega⟩, 1) (by
    simp only [Prod.map, Prod.mk.injEq, and_true]
    rw [below ⟨lo - 2, by omega⟩ le_rfl (by simp; omega),
      below ⟨lo - 1, by omega⟩ (by simp; omega) (by simp; omega)])
  have e₁ : (⟨lo - 2, by omega⟩ : ℕ+) + 1 = ⟨lo - 1, by omega⟩ :=
    PNat.eq (show lo - 2 + 1 = lo - 1 by omega)
  have e₂ : (⟨lo - 1, by omega⟩ : ℕ+) + 1 = ⟨lo, by omega⟩ :=
    PNat.eq (show lo - 1 + 1 = lo by omega)
  dsimp only at e
  rw [e₁, e₂, below ⟨lo - 1, by omega⟩ (by simp; omega) (by simp; omega), atLo] at e
  exact ref σ c hc hσ hd e

/-- A setting with `[±atomic]` and its cuts above five gives a coordination a value that its
conjuncts' values determine exactly when it lacks `[±additive]`, approximative values
excluding it. -/
theorem factorsThrough_number_iff (σ : Setting) (c : Convention) (hc : c.Fits σ.additive)
    (hσ : Setting.Legitimate σ) (ha : σ.atomic ≠ .inactive) {lo hi : ℕ} (h₁ : 5 < lo)
    (h₂ : lo < hi) :
    (fun p : ℕ+ × ℕ+ ↦ Setting.number σ c lo hi (p.1 + p.2)).FactorsThrough
      (Prod.map (Setting.number σ c lo hi) (Setting.number σ c lo hi)) ↔
      σ.additive = .inactive := by
  refine ⟨fun H ↦ ?_, fun hd ↦ ?_⟩
  · by_contra hd
    exact not_factorsThrough_number σ c hc hσ hd h₁ h₂ H
  · obtain rfl : c = .none := by
      rw [hd] at hc
      cases c
      · rfl
      all_goals exact hc.elim
    rw [funext (number_eq_ofCard σ hd ha (by omega))]
    exact Number.determinateInitial_iff_factorsThrough.1
      (toSystem_determinateInitial σ .none (hd ▸ trivial))

end Setting

end Harbour2014

end
