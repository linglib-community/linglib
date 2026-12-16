module

public import Mathlib.Data.Finset.Interval
public import Linglib.Semantics.Mereology.Atomic
public import Linglib.Semantics.Mereology.Stratified
public import Linglib.Semantics.Plurality.Number

/-!
# Link's algebra of plurals

Link models plural and mass reference with a join semilattice `E` of individuals, in which
`x ⊔ y` is the sum of `x` and `y`. The plural closure `*P` of a predicate holds of the sums of
its members, and the proper plural `⊕P` holds of the sums that are not atoms. A materialization
sends each individual to the matter it is made of and preserves sums. On finite sets of
individuals, `*` reduces to distribution over members.

## Definitions

* `Mereology.properPlural P`: the non-atomic elements of `*P`.
* `Mereology.IsDistr P`: `P` holds of atoms only.
* `Mereology.Inv h P`: `P` does not distinguish `h`-equivalent individuals.
* `Mereology.D P x`: Link's 1987 distributive operator.
* `Mereology.Materialization E M`: a `SupHom E M`, with `Mereology.mPart` and
  `Mereology.mEquiv` the preorder and equivalence it induces on `E`.

## Main results

* `Mereology.mem_supClosure_iff_of_isAtom`: on an atom, `*P` and `P` agree.
* `Mereology.IsDistr.of_mem_supClosure_of_isAtom_le`: Link's distributive inference, in a
  distributive join-semilattice.
* `Mereology.D_of_mem_stratified`, `Mereology.mem_stratified_id_isAtom_iff`: an individual that
  is a sum of atoms of `P` satisfies `D P`, and where the individuals are sums of finitely many
  atoms `D P` holds of exactly those and of `⊥`.
* `Mereology.IsDistr.properPlural_sup`, `Mereology.cum_properPlural`: the sum
  of two distinct atoms of a distributive predicate is a proper plural, and proper plurals are
  closed under sum.
* `Mereology.mem_supClosure_image_singleton`: on finite sets of individuals, taken as
  singletons, `*` holds of exactly the nonempty subsets, Sternefeld's identification of `*P` with
  `D P` (15), and the full closure `Mereology.fullSupClosure`, Bylinina and Nouwen's `×`, of
  all subsets (`mem_fullSupClosure_image_singleton`).
* `Mereology.mem_supClosure_image_singleton_prod`: on finite sets of individuals the closure `**`
  of a relation is coverage in both directions.
* `Mereology.card_image_fullSupClosure`, `Mereology.card_image_supClosure`: the
  pluralities of `×S` have `0, …, |S|` atoms and those of `*S` have `1, …, |S|`, so only with
  the empty sum does a count's set of degrees reach `0`.

## Implementation notes

Link's model is a complete atomic Boolean algebra `E` with a null element, and his predicates
are interpreted in `E \ {0}`, the null element being "a dummy object to which no predicate
applies". Here the carrier likewise has a null individual `⊥`, and only `SemilatticeSup E`,
`OrderBot E` and `IsAtom` are used; Link's distributive inference also asks that `E` be
distributive, `IsDistribSemilatticeSup E`. The plural closure `*P` is mathlib's `supClosure` of
the extension of `P`, which excludes `⊥` unless `P` holds of it, and `×P` adds it whatever `P` is.
The closure `**R` of a relation is `supClosure` of its extension in the product semilattice.
Link's materialization is a homomorphism from `E \ {0}`; here it is a `SupHom` on all of `E`.
Schwarzschild's set-based ontology, where an individual is its singleton and sum is union, is the
`Finset α` instance, and the full powerset `Set α` is a model of Link's `E`.

## References

* [G. Link, *The logical analysis of plurals and mass terms* (1983)][link-1983]
* [G. Link, *Generalized quantifiers and plurals* (1987)][link-1987]
* [M. Krifka, *Nominal reference, temporal constitution and quantification in event semantics*
  (1989)][krifka-1989]
* [F. Landman, *Events and plurality* (2000)][landman-2000]
* [L. Champollion, *Parts of a whole* (2017)][champollion-2017]
* [L. Champollion, *Distributivity in formal semantics* (2019)][champollion-2019]
* [R. Schwarzschild, *Pluralities* (1996)][schwarzschild-1996]
* [W. Sternefeld, *Reciprocity and cumulative predication* (1998)][sternefeld-1998]
* [M. Krifka, *Nominalreferenz und Zeitkonstitution* (1986)][krifka-1986]
* [S. Beck and U. Sauerland, *Cumulation is needed: A reply to Winter (2000)*
  (2000)][beck-sauerland-2000]
* [L. Bylinina and R. Nouwen, *On 'zero' and semantic plurality* (2018)][bylinina-nouwen-2018]
-/

@[expose] public section

namespace Mereology

variable {E : Type*} [SemilatticeSup E] [OrderBot E] {P Q : E → Prop} {s : Set E} {x y : E}

/-! ### Predicate operators -/

/-- The proper plural `⊕P` holds of the elements of `*P` that are not atoms (D.12), Harbour's
`[−atomic]` of the closure. -/
def properPlural (s : Set E) : Set E :=
  supClosure s \ {x | IsAtom x}

/-- A distributive predicate holds of atoms only (D.19). -/
def IsDistr (P : E → Prop) : Prop :=
  ∀ x, P x → IsAtom x

/-- An invariant predicate does not distinguish individuals that `h` identifies (D.21). -/
def Inv {M : Type*} (h : E → M) (P : E → Prop) : Prop :=
  ∀ x y, h x = h y → (P x ↔ P y)

/-- The distributive operator `D P` holds of `x` when every atomic part of `x` satisfies `P`, so
it holds of the null individual and of any individual with no atomic part. -/
def D (P : E → Prop) (x : E) : Prop :=
  ∀ y ≤ x, IsAtom y → P y

theorem D_of_isAtom (hx : IsAtom x) (hP : P x) : D P x :=
  fun _ hle hy ↦ (hx.le_iff_eq hy.1).1 hle ▸ hP

theorem D_mono (h : ∀ x, P x → Q x) (hD : D P x) : D Q x :=
  fun y hle hy ↦ h y (hD y hle hy)

/-! ### Materialization -/

section Constitution

variable {M : Type*} [SemilatticeSup M]

/-- A materialization (D.22) is a sum-preserving map from individuals to their portions of
matter. -/
abbrev Materialization (E M : Type*) [SemilatticeSup E] [OrderBot E] [SemilatticeSup M] :=
  SupHom E M

/-- `x` is a material part of `y` (D.23) when the matter of `x` is part of the matter of `y`. -/
def mPart (h : Materialization E M) (x y : E) : Prop :=
  h x ≤ h y

/-- `x` and `y` are materially equivalent (D.24) when they are made of the same matter. -/
def mEquiv (h : Materialization E M) (x y : E) : Prop :=
  h x = h y

theorem mPart_of_le (h : Materialization E M) (hxy : x ≤ y) : mPart h x y :=
  OrderHomClass.mono h hxy

theorem equivalence_mEquiv (h : Materialization E M) : Equivalence (mEquiv h) :=
  ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

theorem mEquiv_iff (h : Materialization E M) : mEquiv h x y ↔ mPart h x y ∧ mPart h y x :=
  le_antisymm_iff

theorem Inv.iff_of_mEquiv {h : Materialization E M} (hP : Inv (⇑h) P) (hxy : mEquiv h x y) :
    P x ↔ P y :=
  hP x y hxy

end Constitution

/-! ### Link's theorems -/

/-- On an atom, `*P` and `P` agree (T.8). -/
theorem mem_supClosure_iff_of_isAtom (hx : IsAtom x) : x ∈ supClosure s ↔ x ∈ s :=
  ⟨(mem_of_mem_supClosure_of_isAtom · hx), fun h ↦ subset_supClosure h⟩

theorem IsDistr.not_properPlural (hP : IsDistr P) (hx : P x) : x ∉ properPlural {x | P x} :=
  fun h ↦ h.2 (hP x hx)

/-- The sum of two distinct atoms of a distributive predicate is a proper plural. -/
theorem IsDistr.properPlural_sup (hP : IsDistr P) (hx : P x) (hy : P y) (hne : x ≠ y) :
    x ⊔ y ∈ properPlural {x | P x} :=
  ⟨supClosed_supClosure (subset_supClosure hx) (subset_supClosure hy),
    not_isAtom_sup_of_ne (hP x hx) (hP y hy) hne⟩

/-- Proper plurals are closed under sum. -/
theorem cum_properPlural : CUM (properPlural s) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  refine ⟨supClosed_supClosure hx hy, fun h ↦ ?_⟩
  by_cases hx0 : x = ⊥
  · rw [hx0, bot_sup_eq] at h
    exact hy' h
  · exact hx' ((h.le_iff_eq hx0).1 le_sup_left ▸ h)

/-- In a distributive part structure, an individual that is a sum of atoms of `P` satisfies `D P`:
the operator of [champollion-2017] built on the closure entails the operator of [link-1987]. -/
theorem D_of_mem_stratified [IsDistribSemilatticeSup E]
    (h : x ∈ stratified (SupHom.id E) {a | IsAtom a} s) :
    D (· ∈ s) x := fun _ hle hy ↦
  let ⟨_, hz, _, hzy⟩ := exists_le_of_mem_stratified_isAtom h hy hle
  hzy ▸ hz

/-- Where moreover the individuals are sums of finitely many atoms, the two operators agree but for
the null individual, of which `D P` holds. -/
theorem mem_stratified_id_isAtom_iff [IsDistribSemilatticeSup E] [IsAtomistic E]
    [LocallyFiniteOrderBot E] :
    x ∈ stratified id {a | IsAtom a} s ↔ x ≠ ⊥ ∧ D (· ∈ s) x := by
  rw [stratified, mem_supClosure_iff_of_forall_isAtom (fun _ ↦ And.right) (finite_atomsBelow x)]
  exact and_congr_right fun _ ↦
    ⟨fun h _ hle hy ↦ (h ⟨hy, hle⟩).1, fun h _ ⟨hy, hle⟩ ↦ ⟨h _ hle hy, hy⟩⟩

/-- In a distributive part structure, every atomic part of an element of `*P` satisfies a
distributive `P`. -/
theorem IsDistr.of_mem_supClosure_of_isAtom_le [IsDistribSemilatticeSup E] (hP : IsDistr P)
    (h : x ∈ supClosure {x | P x}) (hy : IsAtom y) (hle : y ≤ x) : P y :=
  have hs : {x | P x} ⊆ {x | P x} ∩ SupHom.id E ⁻¹' {a | IsAtom a} := fun a ha ↦ ⟨ha, hP a ha⟩
  D_of_mem_stratified (supClosure_mono hs h) y hle hy

/-! ### Sets of individuals

In Schwarzschild's set-based ontology, pluralities are finite sets of individuals, an
individual is its singleton, and sum is union. -/

section Finset
variable {α : Type*} [DecidableEq α]

/-- `*` of a set of individuals, taken as singletons, holds of exactly its nonempty subsets. -/
theorem mem_supClosure_image_singleton (S : Set α) (x : Finset α) :
    x ∈ supClosure (({·} : α → Finset α) '' S) ↔ x.Nonempty ∧ ↑x ⊆ S := by
  rw [mem_supClosure_iff_of_forall_isAtom (by simp) (finite_atomsBelow x), atomsBelow_finset,
    Set.image_subset_image_iff Finset.singleton_injective, Finset.bot_eq_empty,
    Finset.nonempty_iff_ne_empty]

theorem mem_supClosure_iff_of_subset_range_singleton {s : Set (Finset α)}
    (hs : s ⊆ Set.range ({·} : α → Finset α)) (x : Finset α) :
    x ∈ supClosure s ↔ x.Nonempty ∧ ∀ a ∈ x, {a} ∈ s := by
  rw [mem_supClosure_iff_of_forall_isAtom (fun _ h ↦ let ⟨a, ha⟩ := hs h
    ha ▸ Finset.isAtom_singleton a) (finite_atomsBelow x), atomsBelow_finset, Set.image_subset_iff,
    Finset.bot_eq_empty, Finset.nonempty_iff_ne_empty]
  exact Iff.rfl

/-- `**` of a relation between individuals, taken as singletons, holds of two pluralities just in
case they are nonempty, each member of the first is related to a member of the second, and each
member of the second to a member of the first. The closure of a relation under sum
([krifka-1986], [sternefeld-1998]) is thus coverage in both directions ([beck-sauerland-2000]). -/
theorem mem_supClosure_image_singleton_prod {β : Type*} [DecidableEq β] (R : Set (α × β))
    (x : Finset α) (y : Finset β) :
    (x, y) ∈ supClosure (Prod.map ({·} : α → Finset α) ({·} : β → Finset β) '' R) ↔
      x.Nonempty ∧ (∀ a ∈ x, ∃ b ∈ y, (a, b) ∈ R) ∧ ∀ b ∈ y, ∃ a ∈ x, (a, b) ∈ R := by
  classical
  let f : α × β → Finset α × Finset β := Prod.map ({·}) ({·})
  have hsup (t : Finset (α × β)) (ht : t.Nonempty) :
      t.sup' ht f = (t.image Prod.fst, t.image Prod.snd) := by
    have hle {p} (hp : p ∈ t) := Prod.le_def.1 (Finset.le_sup' f hp)
    refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ Prod.le_def.2 ?_) (Prod.le_def.2 ?_)
    · exact ⟨Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hp),
        Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hp)⟩
    · exact ⟨Finset.image_subset_iff.2 fun _ hp ↦ Finset.singleton_subset_iff.1 (hle hp).1,
        Finset.image_subset_iff.2 fun _ hp ↦ Finset.singleton_subset_iff.1 (hle hp).2⟩
  rw [mem_supClosure_image]
  constructor
  · rintro ⟨t, ht, htR, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hsup t ht).symm.trans h)
    refine ⟨ht.image _, ?_, ?_⟩ <;> simp only [Finset.forall_mem_image] <;> intro p hp
    exacts [⟨p.2, Finset.mem_image_of_mem _ hp, htR hp⟩,
      ⟨p.1, Finset.mem_image_of_mem _ hp, htR hp⟩]
  · rintro ⟨⟨a, ha⟩, hl, hr⟩
    have hmem {p : α × β} : p ∈ (x ×ˢ y).filter (· ∈ R) ↔ (p.1 ∈ x ∧ p.2 ∈ y) ∧ p ∈ R := by
      rw [Finset.mem_filter, Finset.mem_product]
    obtain ⟨b, hb, hab⟩ := hl a ha
    refine ⟨(x ×ˢ y).filter (· ∈ R), ⟨(a, b), hmem.2 ⟨⟨ha, hb⟩, hab⟩⟩,
      fun p hp ↦ (hmem.1 hp).2, (hsup _ _).trans (Prod.ext ?_ ?_)⟩
    · refine Finset.Subset.antisymm (Finset.image_subset_iff.2 fun p hp ↦ (hmem.1 hp).1.1)
        fun a ha ↦ ?_
      obtain ⟨b, hb, hab⟩ := hl a ha
      exact Finset.mem_image.2 ⟨(a, b), hmem.2 ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    · refine Finset.Subset.antisymm (Finset.image_subset_iff.2 fun p hp ↦ (hmem.1 hp).1.2)
        fun b hb ↦ ?_
      obtain ⟨a, ha, hab⟩ := hr b hb
      exact Finset.mem_image.2 ⟨(a, b), hmem.2 ⟨⟨ha, hb⟩, hab⟩, rfl⟩

/-- `×` of a set of individuals, taken as singletons, holds of exactly its subsets, the empty one
among them. -/
theorem mem_fullSupClosure_image_singleton (S : Set α) (x : Finset α) :
    x ∈ fullSupClosure (({·} : α → Finset α) '' S) ↔ ↑x ⊆ S := by
  rw [fullSupClosure, Set.mem_insert_iff, mem_supClosure_image_singleton]
  refine ⟨fun h ↦ h.elim (fun h ↦ by simp [h]) And.right, fun h ↦ ?_⟩
  rcases x.eq_empty_or_nonempty with rfl | hx
  exacts [.inl rfl, .inr ⟨hx, h⟩]

/-- The pluralities of `×S` for a finite `S` number `0, …, |S|` atoms. -/
theorem card_image_fullSupClosure {S : Set α} (h : S.Finite) :
    Finset.card '' fullSupClosure (({·} : α → Finset α) '' S) = Set.Iic S.ncard := by
  rw [show fullSupClosure (({·} : α → Finset α) '' S) = {x | x ⊆ h.toFinset} from
    Set.ext fun x ↦ (mem_fullSupClosure_image_singleton S x).trans h.subset_toFinset.symm,
    Set.ncard_eq_toFinset_card _ h]
  ext d
  exact ⟨fun ⟨x, hx, hd⟩ ↦ hd ▸ Finset.card_le_card hx,
    fun hd ↦ let ⟨y, hy, hc⟩ := Finset.exists_subset_card_eq hd; ⟨y, hy, hc⟩⟩

/-- Those of `*S` number `1, …, |S|`: without the empty sum no plurality has zero atoms. -/
theorem card_image_supClosure {S : Set α} (h : S.Finite) :
    Finset.card '' supClosure (({·} : α → Finset α) '' S) = Set.Icc 1 S.ncard := by
  rw [show supClosure (({·} : α → Finset α) '' S) = {x | x.Nonempty ∧ x ⊆ h.toFinset} from
    Set.ext fun x ↦
      (mem_supClosure_image_singleton S x).trans (and_congr_right' h.subset_toFinset.symm),
    Set.ncard_eq_toFinset_card _ h]
  ext d
  refine ⟨fun ⟨x, ⟨hx, hS⟩, hd⟩ ↦ hd ▸ ⟨hx.card_pos, Finset.card_le_card hS⟩, fun ⟨h1, hd⟩ ↦ ?_⟩
  obtain ⟨y, hy, hc⟩ := Finset.exists_subset_card_eq hd
  exact ⟨y, ⟨Finset.card_pos.1 (hc ▸ h1), hy⟩, hc⟩

end Finset

/-! ### Link's individuals

The individuals of Link's model over a set of atoms are the elements of its powerset other than
the null one: the nonempty sets of atoms, with union as sum and the singletons as the minimal
elements. They form a join semilattice with no least element once there are two atoms. -/

section Individual

variable {α : Type*}

/-- An individual of Link's model is a nonempty set of atoms. -/
abbrev Individual (α : Type*) := {s : Set α // s.Nonempty}

instance : SemilatticeSup (Individual α) := Subtype.semilatticeSup fun _ _ hx _ ↦ hx.inl

/-- The atomic individual `Individual.atom a` is the singleton of `a`. -/
def Individual.atom (a : α) : Individual α := ⟨{a}, Set.singleton_nonempty a⟩

/-- The singletons are the minimal individuals. -/
theorem Individual.isMin_atom (a : α) : IsMin (Individual.atom a) := fun y hy b hb ↦ by
  obtain ⟨c, hc⟩ := y.2
  rwa [Set.mem_singleton_iff.1 hb, ← Set.mem_singleton_iff.1 (hy hc)]

end Individual

end Mereology
