module

public import Linglib.Core.Order.GenerateCompleteBoolean
public import Linglib.Semantics.Quantifier.NumberTree.Det
public import Linglib.Semantics.Quantifier.QuantityInvariant
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Invariance classes of determiner denotations

Many classes of determiner denotations are defined by an invariance condition: the value of `d` at a
restrictor `A` and a scope `B` depends only on a function `f` of the pair. For the intersective
denotations the function is `A ∩ B`, for the co-intersective ones `A \ B`, and for the conservative
ones the pair of `A` and `A ∩ B`. This file defines the class of a function `f` as a Boolean
subalgebra of `Det α`, and shows that it is the power set of the codomain of `f` when `f` has a
section.

Quantity invariance is such a class too: its function sends a restrictor and a scope to their
orbit under the permutations of the universe, or on a finite universe to the number of individuals
in each cell of their Venn diagram. Counting the multisets of cells then counts the
quantity-invariant denotations.

## Main results

* `Quantifier.Det.card_invariants`: the class of a surjective function onto a finite type `β` has
  `2 ^ Nat.card β` members.
* `Quantifier.Det.isAtom_invariants_iff`: the atoms of a class are the fibres of its function.
* `Quantifier.Det.generateCompleteBoolean_union_iff`: the closure of the classes of `f` and `g`
  under complements and arbitrary joins is the class of the pair of `f` and `g`.
* `Quantifier.Det.mem_invariants_inter_sdiff_iff`: a determiner denotation depends only on `A ∩ B`
  and `A \ B` if and only if it is conservative.
* `Quantifier.NumberTree.range_toDet`: the denotations of the trees of numbers are the class of
  the sizes `|A \ B|` and `|A ∩ B|`.
* `Quantifier.Det.mem_invariants_ncard_iff`: on a finite universe that class is the conservative,
  quantity-invariant denotations.
* `Quantifier.Det.quantityInvariant_iff_mem_invariants`: a determiner denotation is quantity
  invariant if and only if it depends only on the orbit of its arguments under the permutations of
  the universe.
* `Quantifier.Det.card_quantityInvariant`, `Quantifier.Det.card_conservative_and_quantityInvariant`:
  on `n` individuals there are `2 ^ (n + 3).choose 3` quantity-invariant determiner denotations, of
  which `2 ^ (n + 2).choose 2` are conservative.

## References

* [keenan-stavi-1986]
* [van-benthem-1984]
-/

@[expose] public section

open Function

namespace Quantifier.Det

variable {α : Type*} {β γ : Type*} {f : Set α × Set α → β} {g : Set α × Set α → γ} {d : Det α}

/-! ### The class of a function -/

/-- The class `invariants f` consists of the determiner denotations whose value at a restrictor
and a scope depends only on `f` of them. It is a Boolean subalgebra of `Det α`. -/
def invariants (f : Set α × Set α → β) : BooleanSubalgebra (Det α) where
  carrier := {d | ∀ A B A' B', f (A, B) = f (A', B') → (d A B ↔ d A' B')}
  supClosed' _ hd _ hd' A B A' B' h := or_congr (hd A B A' B' h) (hd' A B A' B' h)
  infClosed' _ hd _ hd' A B A' B' h := and_congr (hd A B A' B' h) (hd' A B A' B' h)
  compl_mem' hd A B A' B' h := not_congr (hd A B A' B' h)
  bot_mem' _ _ _ _ _ := .rfl

theorem mem_invariants :
    d ∈ invariants f ↔ ∀ A B A' B', f (A, B) = f (A', B') → (d A B ↔ d A' B') := .rfl

/-- A determiner denotation depends only on `f` of its arguments if and only if it is a predicate
on the values of `f`, read back along `f`. -/
theorem mem_invariants_iff_exists :
    d ∈ invariants f ↔ ∃ p : β → Prop, ∀ A B, d A B ↔ p (f (A, B)) :=
  ⟨fun h ↦ ⟨fun b ↦ ∃ A B, f (A, B) = b ∧ d A B, fun A B ↦
      ⟨fun hd ↦ ⟨A, B, rfl, hd⟩, fun ⟨A', B', he, hd⟩ ↦ (h A' B' A B he).1 hd⟩⟩,
    fun ⟨p, hp⟩ A B A' B' h ↦ by rw [hp, hp, h]⟩

/-- When `f` has a section `s`, its class is the power set of its codomain, by evaluation along
`s`. -/
def invariantsOrderIso {s : β → Set α × Set α} (hs : RightInverse s f) : invariants f ≃o Set β :=
  Equiv.toOrderIso
    { toFun d := {b | d.1 (s b).1 (s b).2}
      invFun S := ⟨fun A B ↦ f (A, B) ∈ S, fun _ _ _ _ e ↦ iff_of_eq (congrArg (· ∈ S) e)⟩
      left_inv d := Subtype.ext <| funext₂ fun A B ↦ propext <| d.2 _ _ A B (hs (f (A, B)))
      right_inv S := Set.ext fun b ↦ iff_of_eq (congrArg (· ∈ S) (hs b)) }
    (fun _ _ h _ hb ↦ h _ _ hb) fun _ _ h _ _ hd ↦ h hd

/-- A class has two to the size of the codomain of its function as size. -/
theorem card_invariants [Finite β] (hf : Surjective f) :
    Nat.card (invariants f) = 2 ^ Nat.card β := by
  rw [Nat.card_congr (invariantsOrderIso (rightInverse_surjInv hf)).toEquiv]
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

/-- The atoms of a class are the fibres of its function. -/
theorem isAtom_invariants_iff (hf : Surjective f) {d : invariants f} :
    IsAtom d ↔ ∃ b, d.1 = fun A B ↦ f (A, B) = b := by
  have hs := rightInverse_surjInv hf
  rw [← OrderIso.isAtom_iff (invariantsOrderIso hs) d, Set.isAtom_iff]
  refine exists_congr fun b ↦ ⟨fun h ↦ ?_, fun h ↦ Set.ext fun c ↦ ?_⟩
  · rw [← (invariantsOrderIso hs).symm_apply_eq.2 h.symm]
    rfl
  · change d.1 _ _ ↔ c = b
    rw [h]
    exact iff_of_eq (congrArg (· = b) (hs c))

/-! ### The closure of two classes -/

/-- A determiner denotation as the set of restrictors and scopes it relates. -/
private def pairsOrderIso : Det α ≃o Set (Set α × Set α) where
  toFun d := {(A, B) | d A B}
  invFun S A B := (A, B) ∈ S
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Prod.forall.trans <| forall_congr' fun _ ↦ .rfl

/-- The closure of a family of denotations consists of those whose value is a function of the
pattern of values of the family. -/
theorem generateCompleteBoolean_iff_forall {X : Set (Det α)} :
    GenerateCompleteBoolean X d ↔
      ∀ A B A' B', (∀ x ∈ X, x A B ↔ x A' B') → (d A B ↔ d A' B') := by
  rw [generateCompleteBoolean_iff_forall_mem_iff (B := Det α) pairsOrderIso]
  exact ⟨fun h A B A' B' e ↦ h (w := (A, B)) (v := (A', B')) e,
    fun h ⟨A, B⟩ ⟨A', B'⟩ e ↦ h A B A' B' e⟩

/-- The closure of the classes of `f` and `g` under complements and arbitrary joins is the class of
the pair of `f` and `g`. -/
theorem generateCompleteBoolean_union_iff :
    GenerateCompleteBoolean (↑(invariants f) ∪ ↑(invariants g)) d ↔
      d ∈ invariants fun p ↦ (f p, g p) := by
  rw [generateCompleteBoolean_iff_forall, mem_invariants]
  refine forall₄_congr fun A B A' B' ↦ imp_congr_left ?_
  constructor
  · intro h
    have hf := (h (fun X Y ↦ f (X, Y) = f (A, B)) (.inl fun _ _ _ _ e ↦ by simp [e])).1 rfl
    have hg := (h (fun X Y ↦ g (X, Y) = g (A, B)) (.inr fun _ _ _ _ e ↦ by simp [e])).1 rfl
    exact Prod.ext hf.symm hg.symm
  · intro e x hx
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact hx.elim (· A B A' B' e₁) (· A B A' B' e₂)

/-! ### The conservative determiners -/

/-- A nested pair is a restrictor together with a scope inside it. -/
abbrev Nested (α : Type*) := {p : Set α × Set α // p.2 ⊆ p.1}

/-- `nestedOf (A, B)` is the nested pair of `A` and `A ∩ B`. -/
def nestedOf : Set α × Set α → Nested α
  | (A, B) => ⟨(A, A ∩ B), Set.inter_subset_left⟩

/-- The conservative determiner denotations are those whose value depends only on the restrictor
and the part of the scope inside it. -/
abbrev conservativeSubalgebra : BooleanSubalgebra (Det α) := invariants nestedOf

/-- `ConsDet α` is the Boolean algebra of the conservative determiner denotations on `α`. -/
abbrev ConsDet (α : Type*) := conservativeSubalgebra (α := α)

@[simp] theorem mem_conservativeSubalgebra : d ∈ conservativeSubalgebra ↔ d.Conservative :=
  ⟨fun h A B ↦ h A B A (A ∩ B) (Subtype.ext (by simp [nestedOf])), fun h A B A' B' e ↦ by
    obtain ⟨rfl, hB⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact h.iff_of_inter_eq hB⟩

theorem rightInverse_nestedOf : RightInverse (Subtype.val : Nested α → _) nestedOf :=
  fun p ↦ Subtype.ext (Prod.ext rfl (Set.inter_eq_right.2 p.2))

/-- The conservative determiner denotations are the sets of nested pairs, [keenan-stavi-1986]'s
atoms being their singletons. -/
def conservativeOrderIso : ConsDet α ≃o Set (Nested α) :=
  invariantsOrderIso rightInverse_nestedOf

/-- A determiner denotation depends only on `A ∩ B` and `A \ B` if and only if it is conservative.
-/
theorem mem_invariants_inter_sdiff_iff :
    d ∈ invariants (fun (A, B) ↦ (A ∩ B, A \ B)) ↔ d.Conservative := by
  rw [← mem_conservativeSubalgebra]
  refine forall₄_congr fun A B A' B' ↦ imp_congr_left ?_
  simp only [nestedOf, Subtype.mk.injEq, Prod.mk.injEq]
  refine ⟨fun ⟨h, h'⟩ ↦ ?_, ?_⟩
  · refine ⟨?_, h⟩
    rw [← Set.inter_union_sdiff A B, ← Set.inter_union_sdiff A' B', h, h']
  · rintro ⟨rfl, h⟩
    exact ⟨h, by rw [← Set.sdiff_self_inter, h, Set.sdiff_self_inter]⟩

/-! ### Quantity invariance -/

open Pointwise in
/-- A determiner denotation is quantity invariant if and only if its value at a restrictor and a
scope depends only on their orbit under the permutations of the universe. -/
theorem quantityInvariant_iff_mem_invariants : d.QuantityInvariant ↔
    d ∈ invariants (Quotient.mk (MulAction.orbitRel (Equiv.Perm α) (Set α × Set α))) := by
  have e (σ : Equiv.Perm α) (X : Set α) : σ • X = ⇑σ.symm ⁻¹' X := σ.image_eq_preimage_symm X
  rw [mem_invariants]
  refine ⟨fun h A B A' B' hq ↦ ?_, fun h σ A B ↦ h _ _ A B (Quotient.sound ⟨σ.symm, ?_⟩)⟩
  · obtain ⟨σ, hσ⟩ := Quotient.exact hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hσ
    simpa only [e] using h σ.symm A' B'
  · simp only [Prod.smul_mk, e, Equiv.symm_symm]

/-! ### Trees of numbers -/

/-- The determiner denotations of the trees of numbers are the determiner denotations that depend
only on `|A \ B|` and `|A ∩ B|`. -/
theorem _root_.Quantifier.NumberTree.range_toDet :
    Set.range (NumberTree.toDet : NumberTree → Det α) =
      invariants fun ((A, B) : Set α × Set α) ↦ ((A \ B).ncard, (A ∩ B).ncard) := by
  ext d
  rw [SetLike.mem_coe, mem_invariants_iff_exists]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨fun p ↦ q p.1 p.2, fun A B ↦ hq ▸ Iff.rfl⟩,
    fun ⟨p, hp⟩ ↦ ⟨fun a b ↦ p (a, b), funext₂ fun A B ↦ propext (hp A B).symm⟩⟩

/-- On a finite universe the determiner denotations that depend only on `|A \ B|` and `|A ∩ B|`
are the conservative, quantity-invariant ones. -/
theorem mem_invariants_ncard_iff [Finite α] :
    d ∈ invariants (fun ((A, B) : Set α × Set α) ↦ ((A \ B).ncard, (A ∩ B).ncard)) ↔
      d.Conservative ∧ d.QuantityInvariant := by
  rw [← SetLike.mem_coe, ← NumberTree.range_toDet]
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ ⟨q.conservative_toDet, q.quantityInvariant_toDet⟩,
    fun ⟨hC, hQ⟩ ↦ ⟨_, NumberTree.toDet_ofDet hC hQ⟩⟩

/-! ### Counting the quantity-invariant denotations

A restrictor and a scope sort the individuals into the four cells of their Venn diagram, and a
conservative denotation does not tell apart the two cells outside the restrictor. Permuting the
universe leaves only the number of individuals in each cell, so the quantity-invariant denotations
are the sets of multisets of cells. -/

/-- The multiset of the cells `c p x` in which a restrictor and a scope `p` put the individuals. -/
private def cells [Fintype α] (c : Set α × Set α → α → γ) (p : Set α × Set α) :
    Sym γ (Fintype.card α) :=
  Sym.map (c p) (.mk Finset.univ.val rfl)

private theorem cells_surjective [Fintype α] {c : Set α × Set α → α → γ} (hc : Surjective c) :
    Surjective (cells c) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with | h l
  have e : α ≃ Fin l.length := Fintype.equivFinOfCardEq hs.symm
  obtain ⟨p, hp⟩ := hc (l.get ∘ e)
  refine ⟨p, Sym.coe_injective ?_⟩
  rw [cells, hp, Sym.coe_map, Sym.coe_mk, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  simp [Fin.univ_val_map]

private theorem cells_eq_cells_iff [Fintype α] {c : Set α × Set α → α → γ} {p p' : Set α × Set α} :
    cells c p = cells c p' ↔ ∀ b, {x | c p x = b}.ncard = {x | c p' x = b}.ncard := by
  classical
  rw [← Sym.coe_inj]
  simp [cells, Multiset.ext, Multiset.count_map, Set.ncard_eq_toFinset_card', Finset.card_def,
    eq_comm]

private theorem card_invariants_cells [Fintype α] [Fintype γ] {c : Set α × Set α → α → γ}
    (hc : Surjective c) :
    Nat.card (invariants (cells c)) = 2 ^ (Fintype.card γ).multichoose (Fintype.card α) := by
  classical
  rw [card_invariants (cells_surjective hc), Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose]

/-- The cell of the Venn diagram that an individual falls in. -/
private def cell (p : Set α × Set α) (x : α) : Prop × Prop := (x ∈ p.1, x ∈ p.2)

open Classical in
/-- The cell of the Venn diagram that an individual falls in, with the two cells outside the
restrictor identified. -/
private noncomputable def restrictorCell (p : Set α × Set α) (x : α) : Option Prop :=
  if x ∈ p.1 then some (x ∈ p.2) else none

private theorem cell_surjective : Surjective (cell (α := α)) :=
  fun f ↦ ⟨({x | (f x).1}, {x | (f x).2}), rfl⟩

private theorem restrictorCell_surjective : Surjective (restrictorCell (α := α)) :=
  fun f ↦ ⟨({x | (f x).isSome}, {x | f x = some True}), by
    funext x; rcases h : f x with _ | p <;> simp [restrictorCell, h]⟩

private theorem mem_invariants_cell_iff [Fintype α] :
    d ∈ invariants (cells cell) ↔ d.QuantityInvariant := by
  rw [quantityInvariant_iff_forall_ncard_eq, mem_invariants]
  refine forall₄_congr fun A B A' B' ↦ ?_
  simp only [cells_eq_cells_iff, cell, Prod.forall, Prop.forall, Prod.mk.injEq, eq_iff_iff,
    iff_true, iff_false, Set.compl_union, Set.sdiff_eq, Set.inter_comm B, Set.inter_comm B']
  exact ⟨fun h h₁ h₂ h₃ h₄ ↦ h ⟨⟨h₄, h₃⟩, h₂, h₁⟩, fun h ⟨⟨h₄, h₃⟩, h₂, h₁⟩ ↦ h h₁ h₂ h₃ h₄⟩

private theorem mem_invariants_restrictorCell_iff [Fintype α] :
    d ∈ invariants (cells restrictorCell) ↔ d.Conservative ∧ d.QuantityInvariant := by
  rw [← mem_invariants_ncard_iff, mem_invariants, mem_invariants]
  refine forall₄_congr fun A B A' B' ↦ imp_congr_left ?_
  have out (X Y : Set α) : {x | restrictorCell (X, Y) x = none} = Xᶜ := by
    ext; simp [restrictorCell]
  have sdiff (X Y : Set α) : {x | restrictorCell (X, Y) x = some False} = X \ Y := by
    ext; simp [restrictorCell]
  have inter (X Y : Set α) : {x | restrictorCell (X, Y) x = some True} = X ∩ Y := by
    ext; simp [restrictorCell]
  rw [cells_eq_cells_iff, Option.forall, Prop.forall, out, out, sdiff, sdiff, inter, inter,
    Prod.mk.injEq]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' B'
  have := Set.ncard_add_ncard_compl A
  have := Set.ncard_add_ncard_compl A'
  omega

/-- On a universe of `n` individuals there are `2 ^ (n + 3).choose 3` quantity-invariant determiner
denotations. -/
theorem card_quantityInvariant [Finite α] :
    Nat.card {d : Det α // d.QuantityInvariant} = 2 ^ (Nat.card α + 3).choose 3 := by
  have := Fintype.ofFinite α
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_invariants_cell_iff.symm)).trans ?_
  refine (card_invariants_cells cell_surjective).trans ?_
  rw [Nat.multichoose_eq, Nat.card_eq_fintype_card, ← Nat.choose_symm_add]
  simp [add_comm]

/-- On a universe of `n` individuals there are `2 ^ (n + 2).choose 2` conservative,
quantity-invariant determiner denotations ([van-benthem-1984]). -/
theorem card_conservative_and_quantityInvariant [Finite α] :
    Nat.card {d : Det α // d.Conservative ∧ d.QuantityInvariant} =
      2 ^ (Nat.card α + 2).choose 2 := by
  have := Fintype.ofFinite α
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    mem_invariants_restrictorCell_iff.symm)).trans ?_
  refine (card_invariants_cells restrictorCell_surjective).trans ?_
  rw [Nat.multichoose_eq, Nat.card_eq_fintype_card, ← Nat.choose_symm_add]
  simp [add_comm]

end Quantifier.Det
