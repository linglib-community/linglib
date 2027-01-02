/-
Copyright (c) 2027 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Basic
public import Linglib.Syntax.Minimalist.Workspace.Cut

/-!
# Binders for moved terms

A term that merges again binds the position it has left. Interpretation reads this off a
constituent structure in which the lower position is a trace and the sister of the higher one is
under a binder with the index of the trace. Here that structure is computed from a planar object
some of whose leaves are marks. A mark stands where a term is found that is not interpreted there,
and its label `i` is the index of a trace for the term `t i`.

At each Merge, a daughter binds the marks for it that are still unbound in its sister. A mark can
itself bind marks with another label, so movement may go in several steps: an intermediate position
is a trace for the position above it and binds the one below. Two marks for one term may have
different labels, and so traces of different types. A pronoun bound by an operator is a mark too,
since pronouns and traces are interpreted alike.

## Main definitions

* `Minimalist.PlanarSyntacticObject.toCut`: the cut that a planar object with marks describes.
* `Minimalist.PlanarSyntacticObject.Binds`: an object binds the marks with a label in its sister.
* `Minimalist.PlanarSyntacticObject.unbound`: the marks of an object whose term has not merged
  again.
* `Minimalist.PlanarSyntacticObject.withBinders`: the constituent structure of an object with
  marks, with a binder where a term merges again.

## Main results

* `Minimalist.PlanarSyntacticObject.withBinders_map_inl`: without marks, it is the constituent
  structure of the planar object.

## Implementation notes

A term is identified with its occurrences, so two terms with the same leaves bind each other's
marks. Where the leaves of an object are distinct this does not arise.

A mark does not bind marks with its own label. Abstraction over the index of a trace whose result
applies to that same trace changes nothing, and two pronouns with one binder may be sisters.

If a term has unbound marks with two labels in its sister, the sister is put under a binder for
each.

## References

* [heim-kratzer-1998]
* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist.PlanarSyntacticObject

variable {α : Type*} {ι : Type} (t : ι → SyntacticObject α)

/-- The cut that a planar object with marks describes, where a mark `i` is on the term `t i`. -/
def toCut (p : PlanarSyntacticObject (α ⊕ ι)) : Cut α :=
  toSyntacticObject (FreeMagma.map (Sum.map id t) p)

@[simp] theorem toCut_inl (a : α) : toCut t (.of (.inl a)) = SyntacticObject.leaf (.inl a) := rfl

@[simp] theorem toCut_inr (i : ι) : toCut t (.of (.inr i)) = .mark (t i) := rfl

@[simp] theorem toCut_mul (p q : PlanarSyntacticObject (α ⊕ ι)) :
    toCut t (p * q) = toCut t p * toCut t q := rfl

/-- `q` binds the marks `i` in its sister if it is a copy of the term they stand for and is not
itself the mark `i`. -/
def Binds (q : PlanarSyntacticObject (α ⊕ ι)) (i : ι) : Prop :=
  t i = (toCut t q).whole ∧ q ≠ .of (.inr i)

variable [DecidableEq α] [DecidableEq ι]

instance (q : PlanarSyntacticObject (α ⊕ ι)) : DecidablePred (Binds t q) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The marks of an object whose term has not merged again, without repetition. -/
def unbound : PlanarSyntacticObject (α ⊕ ι) → List ι
  | .of (.inl _) => []
  | .of (.inr i) => [i]
  | .mul p q => ((unbound p).filter (¬ Binds t q ·) ++ (unbound q).filter (¬ Binds t p ·)).dedup

/-- The constituent structure of an object with marks. A mark is a trace, and each daughter of a
Merge is under a binder for every unbound mark in it that the other daughter binds. -/
def withBinders :
    PlanarSyntacticObject (α ⊕ ι) → ConstituentStructure (Interpreter.Node ι) (α ⊕ ι)
  | .of x => .leaf x
  | .mul p q => .bin (((unbound t p).filter (Binds t q ·)).foldr .binder (withBinders p))
      (((unbound t q).filter (Binds t p ·)).foldr .binder (withBinders q))

@[simp] theorem unbound_map_inl (p : PlanarSyntacticObject α) :
    unbound t (FreeMagma.map .inl p) = [] := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 p q hp hq =>
    change (List.filter _ (unbound t (FreeMagma.map .inl p)) ++
      List.filter _ (unbound t (FreeMagma.map .inl q))).dedup = []
    rw [hp, hq]; rfl

/-- Without marks, the structure is the constituent structure of the planar object. -/
@[simp] theorem withBinders_map_inl (p : PlanarSyntacticObject α) :
    withBinders t (FreeMagma.map .inl p) = p.toConstituentStructure := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 p q hp hq =>
    change ConstituentStructure.bin
      ((List.filter _ (unbound t (FreeMagma.map .inl p))).foldr _
        (withBinders t (FreeMagma.map .inl p)))
      ((List.filter _ (unbound t (FreeMagma.map .inl q))).foldr _
        (withBinders t (FreeMagma.map .inl q))) = _
    rw [unbound_map_inl, unbound_map_inl, hp, hq]; rfl

end Minimalist.PlanarSyntacticObject
