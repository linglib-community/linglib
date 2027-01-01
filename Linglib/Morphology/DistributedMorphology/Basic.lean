module

public import Linglib.Syntax.Minimalist.Category
public import Linglib.Syntax.ConstituentStructure
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Finset.Basic

/-!
# Distributed Morphology

Distributed Morphology builds words in the syntax and supplies their forms late. The syntax combines
abstract morphemes: roots, which have no category, and functional morphemes, bundles of features,
which bear the categories of the syntax, among them the categorizers *n*, *v*, and *a* with one of
which every root combines. Head movement and the operations after syntax gather a root and the heads
above it into a complex head, and Vocabulary Insertion realizes its terminals, choosing among
Vocabulary Items by the Subset Principle.

A complex head is a root with the heads adjoined above it, innermost first. The root may be an index
with no form, on the view that roots are inserted late like every other morpheme, or a morpheme
whose exponent is already supplied, on the view that a root brings its phonology into the syntax.

## Main definitions

* `DistributedMorphology.Root`: a root, individuated by an index alone.
* `DistributedMorphology.Cat`: the category of a terminal, a root's or a functional head's.
* `DistributedMorphology.ComplexHead`: a root with the heads adjoined above it.
* `DistributedMorphology.ComplexHead.word`: the complex head after some steps of Merger.

## Implementation notes

The operations on complex heads are in their own files: Vocabulary Items and the Subset Principle in
`VocabularyInsertion/Basic.lean`, Vocabulary Insertion as a realization in `Realization.lean`, the
contexts rules read in `Neighborhood.lean`, the last cycle of a complex head in `Locality.lean`, the
locality of allomorphy across phrases in `PhrasalLocality.lean`, the configurations in which a Root
is categorized in `RootCategorization.lean`, gender on *n* in `Gender.lean`, and contextual meaning
in `Allosemy.lean`. The orders a complex head allows for its terminals are those of affixes attached
to a root, in `Morphology/Morph/Attach.lean`.

## References

* [halle-marantz-1993]
* [harley-2014]
* [embick-2015]
* [baker-1985]
* [kalin-bjorkman-etal-2026]
-/

@[expose] public section

namespace DistributedMorphology

/-! ### Roots and categories -/

/-- A root is individuated by an arbitrary index alone, with deliberately no form or meaning, and
receives its form at Vocabulary Insertion. A different object from the comparative-concept root
`Morphology.Distributional.IsRoot`, which is a contentful morph. -/
@[ext]
structure Root where
  /-- The individuating index. -/
  index : Nat
  deriving DecidableEq, Repr

/-- Roots are their indices and nothing more. -/
def Root.equivNat : Root ≃ ℕ where
  toFun := Root.index
  invFun := Root.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The root inventory is unbounded, an open class. -/
instance : Infinite Root := Root.equivNat.infinite_iff.mpr inferInstance

/-- The category of a terminal of the syntax: a root, which has none of the syntax's categories, a
head of one of them, the categorizers `Minimalist.Cat.n`, `Minimalist.Cat.v`, and `Minimalist.Cat.a`
among them, or a functional head that its source leaves unnamed, written F. -/
inductive Cat
  | root
  | head (c : Minimalist.Cat)
  | f
  deriving DecidableEq, Repr

/-! ### Complex heads -/

/-- A complex head is a root with the heads adjoined above it, innermost first. -/
structure ComplexHead (R H : Type*) where
  /-- The root. -/
  root : R
  /-- The heads above the root, innermost first. -/
  heads : List H
  deriving DecidableEq, Repr

namespace ComplexHead

variable {R H : Type*} (s : ComplexHead R H)

/-- The complex head after `k` steps of Merger, the root with the first `k` heads. The remaining
heads are realized periphrastically. -/
def word (k : ℕ) : ComplexHead R H := ⟨s.root, s.heads.take k⟩

theorem heads_word_isPrefix (k : ℕ) : (s.word k).heads <+: s.heads := List.take_prefix k s.heads

theorem mem_word_of_le {k : ℕ} {i j : Fin s.heads.length} (hji : j ≤ i)
    (hi : (i : ℕ) < k) : (j : ℕ) < k := lt_of_le_of_lt hji hi

section ConstituentStructure

variable {P : Type*} (zero : H → Prop) [DecidablePred zero]

/-- The constituent structure of a complex head, read for meaning, is the root under its heads, each
a sister of what is below it, with the heads `zero` holds of pruned. There is none when every head
is pruned. -/
def toConstituentStructure? : Option (ConstituentStructure Unit (R ⊕ H)) :=
  match s.heads.filter (¬ zero ·) with
  | [] => none
  | hs => some (hs.foldl (fun t h ↦ .binary () t (.leaf (.inr h))) (.leaf (.inl s.root)))

/-- The constituent structure of a complex head with `p` adjoined to its `k`th head. There is none
when that head is pruned, the adjunct then having no host. -/
def adjoinedConstituentStructure? (k : ℕ) (p : P) :
    Option (ConstituentStructure Unit (P ⊕ R ⊕ H)) :=
  match (s.heads.take k).getLast? with
  | none => none
  | some h =>
    if zero h then none
    else some <| ((s.heads.drop k).filter (¬ zero ·)).foldl
      (fun t h ↦ .binary () t (.leaf (.inr (.inr h))))
      (.binary () (.leaf (.inl p))
        (((s.heads.take k).filter (¬ zero ·)).foldl
          (fun t h ↦ .binary () t (.leaf (.inr (.inr h)))) (.leaf (.inr (.inl s.root)))))

end ConstituentStructure

end ComplexHead

end DistributedMorphology
