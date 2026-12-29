/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Licensed
public import Mathlib.Order.Cover
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# The prosodic hierarchy

A *prosodic tree* groups a string of syllables into nested constituents, each of a category drawn
from a linearly ordered hierarchy, with syllable below foot below prosodic word below phonological
phrase below intonational phrase. Its nodes are labelled by their categories, and its terminals are
the syllables. A *metrical tree* adds the strong–weak labelling of Liberman and Prince, and
forgetting that labelling recovers the grouping.

A tree is a well-formed constituent if its terminals are the nodes of the lowest category and no
node immediately dominates a node of a higher category than its own.

## Main definitions

* `Prosody.Level`: the categories σ < f < ω < φ < ι.
* `Prosody.Tree`: the trees of categories.
* `Prosody.MetricalTree`: the trees whose nodes are also marked strong or weak.
* `Prosody.MetricalTree.constituency`: the grouping of a metrical tree.
* `Prosody.IsConstituent`: the well-formed constituents of a level.

## Implementation notes

* A tree carries its categories and nothing else, since the constraints on prosodic domination read
  nothing else. A representation that records more at its nodes, as a metrical tree records
  prominence, is a tree over other labels, and is scored on the tree of its categories, its
  `RoseTree.map` along the category of a label. Syllable weight is a property of syllables and is
  not recorded at the nodes; `Foot` and `Footing` take the type of syllables as a parameter.
* Well-formedness takes the categories as a parameter, the lowest category in the role of the
  syllable, so theories that differ in their categories share it. The clitic group and the
  phonological utterance of [nespor-vogel-1986] are not among the categories of `Level`.
* A prosodic tree is an ordered rose tree, so it is rooted and No-Tangling holds by construction. It
  is the carrier of candidates for violable constraints, so it includes structures that are not well
  formed, such as a phrase under a word.
* [selkirk-1996] and [ito-mester-2009] hold two conditions inviolable, that no category dominates a
  higher one and that every category above the lowest dominates one of the next level down.
  Well-formedness asks the first and, of the second, only that a node above the lowest level have a
  daughter. The constraint `headedness` is the whole of the second, since a tableau may list a word
  over a bare syllable as a candidate.
* Recursion and level skipping are well formed, as in the recursive prosodic word of
  [ito-mester-2003]; the constraints `nonrecursivity` and `exhaustivity` count them.
* A strong–weak mark says whether a node heads its mother, so a node with no strong daughter or with
  several is representable; the mark on a root says nothing.

## References

* [selkirk-1980]
* [liberman-prince-1977]
* [nespor-vogel-1986]
* [selkirk-1996]
* [ito-mester-2003]
* [ito-mester-2009]
-/

@[expose] public section

namespace Prosody

/-! ### Categories -/

/-- The levels of the prosodic hierarchy, linearly ordered σ < f < ω < φ < ι. Syllable, stress
foot, and prosodic word are the prosodic categories of [selkirk-1980]. -/
inductive Level
  | syl | ft | om | ph | iota
  deriving DecidableEq, Fintype, Repr

namespace Level

instance : LinearOrder Level := LinearOrder.lift' Level.ctorIdx (by decide)

instance : OrderBot Level where
  bot := syl
  bot_le := by decide

@[simp] theorem bot_eq : (⊥ : Level) = syl := rfl

instance : DecidableRel (α := Level) (· ⋖ ·) := fun a b ↦
  inferInstanceAs (Decidable (a < b ∧ ∀ c, a < c → ¬c < b))

theorem ft_covBy_om : ft ⋖ om := by decide

theorem om_covBy_ph : om ⋖ ph := by decide

theorem ph_covBy_iota : ph ⋖ iota := by decide

end Level

/-! ### Trees -/

/-- A prosodic tree is an ordered rose tree of categories. -/
abbrev Tree := RoseTree Level

namespace Tree

/-- A syllable. -/
abbrev σ : Tree := .node .syl []

/-- A foot node over `cs`. -/
abbrev ft (cs : List Tree) : Tree := .node .ft cs

/-- A prosodic-word (ω) node over `cs`. -/
abbrev om (cs : List Tree) : Tree := .node .om cs

/-- A phonological-phrase (φ) node over `cs`. -/
abbrev ph (cs : List Tree) : Tree := .node .ph cs

/-- An intonational-phrase (ι) node over `cs`. -/
abbrev iota (cs : List Tree) : Tree := .node .iota cs

end Tree

/-- The label of a node of a metrical tree: its category and whether it is strong. -/
structure MetricalTree.Label where
  /-- The category of the node. -/
  level : Level
  /-- Whether the node is strong, the head of its mother. -/
  isHead : Bool
  deriving DecidableEq, Repr

/-- A metrical tree is a prosodic tree whose nodes are also marked strong or weak
([liberman-prince-1977]). -/
abbrev MetricalTree := RoseTree MetricalTree.Label

namespace MetricalTree

/-- A syllable, strong when `h`. -/
abbrev σ (h : Bool := false) : MetricalTree := .node ⟨.syl, h⟩ []

/-- A foot node over `cs`, strong when `h`. -/
abbrev ft (h : Bool) (cs : List MetricalTree) : MetricalTree := .node ⟨.ft, h⟩ cs

/-- A prosodic-word (ω) node over `cs`, strong when `h`. -/
abbrev om (h : Bool) (cs : List MetricalTree) : MetricalTree := .node ⟨.om, h⟩ cs

/-- A phonological-phrase (φ) node over `cs`, strong when `h`. -/
abbrev ph (h : Bool) (cs : List MetricalTree) : MetricalTree := .node ⟨.ph, h⟩ cs

/-- An intonational-phrase (ι) node over `cs`. -/
abbrev iota (cs : List MetricalTree) : MetricalTree := .node ⟨.iota, false⟩ cs

/-- The grouping of a metrical tree, its strong–weak marks forgotten. -/
def constituency (t : MetricalTree) : Tree := t.map Label.level

end MetricalTree

/-! ### Well-formed constituents -/

variable {L : Type*}

/-- A node of the level `a` may have daughters of the levels `ks` when it has none exactly if `a`
is the lowest level, and none of them is higher than `a`. -/
def Licenses [LE L] [OrderBot L] (a : L) (ks : List L) : Prop :=
  (ks = [] ↔ a = ⊥) ∧ ∀ k ∈ ks, k ≤ a

instance [LinearOrder L] [OrderBot L] (a : L) (ks : List L) : Decidable (Licenses a ks) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A well-formed prosodic constituent of the level `ℓ` is a tree rooted in an `ℓ`-node whose
terminals are its nodes of the lowest level and in which no node immediately dominates a higher
level. -/
@[mk_iff]
structure IsConstituent [LE L] [OrderBot L] (ℓ : L) (t : RoseTree L) : Prop where
  /-- The root is of the level. -/
  level_eq : t.value = ℓ
  /-- Every node dominates what its level allows. -/
  licensed : t.Licensed Licenses

instance [LinearOrder L] [OrderBot L] (ℓ : L) (t : RoseTree L) :
    Decidable (IsConstituent ℓ t) :=
  decidable_of_iff' _ (isConstituent_iff ℓ t)

namespace IsConstituent

variable [LE L] [OrderBot L] {ℓ : L} {t c : RoseTree L}

/-- The daughters of a well-formed constituent are well formed. -/
theorem of_mem_children (h : IsConstituent ℓ t) (hc : c ∈ t.children) :
    IsConstituent c.value c :=
  ⟨rfl, h.licensed.of_isSubtree (.of_mem_children hc)⟩

theorem children_eq_nil_iff (h : IsConstituent ℓ t) : t.children = [] ↔ ℓ = ⊥ := by
  simpa [h.level_eq] using (h.licensed t (.refl t)).1

theorem level_le_of_mem_children (h : IsConstituent ℓ t) (hc : c ∈ t.children) :
    c.value ≤ ℓ :=
  h.level_eq ▸ (h.licensed t (.refl t)).2 _ (List.mem_map_of_mem hc)

end IsConstituent

end Prosody
