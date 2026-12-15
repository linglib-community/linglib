/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Prosody.Syllable
public import Linglib.Core.Data.RoseTree.Licensed
public import Mathlib.Order.Cover
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# The prosodic hierarchy

A prosodic tree groups a string of syllables into nested constituents, each of a category drawn
from a linearly ordered hierarchy: syllable below foot below prosodic word below phonological
phrase below intonational phrase. A node is labelled by its category and by a mark, whatever else
the representation records there. The weight of a syllable is a mark, and so is prominence: a
metrical tree adds the strong–weak labelling of [liberman-prince-1977].

A tree is a well-formed constituent when its terminals are the nodes of the lowest category and
no node immediately dominates a node of a higher category than its own.

## Main definitions

* `Prosody.Level`: the categories σ < f < ω < φ < ι.
* `Prosody.Label`: the label of a node, a category and a mark.
* `Prosody.Tree`, `Prosody.MetricalTree`: trees marked with syllable weight, and with weight and
  prominence.
* `Prosody.IsConstituent`: the well-formed constituents of a level.

## Implementation notes

* Labels and well-formedness take the categories and the marks as parameters, the lowest
  category in the role of the syllable, so theories that differ in their categories share them.
  The clitic group and the phonological utterance of [nespor-vogel-1986] are not among the
  categories of `Level`.
* A prosodic tree is an ordered rose tree, so it is rooted and No-Tangling holds by construction.
  It is the carrier of candidates for violable constraints, so it includes structures that are
  not well formed, such as a phrase under a word.
* [selkirk-1996] and [ito-mester-2009] hold two conditions inviolable, that no category dominates
  a higher one and that every category above the lowest dominates one of the next level down.
  Well-formedness asks the first and, of the second, only that a node above the lowest level have
  a daughter. The constraint `headedness` is the whole of the second, since a tableau may list a
  word over a bare syllable as a candidate.
* Recursion and level skipping are well formed, as in the recursive prosodic word of
  [ito-mester-2003]; the constraints `nonrecursivity` and `exhaustivity` count them.
* A strong–weak mark says whether a node heads its mother, so a node with no strong daughter
  or with several is representable; the mark on a root says nothing.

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

/-! ### Labels and trees -/

/-- The label of a node of a prosodic tree: its category `level` and its `mark`. -/
structure Label (L : Type*) (M : Type*) where
  /-- The category of the node. -/
  level : L
  /-- What else the representation records at the node. -/
  mark : M
  deriving DecidableEq, Repr

namespace Label

variable {L M : Type*}

/-- Whether a node with a strong–weak mark heads its mother. -/
def isHead {W : Type*} (a : Label L (W × Bool)) : Bool := a.mark.2

/-- The mora weight of a σ node; `none` for non-σ nodes. -/
def weight? (a : Label Level Syllable.Weight) : Option Syllable.Weight :=
  if a.level = .syl then some a.mark else none

/-- A node labelled `a` may have daughters labelled `ks` when it has none exactly if it is of the
lowest level, and has none of a higher level than its own. -/
def Licenses [LE L] [OrderBot L] (a : Label L M) (ks : List (Label L M)) : Prop :=
  (ks = [] ↔ a.level = ⊥) ∧ ∀ k ∈ ks, k.level ≤ a.level

instance [LinearOrder L] [OrderBot L] (a : Label L M) (ks : List (Label L M)) :
    Decidable (a.Licenses ks) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Label

/-- A prosodic tree is an ordered rose tree whose nodes are marked with syllable weight; ordered
children give No-Tangling by construction. -/
abbrev Tree := RoseTree (Label Level Syllable.Weight)

/-- A metrical tree is a prosodic tree whose nodes are also marked strong or weak
([liberman-prince-1977]). -/
abbrev MetricalTree := RoseTree (Label Level (Syllable.Weight × Bool))

/-- The label of a node of a metrical tree: its level, its weight and its strong–weak mark. -/
abbrev MetricalTree.Label := Prosody.Label Level (Syllable.Weight × Bool)

/-- A syllable leaf of weight `w`. -/
abbrev Tree.σ (w : Syllable.Weight := 0) : Tree := .node ⟨.syl, w⟩ []

/-- A foot node over `cs`. -/
abbrev Tree.ft (cs : List Tree) : Tree := .node ⟨.ft, 0⟩ cs

/-- A prosodic-word (ω) node over `cs`. -/
abbrev Tree.om (cs : List Tree) : Tree := .node ⟨.om, 0⟩ cs

/-- A phonological-phrase (φ) node over `cs`. -/
abbrev Tree.ph (cs : List Tree) : Tree := .node ⟨.ph, 0⟩ cs

/-- An intonational-phrase (ι) node over `cs`. -/
abbrev Tree.iota (cs : List Tree) : Tree := .node ⟨.iota, 0⟩ cs

namespace MetricalTree

/-- A syllable leaf of weight `w`, strong when `h`. -/
abbrev σ (w : Syllable.Weight := 0) (h : Bool := false) : MetricalTree := .node ⟨.syl, w, h⟩ []

/-- A foot node over `cs`, strong when `h`. -/
abbrev ft (h : Bool) (cs : List MetricalTree) : MetricalTree := .node ⟨.ft, 0, h⟩ cs

/-- A prosodic-word (ω) node over `cs`, strong when `h`. -/
abbrev om (h : Bool) (cs : List MetricalTree) : MetricalTree := .node ⟨.om, 0, h⟩ cs

/-- A phonological-phrase (φ) node over `cs`, strong when `h`. -/
abbrev ph (h : Bool) (cs : List MetricalTree) : MetricalTree := .node ⟨.ph, 0, h⟩ cs

/-- An intonational-phrase (ι) node over `cs`. -/
abbrev iota (cs : List MetricalTree) : MetricalTree := .node ⟨.iota, 0, false⟩ cs

end MetricalTree

/-! ### Well-formed constituents -/

variable {L M : Type*}

/-- A well-formed prosodic constituent of the level `ℓ` is a tree rooted in an `ℓ`-node whose
terminals are its nodes of the lowest level and in which no node immediately dominates a higher
level. -/
@[mk_iff]
structure IsConstituent [LE L] [OrderBot L] (ℓ : L) (t : RoseTree (Label L M)) : Prop where
  /-- The root is of the level. -/
  level_eq : t.value.level = ℓ
  /-- Every node dominates what its label allows. -/
  licensed : t.Licensed Label.Licenses

instance [LinearOrder L] [OrderBot L] (ℓ : L) (t : RoseTree (Label L M)) :
    Decidable (IsConstituent ℓ t) :=
  decidable_of_iff' _ (isConstituent_iff ℓ t)

namespace IsConstituent

variable [LE L] [OrderBot L] {ℓ : L} {t c : RoseTree (Label L M)}

/-- The daughters of a well-formed constituent are well formed. -/
theorem of_mem_children (h : IsConstituent ℓ t) (hc : c ∈ t.children) :
    IsConstituent c.value.level c :=
  ⟨rfl, h.licensed.of_isSubtree (.of_mem_children hc)⟩

theorem children_eq_nil_iff (h : IsConstituent ℓ t) : t.children = [] ↔ ℓ = ⊥ := by
  simpa [h.level_eq] using (h.licensed t (.refl t)).1

theorem level_le_of_mem_children (h : IsConstituent ℓ t) (hc : c ∈ t.children) :
    c.value.level ≤ ℓ :=
  h.level_eq ▸ (h.licensed t (.refl t)).2 _ (List.mem_map_of_mem hc)

end IsConstituent

end Prosody
