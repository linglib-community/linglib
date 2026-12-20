module

public import Linglib.Data.Examples.Schwarz2009
public import Linglib.Semantics.Reference.Description

/-!
# Schwarz (2009): Two Types of Definites in Natural Language

German contracts a preposition with the definite article in some uses, *im*, and not in others,
*in dem*. Schwarz takes the two forms for two articles. The weak article denotes the only
individual with the noun's property in a situation, the uniqueness definite of the library, and
the strong article takes an index besides and denotes the only such individual identical to the
value of the index, the anaphoric definite.

A definite can be bridged to an antecedent in two ways, and each article has one of them. The
crisper of a fridge mentioned before takes the weak article. Its noun is relational, and a
type-shifter closes the relatum existentially within the situation; where being a part of a whole
in a situation puts the part in every smaller situation that holds the whole, the shifted noun
asks only that the whole be in the situation. The author of a novel mentioned before takes the
strong article in a second meaning, on which the index is the relatum of the noun and not the
referent. The first meaning is the second at the relation of identity within the noun's property,
and the second is a possessive with the antecedent as possessor. The identity to the index makes
uniqueness idle in the first meaning, which is a variable restricted to the noun's property, and
not in the second, which has no value where the antecedent has two authors.

The examples are checked on models built from what each row records. A noun with one satisfier or
two gives the weak article a value exactly where the row is acceptable, and the strong article
with an antecedent a value either way. A relational noun whose referent is in the situation
exactly when it is a part of the relatum gives the shifted weak article a value exactly where
the row is acceptable, and the relational strong article a value where the antecedent is the
relatum of a producer noun.

## Implementation notes

Individuals and situations are two types, and `In x s` says that the individual `x` is part of
the situation `s`. The meaning of the relational strong article is formalized as the only
individual standing in the noun's relation to the value of the index at the situation.
Assignments are total, so an example without an antecedent has no model here.

## TODO

* The strong article has a value in part-whole bridging on these definitions, and the examples
  mark it unacceptable there; the rows of that cell, and those of the strong article without an
  antecedent, are not paired with a prediction.
* Topic situations, the covarying readings and the larger situation uses.

## References

* [schwarz-2009]
-/

@[expose] public section

namespace Schwarz2009

open Definite Quantifier

variable {E S Ctx : Type*}

/-! ### The weak article -/

-- (184b), (185): the Russellian article is true where the lifted Fregean one is.
theorem the_iff_toTrivalent_eq_true (P : S → Set E) (Q : E → S → Prop) (s s' : S) :
    Det.the (P s) {x | Q x s'} ↔
      (unique fun (_ : Unit) (_ : S) ↦ P s).toTrivalent Q () s' = .true :=
  Det.the_iff_exists_mem_iota.trans
    (toTrivalent_eq_true_iff (nd := unique fun (_ : Unit) (_ : S) ↦ P s) (scope := Q)).symm

/-! ### Part-whole bridging -/

section Pi

variable (In : E → S → Prop) (R : E → S → Set E) {s : S} {x : E} {c : Ctx}

/-- (255a): the type-shifter Π makes a property of a relational noun, the individuals of a
situation that stand in the relation to an individual of the situation. `R y s` holds the
individuals that stand in the relation to `y` at `s`. -/
def Pi (s : S) : Set E := {x | In x s} ∩ ⋃ y ∈ {y | In y s}, R y s

variable {In R}

theorem mem_Pi : x ∈ Pi In R s ↔ ∃ y, x ∈ R y s ∧ In x s ∧ In y s :=
  ⟨fun ⟨hx, hU⟩ ↦ let ⟨y, hy, hR⟩ := Set.mem_iUnion₂.1 hU; ⟨y, hR, hx, hy⟩,
    fun ⟨y, hR, hx, hy⟩ ↦ ⟨hx, Set.mem_iUnion₂.2 ⟨y, hy, hR⟩⟩⟩

/-- (254), (256): where a part of a whole is in every smaller situation that holds the whole, the
shifted noun asks only that the whole be in the situation. -/
theorem Pi_eq_of_forall_le [Preorder S]
    (h : ∀ x y s, x ∈ R y s → ∀ s' ≤ s, In y s' → In x s') (s : S) :
    Pi In R s = ⋃ y ∈ {y | In y s}, R y s :=
  Set.inter_eq_right.2 fun x hx ↦
    let ⟨y, hy, hR⟩ := Set.mem_iUnion₂.1 hx
    h x y s hR s le_rfl hy

-- A producer outside the situation leaves the weak article without a value.
theorem unique_Pi_eq_none (h : ∀ y, ∀ x ∈ R y s, ¬ In x s) :
    unique (fun _ : Ctx ↦ Pi In R) c s = Part.none :=
  Part.eq_none_iff.2 fun x hx ↦
    let ⟨y, hR, hIn, _⟩ := mem_Pi.1 (mem_unique.1 hx).1
    h y x hR hIn

end Pi

/-! ### The strong article -/

section Strong

variable {R : E → S → Set E} {d : ℕ} {g : ℕ → E} {s : S}

/-- (309): the relational strong article denotes the only individual that stands in the noun's
relation to the value of the index. -/
noncomputable def relational (R : E → S → Set E) (d : ℕ) : Definite (ℕ → E) S E :=
  unique fun g s ↦ R (g d) s

/-- The relational strong article has a value exactly where one individual stands in the relation
to the antecedent, so uniqueness is not idle as it is in the anaphoric use. -/
theorem relational_dom : (relational R d g s).Dom ↔ ∃! x, x ∈ R (g d) s :=
  unique_dom

/-- The anaphoric meaning of the strong article is its relational meaning at identity within the
noun's property. -/
theorem anaphoric_eq_relational (P : S → Set E) (d : ℕ) :
    anaphoric (fun _ ↦ P) d = relational (fun y s ↦ P s ∩ {y}) d :=
  rfl

/-- The relational strong article is the possessive with the antecedent as possessor. -/
theorem relational_eq_possessive (R : E → S → Set E) (d : ℕ) :
    relational R d =
      possessive (fun _ _ ↦ Set.univ) (fun g _ ↦ g d) fun _ s y x ↦ x ∈ R y s :=
  congrArg unique <| funext₂ fun _ _ ↦ (Set.univ_inter _).symm

/-- The anaphoric strong article is a variable restricted to the noun's property. -/
theorem anaphoric_eq_var (P : (ℕ → E) → S → Set E) (d : ℕ) (g : ℕ → E) (s : S) :
    anaphoric P d g s = var d (P g s) g s :=
  Part.ext fun _ ↦ mem_anaphoric.trans <| (and_congr_right fun _ ↦ eq_comm).trans mem_var.symm

end Strong

/-! ### The examples -/

section Data

open Examples

/-- A noun with one satisfier or with two. -/
def satisfiers : Unique → Set Bool
  | .yes => {true}
  | .no => Set.univ

theorem unique_satisfiers_dom (u : Unique) (g : ℕ → Bool) :
    (unique (fun _ _ ↦ satisfiers u) g ()).Dom ↔ u = .yes := by
  cases u
  · exact iff_of_true (unique_dom.2 ⟨true, rfl, fun _ h ↦ h⟩) rfl
  · exact iff_of_false (fun h ↦ let ⟨_, _, hu⟩ := unique_dom.1 h
      Bool.noConfusion ((hu true trivial).trans (hu false trivial).symm)) (by decide)

theorem anaphoric_satisfiers_dom (u : Unique) :
    (anaphoric (fun _ _ ↦ satisfiers u) 0 (fun _ ↦ true) ()).Dom :=
  anaphoric_dom.2 (by cases u <;> simp [satisfiers])

/-- The weak article has a value on a noun exactly where the example is acceptable: where the
noun has one satisfier. -/
theorem weak_dom_iff_acceptable (g : ℕ → Bool) (x : Example) (hx : x.article = some .weak)
    (hr : x.relation = none) :
    ∀ u, x.unique = some u →
      ((unique (fun _ _ ↦ satisfiers u) g ()).Dom ↔ x.datum.judgment = .acceptable) := by
  simp only [unique_satisfiers_dom]
  revert x
  decide

/-- The strong article with an antecedent has a value, and the example is acceptable, whether
the noun has one satisfier or two. -/
theorem strong_dom_and_acceptable (x : Example) (hx : x.article = some .strong)
    (ha : x.antecedent = some .yes) :
    ∀ u, x.unique = some u →
      (anaphoric (fun _ _ ↦ satisfiers u) 0 (fun _ ↦ true) ()).Dom ∧
        x.datum.judgment = .acceptable := by
  simp only [anaphoric_satisfiers_dom, true_and]
  revert x
  decide

/-- The referent `true` of a relational noun is in the situation where it is a part of its
relatum `false`, which is in the situation. -/
def InSituation : Relation → Bool → Unit → Prop
  | .part, _, _ => True
  | .nonPart, x, _ => x = false

/-- The relational noun relates `true` to `false`. -/
def referentOf : Bool → Unit → Set Bool := fun y _ ↦ {x | y = false ∧ x = true}

theorem unique_Pi_dom (r : Relation) (g : ℕ → Bool) :
    (unique (fun _ : ℕ → Bool ↦ Pi (InSituation r) referentOf) g ()).Dom ↔ r = .part := by
  cases r
  · exact iff_of_true (Part.dom_iff_mem.2 ⟨true, mem_unique.2
      ⟨mem_Pi.2 ⟨false, ⟨rfl, rfl⟩, trivial, trivial⟩,
        fun _ hy ↦ let ⟨_, hR, _⟩ := mem_Pi.1 hy; hR.2⟩⟩) rfl
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    rw [unique_Pi_eq_none (In := InSituation .nonPart) (R := referentOf) (s := ())
      fun _ x hx (hIn : x = false) ↦ Bool.noConfusion (hx.2.symm.trans hIn)] at h
    exact h

theorem relational_referentOf_dom : (relational referentOf 0 (fun _ ↦ false) ()).Dom :=
  relational_dom.2 ⟨true, ⟨rfl, rfl⟩, fun _ h ↦ h.2⟩

/-- The weak article has a value on a shifted relational noun exactly where the example is
acceptable: where the referent is a part of its relatum. -/
theorem weak_Pi_dom_iff_acceptable (g : ℕ → Bool) (x : Example) (hx : x.article = some .weak) :
    ∀ r, x.relation = some r →
      ((unique (fun _ : ℕ → Bool ↦ Pi (InSituation r) referentOf) g ()).Dom ↔
        x.datum.judgment = .acceptable) := by
  simp only [unique_Pi_dom]
  revert x
  decide

/-- The relational strong article has a value, and the example is acceptable, where the
antecedent is the relatum of a producer noun. -/
theorem relational_dom_and_acceptable (x : Example) (hx : x.article = some .strong)
    (ha : x.antecedent = some .relatum) (hr : x.relation = some .nonPart) :
    (relational referentOf 0 (fun _ ↦ false) ()).Dom ∧ x.datum.judgment = .acceptable := by
  refine ⟨relational_referentOf_dom, ?_⟩
  revert x
  decide

end Data

end Schwarz2009
