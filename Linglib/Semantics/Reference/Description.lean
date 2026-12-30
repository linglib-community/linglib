module

public import Linglib.Semantics.Reference.Definiteness
public import Linglib.Core.Data.Part.Iota
public import Linglib.Semantics.Reference.Definite
public import Linglib.Semantics.Possession
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Polarity.Strawson

/-!
# Definite descriptions

A *definite description* denotes the only member of a set of individuals that its restrictor fixes
at a context and a situation. The *uniqueness* definite denotes the only member of the restrictor,
as *the moon* does. The *maximal* definite denotes its largest member, as *the students* denotes the
sum of the students. The *anaphoric* definite denotes the member that an index selects, and the
*possessive* denotes the only member that a possessor stands in a relation to.

The uniqueness definite is the weak article of Schwarz, and the anaphoric definite is the strong
one. The referent of the first covaries with the situation, and that of the second is fixed by the
index.

## Main definitions

* `Definite.unique`, `Definite.maximal`, `Definite.possessive`: the uniqueness, maximal, and
  possessive definites.
* `Definite.ofStrength`: the description that an article of a given strength denotes.
* `Definite.quantifier`: the quantifier of a definite.

## Main results

* `Definite.anaphoric_eq_unique_inter`: the anaphoric definite is the uniqueness definite over the
  restrictor narrowed to its antecedent.
* `Definite.maximal_eq_unique_of_isAntichain`: the maximal definite is the uniqueness definite if no
  member of the restrictor is part of another.
* `Definite.quantifier_unique`: the quantifier of the uniqueness definite is Russell's
  `Quantifier.Det.the`.
* `Definite.strawsonMonotone_and_strawsonAntitone_unique_toTrivalent`,
  `Definite.strawsonAntitone_maximal_toTrivalent`: Strawson monotonicity in the restrictor.

## Implementation notes

The resource situation is an argument of the denotation, as the assignment is. A situation pronoun
that binds it, as Hanink proposes, is composed above the description, as
`fun gs ↦ Definite.unique R g (gs n)`.

A bare noun read by the covert iota and a noun with the weak article differ in form and not in
meaning, as do a demonstrative and the strong article, so each pair is one definite here.
A partial individual is a `Part`, whose domain is the proposition that the individual exists, so the
definedness of a uniqueness definite is unique existence. Coppock and Beaver separate the two. On
their account the article presupposes uniqueness, and existence comes from the type shift that makes
a description an argument.

The uniqueness definite applies `iota` and the maximal definite applies `greatest`. Partee pairs
*iota* with its inverse *ident*, which sends an individual to the property of being it. Properties
are sets here, so *ident* is the singleton `{j}` and needs no name of its own. Sharvy generalizes
the article to individuals ordered by part-of, and Chierchia adopts the generalization. Krifka,
following Link, writes σ for the largest member, which on degrees is Rullmann's maximality operator.
Winter factors σ as a choice function on singletons, here `iota`, after a function that sends a set
to its members that bound it; Bale and Khanjian put the two on different heads. Dale and Reiter's
two conditions on a distinguishing description are those of `mem_iota_inter_insert`.

Indefinites do not denote a partial individual and are not descriptions. The deictic content of a
demonstrative is not part of its description.

## References

* [schwarz-2009]
* [patel-grosz-grosz-2017]
* [hanink-2021]
* [moroney-2021]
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
* [barker-2011]
* [peters-westerstahl-2006]
-/

@[expose] public section

namespace Definite

variable {Ctx W E ι : Type*} {R : Ctx → W → Set E} {c : Ctx} {s : W} {x : E}

/-! ### The uniqueness definite -/

/-- The uniqueness definite over a restrictor denotes the only member of the restrictor at the
context and the situation: the Russellian iota, the weak article of [schwarz-2009]. -/
noncomputable def unique (R : Ctx → W → Set E) : Definite Ctx W E := fun c s ↦ iota (R c s)

/-- The uniqueness definite denotes `x` iff `x` is the unique satisfier of the restrictor at the
situation. -/
@[simp] theorem mem_unique : x ∈ unique R c s ↔ x ∈ R c s ∧ ∀ y ∈ R c s, y = x :=
  mem_iota

/-- The uniqueness definite is defined iff the restrictor has a unique satisfier at the
situation. -/
theorem unique_dom : (unique R c s).Dom ↔ ∃! x, x ∈ R c s :=
  iota_dom

/-! ### The maximal definite -/

section Maximal

variable [PartialOrder E]

/-- The maximal definite over a restrictor denotes the largest member of the restrictor at the
context and the situation, the article of [sharvy-1980]: *the dogs* is the sum of the dogs. -/
noncomputable def maximal (R : Ctx → W → Set E) : Definite Ctx W E :=
  fun c s ↦ greatest (R c s)

@[simp] theorem mem_maximal : x ∈ maximal R c s ↔ IsGreatest (R c s) x :=
  mem_greatest

theorem maximal_dom : (maximal R c s).Dom ↔ ∃ d, IsGreatest (R c s) d :=
  greatest_dom

/-- Where no member of the restrictor is part of another, the maximal definite is the
uniqueness definite. -/
theorem maximal_eq_unique_of_isAntichain (h : IsAntichain (· ≤ ·) (R c s)) :
    maximal R c s = unique R c s :=
  h.greatest_eq_iota

/-- On a restrictor of atoms the maximal definite is the uniqueness definite: *the dog* is the
only dog. -/
theorem maximal_eq_unique_of_forall_isMin (h : ∀ x ∈ R c s, IsMin x) :
    maximal R c s = unique R c s :=
  maximal_eq_unique_of_isAntichain fun _ _ _ hb hne hab ↦ hne (hab.antisymm (h _ hb hab))

end Maximal

/-! ### The anaphoric definite -/

section Anaphoric

variable {R : (ι → E) → W → Set E} {d : ι} {g : ι → E}

/-- The anaphoric definite is the uniqueness definite over the restrictor narrowed to the value of
the index `d`, the strong article of [schwarz-2009]. -/
theorem anaphoric_eq_unique_inter (R : (ι → E) → W → Set E) (d : ι) :
    anaphoric R d = unique fun g s ↦ R g s ∩ {g d} :=
  funext₂ fun _ _ ↦ Part.ext fun _ ↦ mem_anaphoric.trans mem_iota_inter_singleton.symm

/-- Where the antecedent is the only satisfier of the restrictor, the anaphoric definite denotes
as the uniqueness definite. -/
theorem anaphoric_eq_unique_of_forall_eq (h : ∀ y ∈ R g s, y = g d) :
    anaphoric R d g s = unique R g s :=
  (congrFun₂ (anaphoric_eq_unique_inter R d) g s).trans <| congrArg iota <| Set.inter_eq_left.2 h

/-- An article strength realizes the maximal definite over a restrictor for uniqueness, which on
a restrictor of atoms is the uniqueness definite, and the anaphoric definite for familiarity,
`idx` being the anaphoric index. -/
noncomputable def ofStrength [PartialOrder E] (p : Strength) (R : (ι → E) → W → Set E)
    (idx : ι) : Definite (ι → E) W E :=
  match p with
  | .uniqueness => maximal R
  | .familiarity => anaphoric R idx

@[simp] theorem ofStrength_uniqueness [PartialOrder E] (idx : ι) :
    ofStrength .uniqueness R idx = maximal R := rfl

@[simp] theorem ofStrength_familiarity [PartialOrder E] (idx : ι) :
    ofStrength .familiarity R idx = anaphoric R idx := rfl

end Anaphoric

/-! ### The possessive -/

section Possessive

variable {possessor : Ctx → W → E} {rel : Ctx → W → E → E → Prop}

/-- The possessive is the uniqueness definite over the satisfiers of the restrictor that stand in
`rel` to the `possessor`. For possessors that are quantifiers, see `Quantifier.possessive`. -/
noncomputable def possessive (R : Ctx → W → Set E) (possessor : Ctx → W → E)
    (rel : Ctx → W → E → E → Prop) : Definite Ctx W E :=
  unique fun c s ↦ Possession.π (R c s) (fun x ↦ {y | rel c s x y}) (possessor c s)

/-- The possessive denotes `x` iff `x` is the unique satisfier of the restrictor that stands in the
possession relation to the possessor. -/
theorem mem_possessive :
    x ∈ possessive R possessor rel c s ↔
      (x ∈ R c s ∧ rel c s (possessor c s) x) ∧
        ∀ y, y ∈ R c s ∧ rel c s (possessor c s) y → y = x :=
  mem_iota

/-- The possessive is defined iff exactly one satisfier of the restrictor stands in the
possession relation to the possessor. -/
theorem possessive_dom :
    (possessive R possessor rel c s).Dom ↔ ∃! x, x ∈ R c s ∧ rel c s (possessor c s) x :=
  iota_dom

/-- The anaphoric definite is the possessive whose possessor is the antecedent and whose relation
is identity, so anaphora is relational anaphora to the referent itself. -/
theorem anaphoric_eq_possessive (R : (ι → E) → W → Set E) (d : ι) :
    anaphoric R d = possessive R (fun g _ ↦ g d) fun _ _ y x ↦ x = y :=
  anaphoric_eq_unique_inter R d

end Possessive

/-! ### Strawson monotonicity in the restrictor -/

section Strawson

open Presupposition

variable {α : Type*} [Preorder α] {nd : α → Definite Ctx W E} {scope : E → W → Prop}

/-- Predication of a family of definites whose referents agree at comparable parameters is
Strawson upward and Strawson downward entailing in the parameter. -/
theorem strawsonMonotone_and_strawsonAntitone_toTrivalent
    (h : ∀ ⦃a b⦄, a ≤ b → ∀ ⦃w x y⦄, x ∈ nd a c w → y ∈ nd b c w → x = y) :
    StrawsonMonotone (fun a ↦ toTrivalent (nd a c) scope) ∧
      StrawsonAntitone fun a ↦ toTrivalent (nd a c) scope := by
  refine strawsonMonotone_and_strawsonAntitone_iff.2 fun a b hab w ha hb ↦ ?_
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (not_not.1 (mt toTrivalent_eq_undefined_iff.2 ha))
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (not_not.1 (mt toTrivalent_eq_undefined_iff.2 hb))
  rw [toTrivalent_of_mem hx, toTrivalent_of_mem hy, h hab hx hy]

/-- Predication of the uniqueness definite is Strawson upward and Strawson downward entailing in
the restrictor: where a restrictor and a larger one each have one member, it is the same one. -/
theorem strawsonMonotone_and_strawsonAntitone_unique_toTrivalent (scope : E → W → Prop) (c : Ctx) :
    StrawsonMonotone (fun R : Ctx → W → Set E ↦ toTrivalent (unique R c) scope) ∧
      StrawsonAntitone fun R : Ctx → W → Set E ↦ toTrivalent (unique R c) scope :=
  strawsonMonotone_and_strawsonAntitone_toTrivalent fun _ _ hab _ _ _ ↦
    eq_of_mem_iota_of_subset (hab _ _)

/-- Predication of the anaphoric definite is Strawson upward and Strawson downward entailing in
the restrictor, its referent being the antecedent whatever the restrictor. -/
theorem strawsonMonotone_and_strawsonAntitone_anaphoric_toTrivalent (scope : E → W → Prop) (d : ι)
    (g : ι → E) :
    StrawsonMonotone (fun R : (ι → E) → W → Set E ↦ toTrivalent (anaphoric R d g) scope) ∧
      StrawsonAntitone fun R : (ι → E) → W → Set E ↦ toTrivalent (anaphoric R d g) scope :=
  strawsonMonotone_and_strawsonAntitone_toTrivalent fun _ _ _ _ _ _ hx hy ↦
    (mem_anaphoric.1 hx).2.trans (mem_anaphoric.1 hy).2.symm

/-- Predication of the maximal definite is Strawson downward entailing in the restrictor for a
scope that holds of the parts of what it holds of: the largest member of a restrictor is part of
the largest member of a larger one. -/
theorem strawsonAntitone_maximal_toTrivalent [PartialOrder E] {scope : E → W → Prop}
    (hs : ∀ w, Antitone (scope · w)) (c : Ctx) :
    StrawsonAntitone fun R : Ctx → W → Set E ↦ toTrivalent (maximal R c) scope :=
  strawsonAntitone_iff.2 fun _ _ h w hq hp ↦
    let ⟨_, hb, hsb⟩ := toTrivalent_eq_true_iff.1 hq
    let ⟨_, ha, hsa⟩ := toTrivalent_eq_false_iff.1 hp
    hsa (hs w ((mem_maximal.1 hb).2 (h c w (mem_maximal.1 ha).1)) hsb)

/-- Predication of the maximal definite is not Strawson upward entailing in the restrictor: of two
individuals, one part of the other, a scope can hold of the smaller and not of the larger. -/
theorem not_strawsonMonotone_maximal_toTrivalent :
    ¬ StrawsonMonotone fun R : Unit → Unit → Set Bool ↦
      toTrivalent (maximal R ()) (fun x _ ↦ x = false) := fun h ↦
  strawsonMonotone_iff.1 h (p := fun _ _ ↦ {false}) (q := fun _ _ ↦ Set.univ)
    (fun _ _ ↦ Set.subset_univ _) ()
    (toTrivalent_eq_true_iff.2 ⟨false, mem_maximal.2 isGreatest_singleton, rfl⟩)
    (toTrivalent_eq_false_iff.2
      ⟨true, mem_maximal.2 ⟨trivial, fun b _ ↦ Bool.le_true b⟩, Bool.noConfusion⟩)

end Strawson

/-! ### The quantifier of a definite -/

section Quantifier

open Quantifier

/-- The quantifier of a definite holds of the sets its referent belongs to, and of none where it
has no referent: the quantifier of its partial individual at each context and situation. -/
def quantifier (nd : Definite Ctx W E) (c : Ctx) (s : W) : Quantifier E :=
  ofPart (nd c s)

theorem quantifier_injective :
    Function.Injective (quantifier : Definite Ctx W E → Ctx → W → Quantifier E) :=
  fun _ _ h ↦ funext₂ fun c s ↦ ofPart_injective (congrFun₂ h c s)

/-- The quantifier of the uniqueness definite is Russell's definite article. -/
@[simp] theorem quantifier_unique (R : Ctx → W → Set E) (c : Ctx) (s : W) :
    (unique R).quantifier c s = Det.the (R c s) :=
  (Det.the_eq_ofPart_iota _).symm

end Quantifier

end Definite
