module

public import Linglib.Semantics.Reference.Definiteness
public import Linglib.Semantics.Reference.Iota
public import Linglib.Semantics.Reference.Definite
public import Linglib.Semantics.Possession.Quantifier
public import Linglib.Semantics.Presupposition.Strawson

/-!
# Definite descriptions

A definite description denotes the only member of a set of individuals fixed by its restrictor,
a context and a situation. For a restrictor `R : Ctx → W → Set E` we define four descriptions,
each `iota` of a set built from `R c s`:

* the uniqueness definite, `iota (R c s)`;
* the maximal definite on individuals ordered by part-of, `iota {x | IsGreatest (R c s) x}`;
* the anaphoric definite at an index `d` of an assignment `g`, `iota (R g s ∩ {g d})`;
* the possessive, `iota` of the members of `R c s` that the possessor stands in a relation to.

The uniqueness definite is the weak article of Schwarz and the covert iota of a bare noun, and the
anaphoric definite is his strong article. The index of the anaphoric definite selects its referent
and the situation only decides whether it has one, whereas the referent of the uniqueness definite
covaries with the situation. The maximal definite is the uniqueness definite on a restrictor of
atoms, and on a plural restrictor it denotes the sum of the restrictor.

The quantifier of a definite is the quantifier of its partial individual at each context and
situation; that of the uniqueness definite is Russell's `Quantifier.Det.the`.

Predicating a scope of the uniqueness or the anaphoric definite gives the same value at
comparable restrictors wherever both values are defined, so the restrictor of either is a Strawson
upward and a Strawson downward entailing position. The restrictor of the maximal definite is
Strawson downward entailing for a scope that holds of the parts of what it holds of, and is not
Strawson upward entailing.

## Main definitions

* `Definite.unique`, `Definite.maximal`, `Definite.anaphoric`, `Definite.possessive`: the four
  descriptions.
* `Definite.ofStrength`: the description an article of a given strength denotes.
* `Definite.quantifier`: the quantifier of a definite.

## Main results

* `Definite.mem_anaphoric`: the anaphoric definite denotes its antecedent, where the restrictor
  holds of it.
* `Definite.maximal_eq_unique_of_isAntichain`: the maximal definite is the uniqueness definite
  where no member of the restrictor is part of another.
* `Definite.anaphoric_eq_possessive`: the anaphoric definite is the possessive over identity to
  the antecedent.
* `Definite.quantifier_unique`: the quantifier of the uniqueness definite is `Quantifier.Det.the`.
* `Definite.strawsonMonotone_and_strawsonAntitone_unique_toTrivalent`,
  `Definite.strawsonAntitone_maximal_toTrivalent`,
  `Definite.not_strawsonMonotone_maximal_toTrivalent`: Strawson monotonicity in the restrictor.

## Implementation notes

The resource situation is a Reader argument of the denotation, as the assignment is: a situation
pronoun binding it, as Hanink proposes, is composition above the description,
`fun gs ↦ Definite.unique R g (gs n)`, not part of it. A bare noun read by the covert iota and a
noun with the weak article differ in form and not in meaning, as do a demonstrative and the strong
article, so each pair is one definite here; which forms a language has is a fact about its
determiner inventory. Indefinites do not denote a partial individual and are not descriptions. A
demonstrative's deictic content belongs to the demonstrative and not to its description.

## References

* [schwarz-2009]
* [patel-grosz-grosz-2017]
* [hanink-2021]
* [moroney-2021]
* [russell-1905]
* [sharvy-1980]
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
  fun c s ↦ iota {x | IsGreatest (R c s) x}

@[simp] theorem mem_maximal : x ∈ maximal R c s ↔ IsGreatest (R c s) x :=
  mem_iota_isGreatest

theorem maximal_dom : (maximal R c s).Dom ↔ ∃ d, IsGreatest (R c s) d :=
  iota_isGreatest_dom

/-- Where no member of the restrictor is part of another, the maximal definite is the
uniqueness definite. -/
theorem maximal_eq_unique_of_isAntichain (h : IsAntichain (· ≤ ·) (R c s)) :
    maximal R c s = unique R c s :=
  h.iota_isGreatest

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
noncomputable def anaphoric (R : (ι → E) → W → Set E) (d : ι) : Definite (ι → E) W E :=
  unique fun g s ↦ R g s ∩ {g d}

/-- The anaphoric definite denotes `x` iff `x` is its antecedent and the restrictor holds of the
antecedent at the situation, so the index selects and the situation only decides definedness. -/
@[simp] theorem mem_anaphoric : x ∈ anaphoric R d g s ↔ g d ∈ R g s ∧ x = g d :=
  mem_iota_inter_singleton

/-- The anaphoric definite is defined iff the restrictor holds of its antecedent at the
situation. -/
theorem anaphoric_dom : (anaphoric R d g s).Dom ↔ g d ∈ R g s :=
  iota_inter_singleton_dom

/-- Wherever the anaphoric definite is defined its referent is the antecedent, so the referent
does not covary with the situation. -/
theorem anaphoric_rigid {s' : W} {x' : E} (h : x ∈ anaphoric R d g s)
    (h' : x' ∈ anaphoric R d g s') : x = x' :=
  (mem_anaphoric.1 h).2.trans (mem_anaphoric.1 h').2.symm

/-- Where the antecedent is the only satisfier of the restrictor, the anaphoric definite denotes
as the uniqueness definite. -/
theorem anaphoric_eq_unique_of_forall_eq (h : ∀ y ∈ R g s, y = g d) :
    anaphoric R d g s = unique R g s :=
  congrArg iota <| Set.inter_eq_left.2 h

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
`rel` to the `possessor`. -/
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
    anaphoric R d = possessive R (fun g _ ↦ g d) fun _ _ y x ↦ x = y := rfl

end Possessive

/-! ### Strawson monotonicity in the restrictor -/

section Strawson

open Presupposition

variable {α : Type*} [Preorder α] {nd : α → Definite Ctx W E} {scope : E → W → Prop}

/-- Predication of a family of definites whose referents agree at comparable parameters is
Strawson upward and Strawson downward entailing in the parameter. -/
theorem strawsonMonotone_and_strawsonAntitone_toTrivalent
    (h : ∀ ⦃a b⦄, a ≤ b → ∀ ⦃w x y⦄, x ∈ nd a c w → y ∈ nd b c w → x = y) :
    StrawsonMonotone (fun a ↦ (nd a).toTrivalent scope c) ∧
      StrawsonAntitone fun a ↦ (nd a).toTrivalent scope c := by
  refine strawsonMonotone_and_strawsonAntitone_iff.2 fun a b hab w ha hb ↦ ?_
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (not_not.1 (mt toTrivalent_eq_undefined_iff.2 ha))
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (not_not.1 (mt toTrivalent_eq_undefined_iff.2 hb))
  rw [toTrivalent, presupOfReferent_of_mem hx, toTrivalent, presupOfReferent_of_mem hy,
    h hab hx hy]

/-- Predication of the uniqueness definite is Strawson upward and Strawson downward entailing in
the restrictor: where a restrictor and a larger one each have one member, it is the same one. -/
theorem strawsonMonotone_and_strawsonAntitone_unique_toTrivalent (scope : E → W → Prop) (c : Ctx) :
    StrawsonMonotone (fun R : Ctx → W → Set E ↦ (unique R).toTrivalent scope c) ∧
      StrawsonAntitone fun R : Ctx → W → Set E ↦ (unique R).toTrivalent scope c :=
  strawsonMonotone_and_strawsonAntitone_toTrivalent fun _ _ hab _ _ _ ↦
    eq_of_mem_iota_of_subset (hab _ _)

/-- Predication of the anaphoric definite is Strawson upward and Strawson downward entailing in
the restrictor, its referent being the antecedent whatever the restrictor. -/
theorem strawsonMonotone_and_strawsonAntitone_anaphoric_toTrivalent (scope : E → W → Prop) (d : ι)
    (g : ι → E) :
    StrawsonMonotone (fun R : (ι → E) → W → Set E ↦ (anaphoric R d).toTrivalent scope g) ∧
      StrawsonAntitone fun R : (ι → E) → W → Set E ↦ (anaphoric R d).toTrivalent scope g :=
  strawsonMonotone_and_strawsonAntitone_toTrivalent fun _ _ _ _ _ _ hx hy ↦
    (mem_anaphoric.1 hx).2.trans (mem_anaphoric.1 hy).2.symm

/-- Predication of the maximal definite is Strawson downward entailing in the restrictor for a
scope that holds of the parts of what it holds of: the largest member of a restrictor is part of
the largest member of a larger one. -/
theorem strawsonAntitone_maximal_toTrivalent [PartialOrder E] {scope : E → W → Prop}
    (hs : ∀ w, Antitone (scope · w)) (c : Ctx) :
    StrawsonAntitone fun R : Ctx → W → Set E ↦ (maximal R).toTrivalent scope c :=
  strawsonAntitone_iff.2 fun _ _ h w hq hp ↦
    let ⟨_, hb, hsb⟩ := toTrivalent_eq_true_iff.1 hq
    let ⟨_, ha, hsa⟩ := toTrivalent_eq_false_iff.1 hp
    hsa (hs w ((mem_maximal.1 hb).2 (h c w (mem_maximal.1 ha).1)) hsb)

/-- Predication of the maximal definite is not Strawson upward entailing in the restrictor: of two
individuals, one part of the other, a scope can hold of the smaller and not of the larger. -/
theorem not_strawsonMonotone_maximal_toTrivalent :
    ¬ StrawsonMonotone fun R : Unit → Unit → Set Bool ↦
      (maximal R).toTrivalent (fun x _ ↦ x = false) () := fun h ↦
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

/-- The possessive noun phrase of an individual possessor with the definite article is the
quantifier of the possessive. -/
theorem possNP_individual_the_eq_quantifier_possessive (R : Ctx → W → Set E)
    (possessor : Ctx → W → E) (rel : Ctx → W → E → E → Prop) (c : Ctx) (s : W) :
    Possession.PossNP (individual (possessor c s)) Det.the (rel c s) (R c s) =
      (possessive R possessor rel).quantifier c s :=
  funext fun _ ↦ propext <| by
    rw [Possession.possNP_individual_the, Det.the_iff_exists_mem_iota]
    rfl

end Quantifier

end Definite
