module

public import Linglib.Semantics.Quantifier.Global
public import Linglib.Syntax.Category.Determiner.Strength
public import Linglib.Syntax.Category.Pronoun.Denotation

/-!
# The denotation of a determiner

An article or a demonstrative denotes the definite that its description does. An article that marks
both strengths, such as English *the*, has two denotations, the uniqueness definite and the
anaphoric one. A possessive determiner denotes the only member of its restrictor that stands in the
possession relation to the possessor.

A quantificational determiner records a finite set of determiner symbols, its *readings*, and it
denotes the set of their global determiner denotations. A determiner whose standard is left to
context, such as *many*, records no symbol and denotes the empty set.

## Main definitions

* `Article.denotations`: the definites that an article can denote, one for each strength.
* `PossessiveDeterminer.denote`: the definite of a possessive determiner.
* `Determiner.Entry.DenotesQuantifier`: a determiner denotes a given quantifier.

## Main results

* `QuantificationalDeterminer.ncard_denote`: a quantificational determiner has as many denotations
  as it records symbols.
* `QuantificationalDeterminer.conservative_ext_isom_of_mem_denote`: every denotation of a
  quantificational determiner is conservative, satisfies extension, and is closed under isomorphism.

## Implementation notes

The context is the assignment `ℕ → E`, and the world coordinate is the resource situation `W`. A
quantificational determiner denotes a relation between sets and not an individual, so it has no
definite.

## References

* [barwise-cooper-1981]
* [keenan-stavi-1986]
* [van-benthem-1984]
* [peters-westerstahl-2006]
* [schwarz-2009]
* [coppock-beaver-2015]
-/

@[expose] public section

/-! ### Quantificational determiners -/

section Quantificational

universe u

open Quantifier
open scoped Denotes

namespace QuantificationalDeterminer

/-- A quantificational determiner denotes the denotations of its readings. -/
noncomputable instance : Denotes QuantificationalDeterminer (Set Det.Family.{u}) where
  denote d := (fun s : Det.Symbol ↦ s.denote) '' (d.readings : Set Det.Symbol)

variable {d : QuantificationalDeterminer} {Q : Det.Family.{u}}

theorem denote_def (d : QuantificationalDeterminer) :
    (⟦d⟧ : Set Det.Family.{u}) =
      (fun s : Det.Symbol ↦ s.denote) '' (d.readings : Set Det.Symbol) :=
  rfl

@[simp] theorem mem_denote_iff : Q ∈ ⟦d⟧ ↔ ∃ s ∈ d.readings, s.denote = Q := Iff.rfl

theorem denote_mem_denote {s : Det.Symbol} (hs : s ∈ d.readings) :
    (s.denote : Det.Family.{u}) ∈ ⟦d⟧ :=
  ⟨s, hs, rfl⟩

theorem denote_eq_singleton {s : Det.Symbol} (h : d.readings = {s}) :
    (⟦d⟧ : Set Det.Family.{u}) = {s.denote} := by
  rw [denote_def, h, Finset.coe_singleton, Set.image_singleton]

/-- A quantificational determiner has as many readings as the symbols its entry records. -/
theorem ncard_denote (d : QuantificationalDeterminer) :
    (⟦d⟧ : Set Det.Family.{u}).ncard = d.readings.card := by
  rw [denote_def, Set.ncard_image_of_injective _ Det.Symbol.denote_injective,
    Set.ncard_coe_finset]

/-- Every reading of a quantificational determiner is conservative, satisfies extension, and is
closed under isomorphism. -/
theorem conservative_ext_isom_of_mem_denote (hQ : Q ∈ ⟦d⟧) :
    Q.Conservative ∧ Q.Ext ∧ Q.Isom := by
  obtain ⟨s, -, rfl⟩ := mem_denote_iff.1 hQ
  exact ⟨s.conservative_denote, s.ext_denote, s.isom_denote⟩

end QuantificationalDeterminer

end Quantificational

open SpeechAct Definite
open scoped Denotes
open scoped SetRel

variable {E W : Type} (R : (ℕ → E) → W → Set E) (d : ℕ) (possessor : (ℕ → E) → W → E)
  (rel : (ℕ → E) → W → E → E → Prop)

/-! ### The article's denotations -/

/-- The `Definite`s an article can denote are the images of its admissible [schwarz-2009]
strengths under `Definite.ofStrength`. A syncretic article such as English *the* denotes both the
uniqueness and the anaphoric definite. -/
noncomputable def _root_.Article.denotations [PartialOrder E] (a : Article)
    (R : (ℕ → E) → W → Set E) (idx : ℕ) :
    Set (Definite (ℕ → E) W E) :=
  (ofStrength · R idx) '' a.strengths

/-- An article denotes the set of its readings on every model, the restrictor and the index
being the Reader arguments of its domain. -/
noncomputable instance : Denotes Article
    (∀ (E W : Type) [PartialOrder E],
      ((ℕ → E) → W → Set E) → ℕ → Set (Definite (ℕ → E) W E)) :=
  ⟨fun a _ _ _ ↦ a.denotations⟩

/-! ### The possessive determiner's denotation -/

/-- A possessive determiner denotes the possessive description, under which *my cat* is the unique
cat to which the possessor stands in `rel`. Its only presupposition is the definite's. For
quantified possessors see `Quantifier.possessive`, which agrees with this description at an
individual possessor (`Definite.possessive_individual_the_eq_quantifier_possessive`). -/
noncomputable def _root_.PossessiveDeterminer.denote (_p : PossessiveDeterminer) :
    Definite (ℕ → E) W E :=
  possessive R possessor rel

/-- A possessive determiner denotes on every model, the restrictor, the possessor, and the
possession relation being the Reader arguments of its domain. -/
noncomputable instance : Denotes PossessiveDeterminer
    (∀ (E W : Type), ((ℕ → E) → W → Set E) → ((ℕ → E) → W → E) →
      ((ℕ → E) → W → E → E → Prop) → Definite (ℕ → E) W E) :=
  ⟨fun p _ _ ↦ p.denote⟩

@[simp]
theorem _root_.PossessiveDeterminer.denote_apply (p : PossessiveDeterminer) (g : ℕ → E) (w : W) :
    p.denote R possessor rel g w = possessive R possessor rel g w := rfl

/-! ### The quantifiers of a determiner -/

/-- The quantifiers an article denotes over a restrictor: the individuals of its definite
readings, and the existential where it marks an indefinite degree. -/
noncomputable def Article.quantifiers {E W : Type} [PartialOrder E] (a : Article)
    (R : (ℕ → E) → W → Set E) (d : ℕ) : Set ((ℕ → E) → W → Quantifier E) :=
  Definite.quantifier '' a.denotations R d ∪
    {q | (∃ δ ∈ a.definiteness, δ < .definite) ∧ q = fun g s ↦ Quantifier.Det.some (R g s)}

namespace Determiner.Entry

/-- A determiner denotes a quantifier over a restrictor when the quantifier is among an
article's, or is what a demonstrative denotes at every relation locating referents at participant
sets, or a possessive at every possessor and possession relation. A quantificational determiner
is not counted, *some* leaving ∃ to the bare plural. -/
def DenotesQuantifier {E W : Type} [PartialOrder E] (e : Entry) (R : (ℕ → E) → W → Set E)
    (d : ℕ) (q : (ℕ → E) → W → Quantifier E) : Prop :=
  match e with
  | .article a => q ∈ a.quantifiers R d
  | .demonstrative dem =>
      ∀ N : SetRel (Finset SpeechAct.Role) E, (dem.denote R d N).quantifier = q
  | .possessive p => ∀ (possessor : (ℕ → E) → W → E) (rel : (ℕ → E) → W → E → E → Prop),
      (p.denote R possessor rel).quantifier = q
  | .quantifier _ => False

end Determiner.Entry
