module

public import Mathlib.Basic.Rel
public import Linglib.Semantics.Reference.Definite.Description
public import Linglib.Semantics.Quantifier.Possessive
public import Linglib.Semantics.Denotation
public import Linglib.Semantics.Reference.Definite.Strength
public import Linglib.Semantics.Reference.Definite.Basic
public import Linglib.Semantics.Reference.Demonstrative
public import Linglib.Syntax.Person.Deixis

/-!
# The denotation of a determiner

An article or a demonstrative denotes the definite that its description does. An article that marks
both strengths, such as English *the*, has two denotations, the uniqueness definite and the
anaphoric one. A possessive determiner denotes the only member of its restrictor that stands in the
possession relation to the possessor.

## Main definitions

* `Definite.ofStrength`: the definite that an article of a given strength denotes.
* `Article.denotations`: the definites that an article can denote, one for each strength.
* `PossessiveDeterminer.denote`: the definite of a possessive determiner.
* `Determiner.Entry.DenotesQuantifier`: a determiner denotes a given quantifier.

## Implementation notes

The context is the assignment `ℕ → E`, and the world coordinate is the resource situation `W`. A
quantificational determiner denotes a relation between sets and not an individual, so it has no
definite.

## References

* [schwarz-2009]
* [coppock-beaver-2015]
-/

@[expose] public section

open SpeechAct Definite
open scoped Denotes
open scoped SetRel

/-- The possessive noun phrase of an individual possessor with the definite article is the
quantifier of the possessive. -/
theorem Definite.possessive_individual_the_eq_quantifier_possessive {Ctx W E : Type*}
    (R : Ctx → W → Set E) (possessor : Ctx → W → E) (rel : Ctx → W → E → E → Prop) (c : Ctx)
    (s : W) :
    (Quantifier.individual (possessor c s)).possessive Quantifier.Det.the
        (fun x ↦ {y | rel c s x y}) (R c s) = (possessive R possessor rel).quantifier c s :=
  funext fun _ ↦ propext <| by
    rw [Quantifier.possessive_individual_the, Quantifier.Det.the_iff_exists_mem_iota]
    rfl

variable {E W : Type} (R : (ℕ → E) → W → Set E) (d : ℕ) (possessor : (ℕ → E) → W → E)
  (rel : (ℕ → E) → W → E → E → Prop)

/-! ### The article's denotations -/

namespace Definite

variable {ι E W : Type*} {R : (ι → E) → W → Set E}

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

end Definite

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
