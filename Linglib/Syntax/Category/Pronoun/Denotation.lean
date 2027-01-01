module

public import Linglib.Semantics.Denotation
public import Linglib.Semantics.Reference.Context.Participants
public import Linglib.Semantics.Reference.Definite.Description
public import Linglib.Syntax.Category.Pronoun.Demonstrative
public import Linglib.Syntax.Person.Deixis

/-!
# The denotation of a demonstrative

A demonstrative denotes a `Definite`: the referent of the anaphoric description of a restrictor
at a discourse index, defined where the indexed referent is located at the demonstrative's
deictic content. Deixis narrows where a demonstrative denotes and never selects its referent.

A demonstrative reads a relation between participant sets and referents, a referent standing to
a set when it is located at the referents with those participants, and denotes where the indexed
referent is in the image of its participant sets. Harbour's spatial head χ gives one such
relation, the vicinity of a referent with those participants; the relation of a referent to its
own participants gives the personal pronoun's person.

## Main definitions

* `DemonstrativePronoun.denote`: the demonstrative's `Definite`.

## Main results

* `DemonstrativePronoun.mem_denote`: a demonstrative denotes what the anaphoric description does,
  where the indexed referent is located at one of its participant sets.

## Implementation notes

Context is the entity assignment `ℕ → E` and the world coordinate is the resource situation `W`. A
demonstrative also reads a relation `N : SetRel (Finset Role) E` locating referents at participant
sets. The participant sets a demonstrative covers are those of its person feature value. A
demonstrative without a deictic contrast covers every participant set and so presupposes only that
its referent is located somewhere: its deictic centre is the whole discourse space, as Terenghi puts
it. Harbour and Moroney put the deictic condition inside the restriction, where it can select among
the restrictor's satisfiers; here it is a presupposition on the indexed referent of the
strong-article description, and the two coincide whenever the index supplies a referent that meets
the condition. Distance, visibility, and elevation enter through the relation.

## TODO

* The restrictor is a parameter of the denotation. The noun supplies it for a demonstrative
  determiner, and the general term would supply it for *here* and *then*, the places and the
  times; a `Definite` reading of *thus* and *this much* is not examined.

## References

* [harbour-2016]
* [terenghi-2023]
* [moroney-2021]
-/

@[expose] public section

open SpeechAct Definite
open scoped Denotes
open scoped SetRel

variable {E W : Type} (R : (ℕ → E) → W → Set E) (d : ℕ)

variable (N : SetRel (Finset Role) E)

/-- The participant sets a demonstrative covers: those of its feature value, and every set for a
form that enters no deictic contrast. -/
def _root_.DemonstrativePronoun.participantSets (dem : DemonstrativePronoun) :
    Finset (Finset Role) :=
  dem.deixis.elim Finset.univ (·.participantSets)

/-- A demonstrative denotes the referent of the demonstrative description at discourse index `d`
where the indexed referent `g d` is located at one of its participant sets, and nothing
elsewhere. -/
noncomputable def _root_.DemonstrativePronoun.denote (dem : DemonstrativePronoun) :
    Definite (ℕ → E) W E :=
  fun g w ↦ Part.assert (g d ∈ N.image dem.participantSets)
    fun _ ↦ anaphoric R d g w

/-- A demonstrative denotes on every model, the restrictor, the index, and the relation
locating referents at participant sets being the Reader arguments of its domain. -/
noncomputable instance : Denotes DemonstrativePronoun
    (∀ (E W : Type), ((ℕ → E) → W → Set E) → ℕ → SetRel (Finset Role) E →
      Definite (ℕ → E) W E) :=
  ⟨fun dem _ _ ↦ dem.denote⟩

variable {R d N} in
/-- A demonstrative denotes what the anaphoric description does, where the indexed referent is
located at one of its participant sets: deixis filters the referent and never selects it. -/
@[simp] theorem _root_.DemonstrativePronoun.mem_denote {dem : DemonstrativePronoun}
    {g : ℕ → E} {s : W} {x : E} :
    x ∈ dem.denote R d N g s ↔
      g d ∈ N.image dem.participantSets ∧ x ∈ anaphoric R d g s := by
  simp only [DemonstrativePronoun.denote, Part.mem_assert_iff, exists_prop]

variable {R d N} in
/-- Two demonstratives denote the same individual where both denote. -/
theorem _root_.DemonstrativePronoun.eq_of_mem_denote {dem₁ dem₂ : DemonstrativePronoun}
    {g : ℕ → E} {s : W} {x y : E} (hx : x ∈ dem₁.denote R d N g s)
    (hy : y ∈ dem₂.denote R d N g s) : x = y :=
  Part.mem_unique (DemonstrativePronoun.mem_denote.1 hx).2
    (DemonstrativePronoun.mem_denote.1 hy).2
