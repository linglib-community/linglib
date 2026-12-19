module

public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Functor

/-!
# Intensional compositional DRT

Intensional compositional DRT is Muskens's compositional DRT with intensional discourse referents,
in Hofmann's formulation of the flat update of Stone and Brasoveanu. An individual dref is an
individual concept, a partial function `W →. E` from worlds to individuals, and an assignment
`ℕ → (W →. E)` gives one to each index. A clause computes its local context: from an input
assignment it returns pairs of a context, a set of worlds in which the clause holds, and an output
assignment. An indefinite with restrictor `R` gives its dref a witness, an individual concept that
refers at exactly the worlds of its context, and to an `R` there. An operator maximizes the contexts
of its operands and computes its own from them, the complement for negation. The declarative
`P.dec dc` is the update of assignments by the maximal runs of `P` whose context the commitment set
`dc` entails.

Update is flat: an operator computes with the contexts of its operands and passes their output
assignments on. Negation keeps the maximal runs of its prejacent and complements their contexts, so
a doubly negated clause is its prejacent maximized. A clause with a greatest context `T g` is
asserted by testing that `dc ⊆ T g` and then updating as `P.dec ∅` does, and for *there is an `R`*
under any number of negations that update is Muskens's box `[v | C]`, with `C` the condition that
`v` is a witness of `R`.

## Main results

* `ICDRT.Clause.not_not`: a doubly negated clause is its prejacent maximized.
* `ICDRT.Clause.dec_not_empty`: negation keeps the update of its prejacent.
* `ICDRT.Clause.HasTruthSet.dec_eq`: an assertion tests that the commitments entail the truth set,
  then updates the assignment.
* `ICDRT.Clause.HasTruthSet.connective_iff`: a connective over clauses with truth sets has one iff
  the contexts it computes from the outputs of its first operand have a greatest element.
* `ICDRT.Clause.Introduces.dec_eq`: asserted under commitments that entail its truth set, *there is
  an `R`* under any number of negations is a box.
* `ICDRT.Clause.Introduces.mem_comp`: an antecedent followed by any update runs that update from a
  witness for its dref.

## Implementation notes

The universal falsifier ⋆ is undefinedness of the partial function. Hofmann's fragment stores each
context in a propositional dref, read only in the scope of the operator introducing it; here the
scope returns it to that operator as a value, so the state holds just the individual drefs and an
assertion takes its commitment set as an argument. A witness has Hofmann's biconditional relative
update; Stone's has only the implication from the context to a referent.

A lexical relation has the fragment's type `E → W → Prop`. Read as a relation between worlds and
individuals, its domain is the set of worlds where it is witnessed, and a witness is a partial
function with that domain whose graph lies in the relation.

Worlds and individuals share a universe, as the state monad transformer requires.

## References

* [muskens-1996]
* [stone-1999]
* [brasoveanu-2007]
* [hofmann-2025]
-/

@[expose] public section

attribute [local instance] Set.monad

universe u

namespace ICDRT

open DynamicSemantics SetRel
open DynamicSemantics.Update (test box mem_box_singleton_val)

/-- `g[v ↦ e]` is the assignment sending `v` to `e` and agreeing with `g` elsewhere. -/
scoped notation:max g "[" v " ↦ " e "]" => Function.update g v e

/-! ### Individual concepts and witnesses -/

section Witnesses

variable {W E : Type*} {R S : E → W → Prop} {s : Set W} {e : W →. E} {w : W}

/-- The worlds where the referent of an individual concept satisfies `R`. ⋆ satisfies no relation
([hofmann-2025] fn. 9), so predication entails that the referent exists ((28), (29)). -/
def sat (R : E → W → Prop) (e : W →. E) : Set W := {w | ∃ a ∈ e w, R a w}

@[simp] theorem mem_sat : w ∈ sat R e ↔ ∃ a ∈ e w, R a w := Iff.rfl

theorem sat_subset_dom (R : E → W → Prop) (e : W →. E) : sat R e ⊆ e.Dom :=
  fun _ ⟨_, ha, _⟩ ↦ Part.dom_iff_mem.2 ⟨_, ha⟩

@[gcongr] theorem sat_mono (h : R ≤ S) : sat R e ⊆ sat S e :=
  fun w ⟨a, ha, hR⟩ ↦ ⟨a, ha, h a w hR⟩

@[simp] theorem sat_lift_const (R : E → W → Prop) (a : E) :
    sat R (PFun.lift fun _ : W ↦ a) = {w | R a w} := by
  ext w
  simp [sat, PFun.lift]

/-- The worlds where some individual satisfies `R`. -/
def witnessed (R : E → W → Prop) : Set W := {w | ∃ a, R a w}

@[simp] theorem mem_witnessed : w ∈ witnessed R ↔ ∃ a, R a w := Iff.rfl

@[gcongr] theorem witnessed_mono (h : R ≤ S) : witnessed R ⊆ witnessed S :=
  fun w ⟨a, hR⟩ ↦ ⟨a, h a w hR⟩

/-- `e` is a possible value of the dref of an indefinite with restrictor `R` in the local context
`s`. -/
@[mk_iff] structure IsWitness (R : E → W → Prop) (s : Set W) (e : W →. E) : Prop where
  /-- The concept refers at exactly the worlds of the context ([hofmann-2025] (25)). -/
  eq_dom : s = e.Dom
  /-- The referent is an `R` throughout the context ([hofmann-2025] (27)). -/
  subset_sat : s ⊆ sat R e

theorem IsWitness.subset_witnessed (h : IsWitness R s e) : s ⊆ witnessed R :=
  fun _ hw ↦ let ⟨a, _, hR⟩ := h.subset_sat hw; ⟨a, hR⟩

theorem IsWitness.rel {a : E} (h : IsWitness R s e) (ha : a ∈ e w) : R a w :=
  let ⟨_, hb, hR⟩ := h.subset_sat (h.eq_dom ▸ Part.dom_iff_mem.2 ⟨a, ha⟩)
  Part.mem_unique ha hb ▸ hR

theorem IsWitness.sat_subset (h : IsWitness R s e) :
    sat S e ⊆ s ∩ witnessed (R ⊓ S) :=
  fun _ ⟨a, ha, hS⟩ ↦ ⟨h.eq_dom ▸ sat_subset_dom S e ⟨a, ha, hS⟩, a, h.rel ha, hS⟩

/-- A witness can choose an `S` wherever some `R` is one. -/
theorem exists_isWitness_sat_eq (R S : E → W → Prop) :
    ∃ e, IsWitness R (witnessed R) e ∧ sat S e = witnessed (R ⊓ S) := by
  have h (w : W) (hw : w ∈ witnessed R) : ∃ a, R a w ∧ (w ∈ witnessed (R ⊓ S) → S a w) := by
    by_cases hc : w ∈ witnessed (R ⊓ S)
    · exact hc.imp fun a ha ↦ ⟨ha.1, fun _ ↦ ha.2⟩
    · exact hw.imp fun a ha ↦ ⟨ha, hc.elim⟩
  choose f hR hS using h
  have hW : IsWitness R (witnessed R) fun w ↦ ⟨w ∈ witnessed R, f w⟩ :=
    ⟨rfl, fun w hw ↦ ⟨_, ⟨hw, rfl⟩, hR w hw⟩⟩
  exact ⟨_, hW, (hW.sat_subset.trans Set.inter_subset_right).antisymm fun w hc ↦
    ⟨_, ⟨witnessed_mono inf_le_left hc, rfl⟩, hS w _ hc⟩⟩

/-- Among the witnesses of `R`, the greatest set of worlds where the referent is an `S` is the set
where some `R` is an `S`. -/
theorem isGreatest_sat_isWitness (R S : E → W → Prop) :
    IsGreatest {s | ∃ e, IsWitness R (witnessed R) e ∧ s = sat S e} (witnessed (R ⊓ S)) :=
  ⟨let ⟨e, he, h⟩ := exists_isWitness_sat_eq R S; ⟨e, he, h.symm⟩,
    fun _ ⟨_, he, hs⟩ ↦ hs ▸ he.sat_subset.trans Set.inter_subset_right⟩

theorem exists_isWitness_subset_sat_iff :
    (∃ e, IsWitness R (witnessed R) e ∧ s ⊆ sat S e) ↔ s ⊆ witnessed (R ⊓ S) := by
  refine ⟨fun ⟨e, he, hs⟩ ↦ hs.trans (he.sat_subset.trans Set.inter_subset_right), fun hs ↦ ?_⟩
  obtain ⟨e, he, h⟩ := exists_isWitness_sat_eq R S
  exact ⟨e, he, h ▸ hs⟩

end Witnesses

variable {W E : Type u} {g h : ℕ → (W →. E)} {s dc dc' A : Set W} {R S : E → W → Prop}
  {v v' : ℕ} {a : E} {dox : E → W → Set W}

/-! ### Clauses -/

/-- A clause, of type `wt`, computes its local context: from an input assignment, the pairs of a
context in which it holds and an output assignment. -/
abbrev Clause (W E : Type u) := StateT ((ℕ → (W →. E))) Set (Set W)

/-- Any context that entails `c`, with no change of assignment. -/
def within (c : Set W) : Clause W E := StateT.lift (Set.Iic c)

/-- A common noun or intransitive verb holds in a context where its argument satisfies it
([hofmann-2025] App. C (15)). -/
def commonNoun (R : E → W → Prop) (v : ℕ) : Clause W E :=
  (do within (sat R ((← get) v)) : StateT _ Set _)

/-- The indefinite introduces its dref with a referent at exactly the worlds of the context, in
which its restrictor and its scope hold ([hofmann-2025] App. C (16)). -/
def indefinite (v : ℕ) (P P' : ℕ → Clause W E) : Clause W E :=
  .mk fun g ↦ {(s, h) | ∃ e k, s = e.Dom ∧ (s, k) ∈ (P v).run g[v ↦ e] ∧ (s, h) ∈ (P' v).run k}

/-- A proper name introduces a dref equal to its constant ([hofmann-2025] App. C (14)). -/
def properName (a : E) (v : ℕ) (P : ℕ → Clause W E) : Clause W E :=
  (do modify fun g ↦ g[v ↦ PFun.lift fun _ ↦ a]; P v : StateT _ Set _)

/-- *There is an `R`* ([hofmann-2025] (24)) is the indefinite with a vacuous scope (fn. 8). -/
def existential (R : E → W → Prop) (v : ℕ) : Clause W E :=
  indefinite v (commonNoun R) fun _ ↦ within Set.univ

/-- *It is `S`* ([hofmann-2025] (30)) is the predicate at the pronoun's index (App. C (17)). -/
def it (S : E → W → Prop) (v : ℕ) : Clause W E := commonNoun S v

namespace Clause

/-- Maximization keeps the runs whose context is maximal among the contexts of the clause. -/
def maximal (P : Clause W E) : Clause W E :=
  .mk fun g ↦ {(s, h) | (s, h) ∈ P.run g ∧ Maximal (· ∈ SetRel.dom (P.run g)) s}

/-- Negation returns the complement of the prejacent's context ([hofmann-2025] App. C (18a)). -/
def not (P : Clause W E) : Clause W E := (compl <$> P.maximal : StateT _ Set _)

/-- A binary connective relates its context to those of its operands by the static function `f`
([hofmann-2025] App. C (18b), (18c)). -/
def connective (f : Set W → Set W → Set W) (P Q : Clause W E) : Clause W E :=
  (f <$> P.maximal <*> Q.maximal : StateT _ Set _)

/-- Disjunction's context is the union of the contexts of its disjuncts (App. C (18b)). -/
abbrev or (P Q : Clause W E) : Clause W E := connective (· ∪ ·) P Q

/-- The conditional's context is the union of the antecedent's complement and the consequent's
context (App. C (18c)). -/
abbrev ifThen (P Q : Clause W E) : Clause W E := connective (fun s t ↦ sᶜ ∪ t) P Q

/-- An attitude verb holds where the subject's doxastic state entails its complement's context
([hofmann-2025] App. C (18e), fn. 14). -/
def believed (dox : E → W → Set W) (P : Clause W E) (v : ℕ) : Clause W E :=
  (do let g ← get; let t ← P.maximal; within (sat (fun a w ↦ dox a w ⊆ t) (g v)) : StateT _ Set _)

/-- A veridical attitude's context, moreover, entails its complement's ([hofmann-2025] §2.4). -/
def knows (dox : E → W → Set W) (P : Clause W E) (v : ℕ) : Clause W E :=
  (do let g ← get; let t ← P.maximal; within (t ∩ sat (fun a w ↦ dox a w ⊆ t) (g v)) :
    StateT _ Set _)

/-- The declarative takes the maximal context of the clause, which the speaker's commitments `dc`
entail ([hofmann-2025] (20a), App. C (19)). -/
def dec (P : Clause W E) (dc : Set W) : Update ((ℕ → (W →. E))) :=
  {(g, h) | ∃ s, (s, h) ∈ P.maximal.run g ∧ dc ⊆ s}

/-- A clause has truth set `T` if `T` is its greatest context. -/
def HasTruthSet (P : Clause W E) (T : (ℕ → (W →. E)) → Set W) : Prop :=
  ∀ g, IsGreatest (SetRel.dom (P.run g)) (T g)

/-- A clause introduces `v` as an `R` with truth set `A` if `A` is its greatest context whatever
the input and it updates the assignment as the box `[v | C]` does, where `C` is the condition that
`v` is a witness of `R`. -/
structure Introduces (P : Clause W E) (R : E → W → Prop) (v : ℕ) (A : Set W) : Prop where
  /-- The clause's greatest context is `A`. -/
  hasTruthSet : P.HasTruthSet fun _ ↦ A
  /-- Asserted under no commitments, the clause gives `v` a witness of `R`. -/
  dec_empty : P.dec ∅ = box {v} {k | IsWitness R (witnessed R) (k v)}

end Clause

/-! ### Runs of the operators -/

variable {P Q : Clause W E} {T : (ℕ → (W →. E)) → Set W} {f : Set W → Set W → Set W}

@[simp] theorem mem_within {c : Set W} :
    (s, h) ∈ (within c : Clause W E).run g ↔ s ⊆ c ∧ h = g := by
  simp [within, StateT.run_lift, eq_comm]

theorem mem_commonNoun : (s, h) ∈ (commonNoun R v).run g ↔ s ⊆ sat R (g v) ∧ h = g := by
  simp [commonNoun]

theorem mem_indefinite {P P' : ℕ → Clause W E} :
    (s, h) ∈ (indefinite v P P').run g ↔
      ∃ e k, s = e.Dom ∧ (s, k) ∈ (P v).run g[v ↦ e] ∧ (s, h) ∈ (P' v).run k := Iff.rfl

@[simp] theorem run_properName (a : E) (v : ℕ) (P : ℕ → Clause W E) (g : ℕ → (W →. E)) :
    (properName a v P).run g = (P v).run g[v ↦ PFun.lift fun _ ↦ a] := by
  simp [properName]

theorem mem_it : (s, h) ∈ (it S v).run g ↔ s ⊆ sat S (g v) ∧ h = g := mem_commonNoun

theorem mem_existential :
    (s, h) ∈ (existential R v).run g ↔ ∃ e, IsWitness R s e ∧ h = g[v ↦ e] := by
  simp [existential, mem_indefinite, mem_commonNoun, isWitness_iff]
  grind

namespace Clause

theorem mem_not : (s, h) ∈ P.not.run g ↔ (sᶜ, h) ∈ P.maximal.run g := by
  simp only [Clause.not, StateT.run_map, Set.fmap_eq_image, Set.mem_image, Prod.exists,
    Prod.mk.injEq]
  exact ⟨by rintro ⟨t, k, hk, rfl, rfl⟩; simpa using hk, fun hk ↦ ⟨_, _, hk, compl_compl s, rfl⟩⟩

/-- A connective runs `P`, then `Q` from an output of `P`, each maximized, and applies `f` to their
contexts. -/
theorem mem_connective :
    (s, h) ∈ (connective f P Q).run g ↔
      ∃ t k, (t, k) ∈ P.maximal.run g ∧ ∃ u, (u, h) ∈ Q.maximal.run k ∧ f t u = s := by
  simpa [connective] using exists_comm

theorem mem_believed : (s, h) ∈ (P.believed dox v).run g ↔
    ∃ t, (t, h) ∈ P.maximal.run g ∧ s ⊆ sat (fun a w ↦ dox a w ⊆ t) (g v) := by
  simp [believed, and_comm]

theorem mem_knows : (s, h) ∈ (P.knows dox v).run g ↔
    ∃ t, (t, h) ∈ P.maximal.run g ∧ s ⊆ t ∩ sat (fun a w ↦ dox a w ⊆ t) (g v) := by
  simp [knows, and_comm, and_assoc]

theorem mem_dec : g ~[P.dec dc] h ↔ ∃ s, (s, h) ∈ P.maximal.run g ∧ dc ⊆ s := Iff.rfl

theorem dec_anti (P : Clause W E) : Antitone P.dec :=
  fun _ _ hdc _ ⟨s, hs, h⟩ ↦ ⟨s, hs, hdc.trans h⟩

/-! ### Maximization and negation -/

@[simp] theorem maximal_maximal (P : Clause W E) : P.maximal.maximal = P.maximal :=
  StateT.ext fun _ ↦ Set.ext fun _ ↦ ⟨And.left, fun hs ↦ ⟨hs, ⟨_, hs⟩, fun _ ⟨_, hk⟩ hst ↦
    hs.2.2 ⟨_, hk.1⟩ hst⟩⟩

@[simp] theorem maximal_not (P : Clause W E) : P.not.maximal = P.not :=
  StateT.ext fun _ ↦ Set.ext fun _ ↦ ⟨And.left, fun hs ↦ ⟨hs, ⟨_, hs⟩, fun _ ⟨_, hk⟩ hst ↦
    compl_le_compl_iff_le.1 <|
      (mem_not.1 hk).2.2 ⟨_, (mem_not.1 hs).1⟩ (compl_le_compl hst)⟩⟩

/-- A doubly negated clause is its prejacent maximized. -/
theorem not_not (P : Clause W E) : P.not.not = P.maximal :=
  StateT.ext fun _ ↦ Set.ext fun ⟨_, _⟩ ↦ by simp only [mem_not, maximal_not, compl_compl]

@[simp] theorem dec_maximal (P : Clause W E) (dc : Set W) : P.maximal.dec dc = P.dec dc := by
  rw [dec, maximal_maximal, dec]

@[simp] theorem dec_not_not (P : Clause W E) (dc : Set W) : P.not.not.dec dc = P.dec dc := by
  rw [not_not, dec_maximal]

end Clause

/-! ### Truth sets -/

namespace Clause.HasTruthSet

theorem mem_maximal (hP : P.HasTruthSet T) :
    (s, h) ∈ P.maximal.run g ↔ s = T g ∧ (T g, h) ∈ P.run g := by
  simp only [Clause.maximal, StateT.run_mk, Set.mem_ofPred_eq, (hP g).maximal_iff]
  grind

theorem mem_dec (hP : P.HasTruthSet T) :
    g ~[P.dec dc] h ↔ dc ⊆ T g ∧ (T g, h) ∈ P.run g := by
  simp [Clause.mem_dec, hP.mem_maximal, and_comm]

theorem mem_dom_dec (hP : P.HasTruthSet T) :
    g ∈ (P.dec dc).dom ↔ dc ⊆ T g := by
  simpa [SetRel.mem_dom, hP.mem_dec] using fun _ ↦ (hP g).1

/-- An assertion tests that the commitments entail the truth set and then updates the assignment as
the assertion under no commitments does. -/
theorem dec_eq (hP : P.HasTruthSet T) : P.dec dc = test {g | dc ⊆ T g} ○ P.dec ∅ := by
  ext ⟨g, h⟩
  simp [hP.mem_dec]

theorem mem_not (hP : P.HasTruthSet T) :
    (s, h) ∈ P.not.run g ↔ s = (T g)ᶜ ∧ (T g, h) ∈ P.run g := by
  simp [Clause.not, hP.mem_maximal, and_comm, eq_comm]

protected theorem not (hP : P.HasTruthSet T) : P.not.HasTruthSet fun g ↦ (T g)ᶜ := fun g ↦
  let ⟨k, hk⟩ := (hP g).1
  ⟨⟨k, hP.mem_not.2 ⟨rfl, hk⟩⟩, fun _ ⟨_, hk⟩ ↦ (hP.mem_not.1 hk).1.le⟩

theorem mem_believed (hP : P.HasTruthSet T) :
    (s, h) ∈ (P.believed dox v).run g ↔
      s ⊆ sat (fun a w ↦ dox a w ⊆ T g) (g v) ∧ (T g, h) ∈ P.run g := by
  simp [Clause.mem_believed, hP.mem_maximal, and_comm]

protected theorem believed (hP : P.HasTruthSet T) :
    (P.believed dox v).HasTruthSet fun g ↦ sat (fun a w ↦ dox a w ⊆ T g) (g v) := fun g ↦
  let ⟨k, hk⟩ := (hP g).1
  ⟨⟨k, hP.mem_believed.2 ⟨subset_rfl, hk⟩⟩, fun _ ⟨_, hk⟩ ↦ (hP.mem_believed.1 hk).1⟩

theorem mem_knows (hP : P.HasTruthSet T) :
    (s, h) ∈ (P.knows dox v).run g ↔
      s ⊆ T g ∩ sat (fun a w ↦ dox a w ⊆ T g) (g v) ∧ (T g, h) ∈ P.run g := by
  simp [Clause.mem_knows, hP.mem_maximal, and_comm]

protected theorem knows (hP : P.HasTruthSet T) :
    (P.knows dox v).HasTruthSet fun g ↦ T g ∩ sat (fun a w ↦ dox a w ⊆ T g) (g v) := fun g ↦
  let ⟨k, hk⟩ := (hP g).1
  ⟨⟨k, hP.mem_knows.2 ⟨subset_rfl, hk⟩⟩, fun _ ⟨_, hk⟩ ↦ (hP.mem_knows.1 hk).1⟩

theorem mem_connective {T' : (ℕ → (W →. E)) → Set W} (hP : P.HasTruthSet T)
    (hQ : Q.HasTruthSet T') :
    (s, h) ∈ (connective f P Q).run g ↔
      ∃ k, (T g, k) ∈ P.run g ∧ (T' k, h) ∈ Q.run k ∧ s = f (T g) (T' k) := by
  simp only [Clause.mem_connective, hP.mem_maximal, hQ.mem_maximal]
  grind

/-- A connective over clauses with truth sets has a truth set iff the contexts it computes from
the outputs of its first operand have a greatest element. -/
theorem connective_iff {T' U : (ℕ → (W →. E)) → Set W} (hP : P.HasTruthSet T)
    (hQ : Q.HasTruthSet T') :
    (connective f P Q).HasTruthSet U ↔
      ∀ g, IsGreatest ((fun k ↦ f (T g) (T' k)) '' {k | (T g, k) ∈ P.run g}) (U g) := by
  refine forall_congr' fun g ↦ ?_
  have : SetRel.dom ((connective f P Q).run g) =
      (fun k ↦ f (T g) (T' k)) '' {k | (T g, k) ∈ P.run g} := by
    ext s
    refine ⟨fun ⟨_, hs⟩ ↦ ?_, ?_⟩
    · obtain ⟨k, hk, -, rfl⟩ := (hP.mem_connective hQ).1 hs
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨h, hh⟩ := (hQ k).1
      exact ⟨h, (hP.mem_connective hQ).2 ⟨k, hk, hh, rfl⟩⟩
  rw [this]

protected theorem properName {P : ℕ → Clause W E} (hP : (P v).HasTruthSet T) :
    (properName a v P).HasTruthSet fun g ↦ T g[v ↦ PFun.lift fun _ ↦ a] :=
  fun g ↦ (run_properName a v P g).symm ▸ hP _

end Clause.HasTruthSet

theorem hasTruthSet_it : (it S v).HasTruthSet fun g ↦ sat S (g v) := fun g ↦
  ⟨⟨g, mem_it.2 ⟨subset_rfl, rfl⟩⟩, fun _ ⟨_, h⟩ ↦ (mem_it.1 h).1⟩

theorem mem_maximal_it : (s, h) ∈ (it S v).maximal.run g ↔ s = sat S (g v) ∧ h = g := by
  simp [hasTruthSet_it.mem_maximal, mem_it]

theorem mem_dec_it : g ~[(it S v).dec dc] h ↔ dc ⊆ sat S (g v) ∧ h = g := by
  simp [hasTruthSet_it.mem_dec, mem_it]

theorem hasTruthSet_existential : (existential R v).HasTruthSet fun _ ↦ witnessed R := fun _ ↦
  let ⟨e, he, _⟩ := exists_isWitness_sat_eq R ⊤
  ⟨⟨_, mem_existential.2 ⟨e, he, rfl⟩⟩, fun _ ⟨_, hh⟩ ↦
    let ⟨_, he, _⟩ := mem_existential.1 hh; he.subset_witnessed⟩

/-! ### Flat update -/

namespace Clause

/-- Flat update: negation keeps the update of its prejacent. -/
theorem dec_not_empty (P : Clause W E) : P.not.dec ∅ = P.dec ∅ := by
  ext ⟨g, h⟩
  simp only [mem_dec, Set.empty_subset, and_true, maximal_not, mem_not]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨_, hs⟩, fun ⟨s, hs⟩ ↦ ⟨sᶜ, by simpa using hs⟩⟩

/-- Flat update: negation complements the truth set that the commitments are to entail and keeps
the update of its prejacent. -/
theorem HasTruthSet.dec_not (hP : P.HasTruthSet T) :
    P.not.dec dc = test {g | dc ⊆ (T g)ᶜ} ○ P.dec ∅ := by
  rw [hP.not.dec_eq, dec_not_empty]

theorem HasTruthSet.dec_believed_empty (hP : P.HasTruthSet T) :
    (P.believed dox v).dec ∅ = P.dec ∅ := by
  ext ⟨g, h⟩
  simp [hP.believed.mem_dec, hP.mem_dec, hP.mem_believed]

theorem dec_connective_empty_subset (f : Set W → Set W → Set W) (P Q : Clause W E) :
    (connective f P Q).dec ∅ ⊆ P.dec ∅ ○ Q.dec ∅ := by
  rintro ⟨g, h⟩ ⟨s, hs, -⟩
  obtain ⟨t, k, hP, u, hQ, -⟩ := mem_connective.1 hs.1
  exact ⟨k, ⟨t, hP, Set.empty_subset _⟩, u, hQ, Set.empty_subset _⟩

end Clause

private theorem mem_box_isWitness :
    g ~[box {v} {k | IsWitness R s (k v)}] h ↔ ∃ e, IsWitness R s e ∧ h = g[v ↦ e] :=
  mem_box_singleton_val (p := IsWitness R s)

theorem introduces_existential : (existential R v).Introduces R v (witnessed R) where
  hasTruthSet := hasTruthSet_existential
  dec_empty := Set.ext fun ⟨g, h⟩ ↦ by
    simp [mem_box_isWitness, hasTruthSet_existential.mem_dec, mem_existential]

namespace Clause.Introduces

theorem mem_run (hP : P.Introduces R v A) :
    (A, h) ∈ P.run g ↔ ∃ e, IsWitness R (witnessed R) e ∧ h = g[v ↦ e] := by
  rw [← mem_box_isWitness, ← hP.dec_empty, hP.hasTruthSet.mem_dec]
  exact (and_iff_right (Set.empty_subset _)).symm

/-- Flat update: negation keeps the dref of its prejacent and complements its context. -/
protected theorem not (hP : P.Introduces R v A) : P.not.Introduces R v Aᶜ :=
  ⟨hP.hasTruthSet.not, P.dec_not_empty ▸ hP.dec_empty⟩

/-- Asserted under commitments that entail its truth set, the clause is the box `[v | C]`, where
`C` is the condition that `v` is a witness of `R`. -/
theorem dec_eq (hP : P.Introduces R v A) (hdc : dc ⊆ A) :
    P.dec dc = box {v} {k | IsWitness R (witnessed R) (k v)} := by
  rw [hP.hasTruthSet.dec_eq, hP.dec_empty]
  simp [hdc]

theorem mem_dec (hP : P.Introduces R v A) :
    g ~[P.dec dc] h ↔ dc ⊆ A ∧ ∃ e, IsWitness R (witnessed R) e ∧ h = g[v ↦ e] :=
  hP.hasTruthSet.mem_dec.trans (and_congr_right' hP.mem_run)

/-- The one law of flat update: an antecedent, under any number of negations, followed by any update
runs that update from a witness for the antecedent's dref. -/
theorem mem_comp {D : Update ((ℕ → (W →. E)))} (hP : P.Introduces R v A) :
    g ~[P.dec dc ○ D] h ↔ dc ⊆ A ∧ ∃ e, IsWitness R (witnessed R) e ∧ g[v ↦ e] ~[D] h := by
  simp only [SetRel.mem_comp, hP.mem_dec]
  grind

/-- Any antecedent, under any number of negations, followed by any clause with a truth set: the
speakers commit to their contexts, the second at a witness for the antecedent's dref. -/
theorem mem_dom_comp (hP : P.Introduces R v A) (hQ : Q.HasTruthSet T) :
    g ∈ (P.dec dc ○ Q.dec dc').dom ↔
      dc ⊆ A ∧ ∃ e, IsWitness R (witnessed R) e ∧ dc' ⊆ T g[v ↦ e] := by
  simp only [SetRel.mem_dom, hP.mem_comp, ← hQ.mem_dom_dec, exists_and_left]
  rw [exists_comm]
  simp only [exists_and_left]

theorem mem_dom_comp_it (hP : P.Introduces R v A) :
    g ∈ (P.dec dc ○ (it S v).dec dc').dom ↔ dc ⊆ A ∧ dc' ⊆ witnessed (R ⊓ S) := by
  simp [hP.mem_dom_comp hasTruthSet_it, exists_isWitness_subset_sat_iff]

/-! ### Connectives over an antecedent -/

theorem mem_connective (hP : P.Introduces R v A) (hQ : Q.HasTruthSet T) :
    (s, h) ∈ (Clause.connective f P Q).run g ↔ ∃ e, IsWitness R (witnessed R) e ∧
      (T g[v ↦ e], h) ∈ Q.run g[v ↦ e] ∧ s = f A (T g[v ↦ e]) := by
  simp only [hP.hasTruthSet.mem_connective hQ, hP.mem_run]
  grind

/-- A connective over an antecedent and a clause with a truth set, monotone in the context of the
second, has the truth set that it has at the greatest of the second's truth sets over the witnesses
for the antecedent's dref. -/
theorem hasTruthSet_connective {U : (ℕ → (W →. E)) → Set W} (hP : P.Introduces R v A)
    (hQ : Q.HasTruthSet T) (hf : Monotone (f A))
    (hU : ∀ g, IsGreatest {s | ∃ e, IsWitness R (witnessed R) e ∧ s = T g[v ↦ e]} (U g)) :
    (Clause.connective f P Q).HasTruthSet fun g ↦ f A (U g) := by
  refine (hP.hasTruthSet.connective_iff hQ).2 fun g ↦ ?_
  convert hf.map_isGreatest (hU g) using 1
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq, hP.mem_run]
  grind

theorem mem_connective_it (hP : P.Introduces R v A) :
    (s, h) ∈ (Clause.connective f P (it S v)).run g ↔
      ∃ e, IsWitness R (witnessed R) e ∧ s = f A (sat S e) ∧ h = g[v ↦ e] := by
  simp [hP.mem_connective hasTruthSet_it, mem_it, and_comm]

theorem hasTruthSet_connective_it (hP : P.Introduces R v A) (hf : Monotone (f A)) :
    (Clause.connective f P (it S v)).HasTruthSet fun _ ↦ f A (witnessed (R ⊓ S)) :=
  hP.hasTruthSet_connective hasTruthSet_it hf fun _ ↦ by
    simpa using isGreatest_sat_isWitness R S

theorem hasTruthSet_or_it (hP : P.Introduces R v A) :
    (P.or (it S v)).HasTruthSet fun _ ↦ A ∪ witnessed (R ⊓ S) :=
  hP.hasTruthSet_connective_it fun _ _ h ↦ Set.union_subset_union_right _ h

end Clause.Introduces

/-! ### Attitudes -/

/-- *`a` believes it is `S`* ([hofmann-2025] (52)): a proper name, and the attitude over a pronoun.
-/
abbrev believes (a : E) (dox : E → W → Set W) (S : E → W → Prop) (v v' : ℕ) : Clause W E :=
  properName a v' (Clause.believed dox (it S v))

theorem mem_believes (hv : v ≠ v') : (s, h) ∈ (believes a dox S v v').run g ↔
    s ⊆ {w | dox a w ⊆ sat S (g v)} ∧ h = g[v' ↦ PFun.lift fun _ ↦ a] := by
  simp [Clause.mem_believed, mem_maximal_it, Function.update_of_ne hv, and_comm]

theorem hasTruthSet_believes (hv : v ≠ v') :
    (believes a dox S v v').HasTruthSet fun g ↦ {w | dox a w ⊆ sat S (g v)} := by
  simpa [Function.update_of_ne hv] using
    ((hasTruthSet_it (S := S) (v := v)).believed (dox := dox) (v := v')).properName (a := a)

theorem mem_dec_believes (hv : v ≠ v') : g ~[(believes a dox S v v').dec dc] h ↔
    dc ⊆ {w | dox a w ⊆ sat S (g v)} ∧ h = g[v' ↦ PFun.lift fun _ ↦ a] := by
  rw [(hasTruthSet_believes hv).mem_dec, mem_believes hv]
  simp

end ICDRT
