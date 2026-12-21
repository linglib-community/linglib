module

public import Linglib.Logic.Propositional.Context
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Presupposition.Formula
public import Linglib.Semantics.Presupposition.LocalContext.Dependence

/-!
# Syntactic environments

A *syntactic environment* `a _ b` is a formula with a gap, the position of a trigger. It is
represented by the steps from the gap to the root, innermost first: the argument of a negation, or
the first or the second argument of a binary connective whose other argument is given. Filling the
gap gives a formula, and the meaning of the environment is the function from the gap's truth set
to the formula's.

The *initial string* of an environment is what precedes the gap. Of a step it is *not*, the
bracket that opens a first conjunct or disjunct, *if*, or a first argument with its connective:
the connective after a first conjunct or disjunct follows the gap, and *if* precedes its
antecedent. A *good final* of an environment is an environment with the same initial string, and
the meanings of the good finals are the continuations of the gap for a hearer who has processed
the sentence up to it.

Karttunen's table assigns the gap a local context, computed from the root along the initial
string: the second argument of a connective is evaluated in the context updated as the table
prescribes, and any other gap in the context itself. This local context is the least restriction
of the gap that is transparent for every good final. A presupposition of the gap is satisfied in
a context iff the context entails that it holds wherever the local context does. In the example,
the presupposition that projects from *my sister* is conditional: if I go to London, I have a
sister.

Examples [beaver-2001]: E52

The filtering evaluation of a formula is defined at a world iff every trigger's presupposition
holds there whenever the world is in the trigger's local context, so it is defined throughout a
context iff every trigger's presupposition is satisfied in its local context. The Weak Kleene
evaluation is defined at a world iff every trigger's presupposition holds there.

## Main definitions

* `SyntacticEnvironment`: a formula with a gap, a one-hole context of a formula.
* `SyntacticEnvironment.truth I K`: the meaning of `K`, as a function of the gap's truth set.
* `SyntacticEnvironment.initialString K`: what precedes the gap of `K`.
* `SyntacticEnvironment.localContext I K C`: Karttunen's local context of the gap in `C`.
* `SyntacticEnvironment.goodFinals I K`: the meanings of the good finals of `K`.
* `Formula.triggers F`: the triggers of `F` with their environments.

## Main results

* `SyntacticEnvironment.Step.exists_dependsAt_iff`: a world is in the local context of the gap of
  a step iff the truth value there depends on the gap under some good final.
* `SyntacticEnvironment.isLocalContext_localContext`: Karttunen's local context is the least
  restriction of the gap that is transparent for every good final.
* `SyntacticEnvironment.satisfied_goodFinals_iff`: the presupposition that projects from the gap is
  conditional on its local context.
* `Formula.middleKleene_ne_undefined_iff`: the filtering evaluation is defined where every
  trigger's presupposition holds in its local context.
* `Formula.subset_compl_gapExt_middleKleene_iff`: the filtering evaluation is defined throughout a
  context iff every trigger's presupposition is satisfied in its local context.
* `Formula.weakKleene_ne_undefined_iff`: the Weak Kleene evaluation is defined where every
  trigger's presupposition holds.

## Implementation notes

The source defines good finals on strings. Its bracketed syntax determines the steps from a gap to
the root from the string before the gap, so the initial string is given here step by step, and the
good finals are the environments it is the initial string of.

An environment is a one-hole context of the propositional formulas, `Propositional.Formula.Context`,
and a step is a frame of one; the definitions here are those of the presupposition fragment, whose
letters are atoms and triggers.

## References

* [schlenker-2009]
* [karttunen-1974-presupposition]
* [peters-1979]
* [langendoen-savin-1971]
* [karttunen-1973]
* [geurts-1996]
* [beaver-2001]
-/

@[expose] public section

namespace Presupposition

open Propositional (Connective)

variable {Atom W : Type*}

/-! ### Environments -/

/-- A syntactic environment `a _ b` is a formula with a gap: a one-hole context of a formula, the
steps from the gap to the root, innermost first. -/
abbrev SyntacticEnvironment (Atom : Type*) :=
  Propositional.Formula.Context Empty Connective (Atom ⊕ Atom × Atom)

/-- One step from a gap to the root is the argument of a negation, or the first (`left`) or second
(`right`) argument of a binary connective whose other argument is given. -/
abbrev SyntacticEnvironment.Step (Atom : Type*) :=
  Propositional.Formula.Frame Empty Connective (Atom ⊕ Atom × Atom)

namespace SyntacticEnvironment

namespace Step

/-- The meaning of a step as a function of the gap's truth set. -/
def truth (I : Atom → Set W) (s : Step Atom) : Set W → Set W :=
  s.eval (.set W) (Sum.elim I fun t ↦ I t.1 ∩ I t.2)

@[simp] theorem truth_neg (I : Atom → Set W) (d : Set W) : truth I (.neg : Step Atom) d = dᶜ := rfl

@[simp] theorem truth_left (I : Atom → Set W) (c : Connective) (G : Formula Atom) (d : Set W) :
    truth I (.left c G) d = {w | c.eval (w ∈ d) (w ∈ G.truth I)} := by
  cases c <;> rfl

@[simp] theorem truth_right (I : Atom → Set W) (c : Connective) (F : Formula Atom) (d : Set W) :
    truth I (.right c F) d = {w | c.eval (w ∈ F.truth I) (w ∈ d)} := by
  cases c <;> rfl

theorem isTruthFunctional_truth (I : Atom → Set W) (s : Step Atom) :
    IsTruthFunctional (s.truth I) := fun w d d' h ↦ by
  rcases s with _ | o | _ | _
  exacts [by simp [h], o.elim, by simp [h], by simp [h]]

end Step

/-- The meaning of an environment as a function of the gap's truth set. -/
def truth (I : Atom → Set W) (K : SyntacticEnvironment Atom) : Set W → Set W :=
  K.eval (.set W) (Sum.elim I fun t ↦ I t.1 ∩ I t.2)

@[simp] theorem truth_nil (I : Atom → Set W) (d : Set W) :
    truth I ([] : SyntacticEnvironment Atom) d = d := rfl

@[simp] theorem truth_cons (I : Atom → Set W) (s : Step Atom) (K : SyntacticEnvironment Atom)
    (d : Set W) : truth I (s :: K) d = truth I K (s.truth I d) := rfl

/-- The meaning of a filled environment is the meaning of the environment at the meaning of what
fills the gap. -/
theorem truth_plug (I : Atom → Set W) (K : SyntacticEnvironment Atom) (X : Formula Atom) :
    Formula.truth I (K.plug X) = K.truth I (X.truth I) :=
  Propositional.Formula.Context.eval_plug ..

theorem isTruthFunctional_truth (I : Atom → Set W) (K : SyntacticEnvironment Atom) :
    IsTruthFunctional (K.truth I) := by
  induction K with
  | nil => exact fun _ _ _ h ↦ h
  | cons s K ih => exact ih.comp (Step.isTruthFunctional_truth I s)

/-- The truth value depends on the gap of an environment where it depends on the gap of each
step. -/
theorem dependsAt_truth_iff (I : Atom → Set W) {K : SyntacticEnvironment Atom} {w : W} :
    DependsAt (K.truth I) w ↔ ∀ s ∈ K, DependsAt (Step.truth I s) w := by
  induction K with
  | nil => simp [DependsAt]
  | cons s K ih =>
    rw [List.forall_mem_cons, ← ih]
    exact (isTruthFunctional_truth I K).dependsAt_comp (f := Step.truth I s)

/-! ### Initial strings -/

/-- What of a step precedes its gap: *not*; the bracket that opens a first conjunct or disjunct,
whose connective follows the gap; *if*, which precedes its antecedent; or a first argument with
its connective. -/
inductive Step.Initial (Atom : Type*) where
  | not
  | first
  | antecedent
  | second (c : Connective) (F : Formula Atom)
  deriving DecidableEq

namespace Step

/-- The part of a step that precedes its gap. -/
def initial : Step Atom → Initial Atom
  | .neg => .not
  | .left .cond _ => .antecedent
  | .left _ _ => .first
  | .right c F => .second c F

@[simp] theorem initial_neg : initial (.neg : Step Atom) = .not := rfl

@[simp] theorem initial_right (c : Connective) (F : Formula Atom) :
    initial (.right c F : Step Atom) = .second c F := rfl

theorem initial_left (c : Connective) (G G' : Formula Atom) :
    initial (.left c G : Step Atom) = initial (.left c G') := by cases c <;> rfl

theorem initial_eq_second_iff {s : Step Atom} {c : Connective} {F : Formula Atom} :
    s.initial = .second c F ↔ s = .right c F := by
  rcases s with _ | o | ⟨c', _⟩ | _
  · simp
  · exact o.elim
  · cases c' <;> simp [initial]
  · simp

/-- In [karttunen-1974-presupposition]'s local context of a gap in the context `C`, the second
argument of a binary connective is evaluated in `C` updated as `Connective.localContext`
prescribes, and any other gap in `C` itself. -/
def Initial.localContext (I : Atom → Set W) : Initial Atom → Set W → Set W
  | second c F, C => c.localContext C (F.truth I)
  | _, C => C

@[simp] theorem Initial.localContext_not (I : Atom → Set W) (C : Set W) :
    Initial.not.localContext I C = C := rfl

@[simp] theorem Initial.localContext_second (I : Atom → Set W) (c : Connective)
    (F : Formula Atom) (C : Set W) :
    (Initial.second c F).localContext I C = c.localContext C (F.truth I) := rfl

@[simp] theorem Initial.localContext_initial_left (I : Atom → Set W) (c : Connective)
    (G : Formula Atom) (C : Set W) :
    (initial (.left c G : Step Atom)).localContext I C = C := by
  cases c <;> rfl

theorem Initial.localContext_eq_inter (I : Atom → Set W) (a : Initial Atom) (C : Set W) :
    a.localContext I C = C ∩ a.localContext I Set.univ := by
  cases a with
  | second c F => cases c <;> simp [localContext, Connective.localContext]
  | _ => simp [localContext]

end Step

/-- The initial string of an environment is what precedes its gap, step by step. -/
def initialString (K : SyntacticEnvironment Atom) : List (Step.Initial Atom) :=
  List.map Step.initial K

@[simp] theorem initialString_nil : initialString ([] : SyntacticEnvironment Atom) = [] := rfl

@[simp] theorem initialString_cons (s : Step Atom) (K : SyntacticEnvironment Atom) :
    initialString (s :: K) = s.initial :: initialString K := rfl

@[simp] theorem initialString_append (K K' : SyntacticEnvironment Atom) :
    initialString (K ++ K') = initialString K ++ initialString K' := List.map_append

/-- [karttunen-1974-presupposition]'s local context of the gap of an environment, computed from
the root along the initial string. -/
def localContext (I : Atom → Set W) (K : SyntacticEnvironment Atom) (C : Set W) : Set W :=
  K.initialString.foldr (fun a C ↦ a.localContext I C) C

@[simp] theorem localContext_nil (I : Atom → Set W) (C : Set W) :
    localContext I [] C = C := rfl

@[simp] theorem localContext_cons (I : Atom → Set W) (s : Step Atom)
    (K : SyntacticEnvironment Atom) (C : Set W) :
    localContext I (s :: K) C = s.initial.localContext I (localContext I K C) := rfl

theorem localContext_append (I : Atom → Set W) (K K' : SyntacticEnvironment Atom) (C : Set W) :
    localContext I (K ++ K') C = localContext I K (localContext I K' C) := by
  simp [localContext]

theorem localContext_eq_inter (I : Atom → Set W) (K : SyntacticEnvironment Atom) (C : Set W) :
    localContext I K C = C ∩ localContext I K Set.univ := by
  induction K with
  | nil => simp
  | cons s K ih =>
    rw [localContext_cons, localContext_cons, Step.Initial.localContext_eq_inter, ih,
      Step.Initial.localContext_eq_inter I (Step.initial s) (localContext I K Set.univ),
      Set.inter_assoc]

example (I : Atom → Set W) (F : Formula Atom) (C : Set W) :
    localContext I ([.right .disj F] : SyntacticEnvironment Atom) C = C ∩ (F.truth I)ᶜ := rfl

example (I : Atom → Set W) (G : Formula Atom) (C : Set W) :
    localContext I ([.left .cond G] : SyntacticEnvironment Atom) C = C := rfl

theorem mem_localContext_univ_iff (I : Atom → Set W) {K : SyntacticEnvironment Atom} {w : W} :
    w ∈ K.localContext I Set.univ ↔ ∀ s ∈ K, w ∈ (Step.initial s).localContext I Set.univ := by
  induction K with
  | nil => simp
  | cons s K ih =>
    rw [localContext_cons, Step.Initial.localContext_eq_inter, List.forall_mem_cons, ← ih]
    exact and_comm

/-- The **good finals** of an environment, as functions of the gap: the meanings of the
environments with its initial string, which keep the material before the gap and replace what
follows it. -/
def goodFinals (I : Atom → Set W) (K : SyntacticEnvironment Atom) : Set (Set W → Set W) :=
  (·.truth I) '' {K' : SyntacticEnvironment Atom | K'.initialString = K.initialString}

end SyntacticEnvironment

namespace Formula

open SyntacticEnvironment

/-- The triggers of a formula, each with its environment and its presupposition and assertion, so
that `K.plug (trigger p p') = F` for every `(K, p, p')` listed. -/
def triggers : Formula Atom → List (SyntacticEnvironment Atom × Atom × Atom)
  | atom _ => []
  | trigger p p' => [([], p, p')]
  | not F => (triggers F).map fun o ↦ (o.1 ++ [.neg], o.2)
  | bin c F G => (triggers F).map (fun o ↦ (o.1 ++ [.left c G], o.2)) ++
      (triggers G).map fun o ↦ (o.1 ++ [.right c F], o.2)

@[simp] theorem triggers_accommodate (F : Formula Atom) : F.accommodate.triggers = [] := by
  induction F using Formula.induction with
  | atom => rfl
  | trigger => rfl
  | not F ih => simp [triggers, ih]
  | bin c F G ihF ihG => simp [triggers, ihF, ihG]

theorem plug_of_mem_triggers {F : Formula Atom} {o : SyntacticEnvironment Atom × Atom × Atom}
    (h : o ∈ F.triggers) : o.1.plug (trigger o.2.1 o.2.2) = F := by
  induction F using Formula.induction generalizing o with
  | atom => simp [triggers] at h
  | trigger p p' => simp only [triggers, List.mem_singleton] at h; subst h; rfl
  | not F ih =>
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 h
    rw [Propositional.Formula.Context.plug_append, ih ho']; rfl
  | bin c F G ihF ihG =>
    rcases List.mem_append.1 h with h | h <;> obtain ⟨o', ho', rfl⟩ := List.mem_map.1 h
    · rw [Propositional.Formula.Context.plug_append, ihF ho']; rfl
    · rw [Propositional.Formula.Context.plug_append, ihG ho']; rfl

/-- A trigger is a sentence letter of a formula exactly when it is one of its triggers. -/
theorem inr_mem_atoms_iff {F : Formula Atom} {p p' : Atom} :
    Sum.inr (p, p') ∈ Propositional.Formula.atoms F ↔ ∃ K, (K, p, p') ∈ F.triggers := by
  induction F using Formula.induction with
  | atom q => simp [triggers]
  | trigger q q' => simp [triggers]
  | not F ih => simp [triggers, ih]
  | bin c F G ihF ihG => simp [triggers, ihF, ihG, exists_or]

end Formula

/-! ### Local contexts of the connectives -/

namespace SyntacticEnvironment

variable (I : Atom → Set W)

theorem Step.dependsAt_right_iff (c : Connective) (F : Formula Atom) (w : W) :
    DependsAt (Step.truth I (.right c F)) w ↔ w ∈ c.localContext Set.univ (F.truth I) := by
  cases c <;> simp [DependsAt, Connective.eval, Connective.localContext]

theorem Step.exists_dependsAt_left (c : Connective) (G : Formula Atom) (w : W) :
    ∃ G', DependsAt (Step.truth I (.left c G')) w := by
  cases c
  · exact ⟨.bin .cond G G, by simp [DependsAt, Connective.eval]⟩
  · exact ⟨Formula.not (.bin .cond G G), by simp [DependsAt, Connective.eval]⟩
  · exact ⟨Formula.not (.bin .cond G G), by simp [DependsAt, Connective.eval]⟩

/-- Karttunen's table for one step: a world is in the local context of the gap iff the truth value
there depends on the gap for some step with the same initial part. -/
theorem Step.exists_dependsAt_iff (s : Step Atom) (w : W) :
    (∃ s' : Step Atom, s'.initial = s.initial ∧ DependsAt (s'.truth I) w) ↔
      w ∈ s.initial.localContext I Set.univ := by
  cases s with
  | neg => exact iff_of_true ⟨.neg, rfl, by simp [DependsAt]⟩ trivial
  | op o => exact o.elim
  | left c G =>
    obtain ⟨G', hG'⟩ := exists_dependsAt_left I c G w
    simpa using ⟨.left c G', initial_left c G' G, hG'⟩
  | right c F =>
    simp only [initial_right, initial_eq_second_iff, exists_eq_left, dependsAt_right_iff]
    rfl

theorem exists_dependsAt_iff (K : SyntacticEnvironment Atom) (w : W) :
    (∃ K' : SyntacticEnvironment Atom, K'.initialString = K.initialString ∧
      DependsAt (K'.truth I) w) ↔ w ∈ K.localContext I Set.univ := by
  simp_rw [mem_localContext_univ_iff, ← Step.exists_dependsAt_iff, dependsAt_truth_iff]
  induction K with
  | nil => exact iff_of_true ⟨[], rfl, by simp⟩ (by simp)
  | cons s K ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨K', hK', h⟩
      obtain ⟨s', K'', rfl, hs, hK⟩ := List.map_eq_cons_iff.1 hK'
      exact ⟨⟨s', hs, h s' List.mem_cons_self⟩, K'', hK, fun t ht ↦ h t (List.mem_cons_of_mem _ ht)⟩
    · rintro ⟨⟨s', hs, hd⟩, K', hK, h⟩
      exact ⟨s' :: K', by rw [initialString_cons, initialString_cons, hs, hK],
        List.forall_mem_cons.2 ⟨hd, h⟩⟩

/-- [karttunen-1974-presupposition]'s local context of the gap is the least restriction of the
gap that is transparent for every good final of the initial string. -/
theorem isLocalContext_localContext (K : SyntacticEnvironment Atom) (C : Set W) :
    IsLocalContext C (K.goodFinals I) (K.localContext I C) := by
  convert isLocalContext_of_isTruthFunctional (C := C) (env := K.goodFinals I)
    (by rintro _ ⟨K', -, rfl⟩; exact isTruthFunctional_truth I K') using 1
  rw [localContext_eq_inter, goodFinals]
  congr 1
  ext w
  rw [← exists_dependsAt_iff]
  simp

/-- The presupposition that projects from the gap is conditional on its local context: `P` is
satisfied in `C` iff `C` entails that `P` holds wherever the gap's local context does. For the
second argument of a conjunction or a conditional this is the conditional presupposition of the
satisfaction theory, whose weakness is the proviso problem of [geurts-1996]. -/
theorem satisfied_goodFinals_iff (K : SyntacticEnvironment Atom) (C P : Set W) :
    Satisfied C (K.goodFinals I) P ↔ C ⊆ K.localContext I Set.univ ⇨ P := by
  rw [(isLocalContext_localContext I K C).satisfied_iff, localContext_eq_inter]
  exact le_himp_iff.symm

end SyntacticEnvironment

theorem Formula.middleKleene_ne_undefined_iff (I : Atom → Set W) (F : Formula Atom) (w : W) :
    F.middleKleene I w ≠ .undefined ↔
      ∀ o ∈ F.triggers, w ∈ o.1.localContext I Set.univ → w ∈ I o.2.1 := by
  open SyntacticEnvironment in
  induction F using Formula.induction with
  | atom p => simp [middleKleene, eval_atom, triggers]
  | trigger p p' => simp [middleKleene, eval_trigger, triggers]
  | not F ih =>
    simp only [middleKleene, eval_not, Pi.compl_apply, ne_eq, Trivalent.compl_eq_undefined_iff,
        triggers,
        List.forall_mem_map, localContext_append, localContext_cons, localContext_nil,
        Step.initial_neg, Step.Initial.localContext_not]
    exact ih
  | bin c F G ihF ihG =>
    simp only [triggers, List.forall_mem_append, List.forall_mem_map, localContext_append,
      localContext_cons, localContext_nil, Step.Initial.localContext_initial_left,
      Step.initial_right, Step.Initial.localContext_second]
    rw [← ihF]
    have hG : (∀ o ∈ G.triggers, w ∈ o.1.localContext I (c.localContext Set.univ (F.truth I)) →
        w ∈ I o.2.1) ↔
        (w ∈ c.localContext Set.univ (F.truth I) → G.middleKleene I w ≠ .undefined) := by
      rw [ihG]
      refine ⟨fun h hc o ho hl ↦ h o ho ?_, fun h o ho hl ↦ ?_⟩
      · rw [localContext_eq_inter]; exact ⟨hc, hl⟩
      · rw [localContext_eq_inter] at hl; exact h hl.1 o ho hl.2
    rw [hG, middleKleene_bin_ne_undefined I]

/-- Under the Weak Kleene connectives every presupposition projects: a formula is defined at a world
iff the presupposition of each of its triggers holds there. This is the projection rule of
[langendoen-savin-1971], on which the presuppositions of a subordinate clause stand as
presuppositions of the complex sentence, which [karttunen-1973] reports under the name of the
cumulative hypothesis. -/
theorem Formula.weakKleene_ne_undefined_iff (I : Atom → Set W) (F : Formula Atom) (w : W) :
    F.weakKleene I w ≠ .undefined ↔ ∀ o ∈ F.triggers, w ∈ I o.2.1 := by
  rw [Formula.weakKleene, Formula.eval, ne_eq,
    Propositional.Formula.eval_weakKleene_eq_undefined_iff, not_exists]
  refine ⟨fun h o ho ↦ by_contra fun hw ↦ h (.inr o.2)
      ⟨Formula.inr_mem_atoms_iff.2 ⟨o.1, ho⟩, by simp [Formula.model, Trivalent.condEvent, hw]⟩,
    ?_⟩
  rintro h (p | ⟨p, p'⟩) ⟨ha, hu⟩
  · simp [Formula.model] at hu
  · obtain ⟨K, hK⟩ := Formula.inr_mem_atoms_iff.1 ha
    simp [Formula.model, Trivalent.condEvent, h _ hK] at hu

/-- With every trigger locally accommodated, the filtering evaluation is defined everywhere. -/
theorem Formula.isBivalent_middleKleene_accommodate (I : Atom → Set W) (F : Formula Atom) :
    Trivalent.IsBivalent (F.accommodate.middleKleene I) :=
  (Trivalent.isBivalent_iff_forall_ne_undefined _).2 fun w ↦
    (Formula.middleKleene_ne_undefined_iff I _ w).2 (by simp)

/-- The filtering evaluation of a formula is defined throughout a context iff the presupposition of
each trigger is satisfied in the local context of its gap. -/
theorem Formula.subset_compl_gapExt_middleKleene_iff (I : Atom → Set W) (F : Formula Atom)
    (C : Set W) :
    C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ ↔
      ∀ o ∈ F.triggers, Satisfied C (o.1.goodFinals I) (I o.2.1) := by
  simp only [SyntacticEnvironment.satisfied_goodFinals_iff, Set.subset_def,
    Trivalent.mem_compl_gapExt, Formula.middleKleene_ne_undefined_iff, Set.mem_himp_iff]
  exact ⟨fun h o ho w hw hl ↦ h w hw o ho hl, fun h w hw o ho hl ↦ h o ho w hw hl⟩

end Presupposition
