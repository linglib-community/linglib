module

public import Linglib.Data.Examples.AckemaNeeleman2026
public import Linglib.Data.Examples.Readers
public import Linglib.Core.Order.ParentMap
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Syntax.DependencyGrammar.Catena
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFounded

/-!
# Ackema and Neeleman (2026): Partial ellipsis in Dutch right dislocation

In *Dat Hendrik d'r heeft ontslagen — Carla — verbaast me* 'That Henry has fired her, Carla,
surprises me', the right-dislocated *Carla* is what is left of a second clause, *dat Hendrik Carla
heeft ontslagen*. The second clause can also be reduced less, to *Carla heeft ontslagen* or, a
little worse, *Hendrik Carla heeft ontslagen*, but not to *dat Carla heeft ontslagen*. Ackema and
Neeleman derive the possible reductions from two rules that each elide one constituent at a time.

*Gapping* elides an anaphoric verbal head, a complementizer, an auxiliary, or a verb, if no overt
verbal head is above it. The anaphoric dependents of an elided head must then be elided too.
*Zapping* elides an anaphoric constituent of any category if no overt constituent asymmetrically
c-commands it. A disanaphoric DP whose head is gapped, or which nothing overt c-commands, can be
reduced by zapping in its turn, so that *te veel voormalige burgemeesters* 'too many former mayors'
is cut down to *burgemeesters*.

Both rules let a constituent go once everything that blocks it is silent. The silent sets that such
steps lead to are the sets that contain every blocker of their members. The two rules differ in what
blocks, a higher verbal head or a c-commanding constituent. If zapping were blocked by whatever
precedes, the material after the verb could not matter. It does. The object of *een boek heeft
gekocht* 'has bought a book' cannot be elided when a relative clause extraposed from it is overt,
nor a directional phrase when a temporal modifier follows the verb.

On the rival account the remnants move out of a constituent, which is then deleted. Where a remnant
is a word with all that it dominates, the silent sets this gives are the catenae of dependency
grammar. *Carla heeft ontslagen* is no such case, since the complementizer and the subject are
silent and the auxiliary between them is overt. A catena can also be impossible to elide, as in
*Hendrik Karien*, with the subject overt and its verb gapped.

## Implementation notes

* An example lists the constituents of the reduced clause in their order, and marks those that are
  disanaphoric and those that are elided. The rows are the reduced clauses the article marks with
  strikethrough. Left out are the examples on parallelism between the clauses (58)–(59), on
  material missing from the reduced clause (29)–(30), on auxiliary selection (36), and on extraction
  from the reduced clause (35), whose conditions are not modelled, the sequences of afterthoughts in
  (44)–(45), and the repetitions of the pattern in (66), (70)–(71), and (74)–(77).
* An example marked ? counts as accepted.
* The tree is right-branching. The complementizer, the subject, and the constituents of the middle
  field are attached above the verb cluster, which is a constituent. A constituent after the verb
  is attached on the right, at the height that the article argues for on the basis of preverbal
  orders and fronting: an extraposed relative clause above the object, a modifier above directional,
  resultative, and prepositional complements.
* The heads of a verb cluster are sisters or c-command each other's phrases, so *no overt head
  c-commands* is read as height in the extended projection, as the article reads it.
* Zapping compares constituents with the same labelled constituents above them, so that the parts of
  a DP are blocked by its other parts.
* The rule that a disanaphoric DP counts as reducible and the zapping inside it are one condition on
  the silent parts.
* The silent sets of the movement account are compared on the verbal heads and their dependents, a
  dependent below its head and a verbal head below the next one up.

## TODO

* The parallelism condition on the two clauses.

## References

* [ackema-neeleman-2026]
* [osborne-2019]
-/

@[expose] public section

namespace AckemaNeeleman2026

open Examples (Example Constituent)
open PhraseStructure RoseTree DependencyGrammar
open scoped SetRel

/-! ### Ellipsis in steps -/

section Steps

variable {α : Type*} {r : α → α → Prop} {s : Set α}

/-- The silent sets reached by eliding one constituent at a time, where `b` blocks the ellipsis of
`c` if `r b c` and `b` is overt. -/
inductive Derivable (r : α → α → Prop) : Set α → Prop
  | empty : Derivable r ∅
  | insert {s : Set α} {c : α} (h : Derivable r s) (hc : ∀ b, r b c → b ∈ s) :
      Derivable r (insert c s)

/-- A set can be elided step by step exactly when it contains whatever blocks one of its members. -/
theorem derivable_iff [Finite α] (hr : WellFounded (Function.swap r)) :
    Derivable r s ↔ ∀ c ∈ s, ∀ b, r b c → b ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | empty => simp
    | insert _ hc ih =>
      rintro d (rfl | hd) b hb
      · exact .inr (hc b hb)
      · exact .inr (ih d hd b hb)
  · induction hn : s.ncard generalizing s with
    | zero => exact (Set.ncard_eq_zero s.toFinite).1 hn ▸ .empty
    | succ n ih =>
      obtain ⟨m, hm, hmin⟩ := hr.has_min s (Set.nonempty_of_ncard_ne_zero (by omega))
      have hd : Derivable r (s \ {m}) := by
        refine ih (fun c hc b hb ↦ ⟨h c hc.1 b hb, ?_⟩) ?_
        · rintro rfl
          exact hmin c hc.1 hb
        · rw [Set.ncard_sdiff_singleton_of_mem hm, hn, Nat.add_sub_cancel]
      rw [← Set.insert_sdiff_self_of_mem hm]
      refine .insert hd fun b hb ↦ ⟨h m hm b hb, ?_⟩
      rintro rfl
      exact hmin _ hm hb

end Steps

/-! ### The structure of the reduced clause -/

/-- The height of a verbal head in the extended projection of the verb. -/
def height : Constituent → Option ℕ
  | .complementizer => some 3
  | .modal => some 2
  | .auxiliary => some 1
  | .mainVerb => some 0
  | _ => none

/-- The constituents that are parts of a phrase of the clause. -/
def parts : List Constituent :=
  [.degree, .adjective, .noun, .nounModifier, .preposition, .complement]

/-- The verb cluster. -/
def cluster : List Constituent := [.modal, .auxiliary, .mainVerb]

/-- The attachment sites of the clause, from the highest. -/
def attachment : List Constituent :=
  [.complementizer, .subject, .adverb, .lowerAdverb, .relative, .object, .modifier, .predicate, .pp]

/-- A tree whose labelled nodes are the constituents of a clause. -/
abbrev Tree := RoseTree (Option Constituent)

/-- The right-branching phrase over a list of phrases. -/
def shell : List Tree → List Tree
  | [] => []
  | [t] => [t]
  | t :: ts => [.node none (t :: shell ts)]

/-- The phrases of a clause, each with its parts, from the constituents in their order. -/
def phrases (cs : List Constituent) : List Tree :=
  (cs.foldr (fun c p ↦ if c ∈ parts then (leaf (some c) :: p.1, p.2)
    else ([], .node (some c) (shell p.1) :: p.2)) ([], [])).2

/-- The tree of a clause: its phrases attached in order of height, on the left if they precede the
verb cluster and on the right if they follow it. -/
def tree (cs : List Constituent) : Tree :=
  let isVerb (t : Tree) : Bool := t.value.any (· ∈ cluster)
  let before := (phrases cs).takeWhile (!isVerb ·)
  let after := ((phrases cs).dropWhile (!isVerb ·)).dropWhile isVerb
  attachment.foldr (fun c t ↦
    match before.find? (·.value = some c), after.find? (·.value = some c) with
    | some p, _ => .node none [p, t]
    | none, some p => .node none [t, p]
    | none, none => t) ((shell ((phrases cs).filter isVerb)).headD (leaf none))

/-- The position of a constituent in a tree. -/
def position (t : Tree) (c : Constituent) : Option GornAddress :=
  (t.positionedSubtrees.find? (·.2.value = some c)).map Prod.fst

/-- The positions of the constituents. -/
abbrev labelled (t : Tree) : Set GornAddress := t.positionsWhere (·.value.isSome)

/-! ### What blocks ellipsis -/

/-- Gapping: a verbal head blocks the lower ones. -/
def Higher (b c : Constituent) : Prop := ∃ m ∈ height b, ∃ n ∈ height c, n < m

/-- Zapping: a constituent blocks those it asymmetrically c-commands. -/
def Structural (t : Tree) (b c : Constituent) : Prop :=
  ∃ p ∈ position t b, ∃ q ∈ position t c,
    p ~[mateRelation (labelled t)] q ∧ t.CCommands p q ∧ ¬ t.CCommands q p

/-- Zapping on its linear version: a constituent blocks those it precedes. -/
def Linear (t : Tree) (b c : Constituent) : Prop :=
  ∃ p ∈ position t b, ∃ q ∈ position t c, p ~[mateRelation (labelled t)] q ∧ p.Precedes q

/-- `c` is part of the phrase `d`. -/
def Inside (t : Tree) (c d : Constituent) : Prop :=
  ∃ p ∈ position t c, ∃ q ∈ position t d, q < p

instance : DecidableRel Higher := fun _ _ ↦ inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance (t : Tree) : DecidableRel (Structural t) :=
  fun _ _ ↦ inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance (t : Tree) : DecidableRel (Linear t) := fun _ _ ↦ inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance (t : Tree) : DecidableRel (Inside t) := fun _ _ ↦ inferInstanceAs (Decidable (∃ _ ∈ _, _))

theorem wellFounded_swap_higher : WellFounded (Function.swap Higher) := by
  have : IsTrans Constituent (Function.swap Higher) := ⟨by unfold Function.swap; decide⟩
  have : Std.Irrefl (Function.swap Higher) := ⟨by unfold Function.swap; decide⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

-- what asymmetrically c-commands a node has fewer branching nodes above it
theorem ancestors_ssubset {α : Type*} [Preorder α] {P : Set α} {a b : α} (h : Commands P a b)
    (h' : ¬ Commands P b a) : ancestors P a ⊂ ancestors P b := by
  refine ⟨fun x hx ↦ ⟨hx.1, (h.command hx.1 hx.2).lt_of_not_ge fun hb ↦
    h.not_ge (hb.trans hx.2.le)⟩, fun hba ↦ h' ⟨fun x hx hxb ↦ ?_, h.incompRel.symm⟩⟩
  exact (hba ⟨hx, hxb⟩).2.le

theorem derivable_higher_iff {s : Set Constituent} :
    Derivable Higher s ↔ ∀ c ∈ s, ∀ b, Higher b c → b ∈ s :=
  derivable_iff wellFounded_swap_higher

theorem wellFounded_swap_structural (t : Tree) : WellFounded (Function.swap (Structural t)) := by
  let f (c : Constituent) : Set GornAddress := {x | ∃ p ∈ position t c, x ∈ ancestors t.branching p}
  have : IsTrans Constituent fun x y ↦ f y ⊂ f x := ⟨fun _ _ _ h h' ↦ h'.trans h⟩
  have : Std.Irrefl fun x y : Constituent ↦ f y ⊂ f x := ⟨fun _ h ↦ h.ne rfl⟩
  refine Subrelation.wf (r := fun x y ↦ f y ⊂ f x) ?_ (Finite.wellFounded_of_trans_of_irrefl _)
  rintro c b ⟨p, hp, q, hq, -, h, h'⟩
  have hf {d r} (hr : r ∈ position t d) : f d = ancestors t.branching r := by
    simp only [Option.mem_def] at hr
    simp [f, hr]
  rw [hf hp, hf hq]
  exact ancestors_ssubset h h'

theorem derivable_structural_iff {t : Tree} {s : Set Constituent} :
    Derivable (Structural t) s ↔ ∀ c ∈ s, ∀ b, Structural t b c → b ∈ s :=
  derivable_iff (wellFounded_swap_structural t)

/-! ### The rules -/

/-- The word that a constituent depends on: the finite verb for the subject, the next verbal head
up for a verbal head, and the lexical verb for the others. -/
def governor (cs : List Constituent) : Constituent → Constituent
  | .complementizer | .modal => .complementizer
  | .auxiliary => if .modal ∈ cs then .modal else .complementizer
  | .mainVerb => if .auxiliary ∈ cs then .auxiliary else .complementizer
  | .subject =>
    if .modal ∈ cs then .modal else if .auxiliary ∈ cs then .auxiliary else .mainVerb
  | .relative => .object
  | _ => .mainVerb

/-- A reduced clause: its constituents in their order, those with no parallel in the antecedent
clause, and those that are silent. -/
structure Reduction where
  constituents : List Constituent
  disanaphoric : List Constituent
  elided : List Constituent

namespace Reduction

variable (z : Tree → Constituent → Constituent → Prop) (d : Reduction)

/-- The tree of the reduced clause. -/
abbrev tree (d : Reduction) : Tree := AckemaNeeleman2026.tree d.constituents

/-- Nothing overt blocks the ellipsis of `c`. -/
def Free (r : Constituent → Constituent → Prop) (c : Constituent) : Prop :=
  ∀ b ∈ d.constituents, r b c → b ∈ d.elided

/-- `c` is a dependent of a gapped verbal head. -/
def Stranded (c : Constituent) : Prop :=
  height c = none ∧ c ∉ parts ∧ (height (governor d.constituents c)).isSome ∧
    governor d.constituents c ∈ d.elided

/-- `c` is a disanaphoric DP that can be reduced: it depends on a gapped head, or nothing overt
blocks it. -/
def Reducible (c : Constituent) : Prop :=
  (c = .subject ∨ c = .object) ∧ c ∈ d.disanaphoric ∧ (d.Stranded c ∨ d.Free (z d.tree) c)

/-- Gapping, zapping, or the ellipsis of the dependents of gapped heads elides `c`, a part of a
phrase only if the phrase can be reduced. -/
def Elidable (c : Constituent) : Prop :=
  c ∉ d.disanaphoric ∧
    ((height c).isSome ∧ d.Free Higher c ∨ d.Stranded c ∨ d.Free (z d.tree) c) ∧
    (c ∈ parts → ∃ h ∈ d.constituents, Inside d.tree c h ∧ d.Reducible z h)

/-- The reduction is licensed by gapping and by zapping with the blocking relation `z`: each silent
constituent can be elided, and the anaphoric dependents of gapped heads are silent. -/
def Licensed : Prop :=
  (∀ c ∈ d.elided, d.Elidable z c) ∧
    ∀ c ∈ d.constituents, c ∉ d.disanaphoric → d.Stranded c → c ∈ d.elided

instance (r : Constituent → Constituent → Prop) [DecidableRel r] : DecidablePred (d.Free r) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ ∈ _, _))
instance : DecidablePred d.Stranded := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
instance [∀ t, DecidableRel (z t)] : DecidablePred (d.Reducible z) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
instance [∀ t, DecidableRel (z t)] : DecidablePred (d.Elidable z) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
instance [∀ t, DecidableRel (z t)] : Decidable (d.Licensed z) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Reduction

/-! ### The examples -/

/-- The reduced clause of an example. -/
def reduction (x : Example) : Reduction :=
  ⟨x.lexemes .constituent, x.lexemes .disanaphoric, x.lexemes .elided⟩

/-- The article accepts an example it leaves unmarked or marks `?`. -/
def Accepted (x : Example) : Prop := x.datum.judgment.band ≠ .rejected

instance : DecidablePred Accepted := fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- The two rules accept exactly the reductions that the article accepts. -/
theorem accepted_iff (x : Example) : Accepted x ↔ (reduction x).Licensed Structural := by
  revert x
  decide +kernel

/-- With zapping blocked by what precedes, the account goes wrong on the ellipsis of the verb below
an overt auxiliary (32b) and on the four with overt material after the verb that is attached above
the silent constituent (49b), (53b), (55b), (57b), all of which it lets through. -/
theorem linear_iff (x : Example) : (Accepted x ↔ (reduction x).Licensed Linear) ↔
    x ∉ [.ex_32b, .ex_49b, .ex_53b, .ex_55b, .ex_57b] := by
  revert x
  decide +kernel

/-! ### Movement and deletion -/

section Movement

variable {α : Type*} [PartialOrder α] {s : Set α}

/-- The silent sets of movement and deletion: the words that `a` dominates are deleted after the
yields of the words in `R` have moved out. -/
def DeletedAfterMovement (s : Set α) : Prop :=
  ∃ a, ∃ R ⊆ Set.Ioi a, s = Set.Ici a \ ⋃ r ∈ R, Set.Ici r

/-- Movement and deletion silences exactly the catenae. -/
theorem deletedAfterMovement_iff [Finite α] [PredOrder α] :
    DeletedAfterMovement s ↔ IsCatena s := by
  rw [isCatena_iff]
  constructor
  · rintro ⟨a, R, hR, rfl⟩
    refine ⟨⟨fun x hx y hy z hz ↦ ⟨hx.1.trans hz.1, fun h ↦ hy.2 ?_⟩⟩,
      a, ⟨le_rfl, fun h ↦ ?_⟩, fun x hx ↦ hx.1⟩
    · simp only [Set.mem_iUnion] at h ⊢
      exact h.imp fun r ⟨hr, h⟩ ↦ ⟨hr, le_trans h hz.2⟩
    · simp only [Set.mem_iUnion] at h
      obtain ⟨r, hr, h⟩ := h
      exact (hR hr).not_ge h
  · rintro ⟨hs, a, ha, hmin⟩
    refine ⟨a, Set.Ioi a \ s, Set.sdiff_subset, Set.Subset.antisymm (fun x hx ↦ ⟨hmin hx, ?_⟩)
      fun x hx ↦ by_contra fun hxs ↦ hx.2 ?_⟩
    · simp only [Set.mem_iUnion, not_exists]
      exact fun r hr h ↦ hr.2 (hs.out ha hx ⟨hr.1.le, h⟩)
    · exact Set.mem_biUnion ⟨hx.1.lt_of_ne fun h ↦ hxs (h ▸ ha), hxs⟩ (Set.mem_Ici.2 le_rfl)

end Movement

/-- The dependency tree of a clause. -/
def dependency (cs : List Constituent) : ParentMap Constituent :=
  ⟨governor cs, .complementizer, by
    by_cases hm : Constituent.modal ∈ cs <;> by_cases ha : Constituent.auxiliary ∈ cs <;>
      unfold governor <;> simp only [hm, ha, ite_true, ite_false] <;> decide⟩

/-- The constituents of an example, in the order of its dependency tree. -/
abbrev Word (x : Example) : Type := dependency (reduction x).constituents

/-- The silent constituents of an example. -/
def silent (x : Example) : Finset (Word x) :=
  (reduction x).elided.toFinset

/-- Among the accepted reductions of a clause, movement and deletion gives those that silence no
constituent without the word it depends on. -/
theorem deletedAfterMovement_silent_iff {x : Example} (hx : Accepted x)
    (h : (reduction x).elided ≠ []) (hp : ∀ c ∈ (reduction x).constituents, c ∉ parts) :
    DeletedAfterMovement (silent x : Set (Word x)) ↔ ∀ c ∈ (reduction x).elided,
      governor (reduction x).constituents c ∈ (reduction x).elided := by
  rw [deletedAfterMovement_iff]
  revert x
  decide +kernel

-- *Carla heeft ontslagen*: the subject is silent and the auxiliary is not
theorem not_deletedAfterMovement_22c :
    Accepted .ex_22c ∧ ¬ DeletedAfterMovement (silent .ex_22c : Set (Word .ex_22c)) := by
  rw [deletedAfterMovement_iff]
  decide +kernel

-- *Hendrik Karien*: the subject is overt and the verb it depends on is not
theorem deletedAfterMovement_25 :
    ¬ Accepted .ex_25 ∧ DeletedAfterMovement (silent .ex_25 : Set (Word .ex_25)) := by
  rw [deletedAfterMovement_iff]
  decide +kernel

end AckemaNeeleman2026
