module

public import Linglib.Data.Examples.NewmanBranan2026
public import Studies.Hewett2025

/-!
# Newman and Branan (2026): Paths: the ghosts of features past

Movement out of an adjunct or a subject is usually impossible, but there are exceptions. *What is
the flower open to attract?* has a *wh*-phrase from an adjunct clause whose silent subject is
controlled by *the flower*. Where the silent subject is not controlled, as in *What is the door open
to listen to?*, the movement is excluded, and so is a parasitic gap. In German and Czech a phrase
can leave a subject once the object is scrambled across it. In each of these cases, the paper
argues, the *v*P has more than one specifier, and the second of them is transparent while the first
is opaque.

The account concerns when a probe searches. A head that has merged with a phrase keeps a record of
the feature that the phrase checked, and the record projects. It always projects from a head to its
own projections. It projects out of a maximal projection only if the sister of that phrase is
*indivisible*, that is, a word or a node that took features from only one of its daughters. A node
is examined only if its mother bears a feature that the goal has checked. So there must be a *path*
to the goal, and where the sister of the probe has no such feature the search does not begin.

We define the records on derivations and prove that the sister of a probe bears a feature exactly if
there is a path from it to a phrase that checked the feature. The phrases that merge with a head are
alternately transparent and opaque, beginning with the complement, which is transparent. This gives
the judgments of the paper's examples. A derivation has a path for control into an adjunct clause
exactly if it has one for *wh*-movement and one for the binding of the operator of a parasitic gap.

A path restricts the goals of a search and does not say which goal is closest. Whether the
search goes depth first or breadth first, it finds the closest goal among those with a path, by the
order that belongs to the strategy. No definition of closeness has the effect of a path, because
some goal is always closest when there are goals at all.

## Implementation notes

* A derivation records at each Merge which of the two objects projects and what the other checks.
  Only the features that take part in the dependencies are recorded, and not, for example, the
  selection of a verb phrase by *v*.
* The paper leaves open whether a phrase that has checked nothing projects, and one option it
  mentions is that there are no such phrases. Here the sister of an indivisible node counts as
  projecting whether or not it has checked anything.
* Features carry an index for the phrase that checked them, which the paper adopts tentatively.
* The paper does not fix an order of search. The two strategies are those of Hewett's study, and the
  results that combine them with paths are ours, as is the result that no key has the effect of a
  path.
* The silent subject of an adjunct clause stays in the *v*P. The paper has it move to the edge of
  the clause, which changes nothing for a clause that is a specifier by itself. If it were at the
  edge together with an operator, two adjunct clauses merged with each other would not project.
* With several adjunct clauses the subject is the first specifier and the *wh*-phrase the last, as
  the paper assumes for the licensing of parasitic gaps.
* A sentence is predicted to be acceptable if one of its structures has the paths it needs. Control
  is obligatory in a structure exactly if it has a path for control, following the view that the
  other reading arises where control cannot be established.
* The gap in a subject is put in the specifier of the noun phrase, on the paper's suggestion that
  the head of a noun phrase may attract *wh*-phrases.

## TODO

* Subjects that have raised out of the *v*P, which are opaque after scrambling too. The paper leaves
  open how the copies of a phrase interact with projection.
* The appendix, on weak islands.

## References

* [newman-branan-2026]
* [hewett-2025]
* [muller-2010]
* [nissenbaum-2000]
-/

@[expose] public section

namespace NewmanBranan2026

open RoseTree Examples
open Hewett2025 (goals)

variable {τ κ : Type*} {F : τ}

/-! ### The projection of checked features -/

/-- A syntactic object with the history of its Merges. -/
inductive Derivation (τ : Type*)
  /-- a word -/
  | word
  /-- a head or a projection of it, merged with a maximal projection that checks features on it -/
  | merge (checked : List τ) (head sister : Derivation τ)
  /-- two maximal projections, neither of which projects its category -/
  | pair (left right : Derivation τ)

namespace Derivation

/-- (30): an object is indivisible if it is a word or has features from only one of its daughters.
A head always projects its features, so its sister is the one that may not. -/
def Indivisible : Derivation τ → Prop
  | word => True
  | merge _ h _ => ¬ h.Indivisible
  | pair l r => ¬ (l.Indivisible ∧ r.Indivisible)

instance decidableIndivisible : DecidablePred (Indivisible (τ := τ))
  | word => .isTrue trivial
  | merge _ h _ => @instDecidableNot _ (decidableIndivisible h)
  | pair l r =>
    @instDecidableNot _ (@instDecidableAnd _ _ (decidableIndivisible l) (decidableIndivisible r))

/-- (29): an object bears the features checked on its head, those of the head, and those of a
maximal projection whose sister is indivisible. -/
def Bears (F : τ) : Derivation τ → Prop
  | word => False
  | merge c h s => F ∈ c ∨ h.Bears F ∨ h.Indivisible ∧ s.Bears F
  | pair l r => r.Indivisible ∧ l.Bears F ∨ l.Indivisible ∧ r.Bears F

instance decidableBears [DecidableEq τ] (F : τ) : DecidablePred (Bears F)
  | word => .isFalse id
  | merge _ h s => by
    have := decidableBears F h; have := decidableBears F s; unfold Bears; infer_instance
  | pair l r => by
    have := decidableBears F l; have := decidableBears F r; unfold Bears; infer_instance

/-- The projection of a word that merges with the listed phrases in order, each with the features it
checks. The first is the complement and the rest are specifiers. -/
def ofList (l : List (List τ × Derivation τ)) : Derivation τ :=
  l.foldl (fun h m ↦ merge m.1 h m.2) word

theorem ofList_concat (l : List (List τ × Derivation τ)) (c : List τ) (d : Derivation τ) :
    ofList (l ++ [(c, d)]) = merge c (ofList l) d := by
  simp [ofList]

theorem indivisible_ofList (l : List (List τ × Derivation τ)) :
    (ofList l).Indivisible ↔ Even l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [ofList, Indivisible]
  | append_singleton l m ih =>
    obtain ⟨c, d⟩ := m
    simp [ofList_concat, Indivisible, ih, Nat.even_add_one]

theorem bears_ofList {l : List (List τ × Derivation τ)} :
    (ofList l).Bears F ↔
      ∃ (n : ℕ) (c : List τ) (d : Derivation τ),
        l[n]? = some (c, d) ∧ (F ∈ c ∨ Even n ∧ d.Bears F) := by
  induction l using List.reverseRecOn with
  | nil => simp [ofList, Bears]
  | append_singleton l m ih =>
    obtain ⟨c, d⟩ := m
    simp only [ofList_concat, Bears, ih, indivisible_ofList]
    constructor
    · rintro (h | ⟨n, c', d', hm, h⟩ | h)
      · exact ⟨l.length, c, d, by simp, .inl h⟩
      · exact ⟨n, c', d', by grind, h⟩
      · exact ⟨l.length, c, d, by simp, .inr h⟩
    · rintro ⟨n, c', d', hm, h⟩
      grind

/-- The phrases that merge with a head are alternately transparent and opaque. If only the phrase
merged after `n` others has a feature, the whole bears it exactly if `n` is even: for a complement
and a second specifier, and not for a first specifier. -/
theorem bears_ofList_iff_even {l : List (List τ × Derivation τ)} {n : ℕ} {c : List τ}
    {d : Derivation τ} (hn : l[n]? = some (c, d)) (hd : d.Bears F) (hc : ∀ m ∈ l, F ∉ m.1)
    (hl : ∀ m c' d', l[m]? = some (c', d') → d'.Bears F → m = n) :
    (ofList l).Bears F ↔ Even n := by
  rw [bears_ofList]
  refine ⟨?_, fun h ↦ ⟨n, c, d, hn, .inr ⟨h, hd⟩⟩⟩
  rintro ⟨m, c', d', hm, h | ⟨he, hb⟩⟩
  · exact (hc _ (List.mem_of_getElem? hm) h).elim
  · exact hl m c' d' hm hb ▸ he

/-- Each of two maximal projections merged with each other projects if the other has merged with an
even number of phrases, as an adjunct clause has that has a complement and one specifier. -/
theorem bears_pair_ofList {l r : List (List τ × Derivation τ)} :
    (pair (ofList l) (ofList r)).Bears F ↔
      Even r.length ∧ (ofList l).Bears F ∨ Even l.length ∧ (ofList r).Bears F := by
  rw [Bears, indivisible_ofList, indivisible_ofList]

/-- A derivation with its features read through a map. -/
def map (f : τ → κ) : Derivation τ → Derivation κ
  | word => word
  | merge c h s => merge (c.map f) (h.map f) (s.map f)
  | pair l r => pair (l.map f) (r.map f)

end Derivation

/-! ### Paths -/

/-- A node of the tree of a derivation. -/
structure Node (τ : Type*) where
  /-- The features that the object checked on its sister. -/
  checked : List τ
  /-- The object. -/
  derivation : Derivation τ

/-- The tree of an object that checked the features `c`. -/
def tree (c : List τ) : Derivation τ → RoseTree (Node τ)
  | .word => .node ⟨c, .word⟩ []
  | .merge c' h s => .node ⟨c, .merge c' h s⟩ [tree [] h, tree c' s]
  | .pair l r => .node ⟨c, .pair l r⟩ [tree [] l, tree [] r]

@[simp] theorem value_tree (c : List τ) (d : Derivation τ) : (tree c d).value = ⟨c, d⟩ := by
  cases d <;> rfl

/-- (21): the phrases that checked `F` and to which there is a path from the root, each node above
them bearing `F`. -/
def accessible (F : τ) (t : RoseTree (Node τ)) : Set GornAddress :=
  {p | p ∈ goals (F ∈ ·.checked) t ∧ ∀ q < p, q ∈ goals (·.derivation.Bears F) t}

private theorem forall_lt_of_mul {R : GornAddress → Prop} {i : ℕ} {p : GornAddress} :
    (∀ q < .of i * p, R q) ↔ R 1 ∧ ∀ q < p, R (.of i * q) := by
  constructor
  · exact fun h ↦ ⟨h 1 (bot_lt_iff_ne_bot.2 (GornAddress.of_mul_ne_one i p)),
      fun q hq ↦ h _ (mul_lt_mul_right hq _)⟩
  · rintro ⟨h₁, h⟩ q hq
    obtain rfl | ⟨j, q, rfl⟩ := q.eq_one_or_exists_of_mul
    · exact h₁
    · obtain ⟨rfl, -⟩ := GornAddress.of_mul_le_of_mul.1 hq.le
      exact h q (lt_of_mul_lt_mul_left' hq)

theorem one_mem_accessible {c : List τ} {d : Derivation τ} :
    1 ∈ accessible F (tree c d) ↔ F ∈ c := by
  simp [accessible, mem_positionsWhere]

theorem of_mul_mem_accessible {c : List τ} {d : Derivation τ} {i : ℕ} {p : GornAddress} :
    .of i * p ∈ accessible F (tree c d) ↔
      d.Bears F ∧ ∃ t, (tree c d).children[i]? = some t ∧ p ∈ accessible F t := by
  rw [accessible, Set.mem_ofPred_eq, forall_lt_of_mul]
  cases h : (tree c d).children[i]? <;> simp [mem_positionsWhere, h, accessible]
  tauto

private theorem exists_ne_one_of_bears {c : List τ} {d : Derivation τ} (hd : d.Bears F) :
    ∃ p ∈ accessible F (tree c d), p ≠ 1 := by
  have step {c d} {i : ℕ} {t : RoseTree (Node τ)} (hd : Derivation.Bears F d)
      (ht : (tree c d).children[i]? = some t) (h : (accessible F t).Nonempty) :
      ∃ p ∈ accessible F (tree c d), p ≠ 1 :=
    h.elim fun p hp ↦ ⟨.of i * p, of_mul_mem_accessible.2 ⟨hd, t, ht, hp⟩,
      GornAddress.of_mul_ne_one i p⟩
  induction d generalizing c with
  | word => exact hd.elim
  | merge c' h s ihh ihs =>
    obtain hc | hh | ⟨-, hs⟩ := id hd
    · exact step (i := 1) hd rfl ⟨1, one_mem_accessible.2 hc⟩
    · exact step (i := 0) hd rfl ((ihh hh).imp fun _ ↦ And.left)
    · exact step (i := 1) hd rfl ((ihs hs).imp fun _ ↦ And.left)
  | pair l r ihl ihr =>
    obtain ⟨-, hl⟩ | ⟨-, hr⟩ := id hd
    · exact step (i := 0) hd rfl ((ihl hl).imp fun _ ↦ And.left)
    · exact step (i := 1) hd rfl ((ihr hr).imp fun _ ↦ And.left)

/-- (25): the sister of a probe bears a feature exactly if there is a path from it to a phrase that
checked the feature. -/
theorem accessible_nonempty_iff {d : Derivation τ} :
    (accessible F (tree [] d)).Nonempty ↔ d.Bears F := by
  refine ⟨?_, fun h ↦ (exists_ne_one_of_bears h).imp fun _ ↦ And.left⟩
  rintro ⟨p, hp⟩
  obtain rfl | ⟨i, p, rfl⟩ := p.eq_one_or_exists_of_mul
  · exact absurd (one_mem_accessible.1 hp) List.not_mem_nil
  · exact (of_mul_mem_accessible.1 hp).1

instance [DecidableEq τ] (F : τ) (t : RoseTree (Node τ)) : DecidablePred (· ∈ accessible F t) :=
  fun p ↦ decidable_of_iff (p ∈ goals (F ∈ ·.checked) t ∧
      ∀ q ∈ p.inits, q ≠ p → q ∈ goals (·.derivation.Bears F) t) <|
    and_congr_right fun _ ↦ ⟨fun h q hq ↦ h q (GornAddress.mem_inits.2 hq.le) hq.ne,
      fun h q hq hne ↦ h q ((GornAddress.mem_inits.1 hq).lt_of_ne hne)⟩

/-! ### Search -/

section Prune

variable {α β : Type*} (Q : α → Prop) [DecidablePred Q] {P : α → Prop}

/-- The part of a tree that is examined when the daughters of a node are examined only if it
satisfies `Q`. -/
def prune : RoseTree α → RoseTree α := fold fun a cs ↦ node a (if Q a then cs else [])

theorem prune_node (a : α) (cs : List (RoseTree α)) :
    prune Q (node a cs) = node a (if Q a then cs.map (prune Q) else []) :=
  fold_node ..

theorem goals_prune (t : RoseTree α) :
    goals P (prune Q t) = {p | p ∈ goals P t ∧ ∀ q < p, q ∈ goals Q t} := by
  ext p
  change p ∈ goals P (prune Q t) ↔ p ∈ goals P t ∧ ∀ q < p, q ∈ goals Q t
  induction p generalizing t with
  | one =>
    obtain ⟨a, cs⟩ := t
    simp [mem_positionsWhere, prune_node]
  | of_mul i p ih =>
    obtain ⟨a, cs⟩ := t
    rw [forall_lt_of_mul]
    by_cases h : Q a
    · cases hc : cs[i]? with
      | none => simp [mem_positionsWhere, prune_node, h, hc]
      | some c =>
        have := ih c
        simp_all [mem_positionsWhere, prune_node]
    · simp [mem_positionsWhere, prune_node, h]

/-- Whatever the key by which closeness is measured, some match is closest if there are any. -/
theorem exists_minimalFor_goals [Preorder β] {t : RoseTree α} (k : GornAddress → β)
    (h : (goals P t).Nonempty) : ∃ p, MinimalFor (· ∈ goals P t) k p :=
  Set.Finite.exists_minimalFor k _ (t.vertices.finite_toSet.subset fun _ hp ↦
    mem_vertices.2 (positionsWhere_subset_validPaths _ _ hp)) h

end Prune

/-- No key has the effect of a path: where the sister of the probe does not bear the feature, a
phrase that checked it is closest by any key and is not accessible. -/
theorem exists_minimalFor_notMem_accessible {β : Type*} [Preorder β] {d : Derivation τ}
    (hd : ¬ d.Bears F) (h : (goals (F ∈ ·.checked) (tree [] d)).Nonempty) (k : GornAddress → β) :
    ∃ p, MinimalFor (· ∈ goals (F ∈ ·.checked) (tree [] d)) k p ∧
      p ∉ accessible F (tree [] d) :=
  (exists_minimalFor_goals k h).imp fun p hp ↦
    ⟨hp, fun ha ↦ hd (accessible_nonempty_iff.1 ⟨p, ha⟩)⟩

section Search

variable [DecidableEq τ] {t : RoseTree (Node τ)} {a : GornAddress}

/-- A depth-first search that examines the daughters of a node only if it bears the feature finds
the first of the accessible phrases in the lexicographic order of addresses. -/
theorem search_depthFirst_prune :
    Hewett2025.search .depthFirst (F ∈ ·.checked) (prune (·.derivation.Bears F) t) = some a ↔
      MinimalFor (· ∈ accessible F t) GornAddress.toList a := by
  rw [Hewett2025.search_depthFirst, goals_prune]; rfl

/-- A breadth-first search that examines the daughters of a node only if it bears the feature finds
the leftmost of the least embedded accessible phrases. -/
theorem search_breadthFirst_prune :
    Hewett2025.search .breadthFirst (F ∈ ·.checked) (prune (·.derivation.Bears F) t) = some a ↔
      MinimalFor (· ∈ accessible F t) Hewett2025.level a := by
  rw [Hewett2025.search_breadthFirst, goals_prune]; rfl

end Search

/-! ### Clauses -/

/-- The features that drive Merge. -/
inductive Feature
  /-- [•D•], checked by a noun phrase -/
  | d
  /-- [•wh•], checked by a *wh*-phrase or the operator of a parasitic gap -/
  | wh
  deriving DecidableEq

/-- The phrases that check features. -/
inductive Item
  /-- the subject of the matrix clause -/
  | subject
  /-- a noun phrase in the matrix verb phrase -/
  | object
  /-- the silent subject of an adjunct clause -/
  | pro
  /-- a noun phrase in the verb phrase of an adjunct clause -/
  | adjunctObject
  /-- the `n`-th *wh*-phrase or operator that has moved inside an adjunct clause or a subject -/
  | operator (n : ℕ)
  deriving DecidableEq

/-- A checked feature with the phrase that checked it. -/
abbrev Token := Feature × Item

open Derivation

/-- A noun phrase. -/
abbrev nominal : Derivation Token := ofList [([], word)]

/-- A verb phrase with a noun phrase or without. -/
abbrev verbPhrase : Option Item → Derivation Token
  | none => ofList [([], word)]
  | some i => ofList [([(.d, i)], nominal)]

/-- (36): an adjunct clause with a silent subject. With an operator, the verb phrase has a gap, and
the operator moves through the *v*P to the edge of the clause. -/
def adjunctClause : Option ℕ → Derivation Token
  | none => ofList [([], ofList [([], verbPhrase (some .adjunctObject)), ([(.d, .pro)], nominal)])]
  | some n =>
    ofList [([], ofList [([], verbPhrase (some (.operator n))), ([(.d, .pro)], nominal),
      ([(.d, .operator n), (.wh, .operator n)], nominal)]), ([(.wh, .operator n)], nominal)]

/-- A *v*P with its specifiers in the order of Merge. -/
abbrev vP (o : Option Item) (specifiers : List (List Token × Derivation Token)) :
    Derivation Token :=
  ofList (([], verbPhrase o) :: specifiers)

/-- The projection of T below its specifier, which is the sister of a raised subject. -/
abbrev tBar (v : Derivation Token) : Derivation Token := ofList [([], v)]

/-- A TP with a noun phrase raised to its specifier, which is the sister of C. -/
abbrev tP (raised : Item) (v : Derivation Token) : Derivation Token :=
  ofList [([], v), ([(.d, raised)], nominal)]

/-! ### Dependencies into an adjunct clause -/

/-- The orders in which the subject and an adjunct clause merge with *v*. -/
inductive Order
  /-- The adjunct clause is the second specifier. -/
  | subjectFirst
  /-- The adjunct clause is the first specifier. -/
  | adjunctFirst
  deriving DecidableEq, Fintype

/-- The *v*P with a subject and an adjunct clause. -/
def Order.vP (o : Option Item) (a : Option ℕ) : Order → Derivation Token
  | .subjectFirst => NewmanBranan2026.vP o [([(.d, .subject)], nominal), ([], adjunctClause a)]
  | .adjunctFirst => NewmanBranan2026.vP o [([], adjunctClause a), ([(.d, .subject)], nominal)]

/-- The internal noun phrase of the matrix verb phrase. -/
def internal : NounPhrase → Option Item
  | .absent => none
  | .present => some .object

/-- There is a path for control, from the raised subject to the silent subject. -/
def Controls (v : Derivation Token) : Prop := (tBar v).Bears (.d, .pro)

/-- There is a path for a dependency of the operator in an adjunct clause. A *wh*-phrase is found
from C. The operator of a parasitic gap is found from the *wh*-phrase that merges with the *v*P
next. -/
def Licenses (v : Derivation Token) (n : ℕ) : Dependency → Prop
  | .none => True
  | .wh => (tP .subject v).Bears (.wh, .operator n)
  | .parasiticGap => v.Bears (.wh, .operator n)

instance (v : Derivation Token) : Decidable (Controls v) := by unfold Controls; infer_instance

instance (v : Derivation Token) (n : ℕ) (x : Dependency) : Decidable (Licenses v n x) := by
  cases x <;> unfold Licenses <;> infer_instance

/-- There is a path for control exactly if the adjunct clause is the second specifier. -/
theorem controls_iff (x : NounPhrase) (a : Option ℕ) (o : Order) :
    Controls (o.vP (internal x) a) ↔ o = .subjectFirst := by
  cases a <;> cases x <;> cases o <;>
    simp [Controls, Order.vP, internal, adjunctClause, ofList, Bears, Indivisible]

/-- Transparency is general. An adjunct clause that is open to *wh*-movement or to the binding of an
operator is open to control, and the reverse. -/
theorem licenses_iff_controls (x : NounPhrase) (n : ℕ) (o : Order) {y : Dependency}
    (hy : y ≠ .none) :
    Licenses (o.vP (internal x) (some n)) n y ↔ Controls (o.vP (internal x) (some n)) := by
  cases y <;> cases x <;> cases o <;> first
    | exact absurd rfl hy
    | simp [Licenses, Controls, Order.vP, internal, adjunctClause, ofList, Bears, Indivisible]

/-- With the adjunct clause as the first specifier, some *wh*-phrase in it is closest by any key,
and no *wh*-phrase is accessible from C. -/
theorem exists_minimalFor_adjunctFirst {β : Type*} [Preorder β] (k : GornAddress → β) :
    let t := tree [] (tP .subject (Order.adjunctFirst.vP none (some 0)))
    (∃ p, MinimalFor (· ∈ goals ((Feature.wh, Item.operator 0) ∈ ·.checked) t) k p) ∧
      accessible (Feature.wh, Item.operator 0) t = ∅ := by
  refine ⟨exists_minimalFor_goals k ⟨⟨[0, 1, 0, 1, 1]⟩, ?_⟩, ?_⟩
  · decide +kernel
  · rw [← Set.not_nonempty_iff_eq_empty, accessible_nonempty_iff]
    decide

/-- The operator in the adjunct clause, where there is a dependency that needs one. -/
def operator : Dependency → Option ℕ
  | .none => none
  | _ => some 0

/-- A sentence with an adjunct clause is acceptable exactly if, in one of the two orders, there is a
path for control just if control is obligatory, and a path for the other dependency. -/
theorem acceptable_iff_exists_order (x : Example) {c : Control} {y : Dependency} {m : NounPhrase}
    (hc : x.control = some c) (hy : x.dependency = some y) (hm : x.nounPhrase = some m) :
    x.datum.judgment = .acceptable ↔
      ∃ o : Order, (Controls (o.vP (internal m) (operator y)) ↔ c = .obligatory) ∧
        Licenses (o.vP (internal m) (operator y)) 0 y := by
  cases x <;> cases hc <;> cases hy <;> cases hm <;> decide

/-! ### Features without indices -/

/-- If features did not record which phrase checked them, the silent subject of an adjunct clause in
the first specifier would be accessible exactly if the verb phrase has a noun phrase, so that a
transitive clause would have obligatory control whatever its structure. -/
theorem pro_mem_accessible_map_iff (x : NounPhrase) :
    (∃ p ∈ goals ((Feature.d, Item.pro) ∈ ·.checked)
        (tree [] (tBar (Order.adjunctFirst.vP (internal x) none))),
      p ∈ accessible Feature.d
        (tree [] ((tBar (Order.adjunctFirst.vP (internal x) none)).map Prod.fst))) ↔
      x = .present := by
  have key {t : RoseTree (Node Token)} {R : GornAddress → Prop} :
      (∃ p ∈ goals ((Feature.d, Item.pro) ∈ ·.checked) t, R p) ↔
        ∃ p ∈ t.vertices, p ∈ goals ((Feature.d, Item.pro) ∈ ·.checked) t ∧ R p :=
    exists_congr fun p ↦ ⟨fun h ↦ ⟨mem_vertices.2 (positionsWhere_subset_validPaths _ _ h.1), h⟩,
      And.right⟩
  rw [key]
  cases x <;> decide +kernel

/-! ### Movement out of a subject -/

/-- A subject out of which a *wh*-phrase moves through the specifier of the noun phrase. -/
abbrev subjectWithGap : Derivation Token :=
  ofList [([], nominal), ([(.wh, .operator 0)], nominal)]

/-- The sisters of C in a clause with the object in a given position. A scrambled object passes
through a specifier of *v*P, which merges before the subject or after it. -/
def sistersOfC : ObjectPosition → List (Derivation Token)
  | .inSitu => [tBar (vP (some .object) [([(.d, .subject)], subjectWithGap)])]
  | .scrambled =>
    [tP .object
        (vP (some .object) [([(.d, .object)], nominal), ([(.d, .subject)], subjectWithGap)]),
      tP .object
        (vP (some .object) [([(.d, .subject)], subjectWithGap), ([(.d, .object)], nominal)])]

/-- Movement out of a subject is excluded exactly if C has no path into the subject. -/
theorem ungrammatical_iff_not_exists_bears (x : Example) {o : ObjectPosition}
    (ho : x.object = some o) :
    x.datum.judgment = .ungrammatical ↔
      ¬ ∃ d ∈ sistersOfC o, d.Bears (.wh, .operator 0) := by
  cases x <;> cases ho <;> decide

/-! ### Several adjunct clauses -/

/-- The ways to group adjunct clauses into specifiers. (42): two adjacent clauses may merge with
each other first if both have a parasitic gap or neither has. -/
def groupings : List (Option ℕ) → List (List (Derivation Token))
  | [] => [[]]
  | [a] => [[adjunctClause a]]
  | a :: b :: l =>
    (groupings (b :: l)).map (adjunctClause a :: ·) ++
      if a.isSome = b.isSome then
        (groupings l).map (pair (adjunctClause a) (adjunctClause b) :: ·) else []

/-- The adjunct clauses of a sentence, each with the number of its operator if it has one. -/
def clauses : Adjuncts → List (Option ℕ)
  | .gapGap => [some 0, some 1]
  | .noneGap => [none, some 0]
  | .gapNone => [some 0, none]
  | .gapNoneGap => [some 0, none, some 1]

/-- A sentence with several adjunct clauses is acceptable exactly if they can be grouped into
specifiers above the subject so that every operator is accessible to the *wh*-phrase above them. -/
theorem acceptable_iff_exists_grouping (x : Example) {a : Adjuncts} (ha : x.adjuncts = some a) :
    x.datum.judgment = .acceptable ↔
      ∃ g ∈ groupings (clauses a), ∀ n ∈ (clauses a).reduceOption,
        (vP (some .object) (([(.d, .subject)], nominal) :: g.map ([], ·))).Bears
          (.wh, .operator n) := by
  cases x <;> cases ha <;> decide

end NewmanBranan2026
