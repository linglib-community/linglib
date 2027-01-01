module

public import Linglib.Core.Data.List.MinMax
public import Linglib.Core.Data.RoseTree.PositionsWhere
public import Linglib.Data.Examples.Hewett2025
public import Linglib.Syntax.Command.Closeness
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Syntax.Minimalist.Probe.Basic

/-!
# Hewett (2025): The precedence component in intervention effects

When a verb phrase contains several constituents that could become the subject of an English
passive, only the leftmost of them can. The passive of *depend on Krishna for money* is *Krishna
was depended on for money* and not *Money was depended on Krishna for*. Neither noun phrase
c-commands the other, so a definition of closeness by c-command does not choose between them.

The paper has the passive head search its sister for a noun phrase or a clause. The search
evaluates a node, goes on to its daughters from left to right, and finishes what is below one
daughter before it turns to the next. It stops at the first node that matches. We define the search
on ordered trees, together with the breadth-first search that the paper rejects, and show that each
finds the match that is least in an order of the nodes. For the depth-first search this is the
lexicographic order of addresses, in which a node comes before the nodes it dominates and the nodes
it precedes. For the breadth-first search the order compares depth first.

On the structures that the paper gives to English verb phrases, the depth-first search finds the
first constituent in the base order that is attracted. This gives the judgments of the paper's
examples of passives and of *wh*-questions. The breadth-first search finds the noun phrase in the
*by*-phrase whenever there is one, since a phrase adjoined last is the least embedded. Where both
arguments are prepositional phrases, every noun phrase is closest by c-command, and also by the
maximal projections that dominate it.

## Implementation notes

* The search is a recursion on the list of nodes met and not yet evaluated. The two strategies
  differ only in the end of the list at which the daughters of a node are added.
* A tree labels the noun phrases and clauses that could move, with no structure inside them. The
  verb is not raised, and the external argument of an active is left out.
* The paper lets a search pass over a domain that has been spelled out. No example here needs it.
* A constituent counts as first or second by the base order. An extraposed clause is where it was
  before extraposition, as the paper has passive movement come first.

## TODO

* The paper's argument that the ascending and descending structures of a verb phrase are both
  needed, from parasitic gaps and the binding of pronouns.
* The appendices, on passives of themes and on further classes of verbs.

## References

* [hewett-2025]
* [chomsky-1995]
-/

@[expose] public section

namespace Hewett2025

open RoseTree PhraseStructure Minimalist

variable {α β : Type*}

/-! ### The search -/

/-- The orders in which a search may take up the nodes it has met and not yet evaluated. -/
inductive Strategy
  /-- (12): the daughters of a node before the nodes met earlier -/
  | depthFirst
  /-- (11): the nodes met earlier before the daughters of a node -/
  | breadthFirst
  deriving DecidableEq

/-- A node with its address in the domain of the search. -/
abbrev Node (α : Type*) := GornAddress × RoseTree α

/-- The daughters of a node, from left to right. -/
def daughters (n : Node α) : List (Node α) := n.2.children.mapIdx fun i c ↦ (n.1 * .of i, c)

/-- The nodes still to be evaluated once the daughters of a node are added to them. -/
def Strategy.push : Strategy → List (Node α) → List (Node α) → List (Node α)
  | .depthFirst, new, rest => new ++ rest
  | .breadthFirst, new, rest => rest ++ new

theorem mem_daughters {n m : Node α} :
    m ∈ daughters n ↔ ∃ i, n.2.children[i]? = some m.2 ∧ m.1 = n.1 * .of i := by
  obtain ⟨p, c⟩ := m
  simp only [daughters, List.mem_mapIdx, List.getElem?_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨i, ⟨hi, rfl⟩, rfl⟩
  · rintro ⟨i, ⟨hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

@[simp] theorem Strategy.mem_push {S : Strategy} {new rest : List (Node α)} {n : Node α} :
    n ∈ S.push new rest ↔ n ∈ new ∨ n ∈ rest := by
  cases S <;> simp [push, or_comm]

private theorem sum_numNodes_push (S : Strategy) (n : Node α) (rest : List (Node α)) :
    ((S.push (daughters n) rest).map fun m ↦ m.2.numNodes).sum <
      ((n :: rest).map fun m ↦ m.2.numNodes).sum := by
  obtain ⟨p, ⟨a, cs⟩⟩ := n
  have : ((daughters (p, RoseTree.node a cs)).map fun m ↦ m.2.numNodes) = cs.map numNodes := by
    refine List.ext_getElem (by simp [daughters]) fun i _ _ ↦ by simp [daughters]
  cases S
  · simp [Strategy.push, this]
  · simp [Strategy.push, this]; omega

section Search

variable (S : Strategy) (P : α → Prop) [DecidablePred P]

/-- The address of the first node satisfying `P` in a search that has the listed nodes still to
evaluate. -/
def searchFrom : List (Node α) → Option GornAddress
  | [] => none
  | n :: rest => if P n.2.value then some n.1 else searchFrom (S.push (daughters n) rest)
termination_by A => (A.map fun m ↦ m.2.numNodes).sum
decreasing_by exact sum_numNodes_push S n rest

/-- (13): the search of a domain, which begins at its root. -/
def search (t : RoseTree α) : Option GornAddress := searchFrom S P [(1, t)]

/-- The addresses of the nodes that match. -/
abbrev goals (t : RoseTree α) : Set GornAddress := t.positionsWhere fun s ↦ P s.value

/-- The addresses of the nodes that match at or below the listed nodes. -/
def Pending (A : List (Node α)) (p : GornAddress) : Prop :=
  ∃ n ∈ A, ∃ q ∈ goals P n.2, p = n.1 * q

variable {S P}

omit [DecidablePred P] in
private theorem pending_cons {n : Node α} {rest : List (Node α)} (hn : ¬ P n.2.value)
    {p : GornAddress} :
    Pending P (n :: rest) p ↔ Pending P (S.push (daughters n) rest) p := by
  constructor
  · rintro ⟨m, hm, q, ⟨s, hs, hP⟩, rfl⟩
    obtain rfl | hm := List.mem_cons.1 hm
    · obtain rfl | ⟨i, q, rfl⟩ := q.eq_one_or_exists_of_mul
      · simp at hs; exact absurd (hs ▸ hP) hn
      · obtain ⟨c, hc, hs⟩ := getElem?_of_mul_eq_some_iff.1 hs
        exact ⟨(m.1 * .of i, c), S.mem_push.2 (.inl (mem_daughters.2 ⟨i, hc, rfl⟩)), q,
          ⟨s, hs, hP⟩, (mul_assoc ..).symm⟩
    · exact ⟨m, S.mem_push.2 (.inr hm), q, ⟨s, hs, hP⟩, rfl⟩
  · rintro ⟨m, hm, q, ⟨s, hs, hP⟩, rfl⟩
    obtain hm | hm := S.mem_push.1 hm
    · obtain ⟨i, hc, hi⟩ := mem_daughters.1 hm
      exact ⟨n, List.mem_cons_self, .of i * q,
        ⟨s, getElem?_of_mul_eq_some_iff.2 ⟨_, hc, hs⟩, hP⟩, by rw [hi, mul_assoc]⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, q, ⟨s, hs, hP⟩, rfl⟩

/-- A search finds the match of least key if the key of the node it evaluates is always least among
the nodes at or below those still to be evaluated. -/
theorem searchFrom_eq_some_iff [LinearOrder β] {k : GornAddress → β} (hk : Function.Injective k)
    (I : List (Node α) → Prop)
    (hle : ∀ n rest, I (n :: rest) → ∀ m ∈ n :: rest, ∀ q, k n.1 ≤ k (m.1 * q))
    (hI : ∀ n rest, I (n :: rest) → I (S.push (daughters n) rest))
    {A : List (Node α)} (hA : I A) {a : GornAddress} :
    searchFrom S P A = some a ↔ MinimalFor (Pending P A) k a := by
  induction A using searchFrom.induct S P with
  | case1 => simp [searchFrom, MinimalFor, Pending]
  | case2 n rest h =>
    rw [searchFrom, ite_eq_left h, Option.some.injEq]
    have hp : Pending P (n :: rest) n.1 :=
      ⟨n, List.mem_cons_self, 1, ⟨n.2, by simp, h⟩, (mul_one _).symm⟩
    have hl : ∀ p, Pending P (n :: rest) p → k n.1 ≤ k p := by
      rintro _ ⟨m, hm, q, -, rfl⟩; exact hle n rest hA m hm q
    exact ⟨fun e ↦ e ▸ ⟨hp, fun p h _ ↦ hl p h⟩, fun ha ↦ hk ((hl a ha.1).antisymm (ha.le hp))⟩
  | case3 n rest h ih =>
    rw [searchFrom, ite_eq_right h, ih (hI n rest hA)]
    rw [show Pending P (n :: rest) = Pending P (S.push (daughters n) rest) from
      funext fun p ↦ propext (pending_cons h)]

omit [DecidablePred P] in
private theorem pending_singleton {t : RoseTree α} : Pending P [(1, t)] = (· ∈ goals P t) := by
  funext p; simp [Pending]

private theorem daughters_pairwise {R : GornAddress → GornAddress → Prop} (n : Node α)
    (h : ∀ i j, i < j → R (n.1 * .of i) (n.1 * .of j)) :
    (daughters n).Pairwise fun x y ↦ R x.1 y.1 := by
  rw [daughters, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using h i j hij

/-- The depth-first search finds the match whose address is least in the lexicographic order. -/
theorem search_depthFirst {t : RoseTree α} {a : GornAddress} :
    search .depthFirst P t = some a ↔ MinimalFor (· ∈ goals P t) GornAddress.toList a := by
  rw [search, ← pending_singleton]
  refine searchFrom_eq_some_iff GornAddress.toList_injective
    (fun A ↦ A.Pairwise fun x y ↦ x.1.Precedes y.1) ?_ ?_ (List.pairwise_singleton _ _)
  · intro n rest h m hm q
    obtain rfl | hm := List.mem_cons.1 hm
    · exact not_lt.1 (List.not_lt.2 (List.le_append_left (l₁ := m.1.toList) (l₂ := q.toList)))
    · exact ((List.pairwise_cons.1 h).1 m hm |>.mono le_rfl (GornAddress.le_mul_right _ q)).lt.le
  · intro n rest h
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    refine List.pairwise_append.2 ⟨daughters_pairwise n fun i j ↦
      GornAddress.precedes_mul_of_iff.2, h₂, fun x hx y hy ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := mem_daughters.1 hx
    exact hi ▸ (h₁ y hy).mono (GornAddress.le_mul_right _ _) le_rfl

/-- The node found dominates or precedes every other match. -/
theorem search_depthFirst_iff_precedes {t : RoseTree α} {a : GornAddress} :
    search .depthFirst P t = some a ↔
      a ∈ goals P t ∧ ∀ b ∈ goals P t, b ≠ a → a < b ∨ a.Precedes b := by
  rw [search_depthFirst]
  refine and_congr_right fun _ ↦ ⟨fun h b hb hne ↦ ?_, fun h b hb _ ↦ ?_⟩
  · have hlt : a.toList < b.toList :=
      (le_of_not_gt fun hlt ↦ hlt.not_ge (h hb hlt.le)).lt_of_ne
        fun e ↦ hne (GornAddress.toList_injective e).symm
    by_cases hle : a ≤ b
    · exact .inl (hle.lt_of_ne hne.symm)
    · exact .inr (GornAddress.precedes_iff_lt_and_not_le.2 ⟨hlt, hle⟩)
  · obtain rfl | hne := eq_or_ne b a
    · exact le_rfl
    obtain hlt | hp := h b hb hne
    · obtain ⟨q, rfl⟩ := GornAddress.le_iff_exists_mul.1 hlt.le
      exact not_lt.1 (List.not_lt.2 (List.le_append_left (l₁ := a.toList) (l₂ := q.toList)))
    · exact hp.lt.le

/-- The depth-first search is a probe's search of the nodes listed from left to right, mothers
first. -/
theorem search_depthFirst_eq_probe_search (t : RoseTree α) :
    search .depthFirst P t = (Probe.relativized (· ∈ goals P t)).search t.vertices := by
  refine Option.ext fun a ↦ ?_
  have hv : (fun b ↦ b ∈ t.vertices ∧ b ∈ goals P t) = (· ∈ goals P t) := by
    funext b
    refine propext (and_iff_right_of_imp ?_)
    rintro ⟨s, hs, -⟩
    exact mem_vertices.2 (Option.isSome_iff_exists.2 ⟨s, hs⟩)
  rw [search_depthFirst, Probe.search]
  exact ((List.find?_eq_some_iff_minimalFor t.pairwise_lt_vertices
    (p := (· ∈ goals P t))).trans (by rw [hv])).symm

/-- The order of nodes by depth, and from left to right at the same depth. -/
def level (p : GornAddress) : ℕ ×ₗ List ℕ := toLex (p.depth, p.toList)

theorem level_lt {p q : GornAddress} :
    level p < level q ↔ p.depth < q.depth ∨ p.depth = q.depth ∧ p.toList < q.toList :=
  Prod.Lex.toLex_lt_toLex

/-- The breadth-first search finds the leftmost of the least embedded matches. -/
theorem search_breadthFirst {t : RoseTree α} {a : GornAddress} :
    search .breadthFirst P t = some a ↔ MinimalFor (· ∈ goals P t) level a := by
  rw [search, ← pending_singleton]
  refine searchFrom_eq_some_iff (fun p q h ↦ GornAddress.ext (congrArg (fun x ↦ (ofLex x).2) h))
    (fun A ↦ (A.Pairwise fun x y ↦ level x.1 < level y.1) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ i, level y.1 < level (x.1 * .of i)) ?_ ?_
    ⟨List.pairwise_singleton _ _, ?_⟩
  · intro n rest h m hm q
    have hnm : level n.1 ≤ level m.1 := by
      obtain rfl | hm := List.mem_cons.1 hm
      exacts [le_rfl, ((List.pairwise_cons.1 h.1).1 m hm).le]
    refine hnm.trans ?_
    obtain rfl | ⟨i, q, rfl⟩ := q.eq_one_or_exists_of_mul
    · simp
    · exact (level_lt.2 (.inl (by simp))).le
  · rintro n rest ⟨h, h'⟩
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    have hlt : ∀ x ∈ rest, ∀ i j, level (n.1 * .of i) < level (x.1 * .of j) := by
      intro x hx i j
      rcases level_lt.1 (h₁ x hx) with hd | ⟨hd, hl⟩
      · exact level_lt.2 (.inl (by simpa using hd))
      · refine level_lt.2 (.inr ⟨by simpa using hd, ?_⟩)
        have hnp : ¬ n.1 ≤ x.1 := fun hle ↦ by
          have := (GornAddress.le_def.1 hle).eq_of_length hd
          exact hl.ne this
        exact ((GornAddress.precedes_iff_lt_and_not_le.2 ⟨hl, hnp⟩).mono
          (GornAddress.le_mul_right _ _) (GornAddress.le_mul_right _ _)).lt
    refine ⟨List.pairwise_append.2 ⟨h₂, daughters_pairwise
      (R := fun p q ↦ level p < level q) n fun i j hij ↦
        level_lt.2 (.inr ⟨by simp, (GornAddress.precedes_mul_of_iff.2 hij).lt⟩),
      fun x hx y hy ↦ ?_⟩,
      fun x hx y hy i ↦ ?_⟩
    · obtain ⟨i, -, hi⟩ := mem_daughters.1 hy
      exact hi ▸ h' n List.mem_cons_self x (List.mem_cons_of_mem _ hx) i
    · rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
      · exact h' x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) i
      · obtain ⟨j, -, hj⟩ := mem_daughters.1 hy
        exact hj ▸ hlt x hx j i
      · obtain ⟨j, -, hj⟩ := mem_daughters.1 hx
        refine hj ▸ (h' n List.mem_cons_self y (List.mem_cons_of_mem _ hy) j).trans ?_
        exact level_lt.2 (.inl (by simp))
      · obtain ⟨j, -, hj⟩ := mem_daughters.1 hy
        obtain ⟨l, -, hl⟩ := mem_daughters.1 hx
        exact hj ▸ hl ▸ level_lt.2 (.inl (by simp))
  · simp only [List.mem_singleton]
    rintro _ rfl _ rfl i
    exact level_lt.2 (.inl (by simp))

end Search

/-! ### The structure of the verb phrase -/

open Examples

/-- The labels of a tree, which tell the noun phrases and clauses apart. -/
inductive Label
  /-- a head, or a phrase that is not a noun phrase or a clause -/
  | other
  /-- a noun phrase or a clause, by where it is in the base order -/
  | constituent (s : Source)
  /-- the noun phrase in a *by*-phrase -/
  | agent
  deriving DecidableEq

/-- A head. -/
abbrev word : RoseTree Label := .node .other []

/-- A phrase that is not a noun phrase or a clause. -/
abbrev phrase (ts : List (RoseTree Label)) : RoseTree Label := .node .other ts

/-- A noun phrase or a clause. -/
abbrev nominal (s : Source) : RoseTree Label := .node (.constituent s) []

/-- A prepositional phrase. -/
abbrev prepositional (s : Source) : RoseTree Label := phrase [word, nominal s]

/-- The verb phrase. Two arguments are in a descending structure, the second below the first, if
both are noun phrases or clauses and the first is a noun phrase. They are in an ascending structure
otherwise. -/
def verbPhrase : Frame → RoseTree Label
  | .none => word
  | .dp | .cp => phrase [word, nominal .first]
  | .pp => phrase [word, prepositional .first]
  | .dpDp | .dpCp => phrase [nominal .first, phrase [word, nominal .second]]
  | .dpPp | .cpPp => phrase [phrase [word, nominal .first], prepositional .second]
  | .ppPp => phrase [phrase [word, prepositional .first], prepositional .second]

/-- The *v*P, to which an adjunct is adjoined on the right. -/
def vP (f : Frame) : Adjunct → RoseTree Label
  | .none => phrase [word, verbPhrase f]
  | .pp => phrase [phrase [word, verbPhrase f], prepositional .adjunct]

/-- The sister of the passive head, with a *by*-phrase adjoined to *v*P. -/
def passive (f : Frame) (a : Adjunct) : RoseTree Label :=
  phrase [vP f a, phrase [word, .node .agent []]]

/-- The noun phrases and clauses of the *v*P in the base order. -/
def sources (f : Frame) (a : Adjunct) : List Source :=
  (match f with
    | .none => []
    | .dp | .pp | .cp => [.first]
    | .dpDp | .dpCp | .dpPp | .ppPp | .cpPp => [.first, .second]) ++
  match a with
    | .none => []
    | .pp => [.adjunct]

/-! ### The leftmost constituent -/

section Leftmost

variable {P : Label → Prop} [DecidablePred P]

/-- The label of the node that the depth-first search finds. -/
def found (P : Label → Prop) [DecidablePred P] (t : RoseTree Label) : Option Label :=
  (search .depthFirst P t).bind fun p ↦ t[p]?.map value

theorem found_eq_find? (t : RoseTree Label) : found P t = (t.subtrees.map value).find? (P ·) := by
  have key : ∀ l : List GornAddress, (∀ p ∈ l, t[p]?.isSome) →
      (l.find? (· ∈ goals P t)).bind (fun p ↦ t[p]?.map value) =
        ((l.filterMap (t[·]?)).map value).find? (P ·) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hl p List.mem_cons_self)
      have hp : p ∈ goals P t ↔ P s.value := by simp [goals, mem_positionsWhere, hs]
      have := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
      by_cases h : P s.value <;> simp [hp, h, hs, this]
  rw [found, search_depthFirst_eq_probe_search, ← filterMap_getElem?_vertices]
  exact key _ fun p hp ↦ mem_vertices.1 hp

/-- In an active *v*P the search finds the first constituent in the base order that is attracted. -/
theorem found_vP (h : ¬ P .other) (f : Frame) (a : Adjunct) :
    found P (vP f a) = ((sources f a).map .constituent).find? (P ·) := by
  rw [found_eq_find?]
  cases f <;> cases a <;> simp [vP, verbPhrase, sources, List.find?_cons, h]

/-- (6): in a passive the search finds the first constituent in the base order that is attracted,
and the *by*-phrase comes last. -/
theorem found_passive (h : ¬ P .other) (f : Frame) (a : Adjunct) :
    found P (passive f a) = ((sources f a).map Label.constituent ++ [Label.agent]).find? (P ·) := by
  rw [found_eq_find?]
  cases f <;> cases a <;> simp [passive, vP, verbPhrase, sources, List.find?_cons, h]

end Leftmost

/-! ### The examples -/

/-- The labels that a movement attracts. -/
def Attracts : Attracted → Label → Prop
  | .nominal, l => l ≠ .other
  | .whBoth, l => l = .constituent .first ∨ l = .constituent .second
  | .whSecondAdjunct, l => l = .constituent .second ∨ l = .constituent .adjunct
  | .whFirstAdjunct, l => l = .constituent .first ∨ l = .constituent .adjunct
  | .whAdjunct, l => l = .constituent .adjunct

instance (w : Attracted) : DecidablePred (Attracts w) := fun l ↦ by
  cases w <;> unfold Attracts <;> infer_instance

theorem not_attracts_other (w : Attracted) : ¬ Attracts w .other := by cases w <;> simp [Attracts]

/-- The domain that is searched, which has a *by*-phrase in a passive. -/
def domain (f : Frame) (a : Adjunct) : Attracted → RoseTree Label
  | .nominal => passive f a
  | _ => vP f a

/-- A passive or a *wh*-question is acceptable exactly if what moves is, or is inside, the
constituent that the depth-first search finds. -/
theorem acceptable_iff_found (x : Example) {f : Frame} {a : Adjunct} {w : Attracted} {s : Source}
    (hf : x.frame = some f) (ha : x.adjunct = some a) (hw : x.attracted = some w)
    (hs : x.moved = some s) :
    x.datum.judgment = .acceptable ↔
      found (Attracts w) (domain f a w) = some (.constituent s) := by
  have h : found (Attracts w) (domain f a w) =
      ((sources f a).map Label.constituent ++ [Label.agent]).find? (Attracts w ·) := by
    cases w
    · exact found_passive (not_attracts_other _) f a
    all_goals
      rw [domain, found_vP (not_attracts_other _), List.find?_append]
      · simp [Attracts]
      · simp
  rw [h]
  clear h
  cases x <;> cases hf <;> cases ha <;> cases hw <;> cases hs <;> decide

/-! ### Other definitions of closeness -/

/-- The breadth-first search finds the noun phrase in the *by*-phrase, whatever the arguments. -/
theorem search_breadthFirst_passive (f : Frame) (a : Adjunct) :
    search .breadthFirst (Attracts .nominal) (passive f a) = some (.of 1 * .of 1) := by
  cases f <;> cases a <;>
    simp [search, searchFrom, passive, vP, verbPhrase, daughters, Strategy.push, Attracts]

/-- Without a *by*-phrase the breadth-first search finds the second of two prepositional
arguments. -/
theorem search_breadthFirst_ppPp :
    (search .breadthFirst (Attracts .nominal) (vP .ppPp .none)).bind
      (fun p ↦ (vP .ppPp .none)[p]?.map value) = some (.constituent .second) := by
  have : search .breadthFirst (Attracts .nominal) (vP .ppPp .none) =
      some (.of 1 * .of 1 * .of 1) := by
    simp [search, searchFrom, vP, verbPhrase, daughters, Strategy.push, Attracts, mul_assoc]
  rw [this]; decide

/-- (61): the prepositional phrases of a passive with two prepositional arguments. -/
def prepositionalPhrases : Set GornAddress :=
  {.of 0 * .of 1 * .of 0 * .of 1, .of 0 * .of 1 * .of 1, .of 1}

/-- If closeness compares the nodes of a kind that dominate a constituent, and prepositional phrases
are of that kind, then with two prepositional arguments every noun phrase is closest. -/
theorem minimalFor_ancestors_ppPp {M : Set GornAddress} (hM : prepositionalPhrases ⊆ M)
    {p : GornAddress} :
    MinimalFor (· ∈ goals (Attracts .nominal) (passive .ppPp .none)) (ancestors M) p ↔
      p ∈ goals (Attracts .nominal) (passive .ppPp .none) := by
  have mem : ∀ q ∈ goals (Attracts .nominal) (passive .ppPp .none),
      ∃ r ∈ prepositionalPhrases, q = r * .of 1 := by
    have : ∀ q ∈ (passive .ppPp .none).vertices,
        q ∈ goals (Attracts .nominal) (passive .ppPp .none) →
          q = .of 0 * .of 1 * .of 0 * .of 1 * .of 1 ∨ q = .of 0 * .of 1 * .of 1 * .of 1 ∨
            q = .of 1 * .of 1 := by decide +kernel
    rintro q hq
    obtain ⟨s, hs, -⟩ := id hq
    rcases this q (mem_vertices.2 (Option.isSome_iff_exists.2 ⟨s, hs⟩)) hq with rfl | rfl | rfl
    exacts [⟨_, by simp [prepositionalPhrases], rfl⟩, ⟨_, by simp [prepositionalPhrases], rfl⟩,
      ⟨_, by simp [prepositionalPhrases], rfl⟩]
  have inj : ∀ r ∈ prepositionalPhrases, ∀ r' ∈ prepositionalPhrases, r < r' * .of 1 → r = r' := by
    simp only [prepositionalPhrases, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> decide
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun q hq hqp ↦ ?_⟩⟩
  obtain ⟨r, hr, rfl⟩ := mem p hp
  obtain ⟨r', hr', rfl⟩ := mem q hq
  obtain rfl := inj r' hr' r hr (hqp ⟨hM hr', GornAddress.lt_mul_of _ _⟩).2
  exact le_rfl

/-- By c-command every noun phrase of a passive with two prepositional arguments is closest. -/
theorem minimalFor_branching_ppPp {p : GornAddress} :
    MinimalFor (· ∈ goals (Attracts .nominal) (passive .ppPp .none))
        (ancestors (passive .ppPp .none).branching) p ↔
      p ∈ goals (Attracts .nominal) (passive .ppPp .none) := by
  refine minimalFor_ancestors_ppPp ?_
  rintro _ (rfl | rfl | rfl) <;> decide

end Hewett2025
