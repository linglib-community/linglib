/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Projection.GornAddress
public import Linglib.Syntax.Tree.Basic

/-!
# Heads of labelled trees

On a tree whose nodes carry categories, the head daughter of a node is the one daughter of its
category, the rule the Head Feature Principle imposes on a headed phrase and its head daughter. A
node of the clause category with no daughter of that category is exocentric, and so is a node
with two daughters of its category, as in a compound or a coordination labelled by its conjuncts'
category; a study that resolves such ties supplies its own head relation. A node labelled as the
mother of an adjunction is a further segment of its head daughter's category, so the head relation
splits into projection and adjunction. The maximal projections of a tree and the MAX-command they
generate are read off the tree, and the Head Feature Principle holds along every projection line.

## Main definitions

* `PhraseStructure.Tree.headIndex?`, `PhraseStructure.Tree.headIndexAt`: the head daughter's index.
* `PhraseStructure.Tree.HeadDaughterAt`, `PhraseStructure.Tree.IsSegmentAt`,
  `PhraseStructure.Tree.ProjectsAt`, `PhraseStructure.Tree.AdjoinsAt`: the head relation and its
  split into projection and adjunction.
* `PhraseStructure.Tree.maximalProjectionsAt`: the generators of MAX-command.
* `PhraseStructure.Tree.topSegmentsWhere`: the phrases with a property, each at its top segment.
* `PhraseStructure.Tree.IsHead`, `PhraseStructure.Tree.IsHeadAt`: head-level nodes, a terminal or an
  adjunction of heads.
* `PhraseStructure.Tree.IsZeroLevel`: a head rather than a phrase, a head-level node or a trace.
* `PhraseStructure.Tree.complements`: the complements of the head of a phrase, its sisters.

## Main results

* `PhraseStructure.Tree.cat_eq_of_isProjectionOf`: a projection has the category of what it projects
  from.
* `PhraseStructure.Tree.maximalProjectionsAt_eq_of_forall_not_isSegmentAt`: without adjunction the
  maximal projections are the nodes that are no head daughter.

## References

* [pollard-sag-1994]
* [barker-pullum-1990]
-/

@[expose] public section

namespace PhraseStructure.Tree


variable {C W : Type*} [DecidableEq C]

/-- The index of the head daughter at the root, the one daughter of the root's category. -/
def headIndex? (t : Tree C W) : Option ℕ :=
  match t.children.zipIdx.filter fun x ↦ Tree.cat x.1 = t.cat with
  | [x] => some x.2
  | _ => none

/-- The index of the head daughter at a position of `t`. -/
def headIndexAt (t : Tree C W) (p : GornAddress) : Option ℕ := t[p]?.bind headIndex?

/-- `HeadDaughterAt t m d` says that `d` is the head daughter of `m` in `t`. -/
abbrev HeadDaughterAt (t : Tree C W) : GornAddress → GornAddress → Prop := headDaughterRel
    t.headIndexAt

/-- A position of `t` is a segment when its label marks the mother of an adjunction. -/
abbrev IsSegmentAt (t : Tree C W) (p : GornAddress) : Prop :=
  p ∈ RoseTree.positionsWhere (fun s ↦ s.value.IsSegment) t

/-- `ProjectsAt t m d` says that `m` projects from its head daughter `d`, a new category. -/
abbrev ProjectsAt (t : Tree C W) : GornAddress → GornAddress → Prop :=
  headDaughterRel (projectionIndex t.headIndexAt (IsSegmentAt t))

/-- `AdjoinsAt t m d` says that `m` is the segment above its host `d`, of one category with it. -/
abbrev AdjoinsAt (t : Tree C W) : GornAddress → GornAddress → Prop :=
  headDaughterRel (adjunctionIndex t.headIndexAt (IsSegmentAt t))

theorem headDaughterAt_eq_sup (t : Tree C W) : HeadDaughterAt t = ProjectsAt t ⊔ AdjoinsAt t :=
  headDaughterRel_eq_sup _ _

/-- The maximal projections of `t`, the lowest segments of its maximal categories. -/
abbrev maximalProjectionsAt (t : Tree C W) : Set GornAddress :=
  maximalProjections (ProjectsAt t) (AdjoinsAt t)

/-- On a tree without adjunction the maximal projections are the nodes that are no node's head
daughter. -/
theorem maximalProjectionsAt_eq_of_forall_not_isSegmentAt {t : Tree C W}
    (h : ∀ p, ¬ IsSegmentAt t p) :
    maximalProjectionsAt t = {p | IsMaximalProjection (HeadDaughterAt t) p} := by
  have hA : AdjoinsAt t = ⊥ := by
    funext m d
    simp [AdjoinsAt, headDaughterRel, adjunctionIndex, h]
  have hP : ProjectsAt t = HeadDaughterAt t := by
    funext m d
    simp [ProjectsAt, HeadDaughterAt, headDaughterRel, projectionIndex, h]
  rw [maximalProjectionsAt, hA, hP, maximalProjections_bot]

@[simp] theorem headIndex?_terminal (c : C) (w : W) : (terminal c w).headIndex? = none := rfl

theorem cat_eq_of_headIndex? {t : Tree C W} {i : ℕ} (h : headIndex? t = some i) :
    ∃ d, t.children[i]? = some d ∧ Tree.cat d = t.cat := by
  unfold headIndex? at h
  split at h
  · rename_i x hx
    obtain ⟨rfl⟩ := Option.some.inj h
    have hmem : x ∈ t.children.zipIdx.filter fun x ↦ Tree.cat x.1 = t.cat :=
      hx ▸ List.mem_singleton_self x
    obtain ⟨hz, hc⟩ := List.mem_filter.mp hmem
    exact ⟨x.1, List.mem_zipIdx_iff_getElem?.mp hz, by simpa using hc⟩
  · cases h

/-- A projection has the category of what it projects from. -/
theorem cat_eq_of_isProjectionOf {t : Tree C W} {h p : GornAddress}
    (hp : IsProjectionOf (HeadDaughterAt t) h p) {s s' : Tree C W}
    (hs : t[p]? = some s) (hs' : t[h]? = some s') :
    Tree.cat s = Tree.cat s' := by
  induction hp generalizing s' with
  | refl => rw [hs] at hs'; cases hs'; rfl
  | tail _ hbc ih =>
    obtain ⟨i, hi, hc⟩ := hbc
    simp only [headIndexAt, Option.bind_eq_some_iff] at hi
    obtain ⟨u, hu, hiu⟩ := hi
    obtain ⟨d, hd, hcat⟩ := cat_eq_of_headIndex? hiu
    rw [hc, RoseTree.getElem?_mul, hu, Option.bind_some, RoseTree.getElem?_of, hd,
      Option.some.injEq] at hs'
    rw [← hs', hcat, ih hu]

/-! ### Segments of subtrees and of replacements -/

variable {t s : Tree C W}

theorem headIndex?_eq_of_map_cat {t t' : Tree C W} (h : t.cat = t'.cat)
    (hc : t.children.map Tree.cat = t'.children.map Tree.cat) : t.headIndex? = t'.headIndex? := by
  have key (t : Tree C W) : t.headIndex? =
      match ((t.children.map Tree.cat).zipIdx.filter fun x : C × ℕ ↦ x.1 = t.cat).map Prod.snd with
      | [i] => some i
      | _ => none := by
    have h : ((t.children.map Tree.cat).zipIdx.filter fun x : C × ℕ ↦ x.1 = t.cat).map Prod.snd =
        (t.children.zipIdx.filter fun x ↦ Tree.cat x.1 = t.cat).map Prod.snd := by
      rw [List.zipIdx_map, List.filter_map, List.map_map]; rfl
    rw [h, headIndex?]
    generalize List.filter _ t.children.zipIdx = l
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl
  rw [key, key, h, hc]

theorem adjoinsAt_iff {m d : GornAddress} :
    AdjoinsAt t m d ↔ ∃ s ∈ t[m]?, s.value.IsSegment ∧ ∃ i ∈ Tree.headIndex? s, d = m * .of i := by
  simp only [AdjoinsAt, headDaughterRel, adjunctionIndex, headIndexAt, IsSegmentAt,
    RoseTree.mem_positionsWhere]
  cases h : t[m]? with
  | none => simp
  | some s => by_cases hs : s.value.IsSegment <;> simp [hs]

theorem adjoinsAt_mul_iff {q m d : GornAddress} (h : t[q]? = some s) :
    AdjoinsAt t (q * m) (q * d) ↔ AdjoinsAt s m d := by
  simp [adjoinsAt_iff, RoseTree.getElem?_mul, h, mul_assoc]

theorem adjoinsAt_replaceAt_iff {new : Tree C W} {q m d : GornAddress} (h : t[q]? = some s)
    (hc : Tree.cat new = Tree.cat s) (hm : ¬ q ≤ m) :
    AdjoinsAt (t.replaceAt q new) m d ↔ AdjoinsAt t m d := by
  simp only [adjoinsAt_iff]
  by_cases hmq : m ≤ q
  · obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hmq
    rw [RoseTree.getElem?_mul, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hs⟩ := h
    obtain rfl | ⟨i, r, rfl⟩ := r.eq_one_or_exists_of_mul
    · exact absurd (by simp) hm
    rw [RoseTree.getElem?_replaceAt_mul_left, hu]
    obtain ⟨c, hcu, hs⟩ := RoseTree.getElem?_of_mul_eq_some_iff.1 hs
    have hcc : Tree.cat (c.replaceAt r new) = Tree.cat c := cat_replaceAt hs hc
    have := headIndex?_eq_of_map_cat (t := u.replaceAt (.of i * r) new) (t' := u)
      (by simp [Tree.cat]) (by
        rw [RoseTree.children_replaceAt_of_mul]
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_map, List.getElem?_modify, List.getElem?_map]
        by_cases hij : i = j
        · subst hij; simp [hcu, hcc]
        · simp [hij])
    simp [this]
  · rw [RoseTree.getElem?_replaceAt_of_incomp hm hmq]

/-! ### The phrases of a tree

A phrase that has something adjoined to it is several nodes, the segments of one category. Raising
to its edge adds a segment and does not leave the phrase, so what a phrase confines is read at its
top segment. -/

/-- The phrases of `t` that satisfy `P`, each at its top segment. -/
def topSegmentsWhere (P : Tree C W → Prop) (t : Tree C W) : Set GornAddress :=
  {p ∈ RoseTree.positionsWhere P t | IsMaximalProjection (AdjoinsAt t) p}

variable {P P' : Tree C W → Prop}

instance [DecidablePred P] (t : Tree C W) : DecidablePred (· ∈ topSegmentsWhere P t) := fun p ↦
  inferInstanceAs (Decidable (p ∈ RoseTree.positionsWhere P t ∧ IsMaximalProjection _ p))

theorem topSegmentsWhere_mono (h : ∀ s, P s → P' s) (t : Tree C W) :
    topSegmentsWhere P t ⊆ topSegmentsWhere P' t :=
  fun _ hp ↦ ⟨RoseTree.positionsWhere_mono h t hp.1, hp.2⟩

theorem mem_topSegmentsWhere {p : GornAddress} :
    p ∈ topSegmentsWhere P t ↔ (∃ s ∈ t[p]?, P s) ∧ ¬ AdjoinsAt t p.parent p :=
  and_congr Iff.rfl (isMaximalProjection_headDaughterRel_iff _)

theorem mul_mem_topSegmentsWhere_iff {q r : GornAddress} (h : t[q]? = some s) (hr : r ≠ 1) :
    q * r ∈ topSegmentsWhere P t ↔ r ∈ topSegmentsWhere P s := by
  rw [mem_topSegmentsWhere, mem_topSegmentsWhere, GornAddress.parent_mul q hr,
    adjoinsAt_mul_iff h, RoseTree.getElem?_mul, h, Option.bind_some]

theorem mem_topSegmentsWhere_replaceAt {new : Tree C W} {q p : GornAddress} (h : t[q]? = some s)
    (hc : Tree.cat new = Tree.cat s) (hp : ¬ q < p)
    (hP : ∀ u r, u[r]? = some s → P u → P (u.replaceAt r new)) (hpt : p ∈ topSegmentsWhere P t) :
    p ∈ topSegmentsWhere P (t.replaceAt q new) := by
  rw [mem_topSegmentsWhere] at hpt ⊢
  obtain ⟨⟨u, hu, hPu⟩, htop⟩ := hpt
  constructor
  · by_cases hpq : p ≤ q
    · obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hpq
      refine ⟨u.replaceAt r new, by rw [RoseTree.getElem?_replaceAt_mul_left, hu]; rfl,
        hP u r ?_ hPu⟩
      rwa [RoseTree.getElem?_mul, hu] at h
    · exact ⟨u, by rwa [RoseTree.getElem?_replaceAt_of_incomp (fun h ↦ hp (h.lt_of_ne
        fun e ↦ hpq e.ge)) hpq], hPu⟩
  · obtain rfl | hp1 := eq_or_ne p 1
    · rintro ⟨i, -, hi⟩
      simpa using congrArg GornAddress.depth hi
    · rwa [adjoinsAt_replaceAt_iff h hc]
      obtain ⟨i, hi⟩ := GornAddress.exists_eq_parent_mul_of hp1
      exact fun hq ↦ hp (hq.trans_lt (by conv_rhs => rw [hi]
                                         exact GornAddress.lt_mul_of _ _))

end PhraseStructure.Tree

namespace PhraseStructure.Tree


/-! ### Head-level nodes -/

section HeadLevel

variable {C W : Type*}

/-- Within a head-level node a terminal has no daughters, and every other node is the mother of an
adjunction. -/
def Label.LicensesHead : Label C W → List (Label C W) → Prop
  | .terminal _ _, ks => ks = []
  | .phrase _ .adjunction, _ => True
  | _, _ => False

instance : ∀ (l : Label C W) (ks : List (Label C W)), Decidable (Label.LicensesHead l ks)
  | .terminal _ _, ks => inferInstanceAs (Decidable (ks = []))
  | .phrase _ .adjunction, _ => inferInstanceAs (Decidable True)
  | .phrase _ .projection, _ | .trace _ _, _ | .bind _ _, _ => inferInstanceAs (Decidable False)

/-- A head-level node, an X⁰, is a terminal or an adjunction of heads. -/
def IsHead (t : Tree C W) : Prop := t.Licensed Label.LicensesHead

instance (t : Tree C W) : Decidable t.IsHead := inferInstanceAs (Decidable (t.Licensed _))

/-- A projection is not head-level. -/
@[simp] theorem not_isHead_node (c : C) (cs : List (Tree C W)) : ¬ (node c cs).IsHead :=
  fun h ↦ h.rel_root

/-- A tree put in place of a subtree of a head-level node is head-level. -/
theorem IsHead.of_replaceAt {s t : Tree C W} {q : GornAddress} (hq : s[q]?.isSome)
    (h : Tree.IsHead (s.replaceAt q t)) : t.IsHead :=
  RoseTree.Licensed.of_getElem? h (by simpa using RoseTree.getElem?_replaceAt_mul hq 1)

/-- The node at position `p` of `t` is head-level. -/
def IsHeadAt (t : Tree C W) (p : GornAddress) : Prop := ∀ s ∈ t[p]?, Tree.IsHead s

instance (t : Tree C W) (p : GornAddress) : Decidable (IsHeadAt t p) :=
  inferInstanceAs (Decidable (∀ s ∈ _, _))

/-- The nodes below a head-level node are head-level. -/
theorem IsHeadAt.mono {t : Tree C W} {h p : GornAddress} (hh : IsHeadAt t h) (hp : h ≤ p) :
    IsHeadAt t p := fun s hs ↦ by
  obtain ⟨q, rfl⟩ := GornAddress.le_iff_exists_mul.1 hp
  rw [RoseTree.getElem?_mul] at hs
  obtain ⟨u, hu, hs⟩ := Option.bind_eq_some_iff.mp hs
  exact RoseTree.Licensed.of_getElem? (hh u hu) hs

/-- A node is zero-level, a head rather than a phrase, when it is head-level or has no daughters, as
the trace of a moved head has none. -/
def IsZeroLevel (t : Tree C W) : Prop := t.IsHead ∨ t.children = []

instance (t : Tree C W) : Decidable t.IsZeroLevel :=
  haveI : Decidable (t.children = []) := decidable_of_iff _ List.isEmpty_iff
  inferInstanceAs (Decidable (_ ∨ _))

end HeadLevel

/-! ### Complements -/

section Complements

variable {C W : Type*} [DecidableEq C] {t s : Tree C W} {i : ℕ}

/-- The complements of the head of `t` are its sisters, in order: *the book* and *on the table* in
*put the book on the table*. A phrase whose head daughter is itself a phrase has none, and neither
does an adjunction. -/
def complements (t : Tree C W) : List (Tree C W) :=
  t.headIndex?.elim [] fun i ↦
    if (∃ d ∈ t.children[i]?, Tree.IsZeroLevel d) ∧ ¬ t.value.IsSegment then
      t.children.eraseIdx i else []

theorem complements_of_headIndex? (hi : t.headIndex? = some i)
    (hd : ∃ d ∈ t.children[i]?, Tree.IsZeroLevel d) (ht : ¬ t.value.IsSegment) :
    t.complements = t.children.eraseIdx i := by
  rw [complements, hi, Option.elim_some, ite_eq_left ⟨hd, ht⟩]

/-- A complement is a sister of a zero-level head. -/
theorem mem_complements_iff : s ∈ t.complements ↔ ¬ t.value.IsSegment ∧
    ∃ i ∈ t.headIndex?, (∃ d ∈ t.children[i]?, Tree.IsZeroLevel d) ∧
      ∃ j ≠ i, t.children[j]? = some s := by
  unfold complements
  cases t.headIndex? with
  | none => simp
  | some i =>
    rw [Option.elim_some]
    split_ifs with h
    · simp only [Option.mem_some_iff, exists_eq_left', h.1, h.2, not_false_eq_true, true_and,
        List.mem_eraseIdx_iff_getElem?]
    · simp only [Option.mem_some_iff, exists_eq_left', List.not_mem_nil, false_iff]
      exact fun ⟨ht, hd, _⟩ ↦ h ⟨hd, ht⟩

theorem mem_children_of_mem_complements (h : s ∈ t.complements) : s ∈ t.children :=
  let ⟨_, _, _, _, _, _, hs⟩ := mem_complements_iff.1 h
  List.mem_of_getElem? hs

end Complements

end PhraseStructure.Tree
