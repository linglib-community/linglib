/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Projection.Tree
public import Linglib.Syntax.Spine.Basic

/-!
# Extended projections and the spine of a phrase

A noun projects a noun phrase, and the functional heads above it, such as number and the
determiner, project phrases that are still nominal. The *extended projection* of a lexical head is
the phrase it projects together with this functional shell. A head and the complement of the head
belong to one extended projection when they are of one categorial family and the head is not
lexical, so an extended projection ends below a lexical head: the clause that a verb embeds is
verbal, but it is not in the extended projection of that verb.

The *spine* of a phrase is the list of heads of its extended projection, from the lowest upward. It
is read off a labelled tree by descending from the root, to the head daughter as long as that is
itself a phrase, and from a head to its complement. Specifiers and adjuncts are passed by. Every
phrase met on the way down has a truncation of the spine as its own spine.

A function `lex` gives the categorial family of a category by the lexical category of the family, so
that `lex D = N`. A category is lexical when it is its own family's.

## Main definitions

* `PhraseStructure.Tree.extensionIndex?`: the index of the daughter that continues the extended
  projection, the head daughter of a phrase or the complement of its head.
* `PhraseStructure.Tree.ExtendsAt`: the relation of a position to that daughter, whose
  reflexive-transitive closure `IsProjectionOf (ExtendsAt lex t)` is extended projection.
* `PhraseStructure.Tree.spine`: the spine of a phrase.

## Main results

* `PhraseStructure.Tree.mem_complements_of_extensionIndex?`: past a head, an extended projection
  continues in a complement of the head.
* `PhraseStructure.Tree.extensionIndex?_eq_none_of_lex_eq`: it does not continue past a lexical
  head.
* `PhraseStructure.Tree.lex_eq_of_mem_spine`: the heads on a spine are of one family.
* `PhraseStructure.Tree.lex_ne_of_mem_tail_spine`: no head on a spine but the lowest is lexical.
* `PhraseStructure.Tree.eq_cat_of_mem_getLast?_spine`: the highest has the category of the phrase.
* `PhraseStructure.Tree.spine_le_of_isProjectionOf`: the spine of a phrase is a truncation of the
  spine of each of its extended projections.

## Implementation notes

Grimshaw defines the heads of a phrase as the heads it dominates that share its categorial
features, where every node between shares them too and none between is lexical. She adds that it
may be necessary to let only complements, and not specifiers, take part. Here that restriction is
built in, since a clausal subject is of the family of the clause it is the subject of. The
complement of a head is its one sister of its family, so a head with two such sisters has none.

Grimshaw further considers requiring the functional value of a head to exceed that of its
complement, or not to fall below it. That condition needs an order on the functional heads, which
`lex` does not give, and it is not imposed.

A trace counts as a head where it is the head daughter, so that a phrase whose head has moved keeps
its place on the spine. A phrase whose head daughter `headIndex?` does not determine has the empty
spine.

## References

* [grimshaw-2000]
-/

@[expose] public section

namespace PhraseStructure.Tree

variable {C W : Type*} [DecidableEq C] (lex : C → C)

/-- The index of the complement of the head of `t`, the one sister of the head daughter `i` that is
of its family. A lexical head has no complement in its own extended projection, and neither does
the host of an adjunction. -/
def complementIndex? (t : Tree C W) (i : ℕ) : Option ℕ :=
  if t.value.IsSegment ∨ lex t.cat = t.cat then none else
    match t.children.zipIdx.filter fun x ↦ x.2 ≠ i ∧ lex (Tree.cat x.1) = lex t.cat with
    | [x] => some x.2
    | _ => none

/-- The index of the daughter of `t` that continues its extended projection downward: the
head daughter where it is a phrase, and the complement of the head where it is a head. -/
def extensionIndex? (t : Tree C W) : Option ℕ :=
  t.headIndex?.bind fun i ↦
    if ∃ d ∈ t.children[i]?, Tree.IsZeroLevel d then t.complementIndex? lex i else some i

/-- Where an extended projection continues past a head, it continues in a complement of the head. -/
theorem mem_complements_of_extensionIndex? {lex : C → C} {t s : Tree C W} {j : ℕ}
    (h : t.extensionIndex? lex = some j) (hj : t.headIndex? ≠ some j)
    (hs : t.children[j]? = some s) : s ∈ t.complements := by
  obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 h
  split at hij
  · rename_i hd
    refine mem_complements_iff.2 ⟨fun ht ↦ ?_, i, hi, hd, j, fun e ↦ hj (e ▸ hi), hs⟩
    simp [complementIndex?, ht] at hij
  · exact absurd (hi.trans hij) hj

/-- An extended projection ends at a lexical head, so the complements of the head are outside it. -/
theorem extensionIndex?_eq_none_of_lex_eq {lex : C → C} {t : Tree C W} {i : ℕ}
    (hl : lex t.cat = t.cat) (hi : t.headIndex? = some i)
    (hd : ∃ d ∈ t.children[i]?, Tree.IsZeroLevel d) : t.extensionIndex? lex = none := by
  rw [extensionIndex?, hi, Option.bind_some, ite_eq_left hd, complementIndex?,
    ite_eq_left (.inr hl)]

/-- `ExtendsAt lex t m d` says that `d` is the daughter of `m` in `t` that continues the extended
projection of `m`. -/
abbrev ExtendsAt (t : Tree C W) : GornAddress → GornAddress → Prop :=
  headDaughterRel fun p ↦ t[p]?.bind (extensionIndex? lex)

/-! ### The spine of a phrase -/

mutual

/-- The spine of a phrase is the list of heads of its extended projection, from the lowest upward.
A phrase over its head adds the head to the spine of the complement, and a phrase over a phrase has
the spine of its head daughter. -/
def spine : Tree C W → Spine C
  | RoseTree.node l cs =>
    let t : Tree C W := RoseTree.node l cs
    if t.IsZeroLevel then ⟨[t.cat]⟩ else
      let below := ((t.extensionIndex? lex).bind ((spines cs)[·]?)).getD ⊥
      if ∃ i ∈ t.headIndex?, ∃ d ∈ cs[i]?, Tree.IsZeroLevel d then below.append [t.cat] else below

/-- The spines of the trees in a list. -/
def spines : List (Tree C W) → List (Spine C)
  | [] => []
  | t :: ts => spine t :: spines ts

end

variable {lex} {t s : Tree C W} {c : C} {i : ℕ}

private theorem spines_eq_map (cs : List (Tree C W)) : spines lex cs = cs.map (spine lex) := by
  induction cs with
  | nil => rfl
  | cons t ts ih => rw [spines, ih, List.map_cons]

theorem spine_of_isZeroLevel (h : t.IsZeroLevel) : spine lex t = ⟨[t.cat]⟩ := by
  obtain ⟨l, cs⟩ := t
  rw [spine, ite_eq_left h]

private theorem spine_of_not_isZeroLevel (ht : ¬ t.IsZeroLevel) :
    spine lex t =
      let below := ((t.extensionIndex? lex).bind ((t.children.map (spine lex))[·]?)).getD ⊥
      if ∃ i ∈ t.headIndex?, ∃ d ∈ t.children[i]?, Tree.IsZeroLevel d then
        below.append [t.cat] else below := by
  obtain ⟨l, cs⟩ := t
  rw [spine, ite_eq_right ht, spines_eq_map]
  rfl

omit [DecidableEq C] in
theorem IsZeroLevel.isHead_of_getElem? (ht : t.IsZeroLevel) (hs : t.children[i]? = some s) :
    s.IsHead := by
  rcases ht with ht | ht
  · exact RoseTree.Licensed.of_getElem? ht (p := .of i) (by rwa [RoseTree.getElem?_of])
  · simp [ht] at hs

omit [DecidableEq C] in
theorem isSegment_of_isZeroLevel (ht : t.IsZeroLevel) (hs : t.children[i]? = some s) :
    t.value.IsSegment := by
  rcases ht with ht | ht
  · obtain ⟨l, cs⟩ := t
    have := ht.rel_root
    rcases l with _ | ⟨_, _ | _⟩ | _ | _ <;> simp_all [Label.LicensesHead, Label.IsSegment]
  · simp [ht] at hs

theorem cat_eq_of_complementIndex? {j : ℕ} (h : t.complementIndex? lex i = some j) :
    lex t.cat ≠ t.cat ∧ ∃ d, t.children[j]? = some d ∧ lex (Tree.cat d) = lex t.cat := by
  unfold complementIndex? at h
  split at h
  · cases h
  rename_i ht
  refine ⟨fun h' ↦ ht (.inr h'), ?_⟩
  split at h
  · rename_i x hx
    obtain rfl := Option.some.inj h
    obtain ⟨hz, hc⟩ := List.mem_filter.1 (hx ▸ List.mem_singleton_self x :
      x ∈ t.children.zipIdx.filter fun x ↦ x.2 ≠ i ∧ lex (Tree.cat x.1) = lex t.cat)
    exact ⟨x.1, List.mem_zipIdx_iff_getElem?.1 hz, (of_decide_eq_true hc).2⟩
  · cases h

/-- The extended projection of a phrase continues in a phrase over a phrase of its category, whose
spine it has, or in a head over a complement of its family, whose spine it adds itself to. -/
theorem spine_eq_of_extensionIndex? (h : t.extensionIndex? lex = some i) :
    ∃ s, t.children[i]? = some s ∧
      (Tree.cat s = t.cat ∧ spine lex t = spine lex s ∨
        lex t.cat ≠ t.cat ∧ lex (Tree.cat s) = lex t.cat ∧
          spine lex t = (spine lex s).append [t.cat]) := by
  obtain ⟨k, hk, hi⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, hd, hdc⟩ := cat_eq_of_headIndex? hk
  by_cases hz : Tree.IsZeroLevel d
  · rw [ite_eq_left ⟨d, hd, hz⟩] at hi
    obtain ⟨hl, s, hs, hsc⟩ := cat_eq_of_complementIndex? hi
    have ht : ¬ t.IsZeroLevel := fun ht ↦ by
      simp [complementIndex?, isSegment_of_isZeroLevel ht hd] at hi
    refine ⟨s, hs, .inr ⟨hl, hsc, ?_⟩⟩
    rw [spine_of_not_isZeroLevel ht, ite_eq_left ⟨k, hk, d, hd, hz⟩]
    simp [h, hs]
  · rw [ite_eq_right (by simpa [hd] using hz), Option.some.injEq] at hi
    subst hi
    have ht : ¬ t.IsZeroLevel := fun ht ↦ hz (.inl (ht.isHead_of_getElem? hd))
    refine ⟨d, hd, .inl ⟨hdc, ?_⟩⟩
    rw [spine_of_not_isZeroLevel ht, ite_eq_right (by simp [hk, hd, hz])]
    simp [h, hd]

/-- A phrase whose extended projection goes no lower has at most its own head on its spine. -/
theorem spine_le_of_extensionIndex?_eq_none (h : t.extensionIndex? lex = none) :
    spine lex t ≤ ⟨[t.cat]⟩ := by
  by_cases ht : t.IsZeroLevel
  · rw [spine_of_isZeroLevel ht]
  · rw [spine_of_not_isZeroLevel ht]
    simp only [h, Option.bind_none, Option.getD_none]
    split
    · exact le_rfl
    · exact bot_le

/-- Induction down an extended projection. -/
@[elab_as_elim]
theorem extension_induction {motive : Tree C W → Prop}
    (step : ∀ t, (∀ i s, t.extensionIndex? lex = some i → t.children[i]? = some s → motive s) →
      motive t) (t : Tree C W) : motive t :=
  RoseTree.rec' (motive := motive)
    (fun _ _ ih ↦ step _ fun _ s _ hs ↦ ih s (List.mem_of_getElem? hs)) t

/-- The heads on the spine of a phrase are of the family of the phrase. -/
theorem lex_eq_of_mem_spine (hc : c ∈ spine lex t) : lex c = lex t.cat := by
  induction t using extension_induction (lex := lex) with
  | step t ih =>
    cases h : t.extensionIndex? lex with
    | none =>
      have := Spine.mem_of_le (spine_le_of_extensionIndex?_eq_none h) hc
      simp_all
    | some i =>
      obtain ⟨s, hs, ⟨hsc, he⟩ | ⟨-, hsc, he⟩⟩ := spine_eq_of_extensionIndex? h
      · rw [ih i s h hs (he ▸ hc), hsc]
      · rw [he, Spine.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · rw [ih i s h hs hc, hsc]
        · rfl

/-- No head on a spine but the lowest is lexical. -/
theorem lex_ne_of_mem_tail_spine (hc : c ∈ (spine lex t).heads.tail) : lex c ≠ c := by
  induction t using extension_induction (lex := lex) with
  | step t ih =>
    cases h : t.extensionIndex? lex with
    | none =>
      have := (Spine.le_def.1 (spine_le_of_extensionIndex?_eq_none h)).length_le
      have := List.length_pos_of_mem hc
      simp_all
    | some i =>
      obtain ⟨s, hs, ⟨-, he⟩ | ⟨hl, -, he⟩⟩ := spine_eq_of_extensionIndex? h
      · exact ih i s h hs (he ▸ hc)
      · rw [he, Spine.heads_append] at hc
        cases hl' : (spine lex s).heads with
        | nil => simp [hl'] at hc
        | cons a l =>
          rw [hl', List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact ih i s h hs (by rwa [hl'])
          · exact hl

/-- The highest head on the spine of a phrase has the category of the phrase. -/
theorem eq_cat_of_mem_getLast?_spine (hc : c ∈ (spine lex t).heads.getLast?) : c = t.cat := by
  induction t using extension_induction (lex := lex) with
  | step t ih =>
    cases h : t.extensionIndex? lex with
    | none =>
      have := Spine.mem_of_le (spine_le_of_extensionIndex?_eq_none h) (List.mem_of_getLast? hc)
      simpa using this
    | some i =>
      obtain ⟨s, hs, ⟨hsc, he⟩ | ⟨-, -, he⟩⟩ := spine_eq_of_extensionIndex? h
      · rw [← hsc]
        exact ih i s h hs (he ▸ hc)
      · simpa [he, eq_comm] using hc

/-- The daughter that continues an extended projection has a truncation of its spine. -/
theorem spine_le_of_extensionIndex? (h : t.extensionIndex? lex = some i)
    (hs : t.children[i]? = some s) : spine lex s ≤ spine lex t := by
  obtain ⟨s', hs', ⟨-, he⟩ | ⟨-, -, he⟩⟩ := spine_eq_of_extensionIndex? h <;>
    obtain rfl := Option.some.inj (hs.symm.trans hs') <;> rw [he]
  exact Spine.le_append _ _

/-- The spine of a phrase is a truncation of the spine of each of its extended projections. -/
theorem spine_le_of_isProjectionOf {p q : GornAddress} {u : Tree C W}
    (h : IsProjectionOf (ExtendsAt lex t) q p) (hp : t[p]? = some s) (hq : t[q]? = some u) :
    spine lex u ≤ spine lex s := by
  induction h generalizing u with
  | refl => rw [Option.some.inj (hp.symm.trans hq)]
  | @tail m d _ hmd ih =>
    obtain ⟨i, hi, rfl⟩ := hmd
    obtain ⟨v, hv, hi⟩ := Option.bind_eq_some_iff.1 hi
    refine (spine_le_of_extensionIndex? hi ?_).trans (ih hv)
    rwa [RoseTree.getElem?_mul, hv, Option.bind_some, RoseTree.getElem?_of] at hq

end PhraseStructure.Tree
