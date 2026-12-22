/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Rewrites
public import Linglib.Core.Data.RoseTree.Span
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Syntax.Projection.Tree

/-!
# Quantifier Raising

Quantifier Raising moves a constituent to the edge of a tree that contains it, leaving a trace
that a binder of the same index abstracts over, so that the moved constituent combines with the
rest of the tree as its scope. The movement is covert: a tree is pronounced as it stands and
interpreted as one of its logical forms, the trees that steps of raising derive from it.

A step rewrites a subtree in place. It takes a constituent of the subtree to the subtree's edge,
and it may not take the constituent out of a scope island. A theory of islands says which phrases
are islands for which constituents, since a clause may confine one quantifier and not another. The
islands around a constituent generate a command relation, and raising to the edge of a tree passes
no island when the constituent commands the root under it.

The same relation gives the scope that any number of steps can produce. On the theories where the
islands for the words in `K` are the phrases with a category in `Q`, a constituent can take scope
over another exactly when it commands it under the islands for it, in the sentence as it is
pronounced. One direction raises the constituent to the edge of the least subtree that contains
both. For the other, a word confined to an island stays, in every logical form, in some phrase
that has the category of an island and only words of the original one.

## Main definitions

* `PhraseStructure.Tree.raise`, `PhraseStructure.Tree.raiseOf`: the constituent at an address,
  or a given constituent, raised to the edge of the tree.
* `PhraseStructure.Tree.PassesNoIsland`: a constituent passes no island on its way to the edge.
* `PhraseStructure.Tree.Raises`: one step of raising, within any subtree.
* `PhraseStructure.Tree.IsLogicalForm`: the trees that raising derives from a tree.
* `PhraseStructure.Tree.IslandFor`: the theory on which the phrases of some categories are islands
  for some words.
* `PhraseStructure.Tree.CanScopeOver`: one constituent takes scope over another in some logical
  form.

## Main results

* `PhraseStructure.Tree.closed_raise_iff`: raising leaves no trace free exactly when the raised
  constituent has none and every trace left free in the rest is the binder's.
* `PhraseStructure.Tree.PassesNoIsland.raise`: raising one constituent makes no island for another.
* `PhraseStructure.Tree.IsLogicalForm.yield_perm`: a logical form has the words of its tree.
* `PhraseStructure.Tree.IsConfined.isLogicalForm`: a word confined to an island is confined in every
  logical form.
* `PhraseStructure.Tree.canScopeOver_islandFor_iff`: scope is a command relation on the sentence as
  it is pronounced.

## Implementation notes

`raise` adjoins to the root, the mother an adjunction of the root's category whose host is the
binder. It is total, as `RoseTree.replaceAt` is: an address outside the tree leaves the tree
unchanged.

An adjunction to a phrase and the binder below it are segments of the phrase and not phrases of
their own, so an island is counted once, at its top segment. Counting each segment as an island
would confine a quantifier to its own clause as soon as another had raised there.

Any constituent may raise, a trace or a constituent that contains one included, and to the edge of
any subtree. No condition on the index is imposed, so a step may leave a trace unbound or a binder
vacuous, which a theory of logical form may go on to exclude.

`IslandFor` reads the constituent through the words it contains, so a word that occurs twice in a
sentence is not told apart from its other occurrence, and the characterization of scope asks that
the words of the constituent occur once.

## References

* [may-1985]
* [heim-kratzer-1998]
* [barker-pullum-1990]
* [barker-2027]
-/

@[expose] public section

namespace PhraseStructure.Tree

open scoped SetRel

variable {C W : Type*}

/-- Quantifier Raising of the constituent at `p`: it adjoins to the tree, leaving a trace of index
`n` that a binder of the same index abstracts over. -/
def raise (n : ℕ) (p : GornAddress) (t : Tree C W) : Tree C W :=
  match t[p]? with
  | some a => adjoin t.cat [a, bind n t.cat (t.replaceAt p (trace n (Tree.cat a)))]
  | none => t

theorem raise_of_getElem? {t a : Tree C W} {p : GornAddress} (h : t[p]? = some a) (n : ℕ) :
    t.raise n p = adjoin t.cat [a, bind n t.cat (t.replaceAt p (trace n (Tree.cat a)))] := by
  simp [raise, h]

theorem raise_of_getElem?_eq_none {t : Tree C W} {p : GornAddress} (h : t[p]? = none) (n : ℕ) :
    t.raise n p = t := by
  simp [raise, h]

/-- Quantifier Raising of the first occurrence of the constituent `a`. -/
def raiseOf [DecidableEq C] [DecidableEq W] (t : Tree C W) (n : ℕ) (a : Tree C W) : Tree C W :=
  match t.addressOf? a with
  | some p => t.raise n p
  | none => t

theorem raiseOf_of_addressOf? [DecidableEq C] [DecidableEq W] {t a : Tree C W} {p : GornAddress}
    (h : t.addressOf? a = some p) (n : ℕ) : t.raiseOf n a = t.raise n p := by
  simp [raiseOf, h]

/-- Raising permutes the terminals: the raised constituent is fronted and nothing is added or
lost. -/
theorem terminals_raise_perm (n : ℕ) (p : GornAddress) (t : Tree C W) :
    (t.raise n p).terminals.Perm t.terminals := by
  rcases h : t[p]? with _ | a
  · rw [raise_of_getElem?_eq_none h]
  · rw [raise_of_getElem? h, adjoin, terminals_phrase]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, terminals_bind]
    have h₁ := RoseTree.leafList_replaceAt h (trace n (Tree.cat a))
    have h₂ := RoseTree.take_append_leafList_append_drop h
    rw [terminals, terminals, terminals, h₁]
    conv_rhs => rw [← h₂]
    simp only [List.filterMap_append]
    have : (trace n (Tree.cat a) : Tree C W).leafList.filterMap Label.terminal? = [] := rfl
    rw [this, List.append_nil, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _

theorem yield_raise_perm (n : ℕ) (p : GornAddress) (t : Tree C W) :
    (t.raise n p).yield.Perm t.yield :=
  (terminals_raise_perm n p t).map _

theorem cat_raise (n : ℕ) (p : GornAddress) (t : Tree C W) : Tree.cat (t.raise n p) = t.cat := by
  unfold raise; split <;> rfl

/-! ### Binding -/

theorem freeIndices_raise {t a : Tree C W} {p : GornAddress} (h : t[p]? = some a) (n : ℕ) :
    (t.raise n p).freeIndices =
      a.freeIndices ∪ (Tree.freeIndices (t.replaceAt p (trace n (Tree.cat a)))).erase n := by
  ext; simp [raise_of_getElem? h]

/-- Raising to the edge of a tree leaves no trace free exactly when the raised constituent has no
free trace and every trace free in what is left of the tree has the index of the binder. -/
theorem closed_raise_iff {t a : Tree C W} {p : GornAddress} (h : t[p]? = some a) (n : ℕ) :
    (t.raise n p).Closed ↔
      a.Closed ∧ Tree.freeIndices (t.replaceAt p (trace n (Tree.cat a))) ⊆ {n} := by
  rw [Closed, freeIndices_raise h, Finset.union_eq_empty, Finset.erase_eq_empty_iff,
    ← Finset.subset_singleton_iff, Closed]

/-! ### Islands

A theory of scope islands is a relation `I`, where `I a b` says that the phrase `b` is an island
for the constituent `a`: islandhood may depend on what moves as well as on what it would leave. The
unrestricted theory is `⊥`. -/

variable [DecidableEq C] {I I' : Tree C W → Tree C W → Prop} {t t' a b : Tree C W}

/-- The constituent at `p` passes no island of `I` on its way to the edge of `t` when it commands
the root under the islands for it: no island properly dominates it but `t` itself. -/
def PassesNoIsland (I : Tree C W → Tree C W → Prop) (t : Tree C W) (p : GornAddress) : Prop :=
  ∀ a ∈ t[p]?, p ~[C[topSegmentsWhere (I a) t]] 1

instance (I : Tree C W → Tree C W → Prop) [∀ a b, Decidable (I a b)] (t : Tree C W)
    (p : GornAddress) : Decidable (t.PassesNoIsland I p) :=
  inferInstanceAs (Decidable (∀ a ∈ _, _))

@[simp] theorem passesNoIsland_bot (t : Tree C W) (p : GornAddress) : t.PassesNoIsland ⊥ p :=
  fun _ _ _ hg ↦ hg.1.elim fun _ h ↦ h.2.elim

/-- With more islands, fewer constituents pass. -/
theorem PassesNoIsland.mono (h : I ≤ I') {p : GornAddress} (hp : t.PassesNoIsland I' p) :
    t.PassesNoIsland I p :=
  fun a ha ↦ upperPolar_anti _ (topSegmentsWhere_mono (h a) t) (hp a ha)

/-- A constituent of a subtree passes no island on its way to the edge of the subtree exactly when
it commands the subtree under the islands of the whole tree. -/
theorem passesNoIsland_iff_of_getElem? {s : Tree C W} {q p : GornAddress} (h : t[q]? = some s) :
    PassesNoIsland I s p ↔ ∀ a ∈ s[p]?, (q * p) ~[C[topSegmentsWhere (I a) t]] q := by
  refine forall₂_congr fun a _ ↦ ⟨fun H g hg hgp ↦ ?_, fun H g hg hgp ↦ ?_⟩
  · obtain hgq | ⟨r, hr, rfl⟩ := GornAddress.le_mul_iff.1 hgp.le
    · exact hgq
    obtain rfl | hr1 := eq_or_ne r 1
    · simp
    · exact absurd (le_bot_iff.1 (H ((mul_mem_topSegmentsWhere_iff h hr1).1 hg)
        ((GornAddress.mulLeft q).lt_iff_lt.1 hgp))) hr1
  · obtain rfl | hg1 := eq_or_ne g 1
    · exact le_rfl
    · exact (mul_le_iff_le_one_right' _).1
        (H ((mul_mem_topSegmentsWhere_iff h hg1).2 hg) ((GornAddress.mulLeft q).lt_iff_lt.2 hgp))

/-! ### Logical forms -/

/-- One step of covert movement under the islands `I`: a constituent of a subtree raises to that
subtree's edge, passing no island. -/
def Raises (I : Tree C W → Tree C W → Prop) : Tree C W → Tree C W → Prop :=
  RoseTree.Rewrites fun s s' ↦ ∃ n p, (s[p]?).isSome ∧ PassesNoIsland I s p ∧ Tree.raise n p s = s'

/-- `t'` is a logical form of `t` under the islands `I` when covert movement derives it. -/
def IsLogicalForm (I : Tree C W → Tree C W → Prop) : Tree C W → Tree C W → Prop :=
  Relation.ReflTransGen (Raises I)

/-- Raising to the edge of the whole tree is a step. -/
theorem raises_raise {p : GornAddress} (h : t[p]? = some a) (hI : t.PassesNoIsland I p) (n : ℕ) :
    Raises I t (t.raise n p) :=
  .here ⟨n, p, by simp [h], hI, rfl⟩

theorem Raises.mono (h : I ≤ I') (ht : Raises I' t t') : Raises I t t' :=
  RoseTree.Rewrites.mono (fun _ _ ⟨n, p, hp, hI, e⟩ ↦ ⟨n, p, hp, hI.mono h, e⟩) ht

theorem Raises.terminals_perm (h : Raises I t t') : t'.terminals.Perm t.terminals := by
  obtain ⟨q, s, _, hq, ⟨n, p, -, -, rfl⟩, rfl⟩ := RoseTree.rewrites_iff_exists_replaceAt.1 h
  have h₁ := RoseTree.leafList_replaceAt hq (Tree.raise n p s)
  have h₂ := RoseTree.take_append_leafList_append_drop hq
  rw [terminals, terminals, h₁]
  conv_rhs => rw [← h₂]
  simp only [List.filterMap_append]
  exact ((terminals_raise_perm n p s).append_left _).append_right _

namespace IsLogicalForm

@[refl] protected theorem refl (t : Tree C W) : IsLogicalForm I t t := Relation.ReflTransGen.refl

@[trans] protected theorem trans {t'' : Tree C W} (h : IsLogicalForm I t t')
    (h' : IsLogicalForm I t' t'') : IsLogicalForm I t t'' :=
  Relation.ReflTransGen.trans h h'

/-- A tree with a constituent raised to its edge is a logical form of it. -/
protected theorem raise {p : GornAddress} (h : IsLogicalForm I t t') (ha : t'[p]? = some a)
    (hI : t'.PassesNoIsland I p) (n : ℕ) : IsLogicalForm I t (t'.raise n p) :=
  .tail h (raises_raise ha hI n)

/-- A tree with a given constituent raised to its edge is a logical form of it. -/
protected theorem raiseOf [DecidableEq W] {p : GornAddress} (h : IsLogicalForm I t t')
    (ha : t'.addressOf? a = some p) (hI : t'.PassesNoIsland I p) (n : ℕ) :
    IsLogicalForm I t (t'.raiseOf n a) := by
  rw [raiseOf_of_addressOf? ha]
  exact h.raise (RoseTree.getElem?_of_addressOf? ha) hI n

/-- With more islands, a tree has fewer logical forms. -/
protected theorem mono (h : I ≤ I') (ht : IsLogicalForm I' t t') : IsLogicalForm I t t' :=
  Relation.ReflTransGen.mono (fun _ _ ↦ Raises.mono h) _ _ ht

/-- A logical form has the words of the tree it is derived from. -/
theorem yield_perm (h : IsLogicalForm I t t') : t'.yield.Perm t.yield := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (h.terminals_perm.map _).trans ih

end IsLogicalForm

/-! ### The segments raising adds -/

/-- Raising to the edge of a tree makes the binder a segment of it, provided that what is raised has
another category. -/
private theorem adjoinsAt_adjoin_bind {c : C} (n : ℕ) (a b : Tree C W) (h : Tree.cat a ≠ c) :
    AdjoinsAt (adjoin c [a, bind n c b]) 1 (.of 1) := by
  rw [adjoinsAt_iff]
  exact ⟨_, rfl, by simp [adjoin, phrase, Label.IsSegment], 1,
    by simp [headIndex?, h, List.zipIdx], by simp⟩

/-- What is adjoined by raising is not the host, even when it has the category of the host. -/
private theorem not_adjoinsAt_adjoin_bind (n : ℕ) (c : C) (a b : Tree C W) :
    ¬ AdjoinsAt (adjoin c [a, bind n c b]) (GornAddress.parent (.of 0)) (.of 0) := by
  rw [show GornAddress.parent (.of 0) = 1 from rfl, adjoinsAt_iff]
  rintro ⟨_, ⟨⟩, -, j, hj, hij⟩
  obtain rfl : 0 = j := GornAddress.of_injective (by simpa using hij)
  by_cases h : Tree.cat a = c <;> simp [headIndex?, h, List.zipIdx] at hj

/-! ### Confinement -/

/-- The theory on which a phrase with a category in `Q` is an island for whatever contains a word
in `K`. -/
def IslandFor (K : Set W) (Q : Set C) (a b : Tree C W) : Prop :=
  (∃ w ∈ a.yield, w ∈ K) ∧ b.cat ∈ Q

omit [DecidableEq C] in
theorem islandFor_mono {K K' : Set W} {Q Q' : Set C} (hK : K ⊆ K') (hQ : Q ⊆ Q') :
    IslandFor K Q ≤ IslandFor K' Q' :=
  fun _ _ ⟨⟨w, hw, h⟩, hb⟩ ↦ ⟨⟨w, hw, hK h⟩, hQ hb⟩

instance (K : Set W) (Q : Set C) [DecidablePred (· ∈ K)] [DecidablePred (· ∈ Q)]
    (a b : Tree C W) : Decidable (IslandFor K Q a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {K : Set W} {Q : Set C} {L : Set W}

/-- Raising one constituent to the edge of a tree makes no island for another: the nodes it adds
are segments of the tree. -/
theorem PassesNoIsland.raise {p q : GornAddress} (hp : PassesNoIsland (IslandFor K Q) t p)
    (ha : t[q]? = some a) (hac : Tree.cat a ≠ t.cat) (hpq : IncompRel (· ≤ ·) p q) (n : ℕ) :
    PassesNoIsland (IslandFor K Q) (t.raise n q) (.of 1 * (.of 0 * p)) := by
  have hpq' : ¬ q ≤ p := hpq.2
  rw [raise_of_getElem? ha]
  have h1 : (adjoin (Tree.cat t) [a, bind n (Tree.cat t) (t.replaceAt q (trace n (Tree.cat a)))]
      : Tree C W)[GornAddress.of 1]? =
      some (bind n (Tree.cat t) (t.replaceAt q (trace n (Tree.cat a)))) := by simp
  have h10 : (adjoin (Tree.cat t) [a, bind n (Tree.cat t) (t.replaceAt q (trace n (Tree.cat a)))]
      : Tree C W)[GornAddress.of 1 * .of 0]? = some (t.replaceAt q (trace n (Tree.cat a))) := by
    simp
  have hbt : Tree.cat (t.replaceAt q (trace n (Tree.cat a))) = t.cat := cat_replaceAt ha rfl
  intro b hb g hg hgp
  replace hb : b ∈ t[p]? := by simpa [RoseTree.getElem?_replaceAt_of_incomp hpq.2 hpq.1] using hb
  obtain rfl | ⟨i, z, rfl⟩ := g.eq_one_or_exists_of_mul
  · exact le_rfl
  obtain ⟨rfl, hz⟩ := GornAddress.of_mul_le_of_mul.1 hgp.le
  refine absurd hg fun hg ↦ ?_
  obtain rfl | ⟨j, r, rfl⟩ := z.eq_one_or_exists_of_mul
  · exact (mem_topSegmentsWhere.1 hg).2 (by rw [mul_one]; exact adjoinsAt_adjoin_bind n a _ hac)
  obtain ⟨rfl, hr⟩ := GornAddress.of_mul_le_of_mul.1 hz
  obtain rfl | hr1 := eq_or_ne r 1
  · refine (mem_topSegmentsWhere.1 hg).2 ?_
    rw [mul_one, GornAddress.parent_mul_of, ← mul_one (GornAddress.of 1), mul_assoc, one_mul,
      adjoinsAt_mul_iff h1, adjoinsAt_iff]
    exact ⟨_, rfl, trivial, 0, by simp [headIndex?, hbt, List.zipIdx], by simp⟩
  rw [← mul_assoc, mul_mem_topSegmentsWhere_iff h10 hr1, mem_topSegmentsWhere] at hg
  obtain ⟨⟨u, hu, hub⟩, htop⟩ := hg
  have hqr : ¬ q ≤ r := fun h ↦ hpq' (h.trans hr)
  have hrp : r < p := hr.lt_of_ne fun h ↦ hgp.ne (by rw [h])
  refine hr1 (le_bot_iff.1 (hp b hb (mem_topSegmentsWhere.2 ⟨?_, ?_⟩) hrp))
  · by_cases hrq : r ≤ q
    · obtain ⟨r', rfl⟩ := GornAddress.le_iff_exists_mul.1 hrq
      rw [RoseTree.getElem?_replaceAt_mul_left, Option.mem_def, Option.map_eq_some_iff] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [RoseTree.getElem?_mul, hv] at ha
      exact ⟨v, hv, hub.1, cat_replaceAt ha (new := trace n (Tree.cat a)) rfl ▸ hub.2⟩
    · exact ⟨u, by rwa [RoseTree.getElem?_replaceAt_of_incomp hqr hrq] at hu, hub⟩
  · rwa [← adjoinsAt_replaceAt_iff (new := trace n (Tree.cat a)) ha rfl]
    exact fun h ↦ hqr (h.trans (GornAddress.parent_le r))

/-- The phrases of `t` with a category in `Q` whose words are all in `L`. -/
def phrasesWithin (Q : Set C) (L : Set W) (t : Tree C W) : Set GornAddress :=
  topSegmentsWhere (fun b ↦ Tree.cat b ∈ Q ∧ ∀ w ∈ Tree.yield b, w ∈ L) t

instance (Q : Set C) (L : Set W) [DecidablePred (· ∈ Q)] [DecidablePred (· ∈ L)] (t : Tree C W) :
    DecidablePred (· ∈ phrasesWithin Q L t) :=
  inferInstanceAs (DecidablePred (· ∈ topSegmentsWhere _ t))

/-- The words in `K` are confined to `L` in `t` when each lies in a phrase with a category in `Q`
whose words are all in `L`. -/
def IsConfined (K : Set W) (Q : Set C) (L : Set W) (t : Tree C W) : Prop :=
  ∀ x ∈ t.positionedTerminals, x.2.2 ∈ K → ∃ g ∈ x.1.inits, g ∈ phrasesWithin Q L t

instance (K : Set W) (Q : Set C) (L : Set W) [DecidablePred (· ∈ K)] [DecidablePred (· ∈ Q)]
    [DecidablePred (· ∈ L)] (t : Tree C W) : Decidable (IsConfined K Q L t) :=
  inferInstanceAs (Decidable (∀ x ∈ _, _))

theorem isConfined_iff : IsConfined K Q L t ↔
    ∀ x c w, t[x]? = some (terminal c w) → w ∈ K → ∃ g ≤ x, g ∈ phrasesWithin Q L t := by
  simp only [IsConfined, GornAddress.mem_inits]
  exact ⟨fun h x c w hx hw ↦ h (x, c, w) (mem_positionedTerminals_of_getElem? hx) hw,
    fun h x hx hw ↦ h _ _ _ (getElem?_of_mem_positionedTerminals hx) hw⟩

private theorem mem_phrasesWithin_replaceAt {s new : Tree C W} {q g : GornAddress}
    (h : t[q]? = some s) (hc : Tree.cat new = Tree.cat s) (hy : Tree.yield new ⊆ Tree.yield s)
    (hg : ¬ q < g) (hgt : g ∈ phrasesWithin Q L t) : g ∈ phrasesWithin Q L (t.replaceAt q new) := by
  refine mem_topSegmentsWhere_replaceAt h hc hg (fun u r hu ⟨hQ, hL⟩ ↦ ⟨?_, fun w hw ↦ ?_⟩) hgt
  · rwa [cat_replaceAt hu hc]
  · exact hL w ((mem_yield_replaceAt hu hw).elim id fun h ↦ yield_subset_of_getElem? hu (hy h))

/-- A word of `K` in a tree with a constituent raised to its edge was in the tree, and as many
phrases confine it there. -/
private theorem exists_mem_phrasesWithin_raise {s : Tree C W} {p y : GornAddress} {c : C} {w : W}
    (hI : IslandFor K Q ≤ I) (hp : (s[p]?).isSome) (hpI : PassesNoIsland I s p) (n : ℕ)
    (hy : (Tree.raise n p s)[y]? = some (terminal c w)) (hw : w ∈ K) :
    ∃ y₀, s[y₀]? = some (terminal c w) ∧ ∀ r ≤ y₀, r ≠ 1 → r ∈ phrasesWithin Q L s →
      ∃ r' ≤ y, r' ≠ 1 ∧ r' ∈ phrasesWithin Q L (Tree.raise n p s) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hp
  rw [raise_of_getElem? ha] at hy ⊢
  obtain rfl | ⟨i, z, rfl⟩ := y.eq_one_or_exists_of_mul
  · simp at hy
  match i, hy with
  | 0, hy =>
    have hz : a[z]? = some (terminal c w) := by simpa using hy
    have h0 : (adjoin (Tree.cat s) [a, bind n (Tree.cat s) (s.replaceAt p (trace n (Tree.cat a)))]
      : Tree C W)[GornAddress.of 0]? = some a := by simp
    refine ⟨p * z, by rw [RoseTree.getElem?_mul, ha]; exact hz, fun r hr hr1 hrB ↦ ?_⟩
    have hwa : w ∈ Tree.yield a := yield_subset_of_getElem? hz (by simp)
    obtain hrp | ⟨u, hu, rfl⟩ : r < p ∨ ∃ u, u ≤ z ∧ p * u = r :=
      (GornAddress.le_mul_iff.1 hr).elim
        (fun h ↦ h.lt_or_eq.imp_right fun h ↦ ⟨1, bot_le, by rw [mul_one, h]⟩) .inr
    · obtain ⟨⟨b, hb, hQ, -⟩, htop⟩ := hrB
      exact absurd (hpI a ha ⟨⟨b, hb, hI a b ⟨⟨w, hwa, hw⟩, hQ⟩⟩, htop⟩ hrp)
        fun h ↦ hr1 (le_bot_iff.1 h)
    · obtain rfl | hu1 := eq_or_ne u 1
      · obtain ⟨⟨b, hb, hP⟩, -⟩ := hrB
        obtain rfl := Option.some.inj (ha.symm.trans (by simpa using hb))
        exact ⟨.of 0, GornAddress.le_mul_right _ _, by simpa using GornAddress.of_mul_ne_one 0 1,
          mem_topSegmentsWhere.2 ⟨⟨a, h0, hP⟩, not_adjoinsAt_adjoin_bind n _ a _⟩⟩
      · exact ⟨.of 0 * u, (GornAddress.mulLeft _).monotone hu, by simp,
          (mul_mem_topSegmentsWhere_iff h0 hu1).2 ((mul_mem_topSegmentsWhere_iff ha hu1).1 hrB)⟩
  | 1, hy =>
    obtain rfl | ⟨j, z, rfl⟩ := z.eq_one_or_exists_of_mul
    · simp at hy
    obtain rfl : j = 0 := by
      by_contra hj; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp at hy
    have h1 : (adjoin (Tree.cat s) [a, bind n (Tree.cat s) (s.replaceAt p (trace n (Tree.cat a)))]
      : Tree C W)[GornAddress.of 1 * .of 0]? = some (s.replaceAt p (trace n (Tree.cat a))) := by
      simp
    have hz : (s.replaceAt p (trace n (Tree.cat a)))[z]? = some (terminal c w) := by simpa using hy
    obtain ⟨hpz, hz⟩ | ⟨x, -, hx⟩ := (RoseTree.getElem?_replaceAt_eq_leaf_iff hp).1 hz
    · refine ⟨z, hz, fun r hr hr1 hrB ↦
        ⟨.of 1 * .of 0 * r, ?_, by simp [mul_assoc], ?_⟩⟩
      · rw [← mul_assoc]; exact (GornAddress.mulLeft _).monotone hr
      · exact (mul_mem_topSegmentsWhere_iff h1 hr1).2 (mem_phrasesWithin_replaceAt ha rfl
          (by simp) (fun h ↦ hpz (h.le.trans hr)) hrB)
    · obtain rfl | ⟨i, x, rfl⟩ := x.eq_one_or_exists_of_mul <;> simp at hx
  | i + 2, hy => simp at hy

theorem IsConfined.raises (hI : IslandFor K Q ≤ I) (h : Raises I t t') (ht : IsConfined K Q L t) :
    IsConfined K Q L t' := by
  rw [isConfined_iff] at ht ⊢
  intro x c w hx hw
  obtain ⟨q, s, _, hq, ⟨n, p, hp, hpI, rfl⟩, rfl⟩ := RoseTree.rewrites_iff_exists_replaceAt.1 h
  have hB {g : GornAddress} (hg : ¬ q < g) (hgt : g ∈ phrasesWithin Q L t) :=
    mem_phrasesWithin_replaceAt hq (cat_raise n p s) (yield_raise_perm n p s).subset hg hgt
  obtain ⟨hqx, hx⟩ | ⟨y, rfl, hy⟩ :=
    (RoseTree.getElem?_replaceAt_eq_leaf_iff (by simp [hq])).1 hx
  · obtain ⟨g, hg, hgt⟩ := ht x c w hx hw
    exact ⟨g, hg, hB (fun h ↦ hqx (h.le.trans hg)) hgt⟩
  · obtain ⟨y₀, hy₀, H⟩ := exists_mem_phrasesWithin_raise (L := L) hI hp hpI n hy hw
    obtain ⟨g, hg, hgt⟩ := ht (q * y₀) c w (by rw [RoseTree.getElem?_mul, hq]; exact hy₀) hw
    obtain hgq | ⟨r, hr, rfl⟩ := GornAddress.le_mul_iff.1 hg
    · exact ⟨g, hgq.trans (GornAddress.le_mul_right _ _), hB hgq.not_gt hgt⟩
    obtain rfl | hr1 := eq_or_ne r 1
    · exact ⟨q * 1, (GornAddress.mulLeft q).monotone bot_le, hB (by simp) hgt⟩
    obtain ⟨r', hr', hr1', hrB⟩ := H r hr hr1 ((mul_mem_topSegmentsWhere_iff hq hr1).1 hgt)
    refine ⟨q * r', (GornAddress.mulLeft q).monotone hr', ?_⟩
    refine (mul_mem_topSegmentsWhere_iff (s := Tree.raise n p s) ?_ hr1').2 hrB
    simpa using RoseTree.getElem?_replaceAt_mul (by simp [hq]) 1

/-- Confined words are confined to the same words in every logical form: an island is not left by
any sequence of steps. -/
theorem IsConfined.isLogicalForm (hI : IslandFor K Q ≤ I) (h : IsLogicalForm I t t')
    (ht : IsConfined K Q L t) : IsConfined K Q L t' := by
  induction h with
  | refl => exact ht
  | tail _ h ih => exact ih.raises hI h

/-! ### Scope -/

/-- In the logical form `t` the constituent `a` takes scope over `b` when an occurrence of `b` lies
within a sister of an occurrence of `a`. -/
def ScopesOver (t a b : Tree C W) : Prop :=
  ∃ p q : GornAddress, t[p]? = some a ∧ t[q]? = some b ∧ Commands Set.univ p q

/-- Under the islands `I` the constituent `a` can take scope over `b` in the sentence `t` when it
does in some logical form of `t`. -/
def CanScopeOver (I : Tree C W → Tree C W → Prop) (t a b : Tree C W) : Prop :=
  ∃ t', IsLogicalForm I t t' ∧ ScopesOver t' a b

/-- With more islands, fewer constituents can take scope over one another. -/
theorem CanScopeOver.mono (h : I ≤ I') (hab : CanScopeOver I' t a b) : CanScopeOver I t a b :=
  let ⟨t', ht, hs⟩ := hab; ⟨t', ht.mono h, hs⟩

/-- A constituent with a confined word takes scope only over constituents whose words are among
those it is confined to, unless it contains the island itself. -/
theorem IsConfined.not_canScopeOver (ht : IsConfined K Q L t) (hI : IslandFor K Q ≤ I)
    (haK : ∃ w ∈ a.yield, w ∈ K) (haQ : ∀ c ∈ a.cats, c ∉ Q) (hb : ∃ w ∈ b.yield, w ∉ L) :
    ¬ CanScopeOver I t a b := by
  rintro ⟨t', h, p, q, hp, hq, hpq⟩
  obtain ⟨w, hwa, hw⟩ := haK
  obtain ⟨v, hvb, hv⟩ := hb
  obtain ⟨z, c, hz⟩ := mem_yield_iff_exists_getElem?.1 hwa
  obtain ⟨g, hg, ⟨b', hb', hQ, hL⟩, -⟩ := isConfined_iff.1 (ht.isLogicalForm hI h) (p * z) c w
    (by rw [RoseTree.getElem?_mul, hp]; exact hz) hw
  have hp1 : p ≠ 1 := fun h ↦ hpq.not_le (h ▸ bot_le)
  obtain hgp | ⟨u, -, rfl⟩ : g < p ∨ ∃ u, u ≤ z ∧ p * u = g :=
    (GornAddress.le_mul_iff.1 hg).elim
      (fun h ↦ h.lt_or_eq.imp_right fun h ↦ ⟨1, bot_le, by rw [mul_one, h]⟩) .inr
  · have hcov : p.parent ⋖ p := by
      obtain ⟨i, hi⟩ := GornAddress.exists_eq_parent_mul_of hp1
      conv_rhs => rw [hi]
      exact GornAddress.covBy_mul_of _ _
    have hgq := (GornAddress.le_parent_of_lt hgp).trans
      ((commands_iff_lt_of_covBy hcov (Set.mem_univ _)).1 hpq).1.le
    obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hgq
    rw [RoseTree.getElem?_mul, hb'] at hq
    exact hv (hL v (yield_subset_of_getElem? hq hvb))
  · rw [RoseTree.getElem?_mul, hp] at hb'
    exact haQ _ (cat_mem_cats_of_getElem? hb') hQ

/-- A constituent can take scope over what it commands under the islands for it, by raising to the
edge of the least subtree that contains both. -/
theorem canScopeOver_of_commands {p q : GornAddress} (ha : t[p]? = some a) (hb : t[q]? = some b)
    (hpq : IncompRel (· ≤ ·) p q) (h : p ~[C[topSegmentsWhere (I a) t]] q) :
    CanScopeOver I t a b := by
  obtain ⟨p', hp'⟩ := GornAddress.le_iff_exists_mul.1 (inf_le_left : p ⊓ q ≤ p)
  obtain ⟨q', hq'⟩ := GornAddress.le_iff_exists_mul.1 (inf_le_right : p ⊓ q ≤ q)
  generalize hr : p ⊓ q = r at hp' hq'
  subst hp' hq'
  rw [RoseTree.getElem?_mul, Option.bind_eq_some_iff] at ha hb
  obtain ⟨s, hs, ha⟩ := ha
  obtain ⟨_, hs', hb⟩ := hb
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  have hpq' : ¬ p' ≤ q' ∧ ¬ q' ≤ p' := by simpa [IncompRel] using hpq
  have hI : PassesNoIsland I s p' := by
    rw [passesNoIsland_iff_of_getElem? hs]
    rintro a' ha' g hg hgp
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    exact (le_inf hgp.le (h hg hgp)).trans hr.le
  have hin (z : GornAddress) : (t.replaceAt r (Tree.raise 0 p' s))[r * z]? =
      (Tree.raise 0 p' s)[z]? := RoseTree.getElem?_replaceAt_mul (by simp [hs]) z
  refine ⟨_, .single (RoseTree.rewrites_iff_exists_replaceAt.2
    ⟨r, s, _, hs, ⟨0, p', by simp [ha], hI, rfl⟩, rfl⟩), r * .of 0, r * (.of 1 * (.of 0 * q')),
    ?_, ?_, ?_⟩
  · rw [hin, raise_of_getElem? ha]
    simp
  · rw [hin, raise_of_getElem? ha]
    simpa [RoseTree.getElem?_replaceAt_of_incomp hpq'.1 hpq'.2] using hb
  · refine (commands_iff_lt_of_covBy (GornAddress.covBy_mul_of r 0) (Set.mem_univ _)).2 ⟨?_, ?_⟩
    · exact (GornAddress.le_mul_right _ _).lt_of_ne (by simp)
    · rw [mul_le_mul_iff_left, ← mul_one (GornAddress.of 0), GornAddress.of_mul_le_of_mul]
      simp

/-- Without islands, of two constituents neither of which contains the other each can take scope
over the other. -/
theorem canScopeOver_bot {p q : GornAddress} (ha : t[p]? = some a) (hb : t[q]? = some b)
    (hpq : IncompRel (· ≤ ·) p q) : CanScopeOver ⊥ t a b :=
  canScopeOver_of_commands ha hb hpq fun _ hg ↦ hg.1.elim fun _ h ↦ h.2.elim

/-- Scope is a command relation on the sentence as it is pronounced. Where `Q` are the categories
that are islands for words in `K`, a constituent can take scope over another, by any number of
steps, exactly when it commands it under the islands for it: every island around the one is around
the other. -/
theorem canScopeOver_islandFor_iff [BEq W] [LawfulBEq W] {p q : GornAddress}
    (ha : t[p]? = some a) (hb : t[q]? = some b) (hpq : IncompRel (· ≤ ·) p q)
    (haQ : ∀ c ∈ a.cats, c ∉ Q)
    (haw : ∀ w ∈ a.yield, t.yield.count w = 1) (hbw : ∃ w ∈ b.yield, t.yield.count w = 1) :
    CanScopeOver (IslandFor K Q) t a b ↔ p ~[C[topSegmentsWhere (IslandFor K Q a) t]] q := by
  refine ⟨fun h g hg hgp ↦ by_contra fun hgq ↦ ?_, canScopeOver_of_commands ha hb hpq⟩
  obtain ⟨⟨u, hu, ⟨w, hwa, hwK⟩, hQ⟩, htop⟩ := hg
  obtain ⟨v, hvb, hv⟩ := hbw
  have hsub : Tree.yield a ⊆ Tree.yield u := by
    obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hgp.le
    rw [RoseTree.getElem?_mul, hu] at ha
    exact yield_subset_of_getElem? ha
  have hc : IsConfined {w | w ∈ K ∧ w ∈ a.yield} Q {w | w ∈ Tree.yield u} t := by
    refine isConfined_iff.2 fun x c v hx hv ↦ ⟨g, ?_, ⟨u, hu, hQ, fun _ ↦ id⟩, htop⟩
    obtain ⟨z, d, hz⟩ := mem_yield_iff_exists_getElem?.1 hv.2
    rw [eq_of_count_yield_eq_one (haw v hv.2) hx (q := p * z) (d := d)
      (by rw [RoseTree.getElem?_mul, ha]; exact hz)]
    exact hgp.le.trans (GornAddress.le_mul_right _ _)
  refine hc.not_canScopeOver (islandFor_mono (fun _ h ↦ h.1) subset_rfl)
    ⟨w, hwa, hwK, hwa⟩ haQ ⟨v, hvb, fun hvu ↦ ?_⟩ h
  obtain ⟨x, c, hx⟩ := mem_yield_iff_exists_getElem?.1 hvu
  obtain ⟨y, d, hy⟩ := mem_yield_iff_exists_getElem?.1 hvb
  have := eq_of_count_yield_eq_one hv (p := g * x) (q := q * y) (c := c) (d := d)
    (by rw [RoseTree.getElem?_mul, hu]; exact hx) (by rw [RoseTree.getElem?_mul, hb]; exact hy)
  obtain h | h := List.prefix_or_prefix_of_prefix
    (GornAddress.le_def.1 (this ▸ GornAddress.le_mul_right g x))
    (GornAddress.le_def.1 (GornAddress.le_mul_right q y))
  exacts [hgq (GornAddress.le_def.2 h), hpq.2 ((GornAddress.le_def.2 h).trans hgp.le)]

end PhraseStructure.Tree
