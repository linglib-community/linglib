module

public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Core.Order.SupClosed

/-!
# Reciprocal predicates

A reading of *the Xs R each other* is a relation between the antecedent set `X` and the scope
relation `R`. Dalrymple, Kanazawa, Kim, Mchombo and Peters obtain six readings from two
parameters. The first is how `R` must cover a set of two or more members: `FUL` relates any two
distinct members, `LIN` joins them by a chain of members, and `TOT` relates each member to another.
The second is whether the relation is `R` itself or `R` with its direction ignored,
`Relation.SymmGen R`. Each parameter is ordered by strength, and the readings are ordered by
entailment as the product of the two.

Whether a reading holds depends only on which distinct members of `X` are related, and it carries
over along any map that is injective on `X` and preserves `R` between distinct members. So a
reading is increasing in `R`, conservative, indifferent to whether a member bears `R` to itself, and
the same on every universe, the properties Peters and Westerståhl list for reciprocal quantifiers.
The readings built on `FUL`, and no others, pass from a set to its subsets.

Weak Reciprocity and Partitioned Strong Reciprocity lie outside the parameterization; with them the
file covers the six readings that Beck orders by entailment.

## Main definitions

* `Reciprocal.Coverage`, `Reciprocal.Direction`: the two parameters.
* `Reciprocal.Recip q R X`: the reading at a setting `q : Coverage × Direction`.
* `Reciprocal.StrongReciprocity R X`, `Reciprocal.IntermediateReciprocity R X`,
  `Reciprocal.OneWayWeakReciprocity R X`, `Reciprocal.InclusiveAlternativeOrdering R X`: the
  readings at four of the settings.
* `Reciprocal.WeakReciprocity R X`, `Reciprocal.PartitionedStrongReciprocity R X`: every member
  of `X` is `R`-related to another member and another to it; `X` has a `Finpartition` into
  strongly reciprocal cells.

## Main results

* `Reciprocal.Recip.image`: a reading carries over along a map injective on `X` that preserves `R`
  between distinct members.
* `Reciprocal.recip_congr`, `Reciprocal.recip_map_iff`: a reading depends only on the distinct
  members of `X` that are related, and not on the universe `X` is taken from.
* `Reciprocal.recip_antitone`: a stronger setting of the parameters entails a weaker one.
* `Reciprocal.setOf_recip_subset_iff`: with four or more members, only then, so the six readings
  are distinct.
* `Reciprocal.recip_pair`: on two members the coverage parameter is idle.
* `Reciprocal.forall_recip_subset_iff`: with three or more members, a reading passes to every subset
  of two or more exactly when its coverage is `FUL`.
* `Reciprocal.weakReciprocity_iff`: Weak Reciprocity is One-way Weak Reciprocity of the relation and
  of its converse.

## Implementation notes

Dalrymple and colleagues define their quantifiers as relations between a set and a relation, and so
does this file. Peters and Westerståhl take quantifiers of binary relations on a universe and
relativize them to the set, which by `recip_map_iff` gives the same readings.

## References

* [D. T. Langendoen, *The logic of reciprocity* (1978)][langendoen-1978]
* [R. Fiengo and H. Lasnik, *The logical structure of reciprocal sentences in English*
  (1973)][fiengo-lasnik-1973]
* [Z. Kański, *Logical symmetry and natural language reciprocals* (1987)][kanski-1987]
* [M. Dalrymple, M. Kanazawa, Y. Kim, S. A. Mchombo and S. Peters, *Reciprocal expressions and
  the concept of reciprocity* (1998)][dalrymple-et-al-1998]
* [S. Beck, *Reciprocals are definites* (2001)][beck-2001]
* [W. Sternefeld, *Reciprocity and cumulative predication* (1998)][sternefeld-1998]
* [S. Peters and D. Westerståhl, *Quantifiers in Language and Logic*
  (2006)][peters-westerstahl-2006]
-/

@[expose] public section

namespace Reciprocal

open Relation

variable {α β : Type*} {R S : α → α → Prop} {X Y : Finset α}

/-! ### The two parameters -/

/-- How the reciprocal's relation must cover the antecedent set, ordered by strength. -/
inductive Coverage where
  /-- Every member is related to another member, `TOT`. -/
  | tot
  /-- Every two distinct members are joined by a chain, `LIN`. -/
  | lin
  /-- Every two distinct members are related directly, `FUL`. -/
  | ful
  deriving DecidableEq, Repr, Fintype

/-- The strength of a coverage requirement. -/
def Coverage.rank : Coverage → ℕ
  | .tot => 0
  | .lin => 1
  | .ful => 2

instance : LinearOrder Coverage := LinearOrder.lift' Coverage.rank (by decide)

/-- `c.Holds R X` states that `R` covers `X` as `c` requires. A chain for `lin` runs through members
of `X`. -/
def Coverage.Holds : Coverage → (α → α → Prop) → Finset α → Prop
  | .tot, R, X => ∀ x ∈ X, ∃ y ∈ X, x ≠ y ∧ R x y
  | .lin, R, X => (X : Set α).Pairwise (TransGen fun x y ↦ x ∈ X ∧ y ∈ X ∧ R x y)
  | .ful, R, X => (X : Set α).Pairwise R

/-- Whether the reciprocal relates the members by the scope relation itself or by that relation
with its direction ignored, ordered by strength. -/
inductive Direction where
  /-- The relation with its direction ignored, `Relation.SymmGen R`. -/
  | alternative
  /-- The scope relation itself. -/
  | plain
  deriving DecidableEq, Repr, Fintype

/-- The strength of a direction setting. -/
def Direction.rank : Direction → ℕ
  | .alternative => 0
  | .plain => 1

instance : LinearOrder Direction := LinearOrder.lift' Direction.rank (by decide)

/-- The relation a direction setting takes from the scope relation `R`. -/
def Direction.rel : Direction → (α → α → Prop) → α → α → Prop
  | .alternative, R => SymmGen R
  | .plain, R => R

instance [DecidableRel R] : (d : Direction) → DecidableRel (d.rel R)
  | .alternative => inferInstanceAs (DecidableRel (SymmGen R))
  | .plain => inferInstanceAs (DecidableRel R)

/-! ### The six readings -/

/-- The reciprocal quantifier of [dalrymple-et-al-1998] at a setting of the two parameters: `X` has
two or more members, and the setting's relation covers it as the setting requires. -/
def Recip (q : Coverage × Direction) (R : α → α → Prop) (X : Finset α) : Prop :=
  X.Nontrivial ∧ q.1.Holds (q.2.rel R) X

/-- Strong Reciprocity ([langendoen-1978]) holds when `X` has two or more members and any two
distinct members are `R`-related. -/
abbrev StrongReciprocity (R : α → α → Prop) (X : Finset α) : Prop := Recip (.ful, .plain) R X

/-- Intermediate Reciprocity ([langendoen-1978]) holds when `X` has two or more members and any two
distinct members are joined by a chain of `R`-steps through `X`. -/
abbrev IntermediateReciprocity (R : α → α → Prop) (X : Finset α) : Prop := Recip (.lin, .plain) R X

/-- One-way Weak Reciprocity ([dalrymple-et-al-1998]) holds when `X` has two or more members and
each is `R`-related to another. -/
abbrev OneWayWeakReciprocity (R : α → α → Prop) (X : Finset α) : Prop := Recip (.tot, .plain) R X

/-- Inclusive Alternative Ordering ([kanski-1987]) holds when `X` has two or more members and each
is `R`-related to another in one direction or the other. -/
abbrev InclusiveAlternativeOrdering (R : α → α → Prop) (X : Finset α) : Prop :=
  Recip (.tot, .alternative) R X

theorem strongReciprocity_iff : StrongReciprocity R X ↔ X.Nontrivial ∧ (X : Set α).Pairwise R :=
  .rfl

theorem intermediateReciprocity_iff : IntermediateReciprocity R X ↔
    X.Nontrivial ∧ (X : Set α).Pairwise (TransGen fun x y ↦ x ∈ X ∧ y ∈ X ∧ R x y) :=
  .rfl

theorem oneWayWeakReciprocity_iff :
    OneWayWeakReciprocity R X ↔ X.Nontrivial ∧ ∀ x ∈ X, ∃ y ∈ X, x ≠ y ∧ R x y :=
  .rfl

section Decidable

variable [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (X : Finset α) (d : Direction)

instance : Decidable (Recip (.ful, d) R X) :=
  inferInstanceAs (Decidable (X.Nontrivial ∧ (X : Set α).Pairwise (d.rel R)))

instance : Decidable (Recip (.tot, d) R X) :=
  inferInstanceAs (Decidable (X.Nontrivial ∧ ∀ x ∈ X, ∃ y ∈ X, x ≠ y ∧ d.rel R x y))

end Decidable

/-! ### Transfer along maps -/

variable {q : Coverage × Direction}

/-- A reading carries over along a map that is injective on `X` and preserves the relation between
distinct members. -/
theorem Recip.image [DecidableEq β] {S : β → β → Prop} {f : α → β} (h : Recip q R X)
    (hf : Set.InjOn f X) (hRS : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → R x y → S (f x) (f y)) :
    Recip q S (X.image f) := by
  obtain ⟨c, d⟩ := q
  have hd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d.rel R x y → d.rel S (f x) (f y) := fun x hx y hy hxy ↦ by
    cases d
    exacts [.imp (hRS x hx y hy hxy) (hRS y hy x hx hxy.symm), hRS x hx y hy hxy]
  refine ⟨by simpa [Finset.Nontrivial] using h.1.image_of_injOn hf, ?_⟩
  cases c
  · simp only [Coverage.Holds, Finset.forall_mem_image, Finset.exists_mem_image]
    exact fun x hx ↦ let ⟨y, hy, hne, hR⟩ := h.2 x hx
      ⟨y, hy, hf.ne hx hy hne, hd x hx y hy hne hR⟩
  · simp only [Coverage.Holds, Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    refine (reflTransGen_iff_eq_or_transGen.1 <| (h.2 hx hy (ne_of_apply_ne f hne)).to_reflTransGen
      |>.lift' f fun a b ⟨ha, hb, hR⟩ ↦ ?_).resolve_left hne.symm
    by_cases hab : a = b
    · exact hab ▸ .refl
    · exact .single
        ⟨Finset.mem_image_of_mem f ha, Finset.mem_image_of_mem f hb, hd a ha b hb hab hR⟩
  · simp only [Coverage.Holds, Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy := ne_of_apply_ne f hne
    exact hd x hx y hy hxy (h.2 hx hy hxy)

theorem Recip.imp (h : Recip q R X) (hRS : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → R x y → S x y) :
    Recip q S X := by
  classical simpa using h.image (f := id) (Set.injOn_id _) hRS

theorem Recip.mono (h : Recip q R X) (hRS : R ≤ S) : Recip q S X :=
  h.imp fun x _ y _ _ ↦ hRS x y

/-- A reading depends only on which distinct members of `X` are related, so it is conservative and
indifferent to whether a member bears the relation to itself ([peters-westerstahl-2006]). -/
theorem recip_congr (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (R x y ↔ S x y)) :
    Recip q R X ↔ Recip q S X :=
  ⟨fun hR ↦ hR.imp fun x hx y hy hxy ↦ (h x hx y hy hxy).1,
    fun hS ↦ hS.imp fun x hx y hy hxy ↦ (h x hx y hy hxy).2⟩

/-- A reading holds of the image of `X` under an embedding of universes exactly when it holds of
`X` with the relation pulled back, so the reciprocal is the same quantifier on every universe
([peters-westerstahl-2006]). -/
theorem recip_map_iff {S : β → β → Prop} (f : α ↪ β) :
    Recip q S (X.map f) ↔ Recip q (Function.onFun S f) X := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h.1.nonempty
    obtain ⟨a, -, -⟩ := Finset.mem_map.1 hb
    have : Nonempty α := ⟨a⟩
    have hl := Function.leftInverse_invFun f.injective
    have := h.image (S := Function.onFun S f) (f := Function.invFun f) ?_ ?_
    · simpa [Finset.map_eq_image, Finset.image_image, hl.comp_eq_id] using this
    · simp [Set.InjOn, hl _]
    · simp only [Finset.forall_mem_map, Function.onFun, hl _]
      exact fun _ _ _ _ _ ↦ id
  · rw [Finset.map_eq_image]
    exact h.image f.injective.injOn fun _ _ _ _ _ ↦ id

/-- Every reading but One-way Weak Reciprocity holds of a relation exactly when it holds of the
converse ([peters-westerstahl-2006]). -/
theorem recip_swap_iff (hq : q ≠ (.tot, .plain)) :
    Recip q (Function.swap R) X ↔ Recip q R X := by
  obtain ⟨c, _ | _⟩ := q
  · simp only [Recip, Direction.rel, symmGen_swap]
  suffices key : ∀ {R : α → α → Prop}, Recip (c, .plain) R X → Recip (c, .plain) (Function.swap R) X
    from ⟨key, key⟩
  intro R h
  refine ⟨h.1, ?_⟩
  cases c
  · exact absurd rfl hq
  · exact fun x hx y hy hxy ↦ TransGen.mono (fun _ _ ⟨hb, ha, hR⟩ ↦ ⟨ha, hb, hR⟩) _ _
      (transGen_swap.2 (h.2 hy hx hxy.symm))
  · exact fun x hx y hy hxy ↦ h.2 hy hx hxy.symm

/-! ### Entailment -/

private theorem exists_rel_ne_of_transGen {r : α → α → Prop} {x y : α}
    (h : TransGen r x y) (hyx : y ≠ x) : ∃ z, z ≠ x ∧ r x z := by
  induction h with
  | single h => exact ⟨_, hyx, h⟩
  | @tail b c _ hbc ih =>
    by_cases hbx : b = x
    · exact ⟨c, hyx, hbx ▸ hbc⟩
    · exact ih hbx

theorem Coverage.Holds.anti {c c' : Coverage} (hX : X.Nontrivial) (hc : c ≤ c')
    (h : c'.Holds R X) : c.Holds R X := by
  have hlin : Holds .ful R X → Holds .lin R X :=
    fun h _ hx _ hy hxy ↦ .single ⟨hx, hy, h hx hy hxy⟩
  have htot : Holds .lin R X → Holds .tot R X := fun h x hx ↦
    let ⟨_, hy, hyx⟩ := hX.exists_ne x
    let ⟨z, hzx, _, hz, hR⟩ := exists_rel_ne_of_transGen (h hx hy hyx.symm) hyx
    ⟨z, hz, hzx.symm, hR⟩
  cases c <;> cases c'
  exacts [h, htot h, htot (hlin h), absurd hc (by decide), h, hlin h, absurd hc (by decide),
    absurd hc (by decide), h]

theorem Direction.rel_anti {d d' : Direction} (h : d ≤ d') : d'.rel R ≤ d.rel R := by
  cases d <;> cases d'
  exacts [le_rfl, fun _ _ ↦ .of_rel, absurd h (by decide), le_rfl]

/-- The entailment diagram of [dalrymple-et-al-1998]. A stronger setting of the two parameters
entails a weaker one. -/
theorem recip_antitone : Antitone fun q ↦ Recip q R X := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ hle h
  obtain ⟨hc, hd⟩ := Prod.mk_le_mk.1 hle
  exact ⟨h.1, .anti h.1 hc (Recip.mono (q := (c', .plain)) h (Direction.rel_anti hd)).2⟩

theorem StrongReciprocity.intermediate (h : StrongReciprocity R X) : IntermediateReciprocity R X :=
  recip_antitone (by decide : (Coverage.lin, Direction.plain) ≤ (.ful, .plain)) h

theorem IntermediateReciprocity.oneWayWeak (h : IntermediateReciprocity R X) :
    OneWayWeakReciprocity R X :=
  recip_antitone (by decide : (Coverage.tot, Direction.plain) ≤ (.lin, .plain)) h

theorem OneWayWeakReciprocity.inclusiveAlternativeOrdering (h : OneWayWeakReciprocity R X) :
    InclusiveAlternativeOrdering R X :=
  recip_antitone (by decide : (Coverage.tot, Direction.alternative) ≤ (.tot, .plain)) h

/-- On two members the coverage requirement is idle: every setting asks only that the two be
related both ways by the setting's relation. -/
theorem recip_pair [DecidableEq α] {a b : α} (c : Coverage) (d : Direction) :
    Recip (c, d) R {a, b} ↔ a ≠ b ∧ d.rel R a b ∧ d.rel R b a := by
  refine ⟨fun h ↦ ?_, fun ⟨hab, h⟩ ↦ ?_⟩
  · have hab : a ≠ b := by
      rintro rfl
      simpa using h.1
    have ht := (recip_antitone (by cases c <;> cases d <;> decide : (Coverage.tot, d) ≤ (c, d)) h).2
    simpa [Coverage.Holds, hab, hab.symm] using ht
  · refine recip_antitone (by cases c <;> cases d <;> decide : (c, d) ≤ (Coverage.ful, d))
      ⟨⟨a, by simp, b, by simp, hab⟩, ?_⟩
    simpa [Coverage.Holds, Set.pairwise_pair, hab] using h

theorem intermediateReciprocity_hub {s : α} (hX : X.Nontrivial) (hs : s ∈ X) :
    IntermediateReciprocity (fun x y ↦ x = s ∨ y = s) X := by
  refine ⟨hX, fun x hx y hy _ ↦ ?_⟩
  exact .tail (.single ⟨hx, hs, .inr rfl⟩) ⟨hs, hy, .inl rfl⟩

/-- With three or more members, a reading passes to every subset of two or more members exactly when
it requires any two members to be related directly. -/
theorem forall_recip_subset_iff (hX : 3 ≤ X.card) :
    (∀ R, Recip q R X → ∀ Y ⊆ X, Y.Nontrivial → Recip q R Y) ↔ q.1 = .ful := by
  classical
  obtain ⟨c, d⟩ := q
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hc
    obtain ⟨s, a, b, hs, ha, hb, hsa, hsb, hab⟩ := Finset.two_lt_card_iff.1 hX
    have := h _ (recip_antitone (by revert hc; cases c <;> cases d <;> decide)
      (intermediateReciprocity_hub ⟨a, ha, b, hb, hab⟩ hs)) {a, b}
      (by simp [Finset.insert_subset_iff, ha, hb]) ⟨a, by simp, b, by simp, hab⟩
    have hR := ((recip_pair c d).1 this).2.1
    cases d <;> simp [Direction.rel, SymmGen, hsa.symm, hsb.symm] at hR
  · rintro rfl R h Y hYX hY
    exact ⟨hY, Set.Pairwise.mono (Finset.coe_subset.2 hYX) h.2⟩

/-- One-way Weak Reciprocity on a finite set forces a cycle: following `R` from member to member
must return to some member. -/
theorem OneWayWeakReciprocity.exists_transGen_self (h : OneWayWeakReciprocity R X) :
    ∃ x ∈ X, TransGen R x x := by
  obtain ⟨hX, h⟩ := oneWayWeakReciprocity_iff.1 h
  by_contra! hcyc
  let r : X → X → Prop := fun a b ↦ TransGen R b.1 a.1
  have : IsTrans X r := ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  have : Std.Irrefl r := ⟨fun a ↦ hcyc a.1 a.2⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨_, hX.nonempty.choose_spec⟩, trivial⟩
  obtain ⟨y, hy, -, hR⟩ := h m.1 m.2
  exact hm ⟨y, hy⟩ trivial (.single hR)

/-! ### The settings order the readings exactly

With four or more members, one setting's reading entails another's only when the setting is
stronger, so the six readings are distinct and ordered as the product of the parameters. Four
relations around chosen members separate them: everyone else bearing the relation to all others
but not one member, which has Strong Alternative but not One-way Weak Reciprocity; one member
related both ways to all others, which has Intermediate but not Strong Alternative Reciprocity;
that member bearing it outward only, which has Intermediate Alternative Reciprocity and neither of
those; and two cliques, which have One-way Weak but not Intermediate Alternative Reciprocity. -/

section Separation

private theorem recip_iff_le_of_blocked {w : Coverage × Direction}
    {t : Finset (Coverage × Direction)} (hw : Recip w R X) (ht : ∀ q, ¬ q ≤ w → ∃ c ∈ t, c ≤ q)
    (hR : ∀ c ∈ t, ¬ Recip c R X) (q : Coverage × Direction) : Recip q R X ↔ q ≤ w :=
  ⟨fun h ↦ (IsLowerSet.isGreatest_of_forall_not_le (s := {q | Recip q R X})
    (fun _ _ h hq ↦ recip_antitone h hq) hw ht hR).2 h, fun h ↦ recip_antitone h hw⟩

private theorem not_recip_ful {l l' : α} (hl : l ∈ X) (hl' : l' ∈ X) (hne : l ≠ l')
    (h : ¬ R l l') (h' : ¬ R l' l) (d : Direction) : ¬ Recip (.ful, d) R X := fun hr ↦ by
  have := hr.2 hl hl' hne
  cases d
  · exact this.elim h h'
  · exact h this

private theorem not_oneWayWeak {x : α} (hx : x ∈ X) (h : ∀ y ∈ X, x ≠ y → ¬ R x y) :
    ¬ OneWayWeakReciprocity R X := fun hr ↦
  let ⟨y, hy, hne, hR⟩ := (oneWayWeakReciprocity_iff.1 hr).2 x hx
  h y hy hne hR

private theorem not_intermediate_of_invariant {p : α → Prop} (hp : ∀ x y, R x y → (p x ↔ p y))
    {x y : α} (hx : x ∈ X) (hy : y ∈ X) (hpx : p x) (hpy : ¬ p y) :
    ¬ IntermediateReciprocity R X := fun h ↦ by
  have hxy : x ≠ y := fun e ↦ hpy (e ▸ hpx)
  have key {a b : α} (hab : TransGen (fun u v ↦ u ∈ X ∧ v ∈ X ∧ R u v) a b) : p a ↔ p b := by
    induction hab with
    | single h => exact hp _ _ h.2.2
    | tail _ h ih => exact ih.trans (hp _ _ h.2.2)
  exact hpy ((key ((intermediateReciprocity_iff.1 h).2 hx hy hxy)).1 hpx)

/-- With four or more members, one setting's reading entails another's exactly when it is
stronger, so the six readings are distinct and ordered as the diagram of
[dalrymple-et-al-1998] shows. -/
theorem setOf_recip_subset_iff (hX : 4 ≤ X.card) {q q' : Coverage × Direction} :
    {R | Recip q R X} ⊆ {R | Recip q' R X} ↔ q' ≤ q := by
  classical
  refine ⟨fun h ↦ by_contra fun hq ↦ ?_, fun h _ ↦ recip_antitone h⟩
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  obtain ⟨l, hl, hls⟩ := X.exists_mem_ne (by omega) s
  obtain ⟨l', hl', hl'l⟩ := (X.erase s).exists_mem_ne
    (by have := Finset.pred_card_le_card_erase (s := X) (a := s); omega) l
  obtain ⟨hl's, hl'X⟩ := Finset.mem_erase.1 hl'
  have hX2 : X.Nontrivial := ⟨s, hs, l, hl, Ne.symm hls⟩
  -- the member `s` is a sink, a hub, and an outward hub; `{s, l}` is one of two cliques
  have hub : IntermediateReciprocity (fun x y ↦ x ≠ y ∧ (x = s ∨ y = s)) X :=
    (intermediateReciprocity_hub hX2 hs).imp fun _ _ _ _ ↦ .intro
  have key : ∀ w ∈ ({(.ful, .alternative), (.lin, .plain), (.lin, .alternative), (.tot, .plain)} :
      Finset (Coverage × Direction)), ∃ R : α → α → Prop, ∀ q, Recip q R X ↔ q ≤ w := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨fun x y ↦ x ≠ y ∧ x ≠ s, recip_iff_le_of_blocked (t := {(.tot, .plain)}) ?_
      (by decide) ?_⟩, ⟨fun x y ↦ x ≠ y ∧ (x = s ∨ y = s), recip_iff_le_of_blocked
      (t := {(.ful, .alternative)}) hub (by decide) ?_⟩, ⟨fun x y ↦ x = s ∧ y ≠ s,
      recip_iff_le_of_blocked (t := {(.ful, .alternative), (.tot, .plain)}) ?_ (by decide) ?_⟩,
      ⟨fun x y ↦ x ≠ y ∧ (x = s ∨ x = l ↔ y = s ∨ y = l), recip_iff_le_of_blocked
      (t := {(.lin, .alternative)}) ?_ (by decide) ?_⟩⟩
    · refine strongReciprocity_iff.2 ⟨hX2, fun x _ y _ hxy ↦ ?_⟩
      by_cases hxs : x = s
      · exact .inr ⟨Ne.symm hxy, hxs ▸ Ne.symm hxy⟩
      · exact .inl ⟨hxy, hxs⟩
    · simp only [Finset.mem_singleton, forall_eq]
      exact not_oneWayWeak hs fun y _ hsy h ↦ h.2 rfl
    · simp only [Finset.mem_singleton, forall_eq]
      exact not_recip_ful hl hl'X (Ne.symm hl'l) (fun h ↦ h.2.elim hls hl's)
        (fun h ↦ h.2.elim hl's hls) _
    · exact hub.mono fun x y ⟨hxy, h⟩ ↦ h.elim (fun e ↦ .inl ⟨e, e ▸ Ne.symm hxy⟩)
        fun e ↦ .inr ⟨e, e ▸ hxy⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨not_recip_ful hl hl'X (Ne.symm hl'l) (fun h ↦ hls h.1) (fun h ↦ hl's h.1) _,
        not_oneWayWeak hl fun y _ _ h ↦ hls h.1⟩
    · refine oneWayWeakReciprocity_iff.2 ⟨hX2, fun x hx ↦ ?_⟩
      by_cases hxs : x = s
      · exact ⟨l, hl, hxs ▸ Ne.symm hls, hxs ▸ Ne.symm hls, by simp [hxs]⟩
      by_cases hxl : x = l
      · exact ⟨s, hs, hxl ▸ hls, hxl ▸ hls, by simp [hxl]⟩
      obtain ⟨y, hy⟩ : (((X.erase s).erase l).erase x).Nonempty := Finset.card_pos.1 (by
        have := Finset.pred_card_le_card_erase (s := X) (a := s)
        have := Finset.pred_card_le_card_erase (s := X.erase s) (a := l)
        have := Finset.pred_card_le_card_erase (s := (X.erase s).erase l) (a := x)
        omega)
      obtain ⟨hyx, hyl, hys, hyX⟩ : y ≠ x ∧ y ≠ l ∧ y ≠ s ∧ y ∈ X := by simpa using hy
      exact ⟨y, hyX, Ne.symm hyx, Ne.symm hyx, by simp [hxs, hxl, hys, hyl]⟩
    · simp only [Finset.mem_singleton, forall_eq]
      exact not_intermediate_of_invariant (p := fun x ↦ x = s ∨ x = l)
        (fun x y h ↦ h.elim (fun h ↦ h.2) fun h ↦ h.2.symm) hs hl'X (.inl rfl)
        (by simp [hl's, hl'l])
  obtain ⟨w, hw, hqw, hq'w⟩ := (by decide : ∀ q q' : Coverage × Direction, ¬ q' ≤ q →
    ∃ w ∈ ({(.ful, .alternative), (.lin, .plain), (.lin, .alternative), (.tot, .plain)} :
      Finset (Coverage × Direction)), q ≤ w ∧ ¬ q' ≤ w) q q' hq
  obtain ⟨R, hR⟩ := key w hw
  exact hq'w ((hR q').1 (h ((hR q).2 hqw)))

end Separation

/-! ### Weak Reciprocity -/

/-- Weak Reciprocity ([langendoen-1978]) holds when every member of `X` is `R`-related to another
member, and another member is `R`-related to it. It is the coverage form of `**` applied to `R` with
non-identity conjoined in, the bivalent common ground of [beck-2001] and [sternefeld-1998]. -/
def WeakReciprocity (R : α → α → Prop) (X : Finset α) : Prop :=
  (∀ x ∈ X, ∃ y ∈ X, R x y ∧ x ≠ y) ∧ ∀ y ∈ X, ∃ x ∈ X, R x y ∧ x ≠ y

instance [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (X : Finset α) :
    Decidable (WeakReciprocity R X) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem weakReciprocity_pair [DecidableEq α] {a b : α} :
    WeakReciprocity R {a, b} ↔ a ≠ b ∧ R a b ∧ R b a := by
  obtain rfl | h := eq_or_ne a b
  · simp [WeakReciprocity]
  · simpa [WeakReciprocity, h, h.symm] using fun h h' ↦ And.intro h' h

/-- On a nonempty set, Weak Reciprocity is One-way Weak Reciprocity of the relation and of its
converse ([dalrymple-et-al-1998]). -/
theorem weakReciprocity_iff (hX : X.Nonempty) : WeakReciprocity R X ↔
    OneWayWeakReciprocity R X ∧ OneWayWeakReciprocity (Function.swap R) X := by
  refine ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy, -, hxy⟩ := h.1 x hx
    exact ⟨⟨⟨x, hx, y, hy, hxy⟩, fun x hx ↦ let ⟨y, hy, hR, hne⟩ := h.1 x hx; ⟨y, hy, hne, hR⟩⟩,
      ⟨⟨x, hx, y, hy, hxy⟩, fun x hx ↦ let ⟨y, hy, hR, hne⟩ := h.2 x hx; ⟨y, hy, hne.symm, hR⟩⟩⟩
  · exact let ⟨y, hy, hne, hR⟩ := h.2 x hx; ⟨y, hy, hR, hne⟩
  · exact let ⟨y, hy, hne, hR⟩ := h'.2 x hx; ⟨y, hy, hR, hne.symm⟩

theorem WeakReciprocity.oneWayWeak (h : WeakReciprocity R X) (hX : X.Nonempty) :
    OneWayWeakReciprocity R X :=
  ((weakReciprocity_iff hX).1 h).1

theorem OneWayWeakReciprocity.weak [Std.Symm R] (h : OneWayWeakReciprocity R X) :
    WeakReciprocity R X :=
  (weakReciprocity_iff h.1.nonempty).2 ⟨h, h.mono fun _ _ ↦ symm_of R⟩

/-- A nonempty set on which each member is related to another has a nonempty subset with Weak
Reciprocity: dropping a member nobody is related to preserves the hypothesis. -/
theorem exists_subset_weakReciprocity [DecidableEq α] (hX : X.Nonempty)
    (h : ∀ a ∈ X, ∃ b ∈ X, R a b ∧ a ≠ b) : ∃ Y ⊆ X, Y.Nonempty ∧ WeakReciprocity R Y := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hin : ∀ b ∈ X, ∃ a ∈ X, R a b ∧ a ≠ b
    · exact ⟨X, subset_rfl, hX, h, hin⟩
    · push Not at hin
      obtain ⟨b, hb, hno⟩ := hin
      obtain ⟨c, hc, -, hbc⟩ := h b hb
      obtain ⟨Y, hY, hne, hW⟩ := ih (X.erase b) (Finset.erase_ssubset hb)
        ⟨c, Finset.mem_erase.2 ⟨hbc.symm, hc⟩⟩ fun a ha ↦ by
          obtain ⟨hab, haX⟩ := Finset.mem_erase.1 ha
          obtain ⟨d, hd, hR, had⟩ := h a haX
          exact ⟨d, Finset.mem_erase.2 ⟨fun e ↦ hab (hno a haX (e ▸ hR)), hd⟩, hR, had⟩
      exact ⟨Y, hY.trans (Finset.erase_subset _ _), hne, hW⟩

theorem IntermediateReciprocity.weak (h : IntermediateReciprocity R X) : WeakReciprocity R X :=
  (weakReciprocity_iff h.1.nonempty).2
    ⟨h.oneWayWeak, IntermediateReciprocity.oneWayWeak ((recip_swap_iff (by decide)).2 h)⟩

/-! ### Partitioned Strong Reciprocity -/

/-- Partitioned Strong Reciprocity ([langendoen-1978]), the reciprocal relation of
[fiengo-lasnik-1973], holds when `X` splits into disjoint cells of two or more members within
each of which Strong Reciprocity holds. -/
def PartitionedStrongReciprocity [DecidableEq α] (R : α → α → Prop) (X : Finset α) : Prop :=
  ∃ P : Finpartition X, ∀ c ∈ P.parts, StrongReciprocity R c

variable [DecidableEq α]

theorem StrongReciprocity.partitionedStrong (h : StrongReciprocity R X) :
    PartitionedStrongReciprocity R X :=
  ⟨.indiscrete h.1.nonempty.ne_empty, fun c hc ↦ by
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hc
    exact hc ▸ h⟩

theorem PartitionedStrongReciprocity.weak (h : PartitionedStrongReciprocity R X) :
    WeakReciprocity R X := by
  obtain ⟨P, hP⟩ := h
  have hW {x} (hx : x ∈ X) : ∃ c ∈ P.parts, x ∈ c ∧ WeakReciprocity R c :=
    let ⟨c, hc, hxc⟩ := P.exists_mem hx
    ⟨c, hc, hxc, (hP c hc).intermediate.weak⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨c, hc, hxc, hWc⟩ := hW hx
  · obtain ⟨y, hy, hR⟩ := hWc.1 x hxc
    exact ⟨y, P.le hc hy, hR⟩
  · obtain ⟨y, hy, hR⟩ := hWc.2 x hxc
    exact ⟨y, P.le hc hy, hR⟩

end Reciprocal
