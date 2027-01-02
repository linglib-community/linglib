module

public import Linglib.Data.Examples.NewmanBranan2026
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Head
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

We define the records on syntactic objects whose words carry features, and prove that the sister of
a probe bears a feature exactly if there is a path from it to a phrase that checked the feature. Of
two objects that merge, the one with a feature that the other checks projects, so the features of
the words determine the head of an object. The phrases that merge with a head are alternately
transparent and opaque, beginning with the complement, which is transparent. This gives the
judgments of the paper's examples. An object has a path for control into an adjunct clause exactly
if it has one for *wh*-movement and one for the binding of the operator of a parasitic gap.

A path restricts the goals of a search and does not say which goal is closest. Whether the
search goes depth first or breadth first, it finds the closest goal among those with a path, by the
order that belongs to the strategy. No definition of closeness has the effect of a path, because
some goal is always closest when there are goals at all.

## Implementation notes

* A phrase checks every unchecked feature of a head that it bears. The paper says so of a
  *wh*-phrase that checks both [•D•] and [•wh•] on *v*.
* A feature is checked once, so a *v* that merges with a subject and with a moved noun phrase has
  two [•D•] features. The paper has each of the two phrases check one and does not say that there
  are two. The unchecked features of a word are therefore a multiset, where a feature bundle has one
  slot for each feature.
* The paper has every Merge check a feature and does not name the one that an adjunct checks. The
  feature of *v* that an adjunct clause checks here is ours.
* Two adjunct clauses that merge with each other check nothing, and the object has no head. It bears
  the features that both bear, so that it can merge with *v*. The paper does not say what this
  Merge checks or what the object bears, and these choices are ours.
* The paper leaves open whether a phrase that has checked nothing projects, and one option it
  mentions is that there are no such phrases. Here the sister of an indivisible object counts as
  projecting whether or not it has checked anything.
* Features carry an index for the phrase that checked them, which the paper adopts tentatively.
* The paper does not fix an order of search. The two strategies are those of Hewett's study, and the
  results that combine them with paths are ours, as is the result that no key has the effect of a
  path.
* A path and a search are both given by the goals that a probe inspects, but by different orders. A
  node without the feature closes off what it dominates, and the search goes on elsewhere, where a
  goal that satisfies a probe ends its search.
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

open Minimalist RoseTree Examples
open PlanarSyntacticObject (toSyntacticObject)
open Hewett2025 (goals)

variable {φ ι : Type*} [DecidableEq φ]

/-! ### Heads and the features they check -/

/-- The features of a word or of an object built from words. -/
@[ext] structure Label (φ ι : Type*) where
  /-- The features still to be checked, each by a phrase that bears it. -/
  unchecked : Multiset φ
  /-- The features that the object bears and can check. -/
  bears : Finset φ
  /-- The index of the phrase, if it has one. -/
  index : Option ι
  deriving DecidableEq

namespace Label

/-- Of two objects, the one that projects has an unchecked feature that the other bears. -/
def Projects (a b : Label φ ι) : Prop :=
  (∃ f ∈ a.unchecked, f ∈ b.bears) ∧ ¬ ∃ f ∈ b.unchecked, f ∈ a.bears

instance : DecidableRel (Projects (φ := φ) (ι := ι)) := fun _ _ ↦
  have (a b : Label φ ι) : Decidable (∃ f ∈ a.unchecked, f ∈ b.bears) :=
    Multiset.decidableExistsMultiset
  inferInstanceAs (Decidable (_ ∧ ¬ _))

instance : Std.Asymm (Projects (φ := φ) (ι := ι)) := ⟨fun _ _ h h' ↦ h.2 h'.1⟩

/-- The label of a Merge is that of the object that projects, without the features the other has
checked. Where neither projects, the features that both bear are left. -/
instance : Mul (Label φ ι) where
  mul a b :=
    if a.Projects b then { a with unchecked := a.unchecked - b.bears.val }
    else if b.Projects a then { b with unchecked := b.unchecked - a.bears.val }
    else ⟨0, a.bears ∩ b.bears, none⟩

theorem mul_def (a b : Label φ ι) : a * b =
    if a.Projects b then { a with unchecked := a.unchecked - b.bears.val }
    else if b.Projects a then { b with unchecked := b.unchecked - a.bears.val }
    else ⟨0, a.bears ∩ b.bears, none⟩ := rfl

instance : CommMagma (Label φ ι) where
  mul_comm a b := by
    by_cases h : a.Projects b
    · simp [mul_def, h, Std.Asymm.asymm _ _ h]
    · simp [mul_def, h, Finset.inter_comm]

end Label

/-- The label of a syntactic object, computed from those of its words. -/
def label : SyntacticObject (Label φ ι) →ₙ* Label φ ι := FreeCommMagma.lift id

/-- The object `x` projects over `y` when `y` checks a feature of its head. -/
def Projects (x y : SyntacticObject (Label φ ι)) : Prop := (label x).Projects (label y)

instance : DecidableRel (Projects (φ := φ) (ι := ι)) := fun _ _ ↦
  inferInstanceAs (Decidable (Label.Projects _ _))

instance : Std.Asymm (Projects (φ := φ) (ι := ι)) := ⟨fun _ _ h h' ↦ h.2 h'.1⟩

/-- An object with a head bears the features of its head and has its index. -/
theorem bears_label_of_mem_headLeaf {x : SyntacticObject (Label φ ι)} {w : Label φ ι}
    (h : w ∈ headLeaf Projects x) : (label x).bears = w.bears ∧ (label x).index = w.index := by
  induction x using FreeCommMagma.inductionOn with
  | of a => obtain rfl := Option.some_inj.1 h; exact ⟨rfl, rfl⟩
  | mul x y hx hy =>
    rw [headLeaf_mul] at h
    rw [map_mul, Label.mul_def]
    change _ ∈ if (label x).Projects (label y) then headLeaf Projects x
      else if (label y).Projects (label x) then headLeaf Projects y else none at h
    split_ifs at h ⊢
    exacts [hx h, hy h, by simp at h]

/-- `y` checks the feature `t.1` on `x` and has the index `t.2`. -/
def Checks (t : φ × ι) (x y : SyntacticObject (Label φ ι)) : Prop :=
  Projects x y ∧ t.1 ∈ (label x).unchecked ∧ t.1 ∈ (label y).bears ∧ (label y).index = some t.2

instance [DecidableEq ι] (t : φ × ι) : DecidableRel (Checks t) := fun _ _ ↦ instDecidableAnd

/-! ### The projection of checked features -/

/-- (30): an object is indivisible if it is a word or has features from only one of its daughters.
By (29) a daughter that projects its category always projects its checked features, and any other
daughter does if its sister is indivisible. -/
def Indivisible : SyntacticObject (Label φ ι) → Prop :=
  FreeCommMagma.elim (fun _ ↦ True)
    (fun x y ix iy ↦ ¬ ((Projects x y ∨ iy) ∧ (Projects y x ∨ ix)))
    fun _ _ _ _ ↦ by rw [and_comm]

@[simp] theorem indivisible_of (w : Label φ ι) : Indivisible (FreeCommMagma.of w) := trivial

theorem indivisible_mul (x y : SyntacticObject (Label φ ι)) : Indivisible (x * y) ↔
    ¬ ((Projects x y ∨ Indivisible y) ∧ (Projects y x ∨ Indivisible x)) :=
  iff_of_eq (FreeCommMagma.elim_mul ..)

/-- (29): an object bears the features checked in its Merge and those that its daughters project. -/
def Bears (t : φ × ι) : SyntacticObject (Label φ ι) → Prop :=
  FreeCommMagma.elim (fun _ ↦ False)
    (fun x y bx by' ↦ (Checks t x y ∨ Checks t y x) ∨
      (Projects x y ∨ Indivisible y) ∧ bx ∨ (Projects y x ∨ Indivisible x) ∧ by')
    fun x y _ _ ↦ by rw [or_comm (a := Checks t x y), or_comm (a := _ ∧ _)]

variable {t : φ × ι}

@[simp] theorem not_bears_of (w : Label φ ι) : ¬ Bears t (FreeCommMagma.of w) := id

theorem bears_mul (x y : SyntacticObject (Label φ ι)) : Bears t (x * y) ↔
    (Checks t x y ∨ Checks t y x) ∨
      (Projects x y ∨ Indivisible y) ∧ Bears t x ∨ (Projects y x ∨ Indivisible x) ∧ Bears t y :=
  iff_of_eq (FreeCommMagma.elim_mul ..)

section Decidable

/-- Indivisibility is decided on a planar form. -/
def decidableIndivisible : (x : PlanarSyntacticObject (Label φ ι)) →
    Decidable (Indivisible x.toSyntacticObject)
  | .of _ => .isTrue trivial
  | .mul x y =>
    have := decidableIndivisible x; have := decidableIndivisible y
    decidable_of_iff' _ (indivisible_mul (toSyntacticObject x) (toSyntacticObject y))

instance : DecidablePred (Indivisible (φ := φ) (ι := ι)) := fun x ↦
  Quotient.recOnSubsingleton x decidableIndivisible

/-- The features an object bears are decided on a planar form. -/
def decidableBears [DecidableEq ι] (t : φ × ι) : (x : PlanarSyntacticObject (Label φ ι)) →
    Decidable (Bears t x.toSyntacticObject)
  | .of _ => .isFalse id
  | .mul x y =>
    have := decidableBears t x; have := decidableBears t y
    decidable_of_iff' _ (bears_mul (toSyntacticObject x) (toSyntacticObject y))

instance [DecidableEq ι] (t : φ × ι) : DecidablePred (Bears t) := fun x ↦
  Quotient.recOnSubsingleton x (decidableBears t)

end Decidable

/-! ### The phrases that merge with a head -/

/-- The object formed by a word that merges with the listed phrases in order. The first is the
complement and the rest are specifiers. -/
def project (w : Label φ ι) (l : List (PlanarSyntacticObject (Label φ ι))) :
    PlanarSyntacticObject (Label φ ι) :=
  l.foldl (· * ·) w

section Project

variable {w w' : Label φ ι} {l l' : List (PlanarSyntacticObject (Label φ ι))}
  {d : PlanarSyntacticObject (Label φ ι)}

omit [DecidableEq φ] in
theorem toSyntacticObject_project_concat :
    (project w (l ++ [d])).toSyntacticObject
      = (project w l).toSyntacticObject * d.toSyntacticObject := by
  simp [project]

/-- Each of the listed phrases checks a feature of the word. -/
def Saturates (w : Label φ ι) (l : List (PlanarSyntacticObject (Label φ ι))) : Prop :=
  ∀ n d, l[n]? = some d →
    Projects (project w (l.take n)).toSyntacticObject d.toSyntacticObject

theorem saturates_concat : Saturates w (l ++ [d]) ↔
    Saturates w l ∧ Projects (project w l).toSyntacticObject d.toSyntacticObject := by
  refine ⟨fun h ↦ ⟨fun n e hn ↦ ?_, by simpa using h l.length d (by simp)⟩, fun h n e hn ↦ ?_⟩
  · have hlt := (List.getElem?_eq_some_iff.1 hn).1
    simpa [List.take_append_of_le_length hlt.le] using
      h n e (by rw [List.getElem?_append_left hlt, hn])
  · obtain hlt | hge := lt_or_ge n l.length
    · rw [List.take_append_of_le_length hlt.le]
      exact h.1 n e (by rwa [List.getElem?_append_left hlt] at hn)
    · obtain rfl : n = l.length := by grind
      obtain rfl : d = e := by simpa using hn
      simpa using h.2

theorem indivisible_project (h : Saturates w l) :
    Indivisible (project w l).toSyntacticObject ↔ Even l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [project]
  | append_singleton l d ih =>
    obtain ⟨hl, hd⟩ := saturates_concat.1 h
    simp [toSyntacticObject_project_concat, indivisible_mul, hd, Std.Asymm.asymm _ _ hd, ih hl,
      Nat.even_add_one]

theorem bears_project (h : Saturates w l) : Bears t (project w l).toSyntacticObject ↔
    ∃ (n : ℕ) (d : PlanarSyntacticObject (Label φ ι)), l[n]? = some d ∧
      (Checks t (project w (l.take n)).toSyntacticObject d.toSyntacticObject ∨
        Even n ∧ Bears t d.toSyntacticObject) := by
  induction l using List.reverseRecOn with
  | nil => simp [project]
  | append_singleton l d ih =>
    obtain ⟨hl, hd⟩ := saturates_concat.1 h
    have hd' := Std.Asymm.asymm _ _ hd
    have hc : ¬ Checks t d.toSyntacticObject (project w l).toSyntacticObject := fun h ↦ hd' h.1
    simp only [toSyntacticObject_project_concat, bears_mul, hd, hd', hc, ih hl,
      indivisible_project hl, or_false, true_or, true_and, false_or]
    constructor
    · rintro (h | ⟨n, e, hn, h⟩ | h)
      · exact ⟨l.length, d, by simp, .inl (by simpa using h)⟩
      · have hlt := (List.getElem?_eq_some_iff.1 hn).1
        exact ⟨n, e, by rw [List.getElem?_append_left hlt, hn],
          by rwa [List.take_append_of_le_length hlt.le]⟩
      · exact ⟨l.length, d, by simp, .inr h⟩
    · rintro ⟨n, e, hn, h⟩
      obtain hlt | hge := lt_or_ge n l.length
      · rw [List.take_append_of_le_length hlt.le] at h
        exact .inr (.inl ⟨n, e, by rwa [List.getElem?_append_left hlt] at hn, h⟩)
      · obtain rfl : n = l.length := by grind
        obtain rfl : d = e := by simpa using hn
        exact h.imp (by simp) .inr

/-- The phrases that merge with a head are alternately transparent and opaque. If only the phrase
merged after `n` others has a feature, the whole bears it exactly if `n` is even: for a complement
and a second specifier, and not for a first specifier. -/
theorem bears_project_iff_even {n : ℕ} (h : Saturates w l) (hn : l[n]? = some d)
    (hd : Bears t d.toSyntacticObject)
    (hc : ∀ m e, l[m]? = some e →
      ¬ Checks t (project w (l.take m)).toSyntacticObject e.toSyntacticObject)
    (hl : ∀ m e, l[m]? = some e → Bears t e.toSyntacticObject → m = n) :
    Bears t (project w l).toSyntacticObject ↔ Even n := by
  rw [bears_project h]
  refine ⟨?_, fun h ↦ ⟨n, d, hn, .inr ⟨h, hd⟩⟩⟩
  rintro ⟨m, e, hm, h | ⟨he, hb⟩⟩
  · exact (hc m e hm h).elim
  · exact hl m e hm hb ▸ he

/-- Each of two maximal projections merged with each other projects if the other has merged with an
even number of phrases, as an adjunct clause has that has a complement and one specifier. -/
theorem bears_project_mul_project (h : Saturates w l) (h' : Saturates w' l')
    (hp : ¬ Projects (project w l).toSyntacticObject (project w' l').toSyntacticObject)
    (hp' : ¬ Projects (project w' l').toSyntacticObject (project w l).toSyntacticObject) :
    Bears t (project w l * project w' l').toSyntacticObject ↔
      Even l'.length ∧ Bears t (project w l).toSyntacticObject ∨
        Even l.length ∧ Bears t (project w' l').toSyntacticObject := by
  rw [PlanarSyntacticObject.toSyntacticObject_mul, bears_mul, indivisible_project h,
    indivisible_project h']
  simp [Checks, hp, hp']

end Project

/-! ### Paths -/

/-- An occurrence of a term in an object. -/
structure Occurrence (φ ι : Type*) where
  /-- The sister of the term, if it is not the whole object. -/
  sister : Option (SyntacticObject (Label φ ι))
  /-- The term. -/
  term : SyntacticObject (Label φ ι)

/-- The feature `t.1` was checked by this occurrence, with the index `t.2`. -/
def Occurrence.Checked (t : φ × ι) (o : Occurrence φ ι) : Prop :=
  ∃ s ∈ o.sister, Checks t s o.term

instance [DecidableEq ι] (t : φ × ι) : DecidablePred (Occurrence.Checked t)
  | ⟨none, _⟩ => .isFalse (by simp [Occurrence.Checked])
  | ⟨some s, x⟩ => decidable_of_iff (Checks t s x) (by simp [Occurrence.Checked])

/-- The tree of the occurrences of terms in an object with the sister `s`. -/
def occurrences (s : Option (SyntacticObject (Label φ ι))) :
    PlanarSyntacticObject (Label φ ι) → RoseTree (Occurrence φ ι)
  | .of w => .node ⟨s, FreeCommMagma.of w⟩ []
  | .mul x y => .node ⟨s, toSyntacticObject (.mul x y)⟩
      [occurrences (some (toSyntacticObject y)) x, occurrences (some (toSyntacticObject x)) y]

omit [DecidableEq φ] in
@[simp] theorem value_occurrences (s : Option (SyntacticObject (Label φ ι)))
    (x : PlanarSyntacticObject (Label φ ι)) :
    (occurrences s x).value = ⟨s, x.toSyntacticObject⟩ := by
  cases x <;> rfl

omit [DecidableEq φ] in
/-- The occurrence at an address is that of the term there. -/
theorem getElem?_occurrences (s : Option (SyntacticObject (Label φ ι)))
    (x : PlanarSyntacticObject (Label φ ι)) (p : GornAddress) :
    (occurrences s x)[p]?.map (·.value.term)
      = (x.subAt? p).map PlanarSyntacticObject.toSyntacticObject := by
  obtain ⟨p⟩ := p
  induction x generalizing s p with
  | of a => rcases p with _ | ⟨_ | _ | n, p⟩ <;> rfl
  | mul x y hx hy =>
    rcases p with _ | ⟨_ | _ | n, p⟩
    · rfl
    · exact (hx _ p).trans rfl
    · exact (hy _ p).trans rfl
    · rfl

variable [DecidableEq ι]

/-- The probe that interacts with the phrases that checked `t` and is halted by the objects that do
not bear `t`. -/
def pathProbe (t : φ × ι) (T : RoseTree (Occurrence φ ι)) : Probe GornAddress :=
  ⟨(· ∈ goals (·.Checked t) T), (· ∉ goals (Bears t ·.term) T)⟩

/-- (21): the phrases that checked `t` and to which there is a path from the root. They are the
goals that a probe halted by the objects without `t` inspects and interacts with, when one node is
closer than another if it dominates it. -/
def accessible (t : φ × ι) (T : RoseTree (Occurrence φ ι)) : Set GornAddress :=
  {p ∈ (pathProbe t T).inspected id T.validPaths | (pathProbe t T).int p}

/-- There is a path to a phrase if each object above it bears the feature. -/
theorem mem_accessible_iff {T : RoseTree (Occurrence φ ι)} {p : GornAddress} :
    p ∈ accessible t T ↔
      p ∈ goals (·.Checked t) T ∧ ∀ q < p, q ∈ goals (Bears t ·.term) T := by
  change _ ∈ _ ∧ _ ↔ _
  rw [Probe.mem_inspected_iff, and_comm]
  refine and_congr_right fun hp ↦ ?_
  have hv := positionsWhere_subset_validPaths _ _ hp
  exact ⟨fun h q hq ↦ by_contra fun hb ↦ h.2 q (validPaths_prefix_closed hv hq.le) hb hq,
    fun h ↦ ⟨hv, fun q _ hb hq ↦ hb (h q hq)⟩⟩

omit [DecidableEq φ] [DecidableEq ι] in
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

variable {s : Option (SyntacticObject (Label φ ι))} {x : PlanarSyntacticObject (Label φ ι)}

theorem one_mem_accessible : 1 ∈ accessible t (occurrences s x) ↔
    ∃ y ∈ s, Checks t y x.toSyntacticObject := by
  simp [mem_accessible_iff, mem_positionsWhere, Occurrence.Checked]

theorem of_mul_mem_accessible {i : ℕ} {p : GornAddress} :
    .of i * p ∈ accessible t (occurrences s x) ↔ Bears t x.toSyntacticObject ∧
      ∃ T, (occurrences s x).children[i]? = some T ∧ p ∈ accessible t T := by
  rw [mem_accessible_iff, forall_lt_of_mul]
  cases h : (occurrences s x).children[i]? <;> simp [mem_positionsWhere, h, mem_accessible_iff]
  tauto

private theorem exists_ne_one_of_bears (hx : Bears t x.toSyntacticObject) :
    ∃ p ∈ accessible t (occurrences s x), p ≠ 1 := by
  have step {s x} {i : ℕ} {T : RoseTree (Occurrence φ ι)}
      (hx : Bears t (toSyntacticObject x))
      (hT : (occurrences s x).children[i]? = some T) (h : (accessible t T).Nonempty) :
      ∃ p ∈ accessible t (occurrences s x), p ≠ 1 :=
    h.elim fun p hp ↦ ⟨.of i * p, of_mul_mem_accessible.2 ⟨hx, T, hT, hp⟩,
      GornAddress.of_mul_ne_one i p⟩
  induction x generalizing s with
  | of w => exact hx.elim
  | mul x y ihx ihy =>
    obtain (h | h) | ⟨-, h⟩ | ⟨-, h⟩ :=
      (bears_mul (toSyntacticObject x)
        (toSyntacticObject y)).1 hx
    · exact step (i := 1) hx rfl ⟨1, one_mem_accessible.2 ⟨_, rfl, h⟩⟩
    · exact step (i := 0) hx rfl ⟨1, one_mem_accessible.2 ⟨_, rfl, h⟩⟩
    · exact step (i := 0) hx rfl ((ihx h).imp fun _ ↦ And.left)
    · exact step (i := 1) hx rfl ((ihy h).imp fun _ ↦ And.left)

/-- (25): the sister of a probe bears a feature exactly if there is a path from it to a phrase that
checked the feature. -/
theorem accessible_nonempty_iff :
    (accessible t (occurrences none x)).Nonempty ↔ Bears t x.toSyntacticObject := by
  refine ⟨?_, fun h ↦ (exists_ne_one_of_bears h).imp fun _ ↦ And.left⟩
  rintro ⟨p, hp⟩
  obtain rfl | ⟨i, p, rfl⟩ := p.eq_one_or_exists_of_mul
  · simp [one_mem_accessible] at hp
  · exact (of_mul_mem_accessible.1 hp).1

instance (t : φ × ι) (T : RoseTree (Occurrence φ ι)) :
    DecidablePred (· ∈ accessible t T) :=
  fun p ↦ decidable_of_iff (p ∈ goals (·.Checked t) T ∧
      ∀ q ∈ p.inits, q ≠ p → q ∈ goals (Bears t ·.term) T) <|
    (and_congr_right fun _ ↦ ⟨fun h q hq ↦ h q (GornAddress.mem_inits.2 hq.le) hq.ne,
      fun h q hq hne ↦ h q ((GornAddress.mem_inits.1 hq).lt_of_ne hne)⟩).trans
        mem_accessible_iff.symm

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
theorem exists_minimalFor_notMem_accessible {β : Type*} [Preorder β]
    (hx : ¬ Bears t x.toSyntacticObject)
    (h : (goals (·.Checked t) (occurrences none x)).Nonempty) (k : GornAddress → β) :
    ∃ p, MinimalFor (· ∈ goals (·.Checked t) (occurrences none x)) k p ∧
      p ∉ accessible t (occurrences none x) :=
  (exists_minimalFor_goals k h).imp fun p hp ↦
    ⟨hp, fun ha ↦ hx (accessible_nonempty_iff.1 ⟨p, ha⟩)⟩

section Search

variable {T : RoseTree (Occurrence φ ι)} {a : GornAddress}

/-- A depth-first search that examines the daughters of an object only if it bears the feature finds
the first of the accessible phrases in the lexicographic order of addresses. -/
theorem search_depthFirst_prune :
    Hewett2025.search .depthFirst (·.Checked t) (prune (Bears t ·.term) T) = some a ↔
      MinimalFor (· ∈ accessible t T) GornAddress.toList a := by
  simp_rw [Hewett2025.search_depthFirst, goals_prune, mem_accessible_iff]; rfl

/-- A breadth-first search that examines the daughters of an object only if it bears the feature
finds the leftmost of the least embedded accessible phrases. -/
theorem search_breadthFirst_prune :
    Hewett2025.search .breadthFirst (·.Checked t) (prune (Bears t ·.term) T) = some a ↔
      MinimalFor (· ∈ accessible t T) Hewett2025.level a := by
  simp_rw [Hewett2025.search_breadthFirst, goals_prune, mem_accessible_iff]; rfl

end Search

/-! ### Clauses -/

/-- The features that drive Merge. -/
inductive Feature
  /-- [•D•], checked by a noun phrase -/
  | d
  /-- [•wh•], checked by a *wh*-phrase or the operator of a parasitic gap -/
  | wh
  /-- checked by a verb phrase -/
  | verb
  /-- checked by a *v*P -/
  | v
  /-- checked by an adjunct clause -/
  | adjunct
  /-- checked by a complement with no part in the dependencies, such as that of D -/
  | other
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

/-- The objects of the examples. -/
abbrev Phrase := PlanarSyntacticObject (Label Feature Item)

/-- A complement with no part in the dependencies. -/
abbrev other : Phrase := FreeMagma.of ⟨0, {.other}, none⟩

/-- The features a noun phrase bears. -/
def Item.bears : Item → Finset Feature
  | operator _ => {.d, .wh}
  | _ => {.d}

/-- A noun phrase. The occurrences of a phrase that has moved are the same object. -/
def nounPhrase (i : Item) : Phrase := project ⟨{.other}, i.bears, some i⟩ [other]

/-- A verb phrase with a noun phrase or without. -/
def verbPhrase : Option Item → Phrase
  | none => project ⟨{.other}, {.verb}, none⟩ [other]
  | some i => project ⟨{.d}, {.verb}, none⟩ [nounPhrase i]

/-- A *v*P whose specifiers, in the order of Merge, check the features `fs` on *v*. -/
def vP (fs : Multiset Feature) (o : Option Item) (specifiers : List Phrase) : Phrase :=
  project ⟨.verb ::ₘ fs, {.v}, none⟩ (verbPhrase o :: specifiers)

/-- (36): an adjunct clause with a silent subject. With an operator, the verb phrase has a gap, and
the operator moves through the *v*P to the edge of the clause. -/
def adjunctClause : Option ℕ → Phrase
  | none => project ⟨{.v}, {.adjunct}, none⟩ [vP {.d} (some .adjunctObject) [nounPhrase .pro]]
  | some n =>
    project ⟨{.v, .wh}, {.adjunct}, none⟩
      [vP {.d, .d, .wh} (some (.operator n)) [nounPhrase .pro, nounPhrase (.operator n)],
        nounPhrase (.operator n)]

/-- The inflectional head T. -/
abbrev inflection : Label Feature Item := ⟨{.v, .d}, ∅, none⟩

/-- The projection of T below its specifier, which is the sister of a raised subject. -/
def tBar (v : Phrase) : Phrase := project inflection [v]

/-- A TP with a noun phrase raised to its specifier, which is the sister of C. -/
def tP (raised : Item) (v : Phrase) : Phrase := project inflection [v, nounPhrase raised]

/-! ### Dependencies into an adjunct clause -/

/-- The orders in which the subject and an adjunct clause merge with *v*. -/
inductive Order
  /-- The adjunct clause is the second specifier. -/
  | subjectFirst
  /-- The adjunct clause is the first specifier. -/
  | adjunctFirst
  deriving DecidableEq, Fintype

/-- The *v*P with a subject and an adjunct clause. -/
def Order.vP (o : Option Item) (a : Option ℕ) : Order → Phrase
  | .subjectFirst => NewmanBranan2026.vP {.d, .adjunct} o [nounPhrase .subject, adjunctClause a]
  | .adjunctFirst => NewmanBranan2026.vP {.d, .adjunct} o [adjunctClause a, nounPhrase .subject]

/-- The internal noun phrase of the matrix verb phrase. -/
def internal : NounPhrase → Option Item
  | .absent => none
  | .present => some .object

/-- There is a path for control, from the raised subject to the silent subject. -/
def Controls (v : Phrase) : Prop := Bears (.d, .pro) (tBar v).toSyntacticObject

/-- There is a path for a dependency of the operator in an adjunct clause. A *wh*-phrase is found
from C. The operator of a parasitic gap is found from the *wh*-phrase that merges with the *v*P
next. -/
def Licenses (v : Phrase) (n : ℕ) : Dependency → Prop
  | .none => True
  | .wh => Bears (.wh, .operator n) (tP .subject v).toSyntacticObject
  | .parasiticGap => Bears (.wh, .operator n) v.toSyntacticObject

instance (v : Phrase) : Decidable (Controls v) := by unfold Controls; infer_instance

instance (v : Phrase) (n : ℕ) (x : Dependency) : Decidable (Licenses v n x) := by
  cases x <;> unfold Licenses <;> infer_instance

/-- There is a path for control exactly if the adjunct clause is the second specifier. -/
theorem controls_iff (x : NounPhrase) (a : Option ℕ) (o : Order) :
    Controls (o.vP (internal x) a) ↔ o = .subjectFirst := by
  cases a <;> cases x <;> cases o <;>
    simp [Controls, tBar, Order.vP, vP, adjunctClause, verbPhrase, nounPhrase, project,
      bears_mul, indivisible_mul, Checks, Projects, Label.Projects, label, Label.mul_def,
      Item.bears, internal]

/-- Transparency is general. An adjunct clause that is open to *wh*-movement or to the binding of an
operator is open to control, and the reverse. -/
theorem licenses_iff_controls (x : NounPhrase) (n : ℕ) (o : Order) {y : Dependency}
    (hy : y ≠ .none) :
    Licenses (o.vP (internal x) (some n)) n y ↔ Controls (o.vP (internal x) (some n)) := by
  rw [controls_iff]
  cases y <;> cases x <;> cases o <;> first
    | exact absurd rfl hy
    | simp [Licenses, tP, Order.vP, vP, adjunctClause, verbPhrase, nounPhrase, project,
      bears_mul, indivisible_mul, Checks, Projects, Label.Projects, label, Label.mul_def,
      Item.bears, internal]

/-- With the adjunct clause as the first specifier, some *wh*-phrase in it is closest by any key,
and no *wh*-phrase is accessible from C. -/
theorem exists_minimalFor_adjunctFirst {β : Type*} [Preorder β] (k : GornAddress → β) :
    let T := occurrences none (tP .subject (Order.adjunctFirst.vP none (some 0)))
    (∃ p, MinimalFor (· ∈ goals (·.Checked (.wh, .operator 0)) T) k p) ∧
      accessible (.wh, .operator 0) T = ∅ := by
  refine ⟨exists_minimalFor_goals k ⟨⟨[0, 1, 0, 1, 1]⟩, ?_⟩, ?_⟩
  · decide +kernel
  · rw [← Set.not_nonempty_iff_eq_empty, accessible_nonempty_iff]
    decide +kernel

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
  cases x <;> cases hc <;> cases hy <;> cases hm <;> decide +kernel

/-! ### Features without indices -/

/-- An object whose phrases all have the same index. -/
def eraseIndex : Phrase →ₙ* PlanarSyntacticObject (Label Feature Unit) :=
  FreeMagma.map fun w ↦ ⟨w.unchecked, w.bears, w.index.map fun _ ↦ ()⟩

/-- If features did not record which phrase checked them, the silent subject of an adjunct clause in
the first specifier would be accessible exactly if the verb phrase has a noun phrase, so that a
transitive clause would have obligatory control whatever its structure. -/
theorem pro_mem_accessible_eraseIndex_iff (x : NounPhrase) :
    (∃ p ∈ goals (·.Checked (Feature.d, Item.pro))
        (occurrences none (tBar (Order.adjunctFirst.vP (internal x) none))),
      p ∈ accessible (Feature.d, ())
        (occurrences none (eraseIndex (tBar (Order.adjunctFirst.vP (internal x) none))))) ↔
      x = .present := by
  have key {T : RoseTree (Occurrence Feature Item)} {R : GornAddress → Prop} :
      (∃ p ∈ goals (·.Checked (Feature.d, Item.pro)) T, R p) ↔
        ∃ p ∈ T.vertices, p ∈ goals (·.Checked (Feature.d, Item.pro)) T ∧ R p :=
    exists_congr fun p ↦ ⟨fun h ↦ ⟨mem_vertices.2 (positionsWhere_subset_validPaths _ _ h.1), h⟩,
      And.right⟩
  rw [key]
  cases x <;> decide +kernel

/-! ### Movement out of a subject -/

/-- A subject out of which a *wh*-phrase moves through the specifier of the noun phrase. -/
def subjectWithGap : Phrase :=
  project ⟨{.other, .wh}, {.d}, some .subject⟩
    [project ⟨{.other}, {.other}, none⟩ [other], nounPhrase (.operator 0)]

/-- The sisters of C in a clause with the object in a given position. A scrambled object passes
through a specifier of *v*P, which merges before the subject or after it. -/
def sistersOfC : ObjectPosition → List Phrase
  | .inSitu => [tBar (vP {.d} (some .object) [subjectWithGap])]
  | .scrambled =>
    [tP .object (vP {.d, .d} (some .object) [nounPhrase .object, subjectWithGap]),
      tP .object (vP {.d, .d} (some .object) [subjectWithGap, nounPhrase .object])]

/-- Movement out of a subject is excluded exactly if C has no path into the subject. -/
theorem ungrammatical_iff_not_exists_bears (x : Example) {o : ObjectPosition}
    (ho : x.object = some o) :
    x.datum.judgment = .ungrammatical ↔
      ¬ ∃ y ∈ sistersOfC o, Bears (.wh, .operator 0) y.toSyntacticObject := by
  cases x <;> cases ho <;> decide +kernel

/-! ### Several adjunct clauses -/

/-- Neither of two adjunct clauses checks a feature of the other, so their Merge has no head. -/
theorem headLeaf_adjunctClause_mul (a b : Option ℕ) :
    headLeaf Projects (adjunctClause a * adjunctClause b).toSyntacticObject = none := by
  cases a <;> cases b <;>
    simp [headLeaf_mul, vP, adjunctClause, verbPhrase, nounPhrase, project, Projects,
      Label.Projects, label, Label.mul_def, Item.bears]

/-- The ways to group adjunct clauses into specifiers. (42): two adjacent clauses may merge with
each other first if both have a parasitic gap or neither has. -/
def groupings : List (Option ℕ) → List (List Phrase)
  | [] => [[]]
  | [a] => [[adjunctClause a]]
  | a :: b :: l =>
    (groupings (b :: l)).map (adjunctClause a :: ·) ++
      if a.isSome = b.isSome then
        (groupings l).map (adjunctClause a * adjunctClause b :: ·) else []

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
        Bears (.wh, .operator n) (vP (.d ::ₘ .replicate g.length .adjunct) (some .object)
          (nounPhrase .subject :: g)).toSyntacticObject := by
  cases x <;> cases ha <;> decide +kernel

end NewmanBranan2026
