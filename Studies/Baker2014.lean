module

public import Linglib.Data.Examples.Baker2014
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Languages
public import Linglib.Morphology.Word.Leipzig
public import Linglib.Syntax.Case.Alignment

/-!
# Baker (2014): On Dependent Ergative Case (in Shipibo) and Its Derivation by Phase

Baker defends the rule of dependent case for the ergative of Shipibo, by which the higher of two
noun phrases in a domain is ergative. The rule looks wrong for clauses with two noun phrases inside
VP. The goal of a ditransitive stands above the theme and is not ergative, and neither is the
subject of the reciprocal of a ditransitive or of a verb such as 'want'. In an accusative language
the corresponding noun phrases do become accusative. Baker derives the difference from phases. VP
is spelled out before TP, and at the spell-out of TP only pairs of noun phrases that were not
already in the same relation at the spell-out of VP are considered.

In a clause with one noun phrase above VP, its subject, the new pairs are those of the subject and
the noun phrases it did not stand above inside VP. So the subject is ergative exactly when the
highest noun phrase of VP is another one. That holds of an agent, which is merged above VP, and
of the theme of an applied unaccusative, which moves past the applied argument, and it fails
of a goal or an experiencer that was the highest in VP already.

Languages differ in the dependent cases they assign at each spell-out and in whether the noun
phrases inside VP remain visible at the spell-out of TP. Where they do not, an object has to leave
VP to be accusative, as in Sakha, or to make the subject ergative, as in Eastern Ostyak.

## Main definitions

* `Clause`: the noun phrases of VP and those above it, each from the highest down.
* `Clause.New`: one noun phrase stands above another in TP and did not in VP.
* `Grammar`: the dependent cases of the two spell-out domains, and the visibility of VP.
* `Grammar.assign`: the case of the noun phrases of a clause.
* `Grammar.marking`: the case of each argument role.

## Main results

* `Clause.exists_new_subject_iff`: the subject newly stands above something exactly when the
  highest noun phrase of VP is another one.
* `Grammar.assign_of_soft`, `Grammar.assign_subject`: what a language with visible VPs and no case
  of VP assigns, and what it assigns the subject.
* `Clause.exists_new_right_iff`, `Clause.exists_new_left_iff`: with an agent, what takes the low
  case is what *any* noun phrase stands above, and what takes the high case is what stands above
  *all* the others.
* `Grammar.assign_eq_of_length_le_one`: with at most one noun phrase in VP, phases make no
  difference.
* `case_example`: the case of every noun phrase of the examples.
* `oneDomainCase_eq_iff`, `not_factorsThrough_role`: what one domain gets wrong for Shipibo, and why
  its ergative is not the case of a thematic role.
* `sakha_marking_ne`: no rules applying in one domain mark the roles as Sakha does.

## Implementation notes

* The examples were read in the author's final manuscript and have the manuscript's numbers.
* A noun phrase that has moved is listed in VP and above it, and counts as one noun phrase, as Baker
  assumes of the links of a chain.
* The Sakha ditransitive (23) is left out. It is bracketed with both objects inside VP, and the
  accusative of its theme follows only if the theme has moved out (`sakha_theme`). The dative of its
  goal follows either way (`sakha_goal`).
* The oblique of Chamorro, assigned at the spell-out of VP, and the restructuring that makes
  ergative case optional with the desiderative are not formalized.

## References

* [baker-2014]
* [baker-vinokurova-2010]
* [marantz-1991]
* [woolford-1997]
-/

@[expose] public section

namespace Baker2014

open Case DependentCase FeatureSlot

/-! ### Clauses and their spell-out domains -/

/-- A clause as the case rules see it, by the noun phrases of its two spell-out domains. -/
structure Clause (ι : Type*) where
  /-- The noun phrases in the complement of *v* when it is spelled out, highest first. -/
  vp : List ι
  /-- The noun phrases above VP when the complement of C is spelled out, highest first. One that is
  also in `vp` has moved there. -/
  outer : List ι

variable {ι : Type*} [DecidableEq ι]

namespace Clause

variable (c : Clause ι) {a x y : ι}

/-- The noun phrases of TP when it is spelled out, highest first: those above VP, then those still
inside it. -/
def tp : List ι := c.outer ++ c.vp.filter (· ∉ c.outer)

/-- `x` stands above `y` when TP is spelled out, and did not when VP was: the pair is new, and the
rules of TP consider it. -/
def New (x y : ι) : Prop := [x, y].Sublist c.tp ∧ ¬ [x, y].Sublist c.vp

instance : DecidableRel c.New := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

variable {c}

theorem New.left_mem (h : c.New x y) : x ∈ c.tp := h.1.subset (by simp)

theorem New.right_mem (h : c.New x y) : y ∈ c.tp := h.1.subset (by simp)

/-- In a clause with a single noun phrase above VP, the new pairs are those of the subject with the
noun phrases of VP it did not stand above there. -/
theorem new_iff (h : c.outer = [a]) :
    c.New x y ↔ x = a ∧ y ∈ c.vp ∧ y ≠ a ∧ ¬ [a, y].Sublist c.vp := by
  have hf : (c.vp.filter (· ∉ [a])).Sublist c.vp := List.filter_sublist
  rw [New, tp, h, List.singleton_append, List.sublist_cons_iff]
  constructor
  · rintro ⟨h₁ | ⟨r, hr, h₁⟩, h₂⟩
    · exact absurd (h₁.trans hf) h₂
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      have hy := List.singleton_sublist.1 h₁
      simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq] at hy
      exact ⟨rfl, hy.1, hy.2, h₂⟩
  · rintro ⟨rfl, hy, hya, h₂⟩
    exact ⟨.inr ⟨[y], rfl, List.singleton_sublist.2 (by simp [hy, hya])⟩, h₂⟩

/-- No noun phrase of such a clause newly stands above one noun phrase and below another, so it does
not matter which of the two dependent rules comes first. -/
theorem not_new_and_new (h : c.outer = [a]) (z : ι) : ¬ (c.New y x ∧ c.New x z) := by
  rw [new_iff h, new_iff h]
  rintro ⟨⟨_, _, hx, _⟩, rfl, _⟩
  exact hx rfl

/-- The subject newly stands above some noun phrase exactly when the highest noun phrase of VP is
another one. A subject merged above VP does whenever VP has a noun phrase, and a subject that comes
from VP does when it has moved past another. -/
theorem exists_new_subject_iff (h : c.outer = [a]) (hn : c.vp.Nodup) :
    (∃ y, c.New a y) ↔ ∃ b ∈ c.vp.head?, b ≠ a := by
  simp only [new_iff h, true_and]
  rcases hv : c.vp with _ | ⟨b, l⟩
  · simp
  · rw [hv, List.nodup_cons] at hn
    simp only [List.head?_cons, Option.mem_some_iff, exists_eq_left']
    constructor
    · rintro ⟨y, hy, hya, hs⟩ rfl
      refine hs (.cons_cons _ (List.singleton_sublist.2 ?_))
      exact (List.mem_cons.1 hy).resolve_left hya
    · refine fun hb ↦ ⟨b, by simp, hb, fun hs ↦ ?_⟩
      rcases List.sublist_cons_iff.1 hs with hs | ⟨r, hr, -⟩
      · exact hn.1 (hs.subset (by simp))
      · exact hb (List.cons.inj hr).1.symm

/-! Of a clause with an agent Baker observes that a noun phrase is accusative if *any* other stands
above it, and ergative if it stands above *all* the others. As rules he finds these to have no
explanatory value. The new pairs derive them. -/

theorem exists_new_right_iff (h : c.outer = [a]) (ha : a ∉ c.vp) :
    (∃ y, c.New y x) ↔ ∃ y, [y, x].Sublist c.tp := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.1⟩, fun ⟨y, hy⟩ ↦ ⟨a, (new_iff h).2 ?_⟩⟩
  have hx : x ∈ c.vp := by
    rw [tp, h, List.singleton_append, List.sublist_cons_iff] at hy
    rcases hy with hy | ⟨r, hr, hy⟩
    · exact List.mem_of_mem_filter (hy.subset (by simp : x ∈ [y, x]))
    · obtain ⟨-, rfl⟩ := List.cons.inj hr
      exact List.mem_of_mem_filter (List.singleton_sublist.1 hy)
  exact ⟨rfl, hx, fun e ↦ ha (e ▸ hx), fun hs ↦ ha (hs.subset (by simp))⟩

theorem exists_new_left_iff (h : c.outer = [a]) (ha : a ∉ c.vp) (hv : c.vp ≠ []) :
    (∃ y, c.New x y) ↔ x ∈ c.tp ∧ ∀ y ∈ c.tp, y ≠ x → [x, y].Sublist c.tp := by
  have ht : c.tp = a :: c.vp := by
    rw [tp, h, List.singleton_append, List.filter_eq_self.2]
    exact fun y hy ↦ by simpa using fun e : y = a ↦ ha (e ▸ hy)
  constructor
  · rintro ⟨y, hy⟩
    obtain rfl := ((new_iff h).1 hy).1
    refine ⟨hy.left_mem, fun z hz hzx ↦ ?_⟩
    rw [ht] at hz ⊢
    exact .cons_cons _ (List.singleton_sublist.2 ((List.mem_cons.1 hz).resolve_left hzx))
  · rintro ⟨hx, hall⟩
    by_cases hxa : x = a
    · subst hxa
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hv
      exact ⟨y, (new_iff h).2 ⟨rfl, hy, fun e ↦ ha (e ▸ hy), fun hs ↦ ha (hs.subset (by simp))⟩⟩
    · have hs := hall a (by simp [ht]) (Ne.symm hxa)
      rw [ht, List.sublist_cons_iff] at hs
      rcases hs with hs | ⟨r, hr, -⟩
      · exact absurd (hs.subset (by simp)) ha
      · exact absurd (List.cons.inj hr).1 hxa

/-- With at most one noun phrase in VP every pair of TP is new. -/
theorem new_iff_of_length_le_one (hl : c.vp.length ≤ 1) : c.New x y ↔ [x, y].Sublist c.tp :=
  and_iff_left fun hs ↦ by simpa using hs.length_le.trans hl

end Clause

/-! ### Case by phase -/

/-- What a language fixes about dependent case: the cases of each spell-out domain, and whether the
noun phrases inside VP are still visible when TP is spelled out. -/
structure Grammar where
  /-- The dependent cases of VP. -/
  vp : Rules Case := {}
  /-- The dependent cases of TP, and the elsewhere case. -/
  tp : Rules Case
  /-- The phase of *v* is soft: the noun phrases inside VP are visible in TP. -/
  soft : Bool := true

namespace Grammar

variable (g : Grammar) (c : Clause ι)

/-- The noun phrases visible when TP is spelled out: all of them if the phase of *v* is soft, and
those outside VP if it is hard. -/
def visible : Finset ι := if g.soft then c.tp.toFinset else c.outer.toFinset

/-- The case of the noun phrases of a clause: the dependent cases of VP by the pairs of VP, those of
TP by the new pairs of what is visible, and the elsewhere case. -/
def assign : ι → FeatureSlot (Case × Mechanism) :=
  g.tp.elsewhere.pass c.New c.tp.toFinset <|
    g.tp.dependent.pass c.New (g.visible c) <|
      g.vp.dependent.pass (fun x y ↦ [x, y].Sublist c.vp) c.vp.toFinset fun _ ↦ .unvalued

variable {g c} {x : ι}

/-- Where VPs are visible and have no dependent case of their own, the rules of TP apply to all the
noun phrases of the clause at once, by the new pairs. -/
theorem assign_eq_pass (hs : g.soft) (hh : g.vp.high = none) (hl : g.vp.low = none) :
    g.assign c = g.tp.toCaseRule.pass c.New c.tp.toFinset fun _ ↦ .unvalued := by
  rw [assign, CaseRule.pass_of_forall_eq_none (D := c.vp.toFinset)
    fun _ _ ↦ by simp [Rules.dependent, hh, hl], visible, ite_eq_left hs,
    Rules.elsewhere_pass_dependent_pass]

/-- Where VPs are visible and have no dependent case of their own, a noun phrase takes the high case
if it newly stands above another, otherwise the low case if another newly stands above it, and
otherwise the elsewhere case. -/
theorem assign_of_soft (hs : g.soft) (hh : g.vp.high = none) (hl : g.vp.low = none)
    (hx : x ∈ c.tp) : g.assign c x =
      .offer ((((if ∃ y ∈ c.tp, c.New x y then g.tp.high else none).or
        (if ∃ y ∈ c.tp, c.New y x then g.tp.low else none)).map (·, .dependent)).or
          (g.tp.unmarked.map (·, .unmarked))) := by
  rw [assign_eq_pass hs hh hl, Rules.toCaseRule_pass_of_mem _ (List.mem_toFinset.2 hx) rfl]
  simp

/-- The subject takes the high case exactly when the highest noun phrase of VP is another one. -/
theorem assign_subject {a : ι} (hs : g.soft) (hh : g.vp.high = none) (hl : g.vp.low = none)
    (ho : c.outer = [a]) (hn : c.vp.Nodup) : g.assign c a =
      .offer (((if ∃ b ∈ c.vp.head?, b ≠ a then g.tp.high else none).map (·, .dependent)).or
        (g.tp.unmarked.map (·, .unmarked))) := by
  have h₀ : ¬ ∃ y ∈ c.tp, c.New y a := fun ⟨y, _, hy⟩ ↦ ((Clause.new_iff ho).1 hy).2.2.1 rfl
  have h₁ : (∃ y ∈ c.tp, c.New a y) ↔ ∃ b ∈ c.vp.head?, b ≠ a :=
    (exists_congr fun y ↦ and_iff_right_of_imp Clause.New.right_mem).trans
      (Clause.exists_new_subject_iff ho hn)
  rw [assign_of_soft hs hh hl (by simp [Clause.tp, ho]), ite_eq_right h₀, Option.or_none]
  simp only [h₁]

/-- With at most one noun phrase in VP the phases make no difference: the case of the clause is what
the rules give its noun phrases in one domain, as in [marantz-1991]. -/
theorem assign_eq_of_length_le_one (hs : g.soft) (hh : g.vp.high = none) (hl : g.vp.low = none)
    (hv : c.vp.length ≤ 1) (hn : c.tp.Nodup) : g.assign c = g.tp.assign (fun _ ↦ none) c.tp := by
  rw [assign_eq_pass hs hh hl, Rules.assign]
  refine CaseRule.pass_congr fun x _ y hy ↦ ?_
  rw [Clause.new_iff_of_length_le_one hv, hn.pair_sublist_iff]
  exact and_iff_right (List.mem_toFinset.1 hy)

end Grammar

/-! ### The languages -/

/-- Shipibo: ergative at the spell-out of TP. -/
def shipibo : Grammar where
  tp := .ofAlignment .ergative

/-- Diyari: ergative and accusative at the spell-out of TP. -/
def diyari : Grammar where
  tp := .ofAlignment .tripartite

/-- Korean: accusative at the spell-out of TP. -/
def korean : Grammar where
  tp := .ofAlignment .accusative

/-- Sakha: dative at the spell-out of VP and accusative at that of TP, with a hard phase, after
[baker-vinokurova-2010]. -/
def sakha : Grammar where
  vp := { high := some .dat }
  tp := .ofAlignment .accusative
  soft := false

/-- Eastern Ostyak: ergative at the spell-out of TP, with a hard phase and an elsewhere case called
nominative. -/
def easternOstyak : Grammar where
  tp := { Rules.ofAlignment .ergative with unmarked := some .nom }
  soft := false

/-! ### The constructions -/

/-- The clause of each construction. The agent is merged above VP. Where there is none the subject
comes from VP, the goal in a reciprocal and in the Korean passive, the experiencer in a dyadic
unaccusative, and the theme in an applied unaccusative, whose applied argument cannot become the
subject. -/
def clause : Examples.Construction → Clause Examples.SpanLabel
  | .unergative => ⟨[], [.agent]⟩
  | .unaccusative => ⟨[.theme], [.theme]⟩
  | .transitive => ⟨[.theme], [.agent]⟩
  | .shiftedTransitive => ⟨[.theme], [.agent, .theme]⟩
  | .unergativeApplicative => ⟨[.goal], [.agent]⟩
  | .unaccusativeApplicative => ⟨[.goal, .theme], [.theme]⟩
  | .ditransitive | .transitiveApplicative | .transitiveCausative => ⟨[.goal, .theme], [.agent]⟩
  | .ditransitiveReciprocal => ⟨[.goal, .theme], [.goal]⟩
  | .dyadicUnaccusative => ⟨[.experiencer, .theme], [.experiencer]⟩
  | .dyadicUnaccusativeApplicative => ⟨[.goal, .experiencer, .theme], [.experiencer]⟩
  | .lightVerbActive => ⟨[.goal, .theme, .noun], [.agent]⟩
  | .lightVerbPassive => ⟨[.goal, .theme, .noun], [.goal]⟩

/-- The case a grammar gives a noun phrase of a construction. -/
def case (g : Grammar) (k : Examples.Construction) (x : Examples.SpanLabel) : Option Case :=
  (g.assign (clause k) x).value?.map (·.1)

/-! ### Against one domain -/

/-- The case the rules of TP give a noun phrase when they apply once to the whole clause, as the
rule is first stated in (5). -/
def oneDomainCase (g : Grammar) (k : Examples.Construction) (x : Examples.SpanLabel) :
    Option Case :=
  (g.tp.assign (fun _ ↦ none) (clause k).tp x).value?.map (·.1)

/-- For Shipibo one domain and two agree on the constructions with at most one noun phrase in VP and
on the applied unaccusative, whose theme has moved past the only other one. Elsewhere one domain
makes too many noun phrases ergative: the goal of a ditransitive beside the agent, and the subject
of a reciprocal or of a dyadic unaccusative. -/
theorem oneDomainCase_eq_iff (k : Examples.Construction) :
    (∀ x ∈ (clause k).tp, oneDomainCase shipibo k x = case shipibo k x) ↔
      k ∈ [.unergative, .unaccusative, .transitive, .shiftedTransitive, .unergativeApplicative,
        .unaccusativeApplicative] := by
  revert k; decide +kernel

/-- In Korean one domain already gives the active its accusatives, and goes wrong in the passive,
where it leaves two of them. -/
theorem korean_passive :
    (∀ x ∈ (clause .lightVerbActive).tp,
      oneDomainCase korean .lightVerbActive x = case korean .lightVerbActive x) ∧
    (clause .lightVerbPassive).tp.map (oneDomainCase korean .lightVerbPassive) =
      [some .nom, some .acc, some .acc] ∧
    (clause .lightVerbPassive).tp.map (case korean .lightVerbPassive) =
      [some .nom, some .nom, some .nom] := by
  decide +kernel

/-! ### Against inherent case -/

/-- The case of a noun phrase of Shipibo is no function of its thematic role, contrary to accounts
on which ergative is the inherent case of an agent, as in [woolford-1997]: the theme of an
unaccusative is absolutive and that of its applicative ergative. -/
theorem not_factorsThrough_role : ¬ ∃ f : Examples.SpanLabel → Option Case,
    ∀ k, ∀ x ∈ (clause k).tp, case shipibo k x = f x := by
  rintro ⟨f, h⟩
  have h₁ := h .unaccusative .theme (by decide)
  have h₂ := h .unaccusativeApplicative .theme (by decide)
  exact absurd (h₁.trans h₂.symm) (by decide +kernel)

/-! ### The dative of Sakha -/

/-- The goal of a Sakha ditransitive is dative whether its theme stays inside VP, both objects leave
VP, or the theme alone does. -/
theorem sakha_goal :
    ∀ o ∈ [[.agent], [.agent, .goal, .theme], [.agent, .theme]],
      (sakha.assign ⟨[.goal, .theme], o⟩ Examples.SpanLabel.goal).value? =
        some (.dat, .dependent) := by
  decide +kernel

/-- The case a grammar gives each argument role: S in an unaccusative clause, A and P in a
transitive one, and R and T in a ditransitive one, with every object inside VP. -/
def Grammar.marking (g : Grammar) : ArgumentRole → Option Case
  | .S => case g .unaccusative .theme
  | .A => case g .transitive .agent
  | .P => case g .transitive .theme
  | .R => case g .ditransitive .goal
  | .T => case g .ditransitive .theme

/-- No rules applying once to the whole clause mark the roles as Sakha does. If they had a dative it
would be the case of the agent too, and the agent of Sakha is nominative. -/
theorem sakha_marking_ne (r : Rules Case) : sakha.marking ≠ r.marking := by
  intro h
  have hA : r.marking .A = some .dat :=
    Rules.marking_A_of_isMarker_dat (by rw [← h]; decide +kernel)
  rw [← h] at hA
  exact absurd hA (by decide +kernel)

/-- The theme of a Sakha ditransitive is accusative exactly when it has left VP. -/
theorem sakha_theme :
    ∀ o ∈ [[.agent], [.agent, .goal, .theme], [.agent, .theme]],
      ((sakha.assign ⟨[.goal, .theme], o⟩ Examples.SpanLabel.theme).value? =
        some (.acc, .dependent) ↔ .theme ∈ o) := by
  decide +kernel

/-! ### The examples -/

/-- The grammar of the language of an example. -/
def grammar? (e : Datum) : Option Grammar :=
  e.byLanguage [(.shipiboConibo, shipibo), (.dieri, diyari), (.korean, korean), (.sakha, sakha),
    (.eastKhanty, easternOstyak)]

/-- The case the gloss of a span shows, if any. -/
def printed? (e : Datum) (s : Datum.Span) : Option Case :=
  (s.words e).findSome? (·.features .case)

/-- The gloss of a span shows the case `v`: a dependent case is glossed, and the elsewhere case may
be left out. -/
def Shows (e : Datum) (s : Datum.Span) (v : Option (Case × Mechanism)) : Prop :=
  printed? e s = v.map (·.1) ∨ printed? e s = none ∧ v.map (·.2) = some .unmarked

instance (e : Datum) (s : Datum.Span) (v : Option (Case × Mechanism)) : Decidable (Shows e s v) :=
  inferInstanceAs (Decidable (_ ∨ _))

-- the spans of each example are the noun phrases of its clause
theorem spans_example (x : Examples.Example) : ∃ k ∈ x.construction,
    (x.datum.spans.filterMap Examples.label?).toFinset = (clause k).tp.toFinset := by
  revert x; decide +kernel

/-- An example is acceptable exactly when each of its noun phrases shows the case the grammar of
its language gives it. -/
theorem case_example (x : Examples.Example) : ∃ g ∈ grammar? x.datum, ∃ k ∈ x.construction,
    (x.datum.judgment = .acceptable ↔ ∀ s ∈ x.datum.spans, ∃ l ∈ Examples.label? s,
      Shows x.datum s (g.assign (clause k) l).value?) := by
  revert x; decide +kernel

end Baker2014
