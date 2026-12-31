module

public import Linglib.Data.Examples.Stockwell2026
public import Linglib.Data.Examples.Readers
public import Linglib.Syntax.Minimalist.Ellipsis
public import Mathlib.Algebra.Ring.Parity

/-!
# Stockwell (2026): Elliptical *why not*

*Why not* can stand for a whole question, as in *Chris didn't come, but I don't know why not*. It
needs a negative antecedent, and *John left, but I don't know why not* is out. Its *not* adds no
negation, so that after *John didn't leave* both *why?* and *why not?* ask why John didn't leave.
And the negation belongs to the clause that *why* asks about: after *John told Mary he didn't go*,
*why?* can ask for the reason for telling or for not going, and *why not?* only for the latter.

Stockwell takes *why not* to be one constituent that moves out of a silent clause, with a *not* that
is only concordant with a negation interpreted there. The negation is silent, so it has to match the
antecedent. The response particle *no* is concordant too, but it leaves the polarity head Σ
pronounced, and Σ can bear the negation: *no* can answer *Is Alfonso coming?*. The *not* of negative
stripping, *John cooked beans, not lentils*, is interpreted itself.

Ellipsis is stated here as silence that is *recoverable*. Each silent position corresponds to a
position of the antecedent with matching content. The positions that are silent, the correspondence,
and the match are three separate choices. Merchant's identity condition and nondistinctness are two
instances, and a third ignores uninterpretable negation. One match with two sizes of silence
separates *Do you know why she didn't?*, where negation is pronounced, from *Do you know why not?*,
where it is silent. After *I thought she would arrive on time* only the first is possible.

## Main definitions

* `Stockwell2026.Recoverable`: silence recoverable from an antecedent.
* `Stockwell2026.Remnant.Licensed`: an elliptical clause with a recoverable silent part, negative
  concord, and a remnant that has left no island.

## Main results

* `Stockwell2026.exists_licensed_whyNot_iff`: *why not* asks about the clauses of the antecedent
  that have one negation of their own and are not inside an island.
* `Stockwell2026.neutralization`: *why not* and *why* ask about one negation.
* `Stockwell2026.exists_licensed_no`: *no* has no negative antecedent requirement.
* `Stockwell2026.polarity_mismatch_iff`: an ellipsis tolerates a difference in polarity exactly when
  it leaves negation pronounced.
* `Stockwell2026.accepted_iff`: the analysis gives the examples the readings the article accepts.
* `Stockwell2026.whyAndNot_iff`, `Stockwell2026.stripping_iff`: where two rival analyses go wrong.

## Implementation notes

* An example is an antecedent and a remnant with one reading, which says which clause is asked about
  or asserted and whether it is negative. A reading the article says is missing counts as rejected.
* The ellipsis site is the one the article's paraphrase gives, the embedded clause alone in (10) and
  the whole sentence in (13)–(15). The article gives none for (1c), which is read as asking why Sam
  wouldn't come.
* That *why not* is a constituent is the condition that the clause *why* originates in is the clause
  *not* is concordant with. An island is a clause with an operator in its left edge.
* Sentential negation is a head above Voice, and Σ is a head above T. The antecedents have no
  negation on Σ.
* The first disjunct of *Either the board grants the license, or it explains why not* is entered as
  a negative clause. This stands in for the account of [kroll-2019], by which the second disjunct is
  considered where the first is false.
* Stripping is compared only for the two arguments from islands and from antecedents without a
  *not*. Left out are the examples of why stripping and its restriction to lexical remnants
  (34), (37), (41)–(44), *how come not* and the other wh-phrases (19)–(20), the kinds of *why not*
  set aside in (5)–(7), and the response *yes*.

## References

* [stockwell-2026]
* [kramer-rawlins-2011]
* [hofmann-2018]
* [merchant-2006]
* [zeijlstra-2004]
* [kroll-2019]
-/

@[expose] public section

namespace Stockwell2026

open Minimalist Spine
open Examples (Example Predicate)

/-! ### Recoverability -/

section Recoverable

variable {α α' β β' : Type*} {c : α' → α → Prop} {r : β' → β → Prop} {a : α' → β'} {t : α → β}
  {s s' : Set α}

/-- The silent positions `s` of a structure with content `t` are *recoverable* from an antecedent
with content `a` if each corresponds under `c` to a position of the antecedent whose content
matches under `r`. -/
def Recoverable (c : α' → α → Prop) (r : β' → β → Prop) (a : α' → β') (t : α → β) (s : Set α) :
    Prop :=
  ∀ x ∈ s, ∃ y, c y x ∧ r (a y) (t x)

theorem Recoverable.mono (h : Recoverable c r a t s) (hs : s' ⊆ s) : Recoverable c r a t s' :=
  fun x hx ↦ h x (hs hx)

theorem recoverable_eq_iff {a : α → β'} : Recoverable Eq r a t s ↔ ∀ x ∈ s, r (a x) (t x) := by
  simp [Recoverable]

/-- Where antecedent and target differ at one position, the silent positions are recoverable exactly
when the two contents match there or the position is pronounced. -/
theorem recoverable_update_iff [DecidableEq α] (r : β → β → Prop) [Std.Refl r] (a : α → β) (x : α)
    (v : β) : Recoverable Eq r a (Function.update a x v) s ↔ r (a x) v ∨ x ∉ s :=
  recoverable_eq_iff.trans (Set.forall_mem_rel_update_iff r a x v)

/-- Merchant's identity condition is recoverability under equality of content. -/
theorem identical_iff_recoverable {s : Spine Cat} (e : Ellipsis s) (a t : Site → β) :
    e.Identical a t ↔ Recoverable Eq Eq a t e.domain :=
  recoverable_eq_iff.symm

/-- Nondistinctness is recoverability of the argument domain under the absence of a clash. -/
theorem nondistinct_iff_recoverable [Preorder β] {s : Spine Cat} (e : Ellipsis s) (a t : Site → β) :
    e.Nondistinct a t ↔ Recoverable Eq Compat a t e.argumentDomain :=
  recoverable_eq_iff.symm

end Recoverable

/-! ### Clauses -/

/-- The negative features of [zeijlstra-2004]: [iNeg], which contributes a negation, and [uNeg],
which contributes none. -/
inductive Neg
  | interpretable
  | uninterpretable
  deriving DecidableEq

/-- A clause: its predicate, the features of its sentential negation and of its polarity head Σ, and
whether an operator in its left edge makes it an island. -/
structure Clause where
  predicate : Predicate
  neg : Option Neg := none
  sigma : Option Neg := none
  island : Bool := false
  deriving DecidableEq

/-- The clausal spine with sentential negation above Voice and the polarity head Σ above T. -/
def spine : Spine Cat := ⟨[.V, .v, .Voice, .Neg, .T, .Pol, .C]⟩

/-- What a site of a clause can hold. -/
inductive Content
  | predicate (p : Predicate)
  | neg (n : Neg)
  | operator
  deriving DecidableEq

/-- The content of the sites of a clause. -/
def Clause.content (c : Clause) : Site → Option Content
  | .head .V => some (.predicate c.predicate)
  | .head .Neg => c.neg.map .neg
  | .head .Pol => c.sigma.map .neg
  | .head .C => if c.island then some .operator else none
  | _ => none

/-- A sentence is the list of its clauses from the highest down, and a position is a site of one of
them. -/
def content (cs : List Clause) (x : ℕ × Site) : Option Content := cs[x.1]?.bind (·.content x.2)

/-- What is interpreted of the content of a site: all but [uNeg]. -/
def interpret (u : Option Content) : Option Content :=
  if u = some (.neg .uninterpretable) then none else u

/-- The number of negations a clause contributes. -/
def negations (cs : List Clause) (i : ℕ) : ℕ :=
  [content cs (i, .head .Neg), content cs (i, .head .Pol)].count (some (.neg .interpretable))

/-! ### Elliptical clauses -/

/-- The overt part of an elliptical clause. -/
structure Remnant where
  /-- The feature of *not* or *no*. -/
  neg : Option Neg
  /-- The head with the complement that is silent. -/
  ellipsis : Ellipsis spine
  /-- The clause in which the remnant originates. -/
  origin : ℕ
  /-- The clause whose negation *not* or *no* is concordant with. -/
  associate : ℕ

namespace Remnant

variable (r : Remnant) (a : List Clause) (k : ℕ) (t : List Clause)

/-- The silent positions: the complement of the head with [E] in the highest clause, with all that
is embedded in it. -/
def silent : Set (ℕ × Site) := {x | x.1 = 0 → r.ellipsis.Deletes x.2}

/-- The negations interpreted in the clause `i` of `t`, that of the remnant with them. -/
def total (i : ℕ) : ℕ :=
  negations t i + if i = r.associate ∧ r.neg = some .interpretable then 1 else 0

/-- `r` with the elliptical clause `t` is licensed by the antecedent `a` less its `k` highest
clauses. -/
structure Licensed : Prop where
  /-- What is silent matches the antecedent in what is interpreted. -/
  recoverable : Recoverable (fun y x ↦ y = (x.1 + k, x.2)) (fun u v ↦ interpret u = interpret v)
    (content a) (content t) r.silent
  /-- Negative concord: a clause with [uNeg] has exactly one [iNeg]. -/
  concord : ∀ i, (content t (i, .head .Neg) = some (.neg .uninterpretable) ∨
    content t (i, .head .Pol) = some (.neg .uninterpretable) ∨
      i = r.associate ∧ r.neg = some .uninterpretable) → r.total t i = 1
  origin_lt : r.origin < t.length
  associate_lt : r.associate < t.length
  /-- The remnant moves out of no island. -/
  movement : ∀ i ≤ r.origin, 0 < i → content t (i, .head .C) ≠ some .operator

end Remnant

/-! ### What the conditions come to -/

/-- A clause without its uninterpretable features. -/
def Clause.erase (c : Clause) : Clause :=
  { c with neg := c.neg.filter (· = .interpretable), sigma := c.sigma.filter (· = .interpretable) }

section

variable {r : Remnant} {a t : List Clause} {k i : ℕ}

@[simp] theorem interpret_eq_interpretable {u : Option Content} :
    interpret u = some (.neg .interpretable) ↔ u = some (.neg .interpretable) := by
  unfold interpret; split <;> simp_all

@[simp] theorem interpret_eq_operator {u : Option Content} :
    interpret u = some .operator ↔ u = some .operator := by
  unfold interpret; split <;> simp_all

theorem content_erase_ne (cs : List Clause) (i : ℕ) (x : Site) :
    content (cs.map .erase) (i, x) ≠ some (.neg .uninterpretable) := by
  rcases h : cs[i]? with _ | ⟨p, n, m, b⟩
  · simp [content, h]
  · rcases x with c | c <;> cases c <;> rcases n with _ | _ | _ <;> rcases m with _ | _ | _ <;>
      cases b <;> simp [content, h, Clause.content, Clause.erase]

theorem interpret_content_erase (cs : List Clause) (x : ℕ × Site) :
    interpret (content (cs.map .erase) x) = interpret (content cs x) := by
  obtain ⟨i, x⟩ := x
  rcases h : cs[i]? with _ | ⟨p, n, m, b⟩
  · simp [content, h]
  · rcases x with c | c <;> cases c <;> rcases n with _ | _ | _ <;> rcases m with _ | _ | _ <;>
      cases b <;> simp [content, h, Clause.content, Clause.erase, interpret]

theorem content_drop (cs : List Clause) (k i : ℕ) (x : Site) :
    content (cs.drop k) (i, x) = content cs (i + k, x) := by
  simp [content, List.getElem?_drop, Nat.add_comm]

theorem negations_congr {cs cs' : List Clause} {i j : ℕ}
    (h : ∀ x ∈ [Site.head .Neg, .head .Pol],
      interpret (content cs (i, x)) = interpret (content cs' (j, x))) :
    negations cs i = negations cs' j := by
  have key (x) (hx : x ∈ [Site.head .Neg, .head .Pol]) :
      content cs (i, x) = some (.neg .interpretable) ↔
        content cs' (j, x) = some (.neg .interpretable) := by
    rw [← interpret_eq_interpretable, h x hx, interpret_eq_interpretable]
  simp only [negations, List.count_cons, List.count_nil, beq_iff_eq,
    key (.head .Neg) (by simp), key (.head .Pol) (by simp)]

theorem lt_length_iff {cs : List Clause} : i < cs.length ↔ content cs (i, .head .V) ≠ none := by
  simp [content, Clause.content, List.getElem?_eq_some_iff]

namespace Remnant.Licensed

theorem interpret_eq (h : r.Licensed a k t) {x : Site} (hx : i = 0 → r.ellipsis.Deletes x) :
    interpret (content t (i, x)) = interpret (content a (i + k, x)) := by
  obtain ⟨_, rfl, h⟩ := h.recoverable (i, x) hx
  exact h.symm

theorem negations_eq (h : r.Licensed a k t)
    (hr : i = 0 → r.ellipsis.Deletes (.head .Neg) ∧ r.ellipsis.Deletes (.head .Pol)) :
    negations t i = negations a (i + k) :=
  negations_congr fun x hx ↦ h.interpret_eq fun hi ↦ by
    rcases List.mem_pair.1 hx with rfl | rfl
    exacts [(hr hi).1, (hr hi).2]

theorem lt_length (h : r.Licensed a k t) (hr : r.ellipsis.Deletes (.head .V))
    (hi : i < t.length) : i + k < a.length := by
  rw [lt_length_iff] at *
  have := h.interpret_eq (i := i) fun _ ↦ hr
  rintro ha
  rw [ha] at this
  rcases hc : t[i]? with _ | c
  · simp [content, hc] at hi
  · simp [content, hc, Clause.content, interpret] at this

theorem not_operator (h : r.Licensed a k t) (hi : i ≤ r.origin) (h0 : 0 < i) :
    content a (i + k, .head .C) ≠ some .operator := by
  rw [Ne, ← interpret_eq_operator, ← h.interpret_eq (by omega), interpret_eq_operator]
  exact h.movement i hi h0

end Remnant.Licensed

/-- With all of a clause below C silent, an elliptical clause is possible exactly when the remnant's
clauses are there in the antecedent, no island is crossed, and a *not* with [uNeg] is concordant
with a clause of the antecedent that has just one negation. -/
theorem exists_licensed_iff (he : r.ellipsis = ⟨.C, by decide⟩) {p : ℕ → Prop} :
    (∃ t, r.Licensed a k t ∧ p (r.total t i)) ↔
      (r.origin + k < a.length ∧ r.associate + k < a.length ∧
        (∀ j ≤ r.origin, 0 < j → content a (j + k, .head .C) ≠ some .operator) ∧
        (r.neg = some .uninterpretable → negations a (r.associate + k) = 1)) ∧
      p (r.total (a.drop k) i) := by
  have hs : r.ellipsis.Deletes (.head .Neg) ∧ r.ellipsis.Deletes (.head .Pol) ∧
      r.ellipsis.Deletes (.head .V) := by rw [he]; decide
  have hd (j) : negations (a.drop k) j = negations a (j + k) :=
    negations_congr fun x _ ↦ by rw [content_drop]
  constructor
  · rintro ⟨t, h, hp⟩
    have hn (j) : negations t j = negations a (j + k) := h.negations_eq fun _ ↦ ⟨hs.1, hs.2.1⟩
    refine ⟨⟨h.lt_length hs.2.2 h.origin_lt, h.lt_length hs.2.2 h.associate_lt,
      fun j ↦ h.not_operator, fun hu ↦ ?_⟩, ?_⟩
    · simpa [Remnant.total, hu, hn] using h.concord r.associate (.inr (.inr ⟨rfl, hu⟩))
    · rwa [Remnant.total, hd, ← hn]
  · rintro ⟨⟨h1, h2, h3, h4⟩, hp⟩
    have hn (j) : negations ((a.drop k).map .erase) j = negations a (j + k) :=
      (negations_congr fun x _ ↦ interpret_content_erase _ _).trans (hd j)
    refine ⟨(a.drop k).map .erase, ⟨fun ⟨j, x⟩ _ ↦ ⟨_, rfl, ?_⟩, ?_, ?_, ?_, fun j hj h0 ↦ ?_⟩, ?_⟩
    · exact .symm (by rw [interpret_content_erase, content_drop])
    · rintro j (h | h | ⟨rfl, hu⟩)
      · exact absurd h (content_erase_ne _ _ _)
      · exact absurd h (content_erase_ne _ _ _)
      · rw [Remnant.total, hn, h4 hu, hu]; simp
    · simp only [List.length_map, List.length_drop]; omega
    · simp only [List.length_map, List.length_drop]; omega
    · rw [Ne, ← interpret_eq_operator, interpret_content_erase, content_drop, interpret_eq_operator]
      exact h3 j hj h0
    · rwa [Remnant.total, hn, ← hd]

/-- The clauses of `a` from the `k`-th on, with nothing uninterpretable and `σ` on the highest Σ. -/
def target (a : List Clause) (k : ℕ) (σ : Option Neg) : List Clause :=
  ((a.drop k).map .erase).modifyHead ({ · with sigma := σ })

theorem content_target {σ : Option Neg} {x : ℕ × Site} (hx : x ≠ (0, .head .Pol)) :
    content (target a k σ) x = content ((a.drop k).map .erase) x := by
  obtain ⟨_ | j, x⟩ := x
  · rcases h : a.drop k with _ | ⟨c, cs⟩
    · simp [target, h]
    · rcases x with d | d <;> cases d <;> simp_all [target, content, Clause.content]
  · rcases h : a.drop k with _ | ⟨c, cs⟩ <;> simp [target, h, content]

theorem content_target_pol {σ : Option Neg} (hk : k < a.length) :
    content (target a k σ) (0, .head .Pol) = σ.map .neg := by
  rw [target, List.drop_eq_getElem_cons hk]
  rfl

/-- With Σ pronounced, its feature is free. -/
theorem licensed_target {σ : Option Neg} (hs : ¬ r.ellipsis.Deletes (.head .Pol))
    (h0 : r.origin = 0) (hl : r.associate + k < a.length) (hσ : σ ≠ some .uninterpretable)
    (hc : r.neg = some .uninterpretable → r.total (target a k σ) r.associate = 1) :
    r.Licensed a k (target a k σ) := by
  have hlen : (target a k σ).length = a.length - k := by simp [target]
  refine ⟨fun ⟨j, x⟩ hx ↦ ⟨_, rfl, ?_⟩, ?_, by omega, by omega, fun j hj hj0 ↦ by omega⟩
  · have hne : (j, x) ≠ (0, .head .Pol) := by
      rintro ⟨⟩
      exact hs (hx rfl)
    exact .symm (by rw [content_target hne, interpret_content_erase, content_drop])
  · rintro j (h | h | ⟨rfl, hu⟩)
    · rw [content_target (by simp)] at h
      exact absurd h (content_erase_ne _ _ _)
    · rcases j with _ | j
      · rcases h' : a.drop k with _ | ⟨c, cs⟩
        · simp [target, h', content] at h
        · simp [target, h', content, Clause.content, hσ] at h
      · rw [content_target (by simp)] at h
        exact absurd h (content_erase_ne _ _ _)
    · exact hc hu

end

/-! ### The remnants -/

/-- *Why not*, whose *not* is always [uNeg], is one constituent ([merchant-2006]): *not* is
concordant with the clause in which *why* originates. -/
def whyNot (i : ℕ) : Remnant := ⟨some .uninterpretable, ⟨.C, by decide⟩, i, i⟩

/-- *Why not* as two pieces ([hofmann-2018]), *why* from the clause `i` and *not* concordant
with the clause `j`. -/
def whyAndNot (i j : ℕ) : Remnant := ⟨some .uninterpretable, ⟨.C, by decide⟩, i, j⟩

/-- A wh-phrase without negation, as in *why* or *who with*. -/
def wh (i : ℕ) : Remnant := ⟨none, ⟨.C, by decide⟩, i, i⟩

/-- *Why* with VP-ellipsis, as in *why she didn't*. -/
def whyVPE (i : ℕ) : Remnant := ⟨none, ⟨.Voice, by decide⟩, i, i⟩

/-- The response particle *no* ([kramer-rawlins-2011]), with [E] on Σ, concordant with the
clause `j`. -/
def no (j : ℕ) : Remnant := ⟨some .uninterpretable, ⟨.Pol, by decide⟩, 0, j⟩

/-- The *not* of negative stripping, a new negation of the clause `i`. -/
def notXP (i : ℕ) : Remnant := ⟨some .interpretable, ⟨.C, by decide⟩, i, i⟩

variable {a t : List Clause} {i k : ℕ}

/-- The negative antecedent requirement and the clausemate condition. *Why not* asks about a clause
exactly when that clause of the antecedent has one negation of its own and is not inside an
island. -/
theorem exists_licensed_whyNot_iff : (∃ t, (whyNot i).Licensed a k t) ↔
    negations a (i + k) = 1 ∧ i + k < a.length ∧
      ∀ j ≤ i, 0 < j → content a (j + k, .head .C) ≠ some .operator := by
  have := exists_licensed_iff (r := whyNot i) (a := a) (k := k) (i := i) rfl (p := fun _ ↦ True)
  simp only [and_true] at this
  rw [this]
  simp only [whyNot]
  tauto

/-- Negative neutralization. Where *why not* is possible so is *why*, with the same elliptical
clause, and either way the clause asked about has one negation. -/
theorem neutralization (h : (whyNot i).Licensed a k t) :
    (wh i).Licensed a k t ∧ (whyNot i).total t i = 1 ∧ (wh i).total t i = 1 := by
  have ht (j) : (wh i).total t j = (whyNot i).total t j := by simp [Remnant.total, wh, whyNot]
  have h1 := h.concord i (.inr (.inr ⟨rfl, rfl⟩))
  refine ⟨⟨h.recoverable, fun j hj ↦ ?_, h.origin_lt, h.associate_lt, h.movement⟩, h1, ht i ▸ h1⟩
  rw [ht]
  exact h.concord j (hj.imp_right (Or.imp_right fun hj ↦ by simp [wh] at hj))

/-- Negative stripping adds a negation to those of the antecedent. -/
theorem total_notXP (h : (notXP i).Licensed a k t) :
    (notXP i).total t i = negations a (i + k) + 1 := by
  rw [Remnant.total, h.negations_eq fun _ ↦ by simp only [notXP]; decide]
  simp [notXP]

/-- *No* asserts a negative clause whatever the polarity of the antecedent, since Σ is pronounced
and can bear the negation. -/
theorem exists_licensed_no (hk : k < a.length) :
    ∃ t, (no 0).Licensed a k t ∧ (no 0).total t 0 = 1 := by
  have hN (σ) : content (target a k σ) (0, .head .Neg) = some (.neg .interpretable) ↔
      content a (k, .head .Neg) = some (.neg .interpretable) := by
    rw [content_target (by simp), ← interpret_eq_interpretable, interpret_content_erase,
      content_drop, interpret_eq_interpretable, Nat.zero_add]
  obtain ⟨σ, hσ, h⟩ : ∃ σ, σ ≠ some .uninterpretable ∧ (no 0).total (target a k σ) 0 = 1 := by
    by_cases h : content a (k, .head .Neg) = some (.neg .interpretable)
    · exact ⟨none, by simp, by
        simp [Remnant.total, negations, no, content_target_pol hk, List.count_cons, hN, h]⟩
    · exact ⟨some .interpretable, by simp, by
        simp [Remnant.total, negations, no, content_target_pol hk, hN, h]⟩
  exact ⟨_, licensed_target (by simp only [no]; decide) rfl (by simpa [no]) hσ fun _ ↦ h, h⟩

/-- After an antecedent of one clause *no* asserts just one negation. -/
theorem total_no {j : ℕ} (ha : a.length = k + 1) (h : (no j).Licensed a k t) :
    (no j).total t 0 = 1 := by
  have := h.lt_length (by simp only [no]; decide) h.associate_lt
  obtain rfl : j = 0 := by simp only [no] at this; omega
  exact h.concord 0 (.inr (.inr ⟨rfl, rfl⟩))

/-! ### Two sizes of silence -/

/-- A difference in polarity between a clause and its antecedent is tolerated exactly when negation
is pronounced. -/
theorem polarity_mismatch_iff (e : Ellipsis spine) (a : Site → Option Content)
    (u : Option Content) :
    Recoverable Eq (fun u v ↦ interpret u = interpret v) a (Function.update a (.head .Neg) u)
      e.domain ↔ interpret (a (.head .Neg)) = interpret u ∨ e.Spares (.head .Neg) :=
  have : Std.Refl fun u v ↦ interpret u = interpret v := ⟨fun _ ↦ rfl⟩
  recoverable_update_iff (fun u v ↦ interpret u = interpret v) a _ u

-- *why she didn't* spares negation, and *why not* and *no* do not
example : (whyVPE 0).ellipsis.Spares (.head .Neg) ∧ ¬ (whyNot 0).ellipsis.Spares (.head .Neg) ∧
    ¬ (no 0).ellipsis.Spares (.head .Neg) := by
  simp only [whyVPE, whyNot, no]; decide

/-! ### The examples -/

/-- The feature of a negative expression: [iNeg] for sentential negation and none for the other
downward-entailing expressions. -/
def feature : Examples.Negation → Option Neg
  | .not | .negativeWord | .disjunction => some .interpretable
  | .downwardEntailing | .lexical => none

/-- The antecedent sentence of an example. -/
def antecedent (x : Example) : List Clause :=
  (x.lexemes .clause).map fun p ↦
    { predicate := p
      neg := if p ∈ x.lexemes .negated then x.negation.bind feature else none
      island := p ∈ x.lexemes .island }

/-- The number of clauses of the antecedent sentence above the ellipsis site. -/
def skipped (x : Example) : ℕ :=
  (x.lexemes .source).head?.elim 0 (x.lexemes .clause).idxOf

/-- The clause that the reading of an example is about, counted within the ellipsis site. -/
def questioned (x : Example) : ℕ :=
  (x.lexemes .questioned).head?.elim 0 (x.lexemes .clause).idxOf - skipped x

/-- The remnant of an example about the clause `i`; for *no*, concordant with the clause `j`. -/
def remnant (i j : ℕ) : Examples.Remnant → Remnant
  | .whyNot => whyNot i
  | .wh => wh i
  | .whyVPE => whyVPE i
  | .no => no j
  | .notXP => notXP i

/-- A clause with `n` negations has the polarity of the reading. -/
def Reads (x : Example) (n : ℕ) : Prop := x.reading = some .negative ↔ Odd n

/-- The analysis gives an example its reading. -/
def Predicted (x : Example) : Prop :=
  ∃ m ∈ x.remnant, ∃ j t, (remnant (questioned x) j m).Licensed (antecedent x) (skipped x) t ∧
    Reads x ((remnant (questioned x) j m).total t (questioned x))

/-- The article accepts the example in the reading. -/
def Accepted (x : Example) : Prop := x.datum.judgment.band ≠ .rejected

instance (x : Example) : DecidablePred (Reads x) := fun _ ↦ inferInstanceAs (Decidable (_ ↔ _))
instance : DecidablePred Accepted := fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- For a remnant above a silent clause the prediction can be read off the antecedent. -/
theorem predicted_iff {x : Example} {m : Examples.Remnant} (hx : x.remnant = some m)
    (hm : m = .whyNot ∨ m = .wh ∨ m = .notXP) :
    Predicted x ↔
      let r := remnant (questioned x) 0 m
      (r.origin + skipped x < (antecedent x).length ∧
        r.associate + skipped x < (antecedent x).length ∧
        (∀ j ≤ r.origin, 0 < j →
          content (antecedent x) (j + skipped x, .head .C) ≠ some .operator) ∧
        (r.neg = some .uninterpretable →
          negations (antecedent x) (r.associate + skipped x) = 1)) ∧
      Reads x (r.total ((antecedent x).drop (skipped x)) (questioned x)) := by
  have hr (j) : remnant (questioned x) j m = remnant (questioned x) 0 m := by
    rcases hm with rfl | rfl | rfl <;> rfl
  simp only [Predicted, hx, Option.mem_def, Option.some.injEq, exists_eq_left', hr, exists_const]
  exact exists_licensed_iff (by rcases hm with rfl | rfl | rfl <;> rfl)

/-- For a remnant below a pronounced Σ a target with a suitable feature on Σ is enough. -/
theorem predicted_of_target {x : Example} {m : Examples.Remnant} (hx : m ∈ x.remnant) (j : ℕ)
    (σ : Option Neg) (h : let r := remnant (questioned x) j m
      ¬ r.ellipsis.Deletes (.head .Pol) ∧ r.origin = 0 ∧
        r.associate + skipped x < (antecedent x).length ∧ σ ≠ some .uninterpretable ∧
        (r.neg = some .uninterpretable →
          r.total (target (antecedent x) (skipped x) σ) r.associate = 1) ∧
        Reads x (r.total (target (antecedent x) (skipped x) σ) (questioned x))) :
    Predicted x :=
  ⟨m, hx, j, _, licensed_target h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The analysis gives an elliptical clause a reading exactly when the article accepts it. -/
theorem accepted_iff (x : Example) : Accepted x ↔ Predicted x := by
  obtain h | h : x ∈ Example.all.filter (fun x ↦
      x.remnant = some .whyNot ∨ x.remnant = some .wh ∨ x.remnant = some .notXP) ∨
      x ∈ [.ex_10b, .ex_16, .ex_21_double, .ex_23, .ex_26b, .fn8] := by
    revert x; decide +kernel
  · have key : ∀ m ∈ [Examples.Remnant.whyNot, .wh, .notXP], x.remnant = some m →
        (Accepted x ↔ Predicted x) := by
      intro m hm hx
      rw [predicted_iff hx (by simpa using hm)]
      clear h
      revert x m
      decide +kernel
    rcases (List.mem_filter.1 h).2 |> of_decide_eq_true with h | h | h
    exacts [key _ (by simp) h, key _ (by simp) h, key _ (by simp) h]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true (by decide)
        (predicted_of_target (m := .whyVPE) rfl 0 (some .interpretable) (by decide +kernel))
    · exact iff_of_true (by decide) (predicted_of_target (m := .no) rfl 0 none (by decide +kernel))
    · refine iff_of_false (by decide) ?_
      rintro ⟨_, ⟨⟩, j, t, h, ho⟩
      rw [show questioned .ex_21_double = 0 from rfl] at ho
      exact absurd (ho.2 (total_no (by decide) h ▸ odd_one)) (by decide)
    · exact iff_of_true (by decide)
        (predicted_of_target (m := .no) rfl 0 (some .interpretable) (by decide +kernel))
    · exact iff_of_true (by decide)
        (predicted_of_target (m := .whyVPE) rfl 0 (some .interpretable) (by decide +kernel))
    · exact iff_of_true (by decide) (predicted_of_target (m := .no) rfl 1 none (by decide +kernel))

/-- An antecedent supports *why not* as sentential negation does exactly when it can be continued by
*neither*. -/
theorem feature_isSome_iff_tag (x : Example) {g : Examples.Tag} (hg : x.tag = some g) :
    (x.negation.bind feature).isSome ↔ g = .neither := by
  revert x g
  decide +kernel

/-! ### Rival analyses -/

/-- With *why* and *not* as two pieces, *not* can be concordant with a clause other than the one
*why* asks about. The account goes wrong on the readings of (14) and (15) that ask for the reason
for telling, with the negation of the lower clause. -/
theorem whyAndNot_iff (x : Example) (hx : x.remnant = some .whyNot) :
    (Accepted x ↔ ∃ j < (antecedent x).length, ∃ t,
      (whyAndNot (questioned x) j).Licensed (antecedent x) (skipped x) t ∧
        Reads x ((whyAndNot (questioned x) j).total t (questioned x))) ↔
      x ∉ [.ex_14Rp_tell, .ex_15Rp_tell] := by
  simp only [exists_licensed_iff (r := whyAndNot _ _) rfl]
  revert x
  decide +kernel

/-- If *why not* were why stripping, *not* would move out of the clause asked about, and could do so
out of an island. The account goes wrong on the two islands (15) and (38) and on the antecedents
that are negative without a *not*. -/
theorem stripping_iff (x : Example) (hx : x.remnant = some .whyNot) :
    (Accepted x ↔ x.negation = some .not ∧ x.lexemes .negated = x.lexemes .questioned ∧
      x.reading = some .negative) ↔
      x ∉ [.ex_15Rp_go, .ex_38, .ex_1d, .ex_39_nobody, .ex_39_no, .ex_39_never, .ex_40b] := by
  revert x
  decide +kernel

end Stockwell2026
