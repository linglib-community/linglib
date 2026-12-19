module

public import Linglib.Semantics.Dynamic.Update.Partial
public import Linglib.Semantics.Presupposition.Context

/-!
# Partial context change potentials

Heim's context change potentials are the partial updates of sets of worlds, whose domain condition
is the presupposition. A trivalent proposition gives the update defined on the contexts where it is
defined throughout, and under this update the filtering connectives, Peters' Middle Kleene
connectives, are the admittance conditions of the dynamic connectives. More strongly, the update map
is an isomorphism from trivalent propositions to the updates it reaches, carrying the constant
truth, Peters' conjunction and the Weak Kleene difference, disjunction and conjunction to the null
update, sequencing, difference, union and intersection ([george-2014] §2). Every update built from
these operations out of trivalentisable ones is therefore trivalentisable, and Heim's connectives
are Peters'.

## Main definitions

* `ContextChange.Partial.ofTrivalent`: the update of a trivalent proposition.
* `ContextChange.Partial.disj`: the disjunction that updates its second disjunct with the negation
  of the first.
* `ContextChange.Partial.diff`, `ContextChange.Partial.union`, `ContextChange.Partial.inter`: the
  difference, union and intersection of updates, defined where both updates are.
* `ContextChange.Partial.IsTrivalentisable`: an update given by a trivalent proposition.
* `ContextChange.Partial.ofTrivalentEquiv`: trivalent propositions are the trivalentisable updates.

## Main results

* `PartialUpdate.Presupposes.seq_right`: a presupposition of the second conjunct projects
  conditionalised on the first.
* `ContextChange.Partial.admits_seq_ofTrivalent`, `ContextChange.Partial.admits_cond_ofTrivalent`,
  `ContextChange.Partial.admits_disj_ofTrivalent`: the filtering connectives, derived.
* `ContextChange.Partial.ofTrivalent_injective`, `ContextChange.Partial.ofTrivalent_true`,
  `ContextChange.Partial.ofTrivalent_meetMiddle`, `ContextChange.Partial.ofTrivalent_diff`,
  `ContextChange.Partial.ofTrivalent_joinWeak`, `ContextChange.Partial.ofTrivalent_meetWeak`: the
  update map is an
  isomorphism of the trivalent operations onto the operations on updates.
* `ContextChange.Partial.ofTrivalent_neg`, `ContextChange.Partial.ofTrivalent_cond`,
  `ContextChange.Partial.ofTrivalent_joinMiddle`,
  `ContextChange.Partial.ofTrivalent_joinMiddle_eq_neg_seq_neg`:
  Heim's connectives, and both Beaver's disjunction and its De Morgan form, are Peters'.

## Implementation notes

The partiality is of the update and not of the points. The partial assignments of
`Dynamic/State/Basic.lean` encode referential growth rather than presupposition, the sense of
partial dynamic semantics in Haug's work. Heim gives context change potentials for negation,
conjunction and the conditional only, and the disjunction follows Beaver. [george-2014]'s error
context `#` is the undefinedness of a `Part`, so every update sends `#` to `#`; updates that recover
from `#`, such as his (6a), are not representable, but every trivalentisable update is of this kind.

## References

* [heim-1982]
* [heim-1983]
* [heim-1992]
* [karttunen-1974-presupposition]
* [beaver-2001]
* [beaver-krahmer-2001]
* [coppock-beaver-2015]
* [veltman-1996]
* [groenendijk-stokhof-1990]
* [moggi-1991]
* [shan-2001]
* [haug-2014]
* [george-2014]
-/

@[expose] public section

namespace DynamicSemantics

open Presupposition

/-! ### Heim's partial context change potentials -/

/-- A partial context change potential is a partial update of sets of possibilities, the
partial variant of the `ContextChange` API. -/
abbrev ContextChange.Partial (S : Type*) := PartialUpdate (Set S)

namespace ContextChange.Partial

open PartialUpdate

variable {P W : Type*} {φ ψ χ : ContextChange.Partial P} {s : Set P}

/-- The Heimian update of a trivalent proposition is defined iff the proposition is defined
throughout the context, and keeps the worlds where it is true. This is the `update` relation of
[beaver-krahmer-2001] §5.3 read as a partial function (`mem_ofTrivalent`), and the context update
of [coppock-beaver-2015].

The whole-state domain condition is what separates admittance from per-world filtering (the
static update `ContextChange.up`). A context containing a single presupposition-failing world admits
nothing, rather than silently discarding the world. -/
def ofTrivalent (p : W → Trivalent) : ContextChange.Partial W :=
  fun s ↦ ⟨s ⊆ (Trivalent.gapExt p)ᶜ, fun _ ↦ {w ∈ s | p w = .true}⟩

theorem admits_ofTrivalent (p : W → Trivalent) (s : Set W) :
    (ofTrivalent p).Admits s ↔ s ⊆ (Trivalent.gapExt p)ᶜ := Iff.rfl

theorem admits_ofTrivalent_iff_disjoint_gapExt (p : W → Trivalent) (s : Set W) :
    (ofTrivalent p).Admits s ↔ Disjoint s (Trivalent.gapExt p) := by
  rw [admits_ofTrivalent, Set.subset_compl_iff_disjoint_right]

@[simp] theorem ofTrivalent_get (p : W → Trivalent) (s : Set W) (h : (ofTrivalent p s).Dom) :
    (ofTrivalent p s).get h = {w ∈ s | p w = .true} := rfl

theorem mem_ofTrivalent (p : W → Trivalent) (s t : Set W) :
    t ∈ ofTrivalent p s ↔ s ⊆ (Trivalent.gapExt p)ᶜ ∧ t = {w ∈ s | p w = .true} :=
  ⟨fun ⟨h, e⟩ ↦ ⟨h, e.symm⟩, fun ⟨h, e⟩ ↦ ⟨h, e.symm⟩⟩

theorem mem_ofTrivalent_self (p : W → Trivalent) (s : Set W) :
    s ∈ ofTrivalent p s ↔ ∀ w ∈ s, p w = .true := by
  refine ⟨fun ⟨_, e⟩ ↦ Set.sep_eq_self_iff_mem_true.1 e, fun h ↦ ⟨fun w hw ↦ ?_, ?_⟩⟩
  · simp [Trivalent.mem_gapExt, h w hw]
  · exact Set.sep_eq_self_iff_mem_true.2 h

theorem ofTrivalent_congr {p q : W → Trivalent} {s : Set W} (h : ∀ w ∈ s, p w = q w) :
    ofTrivalent p s = ofTrivalent q s :=
  Part.ext' (forall₂_congr fun w hw ↦ by simp [h w hw])
    fun _ _ ↦ Set.ext fun w ↦ and_congr_right fun hw ↦
      show p w = .true ↔ q w = .true by rw [h w hw]

/-! ### Connectives -/

/-- Disjunction, after [beaver-2001], is `s[φ ∨ ψ] = s[φ] ∪ (s \ s[φ])[ψ]`, evaluating its
second disjunct in the ¬φ local context. -/
def disj (φ ψ : ContextChange.Partial P) : ContextChange.Partial P :=
  fun s ↦ (φ s).bind fun sφ ↦ (ψ (s \ sφ)).map fun sψ ↦ sφ ∪ sψ

/-- The difference of updates is `s[φ \ ψ] = s[φ] \ s[ψ]`, defined iff both updates are
([george-2014], Definition 7). -/
def diff (φ ψ : ContextChange.Partial P) : ContextChange.Partial P := fun s ↦ φ s \ ψ s

/-- The union of updates is `s[φ ∪ ψ] = s[φ] ∪ s[ψ]`, defined iff both updates are
([george-2014], Definition 7). -/
def union (φ ψ : ContextChange.Partial P) : ContextChange.Partial P :=
  fun s ↦ (φ s).bind fun sφ ↦ (ψ s).map fun sψ ↦ sφ ∪ sψ

/-- The intersection of updates is `s[φ ∩ ψ] = s[φ] ∩ s[ψ]`, defined iff both updates are
([george-2014], Definition 7). -/
def inter (φ ψ : ContextChange.Partial P) : ContextChange.Partial P :=
  fun s ↦ (φ s).bind fun sφ ↦ (ψ s).map fun sψ ↦ sφ ∩ sψ

theorem admits_diff (φ ψ : ContextChange.Partial P) (s : Set P) :
    (diff φ ψ).Admits s ↔ φ.Admits s ∧ ψ.Admits s := exists_prop

theorem admits_union (φ ψ : ContextChange.Partial P) (s : Set P) :
    (union φ ψ).Admits s ↔ φ.Admits s ∧ ψ.Admits s := exists_prop

theorem admits_inter (φ ψ : ContextChange.Partial P) (s : Set P) :
    (inter φ ψ).Admits s ↔ φ.Admits s ∧ ψ.Admits s := exists_prop

/-- Heim negation is the difference from the null update ([george-2014], Definition 8). -/
theorem neg_eq_diff (φ : ContextChange.Partial P) : φ.neg = diff (PFun.id _) φ :=
  funext fun s ↦ (Part.bind_some s _).symm

/-- The Heim conditional is `ε \ (φ \ (φ; ψ))` ([george-2014], Definition 8). -/
theorem cond_eq_diff (φ ψ : ContextChange.Partial P) :
    φ.cond ψ = diff (PFun.id _) (diff φ (PartialUpdate.seq φ ψ)) := by
  funext s
  refine Part.ext' ?_ fun _ _ ↦ rfl
  exact ⟨fun ⟨h, h'⟩ ↦ ⟨trivial, h, h, h'⟩, fun ⟨_, h, _, h'⟩ ↦ ⟨h, h'⟩⟩

/-! ### Eliminativity -/

theorem isEliminative_ofTrivalent (p : W → Trivalent) :
    (ofTrivalent p).IsEliminative := fun _ _ h ↦ (Part.mem_mk_iff.mp h).2 ▸ Set.sep_subset _ _

theorem isEliminative_neg (φ : ContextChange.Partial P) : φ.neg.IsEliminative := fun _ _ h ↦ by
  obtain ⟨t, -, rfl⟩ := (Part.mem_map_iff _).mp h
  exact Set.sdiff_subset

theorem isEliminative_cond (φ ψ : ContextChange.Partial P) :
    (φ.cond ψ).IsEliminative := fun _ _ h ↦ by
  obtain ⟨_, -, h⟩ := Part.mem_bind_iff.mp h
  obtain ⟨_, -, rfl⟩ := (Part.mem_map_iff _).mp h
  exact Set.sdiff_subset

theorem admits_disj (φ ψ : ContextChange.Partial P) (s : Set P) :
    (disj φ ψ).Admits s ↔
      ∃ h : φ.Admits s, ψ.Admits (s \ (φ s).get h) :=
  Iff.rfl

/-! ### Local contexts

The connectives evaluate their second argument in [karttunen-1974-presupposition]'s local context:
conjunction and the conditional in the context updated with the first argument, disjunction in the
context updated with its negation. -/

open Propositional (Connective)

theorem admits_seq_ofTrivalent_iff (p : W → Trivalent) (ψ : ContextChange.Partial W) (s : Set W) :
    (PartialUpdate.seq (ofTrivalent p) ψ).Admits s ↔
      s ⊆ (Trivalent.gapExt p)ᶜ ∧ ψ.Admits (Connective.conj.localContext s (Trivalent.posExt p)) :=
  ⟨fun ⟨h, hψ⟩ ↦ ⟨h, hψ⟩, fun ⟨h, hψ⟩ ↦ ⟨h, hψ⟩⟩

theorem admits_cond_ofTrivalent_iff (p : W → Trivalent) (ψ : ContextChange.Partial W) (s : Set W) :
    ((ofTrivalent p).cond ψ).Admits s ↔
      s ⊆ (Trivalent.gapExt p)ᶜ ∧ ψ.Admits (Connective.cond.localContext s (Trivalent.posExt p)) :=
  admits_seq_ofTrivalent_iff p ψ s

theorem admits_disj_ofTrivalent_iff (p : W → Trivalent) (ψ : ContextChange.Partial W) (s : Set W) :
    (disj (ofTrivalent p) ψ).Admits s ↔
      s ⊆ (Trivalent.gapExt p)ᶜ ∧
        ψ.Admits (Connective.disj.localContext s (Trivalent.posExt p)) := by
  have e : s \ {w ∈ s | p w = .true} = Connective.disj.localContext s (Trivalent.posExt p) :=
    Set.ext fun _ ↦ ⟨fun ⟨hs, hn⟩ ↦ ⟨hs, fun ha ↦ hn ⟨hs, ha⟩⟩, fun ⟨hs, hn⟩ ↦ ⟨hs, fun h ↦ hn h.2⟩⟩
  refine ⟨fun ⟨h, hψ⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hψ⟩ ↦ ⟨h, ?_⟩⟩
  · rw [← e]; exact hψ
  · change ψ.Admits (s \ {w ∈ s | p w = .true}); rw [e]; exact hψ

/-! ### Filtering connectives

Under `ofTrivalent`, the admittance conditions of the dynamic connectives are exactly the
definedness conditions of the filtering connectives, Peters' Middle Kleene connectives: both are
satisfaction in the local contexts (`Presupposition.subset_compl_gapExt_meetMiddle_iff` and its
siblings), so Karttunen filtering is the composition law of partial updates, not a
stipulation. -/

/-- Dynamic conjunction admits `s` iff the Middle Kleene conjunction is defined throughout it. -/
theorem admits_seq_ofTrivalent (p q : W → Trivalent) (s : Set W) :
    (PartialUpdate.seq (ofTrivalent p) (ofTrivalent q)).Admits s ↔
      s ⊆ (Trivalent.gapExt fun w ↦ (p w).meetMiddle (q w))ᶜ :=
  (admits_seq_ofTrivalent_iff p _ s).trans Presupposition.subset_compl_gapExt_meetMiddle_iff.symm

/-- The dynamic conditional admits `s` iff the Middle Kleene conditional is defined throughout
it. -/
theorem admits_cond_ofTrivalent (p q : W → Trivalent) (s : Set W) :
    ((ofTrivalent p).cond (ofTrivalent q)).Admits s ↔
      s ⊆ (Trivalent.gapExt fun w ↦ (p w)ᶜ.joinMiddle (q w))ᶜ :=
  (admits_cond_ofTrivalent_iff p _ s).trans
    Presupposition.subset_compl_gapExt_compl_joinMiddle_iff.symm

/-- Dynamic disjunction admits `s` iff the Middle Kleene disjunction is defined throughout it,
the ¬φ local context being Karttunen's negative-antecedent filtering. -/
theorem admits_disj_ofTrivalent (p q : W → Trivalent) (s : Set W) :
    (disj (ofTrivalent p) (ofTrivalent q)).Admits s ↔
      s ⊆ (Trivalent.gapExt fun w ↦ (p w).joinMiddle (q w))ᶜ :=
  (admits_disj_ofTrivalent_iff p _ s).trans Presupposition.subset_compl_gapExt_joinMiddle_iff.symm

/-! ### The update isomorphism

[george-2014]'s Proposition 1: the update map is injective (Remark 1) and carries the constant
truth, Peters' conjunction and the Weak Kleene difference `meetWeak p (-q)`, disjunction and
conjunction to the null update, sequencing, difference, union and intersection. The
trivalentisable updates are therefore closed under these operations (Corollary 1), and reading
Heim's connectives off their isomorphic images shows that they are Peters' (footnote 15). -/

/-- An update is trivalentisable when it is the update of a trivalent proposition
([george-2014], Definition 11). -/
def IsTrivalentisable (φ : ContextChange.Partial W) : Prop := φ ∈ Set.range ofTrivalent

theorem isTrivalentisable_ofTrivalent (p : W → Trivalent) : IsTrivalentisable (ofTrivalent p) :=
  ⟨p, rfl⟩

/-- Distinct trivalent propositions give distinct updates, as the update of a singleton context
recovers the value at its world ([george-2014], Remark 1). -/
theorem ofTrivalent_injective :
    Function.Injective (ofTrivalent : (W → Trivalent) → ContextChange.Partial W) := by
  intro p q h
  funext w
  have h₀ : ∀ r : W → Trivalent, (ofTrivalent r {w}).Dom ↔ ¬ r w = .undefined := fun r ↦ by
    simp [ofTrivalent]
  have h₁ : ∀ r : W → Trivalent, {w} ∈ ofTrivalent r {w} ↔ r w = .true := fun r ↦ by
    simp [mem_ofTrivalent_self]
  refine Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · rw [← not_iff_not, ← h₀, ← h₀, h]
  · rw [← h₁, ← h₁, h]

/-- The constant truth gives the null update. -/
@[simp] theorem ofTrivalent_true :
    ofTrivalent ((fun _ ↦ .true) : W → Trivalent) = PFun.id (Set W) := by
  funext s
  exact Part.ext' (iff_of_true (fun w _ ↦ by simp) trivial) fun _ _ ↦ by simp [ofTrivalent]

/-- Peters' conjunction gives sequencing. -/
theorem ofTrivalent_meetMiddle (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ (p w).meetMiddle (q w)) =
      PartialUpdate.seq (ofTrivalent p) (ofTrivalent q) := by
  funext s
  refine Part.ext' (admits_seq_ofTrivalent p q s).symm fun _ _ ↦ ?_
  show {w ∈ s | _} = {w ∈ {w ∈ s | p w = .true} | q w = .true}
  ext w
  simp [and_assoc]

/-- An update of a pointwise Weak Kleene operation is defined where both operands' updates are. -/
theorem admits_ofTrivalent_weak {f : Trivalent → Trivalent → Trivalent}
    (hf : ∀ a b, f a b ≠ .undefined ↔ a ≠ .undefined ∧ b ≠ .undefined) (p q : W → Trivalent)
        (s : Set W) :
    (ofTrivalent fun w ↦ f (p w) (q w)).Admits s ↔
      (ofTrivalent p).Admits s ∧ (ofTrivalent q).Admits s := by
  simp only [admits_ofTrivalent, Set.subset_def, Trivalent.mem_compl_gapExt, hf]
  exact ⟨fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩,
    fun h w hw ↦ ⟨h.1 w hw, h.2 w hw⟩⟩

/-- The Weak Kleene difference gives the difference of updates. -/
theorem ofTrivalent_diff (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ Trivalent.meetWeak (p w) ((q w)ᶜ)) =
      diff (ofTrivalent p) (ofTrivalent q) := by
  funext s
  refine Part.ext' ((admits_ofTrivalent_weak (f := fun a b ↦ Trivalent.meetWeak a (bᶜ))
    (by decide) p q s).trans (admits_diff _ _ s).symm) fun h _ ↦ ?_
  simp only [diff, Part.sdiff_get_eq, ofTrivalent_get]
  ext w
  by_cases hw : w ∈ s
  · have hd : Trivalent.meetWeak (p w) ((q w)ᶜ) ≠ .undefined := h hw
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hw, true_and]
    revert hd; generalize p w = a; generalize q w = b
    cases a <;> cases b <;> decide
  · simp [hw]

/-- Weak Kleene disjunction gives the union of updates. -/
theorem ofTrivalent_joinWeak (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ Trivalent.joinWeak (p w) (q w)) =
      union (ofTrivalent p) (ofTrivalent q) := by
  funext s
  refine Part.ext' ((admits_ofTrivalent_weak (f := Trivalent.joinWeak) (by decide) p q s).trans
    (admits_union _ _ s).symm) fun h _ ↦ ?_
  change {w ∈ s | _ = Trivalent.true} = {w ∈ s | p w = .true} ∪ {w ∈ s | q w = .true}
  ext w
  by_cases hw : w ∈ s
  · have hd : Trivalent.joinWeak (p w) (q w) ≠ .undefined := h hw
    simp only [Set.mem_ofPred_eq, Set.mem_union, hw, true_and]
    revert hd; generalize p w = a; generalize q w = b
    cases a <;> cases b <;> decide
  · simp [hw]

/-- Weak Kleene conjunction gives the intersection of updates. -/
theorem ofTrivalent_meetWeak (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ Trivalent.meetWeak (p w) (q w)) =
      inter (ofTrivalent p) (ofTrivalent q) := by
  funext s
  refine Part.ext' ((admits_ofTrivalent_weak (f := Trivalent.meetWeak) (by decide) p q s).trans
    (admits_inter _ _ s).symm) fun _ _ ↦ ?_
  change {w ∈ s | _ = Trivalent.true} = {w ∈ s | p w = .true} ∩ {w ∈ s | q w = .true}
  ext w
  simp only [Set.mem_inter_iff, Set.mem_sep_iff, Trivalent.meetWeak_eq_true_iff]
  tauto

/-- Heim negation is Kleene negation, read off the isomorphic images of `ε \ φ`
([george-2014], footnote 15). -/
theorem ofTrivalent_neg (p : W → Trivalent) :
    ofTrivalent (fun w ↦ (p w)ᶜ) = (ofTrivalent p).neg := by
  rw [neg_eq_diff, ← ofTrivalent_true, ← ofTrivalent_diff]
  simp only [Trivalent.meetWeak_true_left]

/-- The Heim conditional is Peters' conditional, read off the isomorphic images of
`ε \ (φ \ (φ; ψ))` ([george-2014], footnote 15). -/
theorem ofTrivalent_cond (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ ((p w)ᶜ).joinMiddle (q w)) = (ofTrivalent p).cond (ofTrivalent q) := by
  rw [cond_eq_diff, ← ofTrivalent_meetMiddle, ← ofTrivalent_diff, ← ofTrivalent_true,
    ← ofTrivalent_diff]
  congr 1; funext w
  generalize p w = a; generalize q w = b
  cases a <;> cases b <;> rfl

/-- Beaver's disjunction is Peters' disjunction. It is not built from the toolbox, so this is
proved directly; `ofTrivalent_joinMiddle_eq_neg_seq_neg` reads off the De Morgan form. -/
theorem ofTrivalent_joinMiddle (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ (p w).joinMiddle (q w)) = disj (ofTrivalent p) (ofTrivalent q) := by
  funext s
  refine Part.ext' (admits_disj_ofTrivalent p q s).symm fun h _ ↦ ?_
  show {w ∈ s | _} = {w ∈ s | p w = .true} ∪ {w ∈ s \ {w ∈ s | p w = .true} | q w = .true}
  ext w
  by_cases hw : w ∈ s
  · have hd : (p w).joinMiddle (q w) ≠ .undefined := h hw
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, hw, true_and]
    revert hd; generalize p w = a; generalize q w = b
    cases a <;> cases b <;> decide
  · simp [hw]

/-- [george-2014]'s disjunction `¬(¬φ; ¬ψ)` (Definition 9) is Peters' disjunction, read off the
isomorphic images (footnote 15). -/
theorem ofTrivalent_joinMiddle_eq_neg_seq_neg (p q : W → Trivalent) :
    ofTrivalent (fun w ↦ (p w).joinMiddle (q w)) =
      ((ofTrivalent p).neg.seq (ofTrivalent q).neg).neg := by
  rw [← ofTrivalent_neg, ← ofTrivalent_neg, ← ofTrivalent_meetMiddle, ← ofTrivalent_neg]
  congr 1; funext w
  generalize p w = a; generalize q w = b
  cases a <;> cases b <;> rfl

/-- On trivalentisable updates Beaver's disjunction is the De Morgan disjunction of
[george-2014]'s Definition 9; on arbitrary updates the two differ. -/
theorem disj_ofTrivalent (p q : W → Trivalent) :
    disj (ofTrivalent p) (ofTrivalent q) =
      ((ofTrivalent p).neg.seq (ofTrivalent q).neg).neg := by
  rw [← ofTrivalent_joinMiddle, ofTrivalent_joinMiddle_eq_neg_seq_neg]

/-- Trivalent propositions are the trivalentisable updates. -/
noncomputable def ofTrivalentEquiv : (W → Trivalent) ≃ Set.range (ofTrivalent (W := W)) :=
  Equiv.ofInjective _ ofTrivalent_injective

section Closure

/-! The trivalentisable updates contain the null update and are closed under the operations of
the toolbox ([george-2014], Corollary 1) and Heim's connectives (Proposition 2). -/

variable {φ ψ : ContextChange.Partial W}

theorem isTrivalentisable_id :
    IsTrivalentisable (PFun.id (Set W)) := ⟨(fun _ ↦ .true), ofTrivalent_true⟩

theorem IsTrivalentisable.seq (hφ : IsTrivalentisable φ) (hψ : IsTrivalentisable ψ) :
    IsTrivalentisable (PartialUpdate.seq φ ψ) := by
  obtain ⟨p, rfl⟩ := hφ; obtain ⟨q, rfl⟩ := hψ
  exact ⟨_, ofTrivalent_meetMiddle p q⟩

theorem IsTrivalentisable.diff (hφ : IsTrivalentisable φ) (hψ : IsTrivalentisable ψ) :
    IsTrivalentisable (diff φ ψ) := by
  obtain ⟨p, rfl⟩ := hφ; obtain ⟨q, rfl⟩ := hψ
  exact ⟨_, ofTrivalent_diff p q⟩

theorem IsTrivalentisable.union (hφ : IsTrivalentisable φ) (hψ : IsTrivalentisable ψ) :
    IsTrivalentisable (union φ ψ) := by
  obtain ⟨p, rfl⟩ := hφ; obtain ⟨q, rfl⟩ := hψ
  exact ⟨_, ofTrivalent_joinWeak p q⟩

theorem IsTrivalentisable.inter (hφ : IsTrivalentisable φ) (hψ : IsTrivalentisable ψ) :
    IsTrivalentisable (inter φ ψ) := by
  obtain ⟨p, rfl⟩ := hφ; obtain ⟨q, rfl⟩ := hψ
  exact ⟨_, ofTrivalent_meetWeak p q⟩

theorem IsTrivalentisable.neg (hφ : IsTrivalentisable φ) : IsTrivalentisable φ.neg := by
  obtain ⟨p, rfl⟩ := hφ
  exact ⟨_, ofTrivalent_neg p⟩

theorem IsTrivalentisable.cond (hφ : IsTrivalentisable φ) (hψ : IsTrivalentisable ψ) :
    IsTrivalentisable (φ.cond ψ) := by
  obtain ⟨p, rfl⟩ := hφ; obtain ⟨q, rfl⟩ := hψ
  exact ⟨_, ofTrivalent_cond p q⟩

theorem IsTrivalentisable.disj (hφ : IsTrivalentisable φ) (hψ : IsTrivalentisable ψ) :
    IsTrivalentisable (disj φ ψ) := by
  obtain ⟨p, rfl⟩ := hφ; obtain ⟨q, rfl⟩ := hψ
  exact ⟨_, ofTrivalent_joinMiddle p q⟩

end Closure

/-! ### Presupposition -/

theorem presupposes_ofProp_iff (φ : ContextChange.Partial W) (p : W → Prop) [DecidablePred p] :
    PartialUpdate.Presupposes φ (ofTrivalent fun w ↦ Trivalent.ofProp (p w)) ↔
      ∀ c, φ.Admits c → ∀ w ∈ c, p w := by
  simp only [PartialUpdate.Presupposes, supports, mem_ofTrivalent_self,
      Trivalent.ofProp_eq_true_iff]

theorem presupposes_ofTrivalent (p : W → Trivalent) :
    PartialUpdate.Presupposes (ofTrivalent p)
      (ofTrivalent fun w ↦ Trivalent.ofProp (p w ≠ .undefined)) :=
  (presupposes_ofProp_iff _ _).2 fun _ h _ hw ↦ (admits_ofTrivalent _ _).1 h hw

end ContextChange.Partial

/-! ### Projection

Negation and the first argument of the conjunction and the conditional pass a presupposition
on unchanged; the second argument passes it on conditionalised on the first. -/

namespace PartialUpdate.Presupposes

variable {P : Type*} {φ ψ χ : ContextChange.Partial P}

theorem neg (h : Presupposes φ ψ) : Presupposes φ.neg ψ := h

theorem cond_left (h : Presupposes φ ψ) : Presupposes (φ.cond χ) ψ :=
  fun s ⟨hs, _⟩ ↦ h s hs

/-- A presupposition of the second conjunct projects conditionalised on the first. -/
theorem seq_right (h : Presupposes φ ψ) : Presupposes (seq χ φ) (χ.cond ψ) := by
  rintro s ⟨hχ, hφ⟩
  exact Part.mem_bind_iff.2 ⟨_, Part.get_mem hχ, (Part.mem_map_iff _).2 ⟨_, h _ hφ, by simp⟩⟩

theorem cond_right (h : Presupposes φ ψ) :
    Presupposes (χ.cond φ) (χ.cond ψ) :=
  fun s hs ↦ h.seq_right s hs

end PartialUpdate.Presupposes

end DynamicSemantics
