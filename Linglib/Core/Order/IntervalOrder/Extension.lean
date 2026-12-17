/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.Acyclic
public import Linglib.Core.Order.IntervalOrder.Basic
public import Mathlib.Order.Extension.Linear

/-!
# Extending relations to interval orders

Let `p` and `q` be relations on a type. An interval order in which `a` precedes `b` whenever
`p a b`, and in which `b` does not precede `a` whenever `q a b`, exists exactly when no cycle
alternates steps of `p` with steps of `q` or equalities. For intervals, `p a b` puts the end of `a`
before the start of `b` and `q b c` puts the start of `b` no later than the end of `c`, so that
`p a b` and `q b c` together put the end of `a` before the end of `c`. If there is no cycle, these
conditions extend to a linear order of the ends, by Szpilrajn's theorem, and the start of `b` can
be placed just after the ends of the elements required to precede it.

If the elements lie over the vertices of a forest, each fibre being totally ordered, a relation
that is an interval order on every two adjacent fibres agrees there with an interval order on the
whole type.

`[UPSTREAM]` candidate for mathlib's order theory.

## Main results

* `exists_isIntervalOrder_iff`: the relations that extend to an interval order are those with no
  alternating cycle.
* `exists_isIntervalOrder_of_isAcyclic`: interval orders on the adjacent fibres over a forest
  extend to an interval order.
-/

@[expose] public section

open Relation

variable {α : Type*} {p q r : α → α → Prop}

/-- In an interval order that contains `p` and whose converse is disjoint from `q`, the ends of
the elements increase along `p` followed by `q` or equality. -/
theorem IsIntervalOrder.exists_of_transGen_comp [IsIntervalOrder α r]
    (hp : ∀ ⦃a b⦄, p a b → r a b) (hq : ∀ ⦃a b⦄, q a b → ¬ r b a) {a c : α}
    (h : TransGen (Relation.Comp p (ReflGen q)) a c) : ∃ b, r a b ∧ ¬ r c b := by
  have step {a c} : Relation.Comp p (ReflGen q) a c → ∃ b, r a b ∧ ¬ r c b := by
    rintro ⟨b, hab, _ | hbc⟩
    exacts [⟨_, hp hab, irrefl_of r _⟩, ⟨b, hp hab, hq hbc⟩]
  induction h with
  | single h => exact step h
  | tail _ h ih =>
    obtain ⟨b, hab, hcb⟩ := ih
    obtain ⟨d, hcd, hed⟩ := step h
    exact ⟨d, (two_plus_two hab hcd).resolve_right hcb, hed⟩

/-- There is an interval order that contains `p` and whose converse is disjoint from `q` exactly
when no cycle alternates `p` with `q` or equality. -/
theorem exists_isIntervalOrder_iff :
    (∃ r, IsIntervalOrder α r ∧ (∀ ⦃a b⦄, p a b → r a b) ∧ ∀ ⦃a b⦄, q a b → ¬ r b a) ↔
      ∀ a, ¬ TransGen (Relation.Comp p (ReflGen q)) a a := by
  refine ⟨fun ⟨r, _, hp, hq⟩ a h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b, hab, hab'⟩ := IsIntervalOrder.exists_of_transGen_comp hp hq h
    exact hab' hab
  have : IsStrictOrder α (TransGen (Relation.Comp p (ReflGen q))) := { irrefl := h }
  let _ := partialOrderOfSO (TransGen (Relation.Comp p (ReflGen q)))
  let e : α → LinearExtension α := toLinearExtension
  have he {a b c : α} (hab : p a b) (hbc : ReflGen q b c) : e a < e c :=
    toLinearExtension.monotone.strictMono_of_injective (fun _ _ ↦ id)
      (show TransGen _ a c from .single ⟨b, hab, hbc⟩)
  refine ⟨fun a b ↦ ∃ a', p a' b ∧ e a ≤ e a', { irrefl := ?_, two_plus_two := ?_ },
    fun a b hab ↦ ⟨a, hab, le_rfl⟩, ?_⟩
  · exact fun a ⟨a', ha', hle⟩ ↦ (he ha' .refl).not_ge hle
  · rintro a b c d ⟨a', hb, ha⟩ ⟨c', hd, hc⟩
    exact (le_total (e a') (e c')).imp (fun h ↦ ⟨c', hd, ha.trans h⟩) fun h ↦ ⟨a', hb, hc.trans h⟩
  · exact fun b c hbc ⟨a', ha', hle⟩ ↦ (he ha' (.single hbc)).not_ge hle

/-! ### Interval orders over a forest -/

section Forest

variable {V : Type*} {G : SimpleGraph V} {f : α → V}

/-- The order of the starts `inl a` and the ends `inr a` of the elements of a totally ordered
fibre. -/
private def EndpointLT (p : α → α → Prop) : α ⊕ α → α ⊕ α → Prop
  | .inl a, .inr b => ¬ p b a
  | .inl a, .inl b | .inr a, .inl b | .inr a, .inr b => p a b

/-- Let `p` be total on the fibres of `f` over a forest `G`, and an interval order on every two
adjacent fibres. Then some interval order agrees with `p` on every two adjacent fibres. -/
theorem exists_isIntervalOrder_of_isAcyclic (hG : G.IsAcyclic)
    (htri : ∀ ⦃a b⦄, f a = f b → p a b ∨ a = b ∨ p b a)
    (h : ∀ ⦃i j⦄, i = j ∨ G.Adj i j → IsIntervalOrder {a // f a = i ∨ f a = j} fun a b ↦ p a b) :
    ∃ r, IsIntervalOrder α r ∧ ∀ ⦃a b⦄, f a = f b ∨ G.Adj (f a) (f b) → (r a b ↔ p a b) := by
  have irr (a : α) : ¬ p a a := (h (.inl rfl)).irrefl ⟨a, .inl rfl⟩
  have two {i j : V} (hij : i = j ∨ G.Adj i j) {a b c d : α} (ha : f a = i ∨ f a = j)
      (hb : f b = i ∨ f b = j) (hc : f c = i ∨ f c = j) (hd : f d = i ∨ f d = j) (hab : p a b)
      (hcd : p c d) : p a d ∨ p c b :=
    (h hij).two_plus_two (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) hab hcd
  let g : α ⊕ α → V := fun x ↦ f (x.elim id id)
  -- a step joins a start and an end in the same fibre or in adjacent ones
  let E : α ⊕ α → α ⊕ α → Prop := fun x y ↦
    x.isLeft ≠ y.isLeft ∧ EndpointLT p x y ∧ (g x = g y ∨ G.Adj (g x) (g y))
  have key : ∀ {x y}, TransGen E x y → g x = g y → EndpointLT p x y := by
    refine hG.rel_of_transGen ?_ ?_ ?_
    · rintro x y ⟨-, h, h' | h'⟩
      exacts [.inl ⟨h', h⟩, .inr h']
    · rintro (a | a) (b | b) (c | c) (hab : f a = f b) (hbc : f b = f c) <;>
        have T {a b c d} := @two _ _ (.inl rfl : f b = f b ∨ _) a b c d <;>
        simp only [EndpointLT] <;> grind
    · rintro (a | a) (b | b) (c | c) (d | d) (hadj : G.Adj (f a) (f b)) (hbc : f b = f c)
        (had : f a = f d) ⟨h₁, hab, -⟩ h ⟨h₃, hcd, -⟩ <;>
        try first | exact absurd rfl h₁ | exact absurd rfl h₃
      all_goals
        have ma : f a = f a ∨ f a = f b := .inl rfl
        have mb : f b = f a ∨ f b = f b := .inr rfl
        have mc : f c = f a ∨ f c = f b := .inr hbc.symm
        have md : f d = f a ∨ f d = f b := .inl had.symm
        have T {w x y z : α} := @two _ _ (.inr hadj) w x y z
        rw [reflGen_iff] at h
        simp only [EndpointLT, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or] at h hab hcd ⊢
      · exact fun hda ↦ (T md ma mb mc hda h).elim hcd hab
      · have hbd : p b d := h.elim (· ▸ hcd) fun h ↦ (T mb mc mc md h hcd).resolve_right (irr c)
        rcases htri had with had | rfl | hda
        exacts [had, absurd hbd hab, ((T mb md md ma hbd hda).elim hab (irr d)).elim]
      · have hac : p a c := h.elim (· ▸ hab) fun h ↦ (T ma mb mb mc hab h).resolve_right (irr b)
        rcases htri had with had | rfl | hda
        exacts [had, absurd hac hcd, ((T md ma ma mc hda hac).elim hcd (irr a)).elim]
      · exact (T ma mb mc md hab hcd).resolve_right h
  obtain ⟨r, hr, hp, hq⟩ := (exists_isIntervalOrder_iff
    (p := fun a b ↦ (f a = f b ∨ G.Adj (f a) (f b)) ∧ p a b)
    (q := fun a b ↦ (f a = f b ∨ G.Adj (f a) (f b)) ∧ ¬ p b a)).2 fun a ha ↦ by
      refine irr a (key (x := .inr a) (y := .inr a) (TransGen.lift' Sum.inr ?_ _ _ ha) rfl)
      rintro a c ⟨b, ⟨hn, hab⟩, hbc⟩
      have h₁ : E (.inr a) (.inl b) := ⟨by simp, hab, hn⟩
      have h₂ : E (.inl b) (.inr c) := ⟨by simp, by
        cases hbc with
        | refl => exact ⟨irr _, .inl rfl⟩
        | single h => exact ⟨h.2, h.1⟩⟩
      exact .tail (.single h₁) h₂
  exact ⟨r, hr, fun a b hab ↦
    ⟨fun h ↦ by_contra fun h' ↦ hq ⟨hab.imp .symm .symm, h'⟩ h, fun h ↦ hp ⟨hab, h⟩⟩⟩

end Forest
