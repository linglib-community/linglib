/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.CCG.Derivation

/-!
# Parsing by application

Categorial grammar without composition combines a functor with an adjacent argument, and nothing
else. A string of lexical items then has finitely many derivations, which this file lists: a string
of one item is a leaf, and a longer string is split in two in every way, a derivation of the first
part being combined with a derivation of the second. A derivation is listed for a string exactly
when the string is the sequence of its leaves.

## Main definitions

* `CCG.Rule.applications`: the applications that combine two categories.
* `CCG.derivations`: the derivations by application over a string of lexical items.

## Main results

* `CCG.mem_derivations`: a derivation is listed for a string if and only if its leaves are that
  string.

## Implementation notes

Application alone is the multimodal rule system of degree `0`. Recursion is on a bound on the
number of rules, so that the list reduces in the kernel.

## References

* [steedman-2000]
-/

@[expose] public section

namespace CCG

variable {α : Type*} [DecidableEq α] {W : Cat α → Type*}

namespace Rule

/-- The forward applications that combine `l` with `r`. -/
def forwardApplications : (l r : Cat α) → List (Σ c, Rule (.multimodal 0) l r c)
  | .slash .right x m y, r =>
    if h : y = r then [⟨x, h ▸ .forward (x := x) (y := y) (m := m) [] RuleSystem.multimodal_nil⟩]
    else []
  | _, _ => []

/-- The backward applications that combine `l` with `r`. -/
def backwardApplications : (l r : Cat α) → List (Σ c, Rule (.multimodal 0) l r c)
  | l, .slash .left x m y =>
    if h : y = l then [⟨x, h ▸ .backward (x := x) (y := y) (m := m) [] RuleSystem.multimodal_nil⟩]
    else []
  | _, _ => []

/-- The applications that combine `l` with `r`. -/
def applications (l r : Cat α) : List (Σ c, Rule (.multimodal 0) l r c) :=
  forwardApplications l r ++ backwardApplications l r

theorem mem_applications {l r c : Cat α} (ru : Rule (.multimodal 0) l r c) :
    ⟨c, ru⟩ ∈ applications l r := by
  cases ru with
  | @forward x y m β h =>
    obtain rfl : β = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h.1)
    exact List.mem_append_left _ (by simp [forwardApplications])
  | @backward x y m β h =>
    obtain rfl : β = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h.1)
    exact List.mem_append_right _ (by simp [backwardApplications])

end Rule

/-- The derivations by application over `ls` with at most `n` nested rules. -/
def derivationsAux : ℕ → List (Σ c, W c) → List (Σ c, Derivation W (.multimodal 0) c)
  | _, [⟨c, w⟩] => [⟨c, .lex c w⟩]
  | 0, _ => []
  | n + 1, ls => (List.range (ls.length - 1)).flatMap fun k ↦
      (derivationsAux n (ls.take (k + 1))).flatMap fun d₁ ↦
        (derivationsAux n (ls.drop (k + 1))).flatMap fun d₂ ↦
          (Rule.applications d₁.1 d₂.1).map fun ru ↦ ⟨ru.1, .node ru.2 d₁.2 d₂.2⟩

/-- The derivations by application over the string `ls` of lexical items. -/
def derivations (ls : List (Σ c, W c)) : List (Σ c, Derivation W (.multimodal 0) c) :=
  derivationsAux ls.length ls

private theorem leaves_of_mem_derivationsAux {n : ℕ} {ls : List (Σ c, W c)}
    {d : Σ c, Derivation W (.multimodal 0) c} (h : d ∈ derivationsAux n ls) : d.2.leaves = ls := by
  induction n generalizing ls d with
  | zero =>
    unfold derivationsAux at h
    split at h
    · obtain rfl := List.mem_singleton.1 h
      rfl
    · simp at h
    · omega
  | succ n ih =>
    unfold derivationsAux at h
    split at h
    · obtain rfl := List.mem_singleton.1 h
      rfl
    · omega
    · rename_i hn _
      obtain rfl := Nat.succ.inj hn
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨k, -, d₁, h₁, d₂, h₂, ru, -, rfl⟩ := h
      simp [Derivation.leaves, ih h₁, ih h₂]

private theorem mem_derivationsAux {c : Cat α} (d : Derivation W (.multimodal 0) c) {n : ℕ}
    (hn : d.leaves.length ≤ n + 1) : ⟨c, d⟩ ∈ derivationsAux n d.leaves := by
  induction d generalizing n with
  | lex => cases n <;> simp [Derivation.leaves, derivationsAux]
  | node ru d₁ d₂ ih₁ ih₂ =>
    have h₁ := List.length_pos_iff.2 d₁.leaves_ne_nil
    have h₂ := List.length_pos_iff.2 d₂.leaves_ne_nil
    simp only [Derivation.leaves, List.length_append] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold derivationsAux
    split
    · rename_i h
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at this
      omega
    · omega
    · rename_i hn' _
      obtain rfl := Nat.succ.inj hn'
      refine List.mem_flatMap.2 ⟨d₁.leaves.length - 1, List.mem_range.2 (by simp; omega), ?_⟩
      rw [Nat.sub_add_cancel h₁, List.take_left, List.drop_left]
      exact List.mem_flatMap.2 ⟨_, ih₁ (by omega), List.mem_flatMap.2 ⟨_, ih₂ (by omega),
        List.mem_map.2 ⟨_, Rule.mem_applications ru, rfl⟩⟩⟩

/-- The derivations over a string are those whose leaves are that string. -/
@[simp]
theorem mem_derivations {c : Cat α} {d : Derivation W (.multimodal 0) c} {ls : List (Σ c, W c)} :
    ⟨c, d⟩ ∈ derivations ls ↔ d.leaves = ls :=
  ⟨leaves_of_mem_derivationsAux, by rintro rfl; exact mem_derivationsAux d (Nat.le_succ _)⟩

end CCG
