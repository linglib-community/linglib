module

public import Linglib.Core.Combinatorics.Enumerative.TreeNumbering
public import Linglib.Syntax.WordOrder.Projectivity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Culbertson and Adger (2014): Language Learners Privilege Structured Meaning

The modifiers of a noun differ in scope. An adjective combines with the noun, a numeral with the
result, and a demonstrative with the whole. An order of the phrase is *scope-isomorphic* if each of
these constituents is an unbroken stretch of it. Ordering the two parts of each constituent in
either way gives the eight scope-isomorphic orders of demonstrative, numeral, adjective, and noun.
The noun is at the edge of two of them, the order of English and its mirror image, which is the
order of Thai. The Kikuyu order has the noun first and its modifiers in the order of English, and
is not scope-isomorphic. It arises from the English order by displacing the noun.

In the experiments, English speakers learn a language from phrases with one modifier, which always
follows the noun, and then choose an order for phrases with several. If they transfer the
surface order of English, they should keep its order of modifiers, and if they transfer its
structure, they should reverse it. The two hypotheses differ on every phrase with two modifiers.
Under the second, the side of the noun on which each modifier stands determines the order of every
phrase. Learners preferred the scope-isomorphic order for each combination of modifiers.

## Implementation notes

* A phrase is a finite linear order of words by scope, widest first, whose greatest element is the
  noun. The constituents are then the sets of words at or above a given one, and an order of the
  phrase is scope-isomorphic if it is a projective arrangement. The results are stated for any
  number of modifiers, which covers the phrases with two modifiers that the experiments test.
* The surface hypothesis is measured in the paper by transitional probabilities. It is stated here
  as the order it predicts, the order of English with the noun placed first.
* That a side for each modifier determines the order is the paper's prediction. That every choice
  of sides is realized is added here.

## References

* [culbertson-adger-2014]
* [cinque-2005]
-/

@[expose] public section

namespace CulbertsonAdger2014

open WordOrder Arrangement

/-! ### Phrases with any number of modifiers -/

section Phrase

variable {α : Type*} [LinearOrder α] [OrderTop α] {n : ℕ} {σ e τ : Arrangement α n} {a b : α}

/-- Greenberg's Universal 20 for scope-isomorphic orders: modifiers before the noun stand in the
order of their scope, and modifiers after it in the reverse order. -/
theorem universal20 (hσ : σ.IsProjective) (hab : a < b) :
    (σ.Precedes a ⊤ → σ.Precedes b ⊤ → σ.Precedes a b) ∧
      (σ.Precedes ⊤ a → σ.Precedes ⊤ b → σ.Precedes b a) :=
  (Set.forall_ordConnectedAlong_Ici_iff σ.injective).1 hσ hab

/-- Once each modifier is known to precede or to follow the noun, exactly one scope-isomorphic
order of the phrase remains. -/
theorem existsUnique_of_training [Fintype α] (hn : Fintype.card α = n)
    (s : Set {a : α // a ≠ ⊤}) :
    ∃! σ : Arrangement α n, σ.IsProjective ∧
      ∀ a : {a : α // a ≠ ⊤}, σ.Precedes ⊤ a ↔ a ∈ s := by
  have h := (Order.numberingEquivSet hn).bijective.existsUnique s
  obtain ⟨σ, hσ, hu⟩ := h
  refine ⟨σ, ⟨σ.2, fun a ↦ hσ ▸ Iff.rfl⟩, fun τ ⟨hτ, h⟩ ↦ ?_⟩
  exact congrArg Subtype.val (hu ⟨τ, hτ⟩ (Set.ext h))

/-- `τ` is the order `e` with the noun displaced to the left edge. -/
structure IsNounFronting (e τ : Arrangement α n) : Prop where
  isInitial : τ.IsInitial ⊤
  precedes_iff : ∀ a b, a ≠ ⊤ → b ≠ ⊤ → (τ.Precedes a b ↔ e.Precedes a b)

/-- A speaker of a scope-isomorphic language with the noun last who transfers its structure to a
language with the noun first infers the mirror image of the native order. -/
theorem eq_mirror_of_isInitial (he : e.IsProjective) (he' : e.IsFinal ⊤) (hσ : σ.IsProjective)
    (hσ' : σ.IsInitial ⊤) : σ = e.mirror :=
  Equiv.eq_of_forall_lt_imp_lt fun _ _ ↦ Set.lt_of_forall_ordConnectedAlong_Ici σ.injective
    e.mirror.injective hσ (isProjective_mirror.2 he) fun a ↦ by
    obtain rfl | ha := eq_or_ne a ⊤
    · simp
    · exact iff_of_true (isInitial_iff.1 hσ' a ha) (isInitial_iff.1 (isInitial_mirror.2 he') a ha)

/-- A speaker who transfers the surface order instead infers an order that is not scope-isomorphic,
as soon as the phrase has two modifiers. -/
theorem IsNounFronting.not_isProjective (h : IsNounFronting e τ) (he : e.IsProjective)
    (he' : e.IsFinal ⊤) (hab : a < b) (hb : b ≠ ⊤) : ¬ τ.IsProjective := fun hτ ↦
  ((isProjective_and_isInitial_top_iff.1 ⟨hτ, h.isInitial⟩) hab).not_gt <|
    (h.precedes_iff a b (ne_top_of_lt hab) hb).2 (isProjective_and_isFinal_top_iff.1 ⟨he, he'⟩ hab)

end Phrase

/-! ### Demonstrative, numeral, adjective, and noun -/

/-- The words of the full noun phrase, from the widest scope to the noun. -/
inductive Word
  | dem | num | adj | noun
  deriving DecidableEq, Fintype, Repr

namespace Word

instance : LinearOrder Word := .lift' Word.ctorIdx fun a b ↦ by cases a <;> cases b <;> decide

instance : OrderTop Word where
  top := noun
  le_top a := by cases a <;> decide

end Word

open Word

/-- *these two red cars*: demonstrative, numeral, adjective, noun. -/
def english : Arrangement Word 4 where
  toFun | dem => 0 | num => 1 | adj => 2 | noun => 3
  invFun := ![dem, num, adj, noun]
  left_inv := by decide
  right_inv := by decide

/-- The Thai order: noun, adjective, numeral, demonstrative. -/
def thai : Arrangement Word 4 where
  toFun | dem => 3 | num => 2 | adj => 1 | noun => 0
  invFun := ![noun, adj, num, dem]
  left_inv := by decide
  right_inv := by decide

/-- The Kikuyu order: noun, demonstrative, numeral, adjective. -/
def kikuyu : Arrangement Word 4 where
  toFun | dem => 1 | num => 2 | adj => 3 | noun => 0
  invFun := ![noun, dem, num, adj]
  left_inv := by decide
  right_inv := by decide

theorem strictMono_english : StrictMono english :=
  show ∀ a b : Word, a < b → english a < english b by decide

theorem mirror_english : english.mirror = thai :=
  Equiv.ext (by decide)

theorem isProjective_english : english.IsProjective :=
  (isProjective_and_isFinal_top_iff.2 strictMono_english).1

theorem isProjective_thai : thai.IsProjective :=
  mirror_english ▸ isProjective_mirror.2 isProjective_english

theorem isNounFronting_kikuyu : IsNounFronting english kikuyu := ⟨by decide, by decide⟩

theorem not_isProjective_kikuyu : ¬ kikuyu.IsProjective :=
  isNounFronting_kikuyu.not_isProjective isProjective_english (by decide)
    (show dem < num by decide) (by decide)

-- Fig. 2
theorem card_isProjective_word : Nat.card {σ : Arrangement Word 4 // σ.IsProjective} = 8 :=
  Order.card_ordConnectedAlong_Ici_of_linearOrder rfl

/-- The English and the Thai order are the only scope-isomorphic orders with the noun at an
edge. -/
theorem isProjective_and_peripheral_iff {σ : Arrangement Word 4} :
    σ.IsProjective ∧ (σ.IsInitial noun ∨ σ.IsFinal noun) ↔ σ = english ∨ σ = thai := by
  have hf : english.IsFinal ⊤ := by decide
  constructor
  · rintro ⟨h, hi | hi⟩
    · exact .inr (mirror_english ▸ eq_mirror_of_isInitial isProjective_english hf h hi)
    · refine .inl (Equiv.eq_of_forall_lt_imp_lt fun x y hxy ↦ strictMono_english ?_)
      exact (isProjective_and_isFinal_top_iff.1 ⟨h, hi⟩).lt_iff_lt.1 hxy
  · rintro (rfl | rfl)
    exacts [⟨isProjective_english, .inr hf⟩, ⟨isProjective_thai, .inl (by decide)⟩]

end CulbertsonAdger2014
