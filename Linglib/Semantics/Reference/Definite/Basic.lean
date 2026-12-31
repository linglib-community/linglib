module

public import Linglib.Logic.Trivalent.Part
public import Linglib.Semantics.Reference.Character.Basic

/-!
# Definite denotations

A pronoun, a definite description, a demonstrative, and a bound variable denote, at a context and a
world, at most one individual. An expression whose presupposition fails denotes nothing, as *the
king of France* does in the actual world. The kinds of definite differ only in how the individual is
chosen.

Predicating a scope of a definite gives a trivalent proposition, which is undefined where the
definite denotes nothing.

## Main definitions

* `Definite`: a partial individual at each context and world.
* `Definite.toTrivalent`: the trivalent proposition that a scope holds of a partial referent.
* `Definite.var`: a variable restricted to a domain.
* `Definite.anaphoric`: the anaphoric definite, a variable restricted to the restrictor.
* `Character.toDefinite`: a character as a definite that denotes everywhere.

## Main results

* `Character.isDirectlyReferential_iff`: a character is directly referential if and only if its
  definite is rigid at every context.

## Implementation notes

The partial denotation is that of Heim and Kratzer, and the view that definites differ only in how
the individual is chosen is Büring's. A two-dimensional account, which stores a presupposition
beside a value that is defined either way, is finer than this one and maps onto it.

## References

* [buring-2012]
* [heim-kratzer-1998]
-/

@[expose] public section

/-- A definite denotes, at a context and a world, at most one individual. -/
abbrev Definite (Ctx : Type*) (W : Type*) (E : Type*) := Ctx → W → Part E

namespace Definite

variable {Ctx : Type*} {W : Type*} {E : Type*}

section Predication

variable {r : W → Part E} {scope : E → W → Prop} {w : W} {e : E}

open Classical in
/-- Predicating `scope` of a partial referent `r` gives the trivalent proposition that is undefined
where `r` denotes nothing and has the value of `scope` at the referent elsewhere. The referent of a
definite `nd` at a context `c` is `nd c`. -/
noncomputable def toTrivalent (r : W → Part E) (scope : E → W → Prop) : W → Trivalent :=
  fun w ↦ Trivalent.ofPart ((r w).map (scope · w))

@[simp] theorem toTrivalent_eq_undefined_iff :
    toTrivalent r scope w = .undefined ↔ ¬ (r w).Dom := by
  simp [toTrivalent]

@[simp] theorem toTrivalent_eq_true_iff :
    toTrivalent r scope w = .true ↔ ∃ e ∈ r w, scope e w := by
  simp only [toTrivalent, Trivalent.ofPart_eq_true_iff, Part.mem_map_iff, eq_iff_iff]
  exact ⟨fun ⟨_, ⟨e, he, h⟩, ha⟩ ↦ ⟨e, he, h.2 ha⟩, fun ⟨e, he, h⟩ ↦ ⟨_, ⟨e, he, .rfl⟩, h⟩⟩

@[simp] theorem toTrivalent_eq_false_iff :
    toTrivalent r scope w = .false ↔ ∃ e ∈ r w, ¬ scope e w := by
  simp only [toTrivalent, Trivalent.ofPart_eq_false_iff, Part.mem_map_iff, eq_iff_iff]
  exact ⟨fun ⟨_, ⟨e, he, h⟩, ha⟩ ↦ ⟨e, he, fun hs ↦ ha (h.1 hs)⟩,
    fun ⟨e, he, h⟩ ↦ ⟨_, ⟨e, he, .rfl⟩, h⟩⟩

/-- Negating the scope of a definite negates the sentence and leaves its presupposition, so
negation takes no scope with respect to a definite. -/
theorem toTrivalent_not :
    toTrivalent r (fun e w ↦ ¬ scope e w) w = (toTrivalent r scope w)ᶜ :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

open Classical in
theorem toTrivalent_of_mem (h : e ∈ r w) :
    toTrivalent r scope w = Trivalent.ofProp (scope e w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff
    (by simpa using Part.dom_iff_mem.2 ⟨e, h⟩)
    (by simpa using ⟨fun ⟨_, he', hs⟩ ↦ Part.mem_unique he' h ▸ hs, fun hs ↦ ⟨e, h, hs⟩⟩)

theorem toTrivalent_of_not_dom (h : ¬ (r w).Dom) : toTrivalent r scope w = .undefined :=
  toTrivalent_eq_undefined_iff.2 h

end Predication

/-! ### Variables -/

section Var

variable {ι : Type*} {i : ι} {D : Set E} {scope : E → W → Prop} {g : ι → E} {w : W} {e : E}

/-- A variable restricted to a domain denotes the value `g i` of its index under the assignment
where that value lies in the domain `D`, and nothing elsewhere. -/
def var (i : ι) (D : Set E) : Definite (ι → E) W E := fun g _ ↦ ⟨g i ∈ D, fun _ ↦ g i⟩

@[simp] theorem var_dom : (var (W := W) i D g w).Dom ↔ g i ∈ D := Iff.rfl

@[simp] theorem mem_var : e ∈ var (W := W) i D g w ↔ g i ∈ D ∧ g i = e :=
  ⟨fun ⟨h, he⟩ ↦ ⟨h, he⟩, fun ⟨h, he⟩ ↦ ⟨h, he⟩⟩

theorem var_toTrivalent_eq_undefined_iff :
    toTrivalent (var i D g) scope w = .undefined ↔ g i ∉ D := by
  simp

theorem var_toTrivalent_eq_true_iff :
    toTrivalent (var i D g) scope w = .true ↔ g i ∈ D ∧ scope (g i) w := by
  simp

variable {R : (ι → E) → W → Set E} {d : ι}

/-- The anaphoric definite at the index `d` denotes the value `g d` of the index where the
restrictor holds of it at the assignment and the world: the variable `d` restricted to
`R g w`. -/
def anaphoric (R : (ι → E) → W → Set E) (d : ι) : Definite (ι → E) W E :=
  fun g w ↦ var d (R g w) g w

theorem anaphoric_apply : anaphoric R d g w = var d (R g w) g w := rfl

/-- The anaphoric definite denotes `e` iff `e` is its antecedent and the restrictor holds of the
antecedent at the world, so the index selects and the world only decides definedness. -/
@[simp] theorem mem_anaphoric : e ∈ anaphoric R d g w ↔ g d ∈ R g w ∧ e = g d :=
  mem_var.trans <| and_congr_right fun _ ↦ eq_comm

theorem anaphoric_dom : (anaphoric R d g w).Dom ↔ g d ∈ R g w := Iff.rfl

/-- Wherever the anaphoric definite is defined its referent is the antecedent, so the referent
does not covary with the world. -/
theorem anaphoric_rigid {w' : W} {e' : E} (h : e ∈ anaphoric R d g w)
    (h' : e' ∈ anaphoric R d g w') : e = e' :=
  (mem_anaphoric.1 h).2.trans (mem_anaphoric.1 h').2.symm

end Var

end Definite

/-! ### Characters as definites -/

namespace Character

variable {C W E : Type*}

/-- A character is the definite that denotes at every context and world. -/
def toDefinite (χ : Character C W E) : Definite C W E := fun c w ↦ Part.some (χ c w)

@[simp] theorem toNominal_apply (χ : Character C W E) (c : C) (w : W) :
    χ.toDefinite c w = Part.some (χ c w) :=
  rfl

theorem isDirectlyReferential_iff (χ : Character C W E) :
    χ.IsDirectlyReferential ↔ ∀ c, IsRigid (χ.toDefinite c) :=
  forall_congr' fun _ ↦ (Part.some_injective (α := E)).isConst_comp_iff.symm

end Character
