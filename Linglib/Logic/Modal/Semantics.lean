module

public import Linglib.Logic.Modal.Bisimulation
public import Linglib.Logic.Propositional.Basic

/-!
# Truth in a Kripke model

The operators of a modal language are each necessity or possibility for one of its modalities, and
its connectives are truth functions. Given what each operator and each connective stands for, a
Kripke model interprets the propositional formulas over them in the propositions about its worlds,
and a formula is true at a world when its value holds there.

Worlds related by a bisimulation satisfy the same formulas. For one formula it is enough that
related worlds agree on the atoms that occur in it and that the two conditions hold for the
modalities of the operators that occur in it.

## Main definitions

* `ModalLogic.Operator`: necessity or possibility for a modality.
* `ModalLogic.interpretation`: the interpretation of a modal language in the propositions about
  the worlds of a frame.
* `ModalLogic.KripkeModel.Sat`: truth of a formula at a world.

## Main results

* `ModalLogic.KripkeModel.sat_iff_of_comp_subset`: truth of a formula is invariant under a relation
  that is a bisimulation for what occurs in it.
* `ModalLogic.KripkeModel.IsBisimulation.sat_iff`: truth is invariant under bisimulation.

## Implementation notes

Languages differ in which operators are primitive. In [hintikka-1962] both the necessity and the
possibility of a modality are. In [von-kutschera-1997] only the necessity is, and the axioms do not
relate it to a primitive possibility. The operators `O` of a language are therefore any type, with
a map `r : O → Operator ι` that says what each stands for.

## References

* [blackburn-derijke-venema-2001]
* [hintikka-1962]
* [von-kutschera-1997]
-/

@[expose] public section

namespace ModalLogic

open SetRel

variable {ι W W' O B Atom : Type*}

/-- An operator of a modal language is the necessity or the possibility of a modality. -/
inductive Operator (ι : Type*)
  /-- The necessity of `i`. -/
  | box (i : ι)
  /-- The possibility of `i`. -/
  | diamond (i : ι)
  deriving DecidableEq

/-- The modality of an operator. -/
def Operator.modality : Operator ι → ι
  | .box i => i
  | .diamond i => i

/-- The operation on propositions that an operator stands for in a frame. -/
def Operator.eval (R : ι → SetRel W W) : Operator ι → (W → Prop) → W → Prop
  | .box i => □[R i]
  | .diamond i => ◇[R i]

instance [Fintype W] (R : ι → SetRel W W) [∀ i w v, Decidable (w ~[R i] v)] (p : W → Prop)
    [DecidablePred p] : ∀ o : Operator ι, DecidablePred (o.eval R p)
  | .box i, w => inferInstanceAs (Decidable (□[R i] p w))
  | .diamond i, w => inferInstanceAs (Decidable (◇[R i] p w))

/-- The interpretation of a modal language in the propositions about the worlds of a frame `R`,
where the operator `o` stands for `r o` and the connective `b` for the truth function `c b`. -/
def interpretation (R : ι → SetRel W W) (r : O → Operator ι) (c : B → Prop → Prop → Prop) :
    Propositional.Interpretation O B (W → Prop) where
  neg p w := ¬ p w
  op o := (r o).eval R
  bin b p q w := c b (p w) (q w)

namespace KripkeModel

variable (M : KripkeModel ι W Atom) {M' : KripkeModel ι W' Atom} {Z : SetRel W W'}
  (r : O → Operator ι) (c : B → Prop → Prop → Prop)

/-- `M.Sat r c φ w` says that `φ` is true at the world `w` of `M`, where the operators stand for
`r` and the connectives for `c`. -/
def Sat (φ : Propositional.Formula O B Atom) : W → Prop :=
  φ.eval (interpretation M.rel r c) M.val

/-- Truth is decidable over finitely many worlds. -/
instance decidableSat [Fintype W] [∀ i w v, Decidable (w ~[M.rel i] v)]
    [∀ p, DecidablePred (M.val p)] [∀ b (p q : Bool), Decidable (c b p q)] :
    ∀ φ : Propositional.Formula O B Atom, DecidablePred (M.Sat r c φ)
  | .atom p, w => inferInstanceAs (Decidable (M.val p w))
  | .neg φ, w => @instDecidableNot _ (decidableSat φ w)
  | .op o φ, w =>
    have := decidableSat φ
    inferInstanceAs (Decidable ((r o).eval M.rel (M.Sat r c φ) w))
  | .bin b φ ψ, w =>
    have := decidableSat φ w
    have := decidableSat ψ w
    decidable_of_iff (c b (decide (M.Sat r c φ w) = true) (decide (M.Sat r c ψ w) = true)) <| by
      rw [decide_eq_true_eq, decide_eq_true_eq]; rfl

variable {M r c}

/-- Worlds related by a relation that is a bisimulation for the operators occurring in a formula,
and that respects the atoms occurring in it, agree on the formula. -/
theorem sat_iff_of_comp_subset (φ : Propositional.Formula O B Atom)
    (hV : ∀ p ∈ φ.atoms, ∀ ⦃w w'⦄, w ~[Z] w' → (M.val p w ↔ M'.val p w'))
    (forth : ∀ o ∈ φ.operators, Z.inv ○ M.rel (r o).modality ⊆ M'.rel (r o).modality ○ Z.inv)
    (back : ∀ o ∈ φ.operators, Z ○ M'.rel (r o).modality ⊆ M.rel (r o).modality ○ Z)
    ⦃w : W⦄ ⦃w' : W'⦄ (h : w ~[Z] w') : M.Sat r c φ w ↔ M'.Sat r c φ w' := by
  refine Propositional.Formula.eval_rel_of_mem
    (R := fun (p : W → Prop) (p' : W' → Prop) ↦ ∀ ⦃w w'⦄, w ~[Z] w' → (p w ↔ p' w'))
    (fun _ _ hp _ _ h ↦ not_congr (hp h))
    (fun b _ _ hp _ _ hq _ _ h ↦ iff_of_eq (congrArg₂ (c b) (propext (hp h)) (propext (hq h))))
    φ (fun o ho p p' hp w w' h ↦ ?_) hV h
  specialize forth o ho
  specialize back o ho
  change (r o).eval M.rel p w ↔ (r o).eval M'.rel p' w'
  generalize r o = m at forth back ⊢
  cases m
  exacts [box_iff_of_comp_subset forth back hp h, diamond_iff_of_comp_subset forth back hp h]

/-- Worlds related by a bisimulation satisfy the same formulas. -/
theorem IsBisimulation.sat_iff (hZ : M.IsBisimulation M' Z) (φ : Propositional.Formula O B Atom)
    ⦃w : W⦄ ⦃w' : W'⦄ (h : w ~[Z] w') : M.Sat r c φ w ↔ M'.Sat r c φ w' :=
  sat_iff_of_comp_subset φ (fun p _ _ _ h ↦ hZ.val_iff h p) (fun _ _ ↦ hZ.inv_comp_rel_subset _)
    (fun _ _ ↦ hZ.comp_rel_subset _) h

end KripkeModel

end ModalLogic
