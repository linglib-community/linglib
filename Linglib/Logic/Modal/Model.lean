module

public import Mathlib.Basic.Rel

/-!
# Kripke models

A Kripke model gives each modality a relation between worlds, along which it is necessity or
possibility (`□[M.rel i]`, `◇[M.rel i]`), and each atom the worlds at which it is true.

## References

* [kripke-1963]
* [blackburn-derijke-venema-2001]
-/

@[expose] public section

namespace ModalLogic

/-- A *Kripke model* over worlds `W` has an accessibility relation for each modality in `ι` and a
valuation of the atoms. -/
structure KripkeModel (ι W Atom : Type*) where
  /-- `rel i` is the accessibility relation of the modality `i`. -/
  rel : ι → SetRel W W
  /-- `val p w` says that the atom `p` is true at the world `w`. -/
  val : Atom → W → Prop

end ModalLogic
