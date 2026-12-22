/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Agreement.Features
public import Linglib.Syntax.Minimalist.Probe.Valuation

/-!
# Nominals as goals of φ-probes

The goals of a φ-probe are nominals. The bundle of a nominal has a checking slot at each agreement
feature. It carries the nominal's φ-features, and the nominal is active, visible to Agree, when the
slot for its case is unvalued.

## Main definitions

* `Minimalist.FeatureBundle.agreement`: the agreement features a bundle has values for.
* `Minimalist.FeatureBundle.nominal`: the bundle of a nominal with given φ-features and case slot.
* `Minimalist.FeatureBundle.IsActive`: a bundle whose case slot is unvalued.

## References

* [chomsky-2000]
-/

@[expose] public section

namespace Minimalist

namespace FeatureBundle

/-- The agreement features of a bundle, with no value at a feature that is absent or unvalued. -/
def agreement (b : FeatureBundle Agreement.Feature.Value) : Agreement.Features :=
  fun d ↦ (b d).value?

/-- The bundle of a nominal with φ-features `c` and case slot `k`, absent at every other feature
that `c` leaves unspecified. -/
def nominal (c : Agreement.Features) (k : FeatureSlot Case) :
    FeatureBundle Agreement.Feature.Value :=
  Function.update (fun d ↦ .ofOption (c d)) .case k

/-- A bundle is active when its case slot is unvalued. -/
def IsActive (b : FeatureBundle Agreement.Feature.Value) : Prop := b .case = .unvalued

instance (b : FeatureBundle Agreement.Feature.Value) : Decidable b.IsActive :=
  inferInstanceAs (Decidable (_ = _))

theorem agreement_update (b : FeatureBundle Agreement.Feature.Value) (d : Agreement.Feature)
    (s : FeatureSlot d.Value) :
    agreement (Function.update b d s) = Function.update b.agreement d s.value? :=
  funext fun d' ↦ Function.apply_update (fun _ ↦ FeatureSlot.value?) b d s d'

variable {c : Agreement.Features} {k : FeatureSlot Case}

@[simp] theorem nominal_case : nominal c k .case = k := Function.update_self ..

@[simp] theorem isActive_nominal : (nominal c k).IsActive ↔ k = .unvalued := by
  simp [IsActive]

@[simp] theorem agreement_nominal :
    (nominal c k).agreement = Function.update c .case k.value? := by
  rw [nominal, agreement_update]
  exact congrArg (Function.update · _ _) (funext fun d ↦ FeatureSlot.value?_ofOption (c d))

theorem update_case_nominal (k' : FeatureSlot Case) :
    Function.update (nominal c k) .case k' = nominal c k' :=
  Function.update_idem ..

end FeatureBundle

end Minimalist
