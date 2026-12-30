module

public import Mathlib.Data.Set.Basic

/-!
# Supported alternatives

An information state is a set of worlds `s`, such as what a speaker believes or what is permitted.
It *supports* the alternatives that are true throughout it. Where the alternatives are the answers
to a question and `s` is a single world, these are the true answers.

## Main definitions

* `Alternatives.supported`: the alternatives true throughout an information state.
-/

@[expose] public section

namespace Alternatives

variable {W : Type*} {H : Set (Set W)} {s p : Set W}

/-- The members of `H` that an information state `s` supports, those true throughout `s`. -/
def supported (H : Set (Set W)) (s : Set W) : Set (Set W) := {p ∈ H | s ⊆ p}

@[simp] theorem mem_supported : p ∈ supported H s ↔ p ∈ H ∧ s ⊆ p := Iff.rfl

end Alternatives
