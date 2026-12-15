module

public import Linglib.Logic.Modal.Definability
public import Linglib.Semantics.Modality.ConversationalBackground.Basic

/-!
# Factual modality

A modal can take its domain from a thing, its *anchor*, in two ways. If the anchor has content, the
domain may be the worlds compatible with that content. Any anchor gives in addition a domain of
worlds like its own: those that contain a counterpart of it. What is necessary in this sense, given
a glass, is what holds wherever there is a glass like it.

Let `w a` be the world that the anchor `a` is part of and let `C` relate things to their
counterparts. A world contains a counterpart of `a` when it is reached from `a` by `C` followed by
`w`, so the domain of factual modality is the composite relation `C ○ w.graph`. Further facts about
the anchor and its circumstances can narrow the domain. They are given by a conversational
background `F`, where `F a` is the set of facts retained from the world of `a`, and `domain w C F`
is the intersection of the composite with the accessibility relation of `F`.

With no facts retained, a proposition is necessary at `a` exactly when it is true at the world of
every counterpart of `a`. Retaining more facts leaves fewer worlds. If everything is its own
counterpart, then what is necessary at an anchor is true at the world of the anchor, for every
proposition and every anchor, exactly when the retained facts are all true there.

## Main definitions

* `Counterpart.domain`: the relation between an anchor and the worlds that contain a counterpart of
  it and where the retained facts hold.

## Main results

* `Counterpart.box_domain_bot_iff`: what is necessary at an anchor, no facts being retained, is what
  is true at the world of each of its counterparts.
* `Counterpart.domain_subset_domain`: the domain shrinks as more facts are retained.
* `Counterpart.box_domain_le_iff`: what is necessary at an anchor is true at its world iff the
  retained facts are.

## Implementation notes

A thing is part of one world, as in counterpart theory, so the world of a thing is a function of it.
The retained facts are not required to be facts. That they are is a hypothesis of the theorems that
need it, and for a reflexive counterpart relation it is equivalent to the domain containing the
world of the anchor.

## References

* [kratzer-2013]
* [hacquard-2010]
-/

@[expose] public section

namespace Counterpart

open ModalLogic
open scoped SetRel

variable {α W : Type*} {w : α → W} {C C' : SetRel α α} {F F' : ConversationalBackground α W}
    {a : α} {v : W}

/-- The domain of factual modality relates `a` to the worlds that contain a counterpart of `a` and
that are accessible from `a` under the background `F` of retained facts. -/
def domain (w : α → W) (C : SetRel α α) (F : ConversationalBackground α W) : SetRel α W :=
  (C ○ w.graph) ∩ F.accessible

theorem mem_domain : a ~[domain w C F] v ↔ (∃ b, a ~[C] b ∧ w b = v) ∧ ∀ p ∈ F a, v ∈ p := .rfl

theorem domain_bot : domain w C ⊥ = C ○ w.graph :=
  Set.inter_eq_left.2 fun ⟨a, v⟩ _ ↦ ConversationalBackground.accessible_bot a v

@[gcongr]
theorem domain_subset_domain (hC : C ⊆ C') (hF : F' ≤ F) : domain w C F ⊆ domain w C' F' :=
  fun ⟨a, _⟩ ⟨⟨b, hb, hv⟩, h⟩ ↦ ⟨⟨b, hC hb, hv⟩, fun p hp ↦ h p (hF a hp)⟩

/-- With no facts retained, a proposition is necessary at `a` exactly when it is true at the world
of every counterpart of `a`. -/
theorem box_domain_bot_iff {p : W → Prop} :
    □[domain w C ⊥] p a ↔ ∀ b, a ~[C] b → p (w b) := by
  rw [domain_bot, box_comp, box_graph]
  rfl

/-- The domain contains the world of every anchor exactly when the retained facts are true there. -/
theorem graph_subset_domain_iff [C.IsRefl] :
    w.graph ⊆ domain w C F ↔ F.IsRealistic w := by
  rw [domain, Set.subset_inter_iff, ← ConversationalBackground.isRealistic_iff_graph_subset]
  exact and_iff_right fun ⟨a, _⟩ ha ↦ ⟨a, C.rfl, ha⟩

/-- What is necessary at an anchor is true at its world, for every proposition, exactly when the
retained facts are true there. -/
theorem box_domain_le_iff [C.IsRefl] :
    (∀ p, □[domain w C F] p ≤ p ∘ w) ↔ F.IsRealistic w :=
  box_le_comp_iff.trans graph_subset_domain_iff

end Counterpart
