module

public import Linglib.Semantics.Alternatives.WithAlternatives

/-!
# Contrastive topic

In *FRED ate the BEANS*, with a contrastive topic on *Fred* and a focus on *the beans*, there are
two layers of alternatives. For each alternative to the topic, the focus evokes a set of
propositions: that Fred ate the beans, that he ate the eggplant, and so on, and likewise for Mary.
The *contrastive-topic value* of the sentence is the set of these sets.

A meaning with both layers is a meaning whose values are themselves meanings with alternatives, the
topic alternatives outside and the focus alternatives inside. A constituent `m` with no topic in it
enters as `pure m`, and a contrastive topic with the alternatives of `m` enters as `pure <$> m`.
Two constituents compose by `map₂ (map₂ f)`. Forgetting which layer an alternative belongs to is
the multiplication `joinM` of the monad, and it gives back the ordinary alternatives.

## Main definitions

* `WithAlternatives.contrastiveTopicValue`: the contrastive-topic value.

## Main results

* `WithAlternatives.contrastiveTopicValue_map₂`: the value of a complex expression is computed from
  the values of its parts.
* `WithAlternatives.sUnion_contrastiveTopicValue`: the union of the value is the set of ordinary
  alternatives.

## References

* [buring-2003]
-/

@[expose] public section

namespace WithAlternatives

universe u

/-- The contrastive-topic value of a meaning with two layers of alternatives is the set of the inner
sets of alternatives, one for each outer alternative ([buring-2003] (52)). -/
def contrastiveTopicValue {α : Type*} (m : WithAlternatives (WithAlternatives α)) : Set (Set α) :=
  alternatives '' m.alternatives

@[simp] theorem contrastiveTopicValue_pure {α : Type u} (m : WithAlternatives α) :
    contrastiveTopicValue (pure m) = {m.alternatives} := by
  rw [contrastiveTopicValue, alternatives_pure, Set.image_singleton]

@[simp] theorem contrastiveTopicValue_map {α β : Type u} (f : α → WithAlternatives β)
    (m : WithAlternatives α) :
    contrastiveTopicValue (f <$> m) = (fun a ↦ (f a).alternatives) '' m.alternatives := by
  ext
  simp [contrastiveTopicValue]

@[simp] theorem contrastiveTopicValue_map₂ {α β γ : Type*} (f : α → β → γ)
    (m : WithAlternatives (WithAlternatives α)) (n : WithAlternatives (WithAlternatives β)) :
    contrastiveTopicValue (map₂ (map₂ f) m n) =
      Set.image2 (Set.image2 f) m.contrastiveTopicValue n.contrastiveTopicValue := by
  simp [contrastiveTopicValue, Set.image_image2, Set.image2_image_left, Set.image2_image_right]

theorem sUnion_contrastiveTopicValue {α : Type u} (m : WithAlternatives (WithAlternatives α)) :
    ⋃₀ m.contrastiveTopicValue = (joinM m).alternatives := by
  ext
  simp [contrastiveTopicValue, joinM, alternatives_bind]

end WithAlternatives
