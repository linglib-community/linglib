module

public import Linglib.Phonology.FeatureGeometry
public import Linglib.Phonology.Autosegmental.KripkeModel.Spread
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Feature geometry as an autosegmental representation

A word of segments in a feature geometry is an autosegmental representation along a tree of
tiers, `Tier node`: the timing slots at the root, the tier of the root node under them, each
class node under its parent and each feature under its node. For a specification `s`, the
representation `ofSpec node s` has a slot, a token of the root node, a token on the tier of each
node `s` bears and a token on the tier of each placed feature `s` specifies, labelled with its
value; each token has a line to the token of the tier its own hangs from. `ofWord node w`
concatenates these, as the monoid homomorphism `ofWordHom` does on the free monoid, and its
lines do not cross (`noCrossing_ofWord`). The labels its slots bear give back its segments
(`mem_melody_ofWord_iff`), and a representation in which each token has at most one line to each
lower tier is bisimilar at a slot to a segment of a word exactly when it bears there a slot,
the nodes the segment bears and the values the segment gives the placed features
(`exists_isBisimulation_ofWord_iff`).

Spreading is a change of lines. `linkNode node w a m n` spreads the node `a` from segment `m` onto
segment `n`, and `linkFeature node w f m n` a single feature, by `Autosegmental.AR.spreadTier`:
the token of segment `n` above is delinked from its own token and linked to that of segment
`m`, which the two segments then share. The result is bisimilar to the word with
`spread node a` applied at `n`, or with the one feature copied, so its slots bear what that
word's do
(`mem_melody_linkNode_iff`, `mem_melody_linkFeature_iff`): linking shares what copying duplicates.
Spreading a node crosses no line exactly when no segment strictly between the two has the node
(`noCrossing_linkNode_iff`). Spreading the root node shares a whole segment between two slots,
and every segment between blocks it.

## Implementation notes

Every segment has a slot and a root node, whether or not it specifies a placed feature. An
unplaced feature has an empty tier, hanging from the slots. The position of the token of
segment `k` on a tier is the number of earlier segments with a token there,
`Autosegmental.AR.tierOffset`.

## TODO

* Contour segments, with two tokens of one feature under one node token, and geminates, with one
  root node under two slots, as representations that no word of specifications realizes.

## References

* [G. N. Clements, *The Geometry of Phonological Features* (1985)][clements-1985]
* [E. C. Sagey, *The Representation of Features and Relations in Non-Linear Phonology*
  (1986)][sagey-1986]
-/

@[expose] public section

open Autosegmental SetRel

namespace Phonology.FeatureGeometry

universe u

variable {N F : Type*} {β : Type u}

/-- The tiers of a geometry that places the features at the nodes `node`: the timing slots, a tier
for each class node and a tier for each feature. -/
inductive Tier (node : F → Option N) where
  | slot
  | node (a : N)
  | feature (f : F)
  deriving DecidableEq, Fintype

/-- A slot and a node token carry no label, and a feature token carries its value. -/
abbrev Tiers (node : F → Option N) (β : Type u) : Tier node → Type u
  | .feature _ => β
  | _ => PUnit

instance {node : F → Option N} [DecidableEq β] : ∀ t, DecidableEq (Tiers node β t)
  | .slot => inferInstanceAs (DecidableEq PUnit)
  | .node _ => inferInstanceAs (DecidableEq PUnit)
  | .feature _ => inferInstanceAs (DecidableEq β)

variable [PartialOrder N] [OrderBot N] [PredOrder N] [DecidableEq N] (node : F → Option N)

/-- The tier a tier hangs from: the root node from the slots, another class node from its
parent, a feature from its node, and an unplaced feature from the slots; the slots are their
own. -/
def tierParent : Tier node → Tier node
  | .slot => .slot
  | .node a => if a = ⊥ then .slot else .node (Order.pred a)
  | .feature f => (node f).elim .slot .node

theorem iterate_tierParent_node (n : ℕ) (a : N) (h : Order.pred^[n] a = ⊥) :
    (tierParent node)^[n + 1] (.node a) = .slot := by
  induction n generalizing a with
  | zero =>
    have ha : a = ⊥ := h
    simp [tierParent, ha]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases ha : a = ⊥
    · subst ha
      simp only [tierParent, ite_true]
      exact Function.iterate_fixed rfl _
    · simp only [tierParent, ha, ite_false]
      exact ih _ (by rwa [Function.iterate_succ_apply] at h)

/-- The tiers form a tree with the timing slots at its root. -/
theorem isParentMap_tierParent [IsPredArchimedean N] :
    Function.IsParentMap (tierParent node) .slot where
  map_root := rfl
  exists_iterate_eq t := by
    rcases t with _ | a | f
    · exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := (bot_le (a := a)).exists_pred_iterate
      exact ⟨n + 1, iterate_tierParent_node node n a hn⟩
    · rcases h : node f with _ | a
      · exact ⟨1, by simp [tierParent, h]⟩
      · obtain ⟨n, hn⟩ := (bot_le (a := a)).exists_pred_iterate
        refine ⟨n + 2, ?_⟩
        rw [Function.iterate_succ_apply]
        simp only [tierParent, h, Option.elim_some]
        exact iterate_tierParent_node node n a hn

section Order

variable [IsPredArchimedean N] {node}

/-- A tier precedes those that hang from it, the timing slots being the least. -/
instance : PartialOrder (Tier node) := (isParentMap_tierParent node).toPartialOrder

instance : OrderBot (Tier node) := (isParentMap_tierParent node).toOrderBot

instance : PredOrder (Tier node) := (isParentMap_tierParent node).toPredOrder

instance : IsPredArchimedean (Tier node) := (isParentMap_tierParent node).isPredArchimedean

instance [DecidableEq F] : DecidableRel ((· ⋖ ·) : Tier node → Tier node → Prop) := fun _ _ ↦
  decidable_of_iff' _ Order.covBy_iff_pred_eq_and_ne_bot

@[simp] theorem Tier.bot_eq : (⊥ : Tier node) = .slot := rfl

end Order

variable [DecidableLE N] [Fintype F] [DecidableEq F]

/-- The tokens of a specification on each tier: a slot, a root node, a token for each node it
bears, and its value for each placed feature it specifies. -/
def tierWord (s : F → Option β) : ∀ t, List (Tiers node β t)
  | .slot => [PUnit.unit]
  | .node a => if a = ⊥ ∨ Bears node s a then [PUnit.unit] else []
  | .feature f => if (node f).isSome then (s f).toList else []

omit [PredOrder N] [DecidableEq F] in
theorem length_tierWord_le_one (s : F → Option β) (t : Tier node) :
    (tierWord node s t).length ≤ 1 := by
  rcases t with _ | a | f
  · simp [tierWord]
  · simp only [tierWord]
    split_ifs <;> simp
  · simp only [tierWord]
    split_ifs
    · cases s f <;> simp
    · simp

/-- The representation of one specification: its tokens, each linked to the token of the tier
its own hangs from. -/
def ofSpec (s : F → Option β) : AR (Tiers node β) :=
  AR.fromRel (tierWord node s) fun t' t _ _ ↦ tierParent node t = t' ∧ t ≠ .slot

/-- The representation of a word of specifications, those of its segments in order. -/
def ofWord (w : List (F → Option β)) : AR (Tiers node β) := (w.map (ofSpec node)).prod

/-- `ofWord` as a monoid homomorphism out of the free monoid on the specifications. -/
def ofWordHom : FreeMonoid (F → Option β) →* AR (Tiers node β) := FreeMonoid.lift (ofSpec node)

@[simp] theorem ofWordHom_ofList (w : List (F → Option β)) :
    ofWordHom node (FreeMonoid.ofList w) = ofWord node w :=
  FreeMonoid.lift_ofList _ _

theorem noCrossing_ofSpec (s : F → Option β) : (ofSpec node s).NoCrossing :=
  fun t' _ ↦ AR.isChain_lines_iff.2 fun p _ p' _ _ h₂ hlt ↦ by
    have h : p' < (tierWord node s t').length := h₂.lt_left
    have := length_tierWord_le_one node s t'
    omega

/-- The lines of a realized word do not cross. -/
theorem noCrossing_ofWord (w : List (F → Option β)) : (ofWord node w).NoCrossing :=
  AR.NoCrossing.prod fun X hX ↦ by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hX
    exact noCrossing_ofSpec node s

variable [IsPredArchimedean N]

/-- Spreading the node `a` from segment `m` onto segment `n` by a change of lines. -/
def linkNode (w : List (F → Option β)) (a : N) (m n : ℕ) : AR (Tiers node β) :=
  AR.spreadTier (ofSpec node) w (Order.pred (.node a)) (.node a) m n

/-- Spreading the feature `f` from segment `m` onto segment `n` by a change of lines. -/
def linkFeature (w : List (F → Option β)) (f : F) (m n : ℕ) : AR (Tiers node β) :=
  AR.spreadTier (ofSpec node) w (Order.pred (.feature f)) (.feature f) m n

variable {node} {w : List (F → Option β)} {s : F → Option β} {a : N} {m n k : ℕ}
  {f g : F} {b : β}

omit [IsPredArchimedean N] in
theorem word_ofSpec_node_ne_nil {c : N} :
    (ofSpec node s).word (.node c) ≠ [] ↔ c = ⊥ ∨ Bears node s c := by
  show (if c = ⊥ ∨ Bears node s c then [PUnit.unit] else []) ≠ [] ↔ _
  split_ifs with h <;> simp [h]

omit [DecidableLE N] [Fintype F] [DecidableEq F] in
theorem pred_node {c : N} (hc : c ≠ ⊥) :
    Order.pred (.node c : Tier node) = .node (Order.pred c) := by
  show tierParent node (.node c) = _
  simp only [tierParent, hc, ↓reduceIte]

omit [DecidableLE N] [Fintype F] [DecidableEq F] in
theorem pred_node_bot : Order.pred (.node ⊥ : Tier node) = .slot := by
  show tierParent node (.node ⊥) = _
  simp only [tierParent, ↓reduceIte]

omit [DecidableLE N] [Fintype F] [DecidableEq F] in
theorem pred_feature {c : N} (hc : node f = some c) :
    Order.pred (.feature f : Tier node) = .node c := by
  show tierParent node (.feature f) = _
  simp only [tierParent, hc, Option.elim_some]

omit [DecidableLE N] [Fintype F] [DecidableEq F] in
theorem pred_feature_of_eq_none (hf : node f = none) :
    Order.pred (.feature f : Tier node) = .slot := by
  show tierParent node (.feature f) = _
  simp only [tierParent, hf, Option.elim_none]

theorem word_ofSpec_parent_ne_nil {c : N}
    (h : c = ⊥ ∨ Order.pred c = ⊥ ∨ Bears node s (Order.pred c)) :
    (ofSpec node s).word (Order.pred (.node c)) ≠ [] := by
  by_cases hc : c = ⊥
  · subst hc
    rw [pred_node_bot]
    exact List.cons_ne_nil _ _
  · rw [pred_node hc]
    exact word_ofSpec_node_ne_nil.2 (h.resolve_left hc)

/-- A specification has a line from a node to the tier above exactly when it has the node. -/
theorem link_ofSpec_node_iff :
    (ofSpec node s).Link (Order.pred (.node a)) (.node a) 0 0 ↔
      a = ⊥ ∨ Bears node s a := by
  constructor
  · exact fun h ↦ word_ofSpec_node_ne_nil.1 (List.ne_nil_of_length_pos h.lt_right)
  · intro h
    refine AR.link_fromRel.2 ⟨(Order.pred_covBy_of_ne_bot (by simp)).ne,
      List.length_pos_iff.2 (word_ofSpec_parent_ne_nil ?_),
      List.length_pos_iff.2 (word_ofSpec_node_ne_nil.2 h), .inl ⟨rfl, by simp⟩⟩
    exact h.imp_right fun hb ↦ .inr (hb.of_le (Order.pred_le a))

/-- Spreading a node crosses no line exactly when no segment strictly between the two has the
node. -/
theorem noCrossing_linkNode_iff (hm : m < w.length) (hn : n < w.length)
    (hma : a = ⊥ ∨ Bears node w[m] a)
    (hna : a = ⊥ ∨ Order.pred a = ⊥ ∨ Bears node w[n] (Order.pred a)) :
    (linkNode node w a m n).NoCrossing ↔
      ∀ k (hk : k < w.length), k ∈ Set.uIoo m n → ¬ (a = ⊥ ∨ Bears node w[k] a) := by
  rw [linkNode, AR.noCrossing_spreadTier_iff (ofSpec node)
    ((Order.pred_covBy_of_ne_bot (by simp)).ne)
    (fun s ↦ length_tierWord_le_one node s _) (fun s ↦ length_tierWord_le_one node s _) hm hn
    (word_ofSpec_node_ne_nil.2 hma) (word_ofSpec_parent_ne_nil hna) (noCrossing_ofWord node w)]
  exact forall_congr' fun k ↦ forall_congr' fun hk ↦ imp_congr_right fun _ ↦
    not_congr link_ofSpec_node_iff

omit [DecidableLE N] [Fintype F] [DecidableEq F] in
/-- The node tiers at or below the tier of a node are those of the nodes it dominates. -/
theorem node_le_node_iff {c : N} : (.node a : Tier node) ≤ .node c ↔ a ≤ c := by
  obtain ⟨n, hn⟩ := (bot_le (a := c)).exists_pred_iterate
  induction n generalizing c with
  | zero =>
    obtain rfl : c = ⊥ := hn
    rw [Order.le_iff_eq_or_le_pred', pred_node_bot, ← Tier.bot_eq, le_bot_iff,
      le_bot_iff]
    simp [eq_comm]
  | succ n ih =>
    by_cases hc : c = ⊥
    · exact hc ▸ ih (Function.iterate_fixed Order.pred_bot n)
    · rw [Order.le_iff_eq_or_le_pred', pred_node hc,
        ih (by rwa [Function.iterate_succ_apply] at hn), Tier.node.injEq]
      exact Order.le_iff_eq_or_le_pred'.symm

omit [DecidableEq F] in
/-- The feature tiers below the tier of a node are those of its feature class. -/
theorem node_le_feature_iff : (.node a : Tier node) ≤ .feature f ↔ f ∈ featureClass node a := by
  rw [Order.le_iff_eq_or_le_pred', mem_featureClass]
  rcases hf : node f with _ | c
  · simp [pred_feature_of_eq_none hf, ← Tier.bot_eq]
  · simp [pred_feature hf, node_le_node_iff]

omit [DecidableLE N] [Fintype F] [DecidableEq F] in
/-- Nothing hangs below the tier of a feature. -/
theorem feature_le_iff {t : Tier node} : .feature g ≤ t ↔ t = .feature g := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h.ge⟩
  cases r with
  | zero => exact hr
  | succ r =>
    rw [Function.iterate_succ_apply'] at hr
    generalize (tierParent node)^[r] t = u at hr
    rcases u with _ | c | f
    · simp [tierParent] at hr
    · simp only [tierParent] at hr
      split_ifs at hr
    · cases h : node f <;> simp [tierParent, h] at hr

theorem link_ofSpec_parent_iff {t : Tier node} (ht : t ≠ .slot) :
    (ofSpec node s).Link (Order.pred t) t 0 0 ↔ (ofSpec node s).word t ≠ [] := by
  rcases t with _ | c | f
  · exact absurd rfl ht
  · exact link_ofSpec_node_iff.trans word_ofSpec_node_ne_nil.symm
  · refine ⟨fun h ↦ List.ne_nil_of_length_pos h.lt_right, fun h ↦ ?_⟩
    have hw : (ofSpec node s).word (.feature f) =
        if (node f).isSome then (s f).toList else [] := rfl
    rw [hw] at h
    split_ifs at h with hf
    swap
    · exact absurd rfl h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨v, hv⟩ : ∃ v, s f = some v := by
      cases hsf : s f with
      | none => rw [hsf] at h; exact absurd rfl h
      | some v => exact ⟨v, rfl⟩
    have hb : Bears node s c := bears_of_isSome hc (by rw [hv]; rfl) le_rfl
    rw [pred_feature hc]
    exact AR.link_fromRel.2 ⟨by simp, List.length_pos_iff.2 (word_ofSpec_node_ne_nil.2 (.inr hb)),
      by simp [tierWord, hf, hv], .inl ⟨by simp [tierParent, hc], by simp⟩⟩

variable [Fintype N]

omit [Fintype N] in
/-- The slot of the representation of a specification dominates the nodes the specification
bears. -/
theorem dom_ofSpec_node (s : F → Option β) {c : N} (hc : c = ⊥ ∨ Bears node s c) :
    (ofSpec node s).Dom (· ⋖ ·) (.slot, 0) (.node c, 0) := by
  obtain ⟨n, h⟩ := (bot_le (a := c)).exists_pred_iterate
  induction n generalizing c with
  | zero =>
    obtain rfl : c = ⊥ := h
    refine .single ⟨Order.covBy_iff_pred_eq_and_ne_bot.2 ⟨pred_node_bot, by simp⟩, ?_⟩
    have := (link_ofSpec_node_iff (node := node) (s := s) (a := ⊥)).2 (.inl rfl)
    rwa [pred_node_bot] at this
  | succ n ih =>
    by_cases hbot : c = ⊥
    · subst hbot
      exact ih (.inl rfl) (Function.iterate_fixed Order.pred_bot n)
    · have hb : Bears node s c := hc.resolve_left hbot
      refine (ih (.inr (hb.of_le (Order.pred_le c)))
        (by rwa [Function.iterate_succ_apply] at h)).tail
        ⟨Order.covBy_iff_pred_eq_and_ne_bot.2 ⟨pred_node hbot, by simp⟩, ?_⟩
      have := (link_ofSpec_node_iff (node := node) (s := s) (a := c)).2 (.inr hb)
      rwa [pred_node hbot] at this

theorem mem_melody_ofSpec_iff :
    b ∈ (ofSpec node s).melody 0 (.feature f) ↔ (node f).isSome ∧ s f = some b := by
  have hword : (ofSpec node s).word (.feature f) =
      if (node f).isSome then (s f).toList else [] := rfl
  constructor
  · intro h
    obtain ⟨q, -, hb⟩ := AR.mem_melody_iff_exists_dom.1 h
    rw [hword] at hb
    split_ifs at hb with hf
    · exact ⟨hf, Option.mem_toList.1 (List.mem_of_getElem? hb)⟩
    · simp at hb
  · rintro ⟨hf, hs⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hf
    have hb : Bears node s c := bears_of_isSome hc (by rw [hs]; rfl) le_rfl
    have hdown : (ofSpec node s).Down (· ⋖ ·) (.node c, 0) (.feature f, 0) :=
      ⟨Order.covBy_iff_pred_eq_and_ne_bot.2 ⟨pred_feature hc, by simp⟩,
        AR.link_fromRel.2 ⟨by simp, List.length_pos_iff.2 (word_ofSpec_node_ne_nil.2 (.inr hb)),
          by simp [tierWord, hf, hs], .inl ⟨by simp [tierParent, hc], by simp⟩⟩⟩
    exact AR.mem_melody_iff_exists_dom.2
      ⟨0, (dom_ofSpec_node s (.inr hb)).tail hdown,
        by simp [hword, hf, hs]⟩

/-- The representation of a specification bears a slot. -/
theorem mem_melody_ofSpec_slot : PUnit.unit ∈ (ofSpec node s).melody 0 .slot :=
  AR.mem_melody_iff_exists_dom.2 ⟨0, .refl, rfl⟩

/-- The slot of the representation of a specification bears the nodes the specification
bears. -/
theorem mem_melody_ofSpec_node_iff :
    PUnit.unit ∈ (ofSpec node s).melody 0 (.node a) ↔
      a = ⊥ ∨ Bears node s a := by
  constructor
  · intro h
    obtain ⟨q, -, hb⟩ := AR.mem_melody_iff_exists_dom.1 h
    exact word_ofSpec_node_ne_nil.1 (List.ne_nil_of_length_pos
      (Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.1 hb).1))
  · intro h
    have hword : (ofSpec node s).word (.node a) = [PUnit.unit] := ite_eq_left h
    exact AR.mem_melody_iff_exists_dom.2 ⟨0, dom_ofSpec_node s h, by rw [hword]; rfl⟩

/-- The labels the slots of a realized word bear give back its segments. -/
theorem mem_melody_ofWord_iff :
    b ∈ (ofWord node w).melody k (.feature f) ↔
      ∃ h : k < w.length, (node f).isSome ∧ w[k] f = some b :=
  (AR.mem_melody_prod_map (ofSpec node) fun _ ↦ rfl).trans
    (exists_congr fun _ ↦ mem_melody_ofSpec_iff)

/-- A slot of a representation in which each token has at most one line to each lower tier is
bisimilar to a segment of a word exactly when it bears a slot, the nodes the segment bears and
the values the segment gives the placed features. -/
theorem exists_isBisimulation_ofWord_iff {X : AR (Tiers node β)}
    (hX : X.IsFunctional) {k' : ℕ} (hk' : k' < w.length) :
    (∃ r, (X.toKripkeModel).IsBisimulation
        ((ofWord node w).toKripkeModel) r ∧ (.slot, k) ~[r] (.slot, k')) ↔
      PUnit.unit ∈ X.melody k .slot ∧
      (∀ a, PUnit.unit ∈ X.melody k (.node a) ↔ a = ⊥ ∨ Bears node w[k'] a) ∧
      ∀ f b, b ∈ X.melody k (.feature f) ↔ (node f).isSome ∧ w[k'] f = some b :=
  (AR.exists_isBisimulation_prod_map_iff (ofSpec node) hX
    (fun s t ↦ length_tierWord_le_one node s t) (fun _ ↦ rfl) hk').trans
    ⟨fun h ↦ ⟨(h .slot PUnit.unit).2 mem_melody_ofSpec_slot,
        fun a ↦ (h (.node a) PUnit.unit).trans mem_melody_ofSpec_node_iff,
        fun f b ↦ (h (.feature f) b).trans mem_melody_ofSpec_iff⟩,
      fun ⟨h₀, h₁, h₂⟩ t b ↦ by
        rcases t with _ | a | f
        · exact iff_of_true h₀ mem_melody_ofSpec_slot
        · exact (h₁ a).trans mem_melody_ofSpec_node_iff.symm
        · exact (h₂ f b).trans mem_melody_ofSpec_iff.symm⟩

/-- Spreading a node by a change of lines gives each slot the feature values of spreading it by
a change of values. -/
theorem mem_melody_linkNode_iff (hm : m < w.length) (hn : n < w.length)
    (hma : a = ⊥ ∨ Bears node w[m] a)
    (hna : a = ⊥ ∨ Order.pred a = ⊥ ∨ Bears node w[n] (Order.pred a)) :
    b ∈ (linkNode node w a m n).melody k (.feature f) ↔
      b ∈ (ofWord node (w.set n (spread node a w[m] w[n]))).melody k
        (.feature f) := by
  refine AR.mem_melody_spreadTier_iff (ofSpec node) (by simp)
    (fun s t ↦ length_tierWord_le_one node s t) (fun _ ↦ rfl)
    (fun s t ht ↦ link_ofSpec_parent_iff ht) hm hn (word_ofSpec_node_ne_nil.2 hma)
    (word_ofSpec_parent_ne_nil hna) ?_ ?_
  · rintro (_ | c | g) hb
    · exact absurd (le_bot_iff.1 hb) (by simp)
    · exact if_congr (or_congr_right (bears_spread_of_le (node_le_node_iff.1 hb))) rfl rfl
    · show (if (node g).isSome then (spread node a w[m] w[n] g).toList else []) =
        if (node g).isSome then (w[m] g).toList else []
      rw [spread_of_mem (node_le_feature_iff.1 hb)]
  · rintro (_ | c | g) hb
    · rfl
    · have hac : ¬ a ≤ c := fun h ↦ hb (node_le_node_iff.2 h)
      by_cases hca : c ≤ a
      · have hne : a ≠ ⊥ := fun h ↦ hac (h ▸ bot_le)
        have hlt : c < a := lt_of_le_of_ne hca fun h ↦ hac h.ge
        have h₁ : c = ⊥ ∨ Bears node (spread node a w[m] w[n]) c :=
          .inr (((bears_spread_of_le le_rfl).2 (hma.resolve_left hne)).of_le hca)
        have h₂ : c = ⊥ ∨ Bears node w[n] c := by
          rcases hna.resolve_left hne with hp | hp
          · exact .inl (le_bot_iff.1 (hp ▸ Order.le_pred_of_lt hlt))
          · exact .inr (hp.of_le (Order.le_pred_of_lt hlt))
        exact if_congr (iff_of_true h₁ h₂) rfl rfl
      · exact if_congr (or_congr_right (bears_spread_of_incompRel ⟨hac, hca⟩)) rfl rfl
    · have hg : g ∉ featureClass node a := fun h ↦ hb (node_le_feature_iff.2 h)
      show (if (node g).isSome then (spread node a w[m] w[n] g).toList else []) =
        if (node g).isSome then (w[n] g).toList else []
      rw [spread_of_notMem hg]

/-- Spreading a feature by a change of lines gives each slot the feature values of copying its
value. -/
theorem mem_melody_linkFeature_iff (hm : m < w.length) (hn : n < w.length) (hg : (node g).isSome)
    (hmg : (w[m] g).isSome) (hng : ∀ c ∈ node g, c = ⊥ ∨ Bears node w[n] c) :
    b ∈ (linkFeature node w g m n).melody k (.feature f) ↔
      b ∈ (ofWord node (w.set n (Function.update w[n] g (w[m] g)))).melody k
        (.feature f) := by
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.1 hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hmg
  refine AR.mem_melody_spreadTier_iff (ofSpec node) (by simp)
    (fun s t ↦ length_tierWord_le_one node s t) (fun _ ↦ rfl)
    (fun s t ht ↦ link_ofSpec_parent_iff ht) hm hn ?_ ?_ ?_ ?_
  · show (if (node g).isSome then (w[m] g).toList else []) ≠ []
    simp [hg, hv]
  · rw [pred_feature hc₀]
    exact word_ofSpec_node_ne_nil.2 (hng c₀ hc₀)
  · intro t hb
    obtain rfl := feature_le_iff.1 hb
    show (if (node g).isSome then (Function.update w[n] g (w[m] g) g).toList else []) =
      if (node g).isSome then (w[m] g).toList else []
    rw [Function.update_self]
  · rintro (_ | c | f') hb
    · rfl
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro (h | ⟨f', hf', hs⟩)
        · exact .inl h
        · by_cases hfg : f' = g
          · subst hfg
            have hle := le_of_mem_featureClass hf' hc₀
            rcases hng c₀ hc₀ with h | h
            · exact .inl (le_bot_iff.1 (h ▸ hle))
            · exact .inr (h.of_le hle)
          · exact .inr ⟨f', hf', by rwa [Function.update_of_ne hfg] at hs⟩
      · rintro (h | ⟨f', hf', hs⟩)
        · exact .inl h
        · by_cases hfg : f' = g
          · subst hfg
            exact .inr ⟨_, hf', by rw [Function.update_self, hv]; rfl⟩
          · exact .inr ⟨f', hf', by rwa [Function.update_of_ne hfg]⟩
    · have hfg : f' ≠ g := fun h ↦ hb (h ▸ le_rfl)
      show (if (node f').isSome then (Function.update w[n] g (w[m] g) f').toList else []) =
        if (node f').isSome then (w[n] f').toList else []
      rw [Function.update_of_ne hfg]

end Phonology.FeatureGeometry
