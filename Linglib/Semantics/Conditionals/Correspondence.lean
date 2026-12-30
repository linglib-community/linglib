module

public import Linglib.Semantics.Conditionals.VariablyStrict
public import Linglib.Logic.Nonmonotonic.Selection.Rational

/-!
# Conditions on orderings and the principles they validate

Theories of the variably strict conditional differ in what they require of the ordering of worlds.
Each requirement corresponds to a principle of the logic of conditionals, which holds for every
antecedent and consequent if and only if the ordering meets the requirement.

* Weak centering: modus ponens.
* Centering: *p and q* entails *if p, q*.
* The Limit Assumption: the consequents of an antecedent are closed under arbitrary conjunction.
* Stalnaker's Assumption: conditional excluded middle.
* Comparability: rational monotonicity.
* Local uniformity, that the worlds accessible from a world have the same accessible worlds as it
  has: what is necessary or possible is necessarily so.
* Local absoluteness, that they also have the same ordering: the conditionals that are true or false
  are necessarily so.

Every ordering validates the rules of system P.

## Main definitions

* `IsWeaklyCentered`, `IsCentered`: every world is at least as close to itself as any other, or
  strictly closer.
* `StalnakerAssumption`: each possible antecedent has exactly one closest world.

## Main results

* `variablyStrictImp_subset_materialImp_iff`, `closestImp_subset_materialImp_iff`: modus ponens.
* `inter_subset_variablyStrictImp_iff`: conjunctive sufficiency.
* `forall_mem_variablyStrictImp_of_sInter_subset_iff`: the Limit Assumption.
* `stalnakerAssumption_iff_forall_mem_or_compl`: conditional excluded middle.
* `isRational_variablyStrictImp_iff`: rational monotonicity.
* `stalnakerAssumption_iff`: Stalnaker's Assumption says that the preorder well-orders the
  accessible worlds.
* `isPreferential_variablyStrictImp`: system P.
* `forall_strictImp_persists_iff`: local uniformity.
* `forall_variablyStrictImp_persists_iff`: local absoluteness.

## Implementation notes

The centering classes are stated over all worlds, as Lewis states them with every world accessible.
The correspondences restrict them to the accessible worlds.

Lewis also considers uniformity and absoluteness proper, which compare every two worlds. They
validate the same sentences as the local conditions, so no principle corresponds to them. He states
absoluteness as identity of the systems of spheres and its principle with comparative possibility.
Here the principle is stated with the conditional, and the condition with the strict ordering of the
accessible worlds, which is all that the conditional depends on.

## References

* [lewis-1973b]
* [lewis-1981]
* [stalnaker-1968]
* [stalnaker-1981]
* [burgess-1981]
* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Conditional

open scoped Filter

variable {I W : Type*}

/-! ### Centering -/

section Centering

variable {ord : W → Preorder W} {access : W → Set W} {p q : Set W} {w : W}

/-- A family of preorders is **weakly centered** if every world is at least as close to itself as
any world is. -/
class IsWeaklyCentered (ord : W → Preorder W) : Prop where
  le (ord) : ∀ w v : W, (ord w).le w v

/-- A family of preorders is **centered** if every world is strictly closer to itself than any other
world is. -/
class IsCentered (ord : W → Preorder W) : Prop where
  lt (ord) : ∀ w v : W, w ≠ v → (ord w).lt w v

/-- A centered family is weakly centered. -/
instance (priority := 100) [IsCentered ord] : IsWeaklyCentered ord where
  le w v := by
    let := ord w
    rcases eq_or_ne w v with rfl | h
    exacts [le_rfl, (IsCentered.lt ord w v h).le]

theorem IsCentered.not_le (ord : W → Preorder W) [IsCentered ord] {w v : W} (h : w ≠ v) :
    ¬ (ord w).le v w :=
  let := ord w
  (IsCentered.lt ord w v h).not_ge

theorem minimals_eq_singleton [IsCentered ord] (hw : w ∈ p) : (ord w).minimals p = {w} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨hw, fun u _ _ ↦ IsWeaklyCentered.le ord w u⟩, fun u hu ↦ ?_⟩
  by_contra hne
  exact IsCentered.not_le ord (Ne.symm hne) (hu.2 hw (IsWeaklyCentered.le ord w u))

/-- Modus ponens holds for the variably strict conditional when every world is accessible from
itself and the family is weakly centered, [lewis-1973b]'s condition (W). -/
theorem variablyStrictImp_subset_materialImp [IsWeaklyCentered ord] (hr : ∀ w, w ∈ access w) :
    variablyStrictImp access ord p q ⊆ materialImp p q := fun w h hp ↦
  let ⟨v, _, _, hvq⟩ := h w ⟨hr w, hp⟩
  hvq w ⟨hr w, hp⟩ (IsWeaklyCentered.le ord w v)

/-- Modus ponens for the variably strict conditional defines the pairs in which every world is
accessible from itself and no accessible world is strictly closer to it than itself. -/
theorem variablyStrictImp_subset_materialImp_iff :
    (∀ p q, variablyStrictImp access ord p q ⊆ materialImp p q) ↔
      ∀ w, w ∈ access w ∧ ∀ v ∈ access w, (ord w).le v w → (ord w).le w v := by
  refine ⟨fun h w ↦ ?_, fun h p q w hw hp ↦ ?_⟩
  · have hw : w ∈ access w := by_contra fun hw ↦
      h {w} ∅ (fun u hu ↦ absurd (by obtain ⟨hu, rfl⟩ := hu; exact hu) hw) rfl
    refine ⟨hw, fun v hv hvw ↦ by_contra fun hwv ↦ ?_⟩
    have key : w ∈ variablyStrictImp access ord {w, v} {v} := by
      rintro u hu
      refine ⟨v, ⟨hv, .inr rfl⟩, ?_, ?_⟩
      · rcases hu.2 with rfl | rfl
        exacts [hvw, (ord w).le_refl _]
      · rintro x ⟨-, rfl | rfl⟩ hx
        exacts [absurd hx hwv, rfl]
    exact hwv (h {w, v} {v} key (Set.mem_insert w _) ▸ (ord w).le_refl w)
  · obtain ⟨v, hv, hvw, hvq⟩ := hw w ⟨(h w).1, hp⟩
    exact hvq w ⟨(h w).1, hp⟩ ((h w).2 v hv.1 hvw)

/-- Modus ponens holds for the conditional of the closest worlds on a weakly centered family. -/
theorem closestImp_subset_materialImp [IsWeaklyCentered ord] :
    closestImp ord p q ⊆ materialImp p q :=
  selectionImp_subset_materialImp fun w hw ↦ ⟨hw, fun u _ _ ↦ IsWeaklyCentered.le ord w u⟩

/-- Modus ponens holds for the conditional of the closest worlds if and only if no world is strictly
closer to a world than the world itself. -/
theorem closestImp_subset_materialImp_iff :
    (∀ p q, closestImp ord p q ⊆ materialImp p q) ↔
      ∀ w v, (ord w).le v w → (ord w).le w v := by
  refine ⟨fun h w v hvw ↦ by_contra fun hwv ↦ ?_,
    fun h p q w hw hp ↦ hw ⟨hp, fun u _ huw ↦ h w u huw⟩⟩
  have hmin : (ord w).minimals {w, v} ⊆ {v} := by
    rintro u ⟨rfl | rfl, hu⟩
    exacts [absurd (hu (.inr rfl) hvw) hwv, rfl]
  exact hwv (h {w, v} {v} hmin (Set.mem_insert w _) ▸ (ord w).le_refl w)

/-- Conjunctive sufficiency, that *p and q* entails *if p, q*, defines the pairs in which a world
with another world accessible is accessible from itself and strictly closer to itself than every
other accessible world. -/
theorem inter_subset_variablyStrictImp_iff :
    (∀ p q, p ∩ q ⊆ variablyStrictImp access ord p q) ↔
      ∀ w, ∀ v ∈ access w, v ≠ w → w ∈ access w ∧ (ord w).lt w v := by
  refine ⟨fun h w v hv hne ↦ ?_, fun h p q w ⟨hp, hq⟩ ↦ ?_⟩ <;> let := ord w
  · have hw : w ∈ variablyStrictImp access ord {w, v} {w} := h _ _ ⟨.inl rfl, rfl⟩
    obtain ⟨x, ⟨hx, hxp⟩, hxv, hall⟩ := hw v ⟨hv, .inr rfl⟩
    obtain rfl : x = w := hall x ⟨hx, hxp⟩ le_rfl
    exact ⟨hx, lt_of_le_not_ge hxv fun hvx ↦ hne (hall v ⟨hv, .inr rfl⟩ hvx)⟩
  · have key (z) (hz : z ∈ access w) (hzw : z ≤ w) : z = w :=
      by_contra fun hne ↦ (h w z hz hne).2.not_ge hzw
    rintro u ⟨hu, hup⟩
    rcases eq_or_ne u w with rfl | hne
    · exact ⟨u, ⟨hu, hup⟩, le_rfl, fun z hz hzu ↦ key z hz.1 hzu ▸ hq⟩
    · exact ⟨w, ⟨(h w u hu hne).1, hp⟩, (h w u hu hne).2.le, fun z hz hzu ↦ key z hz.1 hzu ▸ hq⟩

/-- Conjunctive sufficiency holds on a centered family, [lewis-1973b]'s condition (C). -/
theorem inter_subset_variablyStrictImp [IsCentered ord] (hr : ∀ w, w ∈ access w) :
    p ∩ q ⊆ variablyStrictImp access ord p q :=
  inter_subset_variablyStrictImp_iff.2
    (fun w v _ hne ↦ ⟨hr w, IsCentered.lt ord w v hne.symm⟩) p q

end Centering

/-! ### The Limit Assumption and Stalnaker's Assumption

[lewis-1973b]'s Limit Assumption for an antecedent says that every accessible antecedent-world has a
closest one at least as close; for every antecedent it says that the strict order is well founded
on the accessible worlds. Stalnaker's Assumption adds that the closest one is unique. -/

section Limit

variable {access : I → Set W} {ord : I → Preorder W} {p : Set W} {i : I}

/-- An antecedent satisfies the Limit Assumption exactly when any proposition that follows from a
set, possibly infinite, of its consequents is one of its consequents: the consequence principle
that [stalnaker-1981] pairs with the assumption. -/
theorem forall_mem_variablyStrictImp_of_sInter_subset_iff :
    (∀ (Γ : Set (Set W)) (q : Set W), ⋂₀ Γ ⊆ q →
        (∀ r ∈ Γ, i ∈ variablyStrictImp access ord p r) → i ∈ variablyStrictImp access ord p q) ↔
      @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p)) :=
  Filter.forall_mem_atBotOn_of_sInter_subset_iff

/-- Stalnaker's Assumption at `i`: an antecedent true at some accessible world has exactly one
closest accessible antecedent-world ([lewis-1973b] §3.4). -/
def StalnakerAssumption (access : I → Set W) (ord : I → Preorder W) (i : I) : Prop :=
  ∀ p : Set W, (access i ∩ p).Nonempty → ∃ v, (ord i).minimals (access i ∩ p) = {v}

/-- Stalnaker's Assumption implies the Limit Assumption for every antecedent. -/
theorem StalnakerAssumption.wellFoundedOn (h : StalnakerAssumption access ord i) :
    (access i).WellFoundedOn (ord i).lt :=
  Preorder.wellFoundedOn_lt_iff.2 fun t ht hne ↦ by
    obtain ⟨v, hv⟩ := h t (by rwa [Set.inter_eq_right.2 ht])
    exact ⟨v, by rw [Set.inter_eq_right.2 ht] at hv; exact hv ▸ rfl⟩

/-- Stalnaker's Assumption holds exactly when the preorder well-orders the accessible worlds: it is
antisymmetric on them, and every nonempty set of them has a closest member
([lewis-1973b] §3.4). -/
theorem stalnakerAssumption_iff [Std.Total (ord i).le] :
    StalnakerAssumption access ord i ↔
      (∀ j ∈ access i, ∀ k ∈ access i, (ord i).le j k → (ord i).le k j → j = k) ∧
        ∀ B ⊆ access i, B.Nonempty → ∃ b ∈ B, ∀ x ∈ B, (ord i).le b x := by
  have hmin (s : Set W) (a : W) : a ∈ (ord i).minimals s ↔ a ∈ s ∧ ∀ b ∈ s, (ord i).le a b :=
    Preorder.mem_minimals_iff_forall_le
  refine ⟨fun h ↦ ⟨fun j hj k hk hjk hkj ↦ ?_, fun B hB hne ↦ ?_⟩, fun ⟨hanti, hleast⟩ p hp ↦ ?_⟩
  · -- two tied accessible worlds are both closest among themselves
    obtain ⟨v, hv⟩ := h {j, k} ⟨j, hj, .inl rfl⟩
    have hjv : j ∈ (ord i).minimals (access i ∩ {j, k}) := (hmin _ _).2 ⟨⟨hj, .inl rfl⟩,
      fun y hy ↦ by rcases hy.2 with rfl | rfl; exacts [(ord i).le_refl _, hjk]⟩
    have hkv : k ∈ (ord i).minimals (access i ∩ {j, k}) := (hmin _ _).2 ⟨⟨hk, .inr rfl⟩,
      fun y hy ↦ by rcases hy.2 with rfl | rfl; exacts [hkj, (ord i).le_refl _]⟩
    rw [hv] at hjv hkv
    exact (Set.mem_singleton_iff.1 hjv).trans (Set.mem_singleton_iff.1 hkv).symm
  · rw [← Set.inter_eq_right.2 hB] at hne ⊢
    obtain ⟨v, hv⟩ := h B hne
    exact ⟨v, (hmin _ _).1 (hv ▸ Set.mem_singleton v)⟩
  · obtain ⟨b, hb, hbl⟩ := hleast _ Set.inter_subset_left hp
    refine ⟨b, Set.eq_singleton_iff_unique_mem.2 ⟨(hmin _ _).2 ⟨hb, hbl⟩, fun m hm ↦ ?_⟩⟩
    have hm' := (hmin _ _).1 hm
    exact hanti m hm'.1.1 b hb.1 (hm'.2 b hb) (hbl m hm'.1)

/-- Stalnaker's Assumption holds exactly when conditional excluded middle holds for every antecedent
and consequent. The ordering need not be total, and the Limit Assumption follows. -/
theorem stalnakerAssumption_iff_forall_mem_or_compl :
    StalnakerAssumption access ord i ↔
      ∀ p q, i ∈ variablyStrictImp access ord p q ∨ i ∈ variablyStrictImp access ord p qᶜ := by
  let := ord i
  refine ⟨fun h p q ↦ ?_, fun h p hp ↦ ?_⟩
  · rcases (access i ∩ p).eq_empty_or_nonempty with he | hne
    · exact .inl fun u hu ↦ absurd (he ▸ hu) (Set.notMem_empty u)
    · obtain ⟨v, hv⟩ := h p hne
      have hlim : @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p)) :=
        fun _ hu ↦ Preorder.exists_le_mem_minimals_of_wellFoundedOn h.wellFoundedOn
          Set.inter_subset_left hu
      simp only [mem_variablyStrictImp_iff_mem_orderingImp hlim]
      change (ord i).minimals (access i ∩ p) ⊆ q ∨ (ord i).minimals (access i ∩ p) ⊆ qᶜ
      rw [hv, Set.singleton_subset_iff, Set.singleton_subset_iff]
      exact em (v ∈ q)
  · obtain ⟨v, hv⟩ := (Filter.forall_mem_or_compl_mem_atBotOn_iff.1 (h p)).resolve_left hp.ne_empty
    rw [Filter.atBotOn_eq_principal (Filter.exists_minimalFor_le_of_forall_mem_or_compl_mem (h p)),
      ← Filter.principal_singleton, Filter.principal_eq_iff_eq] at hv
    exact ⟨v, hv⟩

end Limit

/-! ### Uniformity and absoluteness

The conditions so far concern the ordering at one world. [lewis-1973b] §6.1 also compares the worlds
accessible from one another, and the principles are about necessities and conditionals within the
scope of a necessity. -/

section Uniformity

variable {access : W → Set W} {ord : W → Preorder W}

/-- Necessity and possibility over the accessible worlds are themselves necessary, [lewis-1973b]'s
axioms (U), if and only if every world accessible from a world has the same accessible worlds as it
has, his local uniformity. -/
theorem forall_strictImp_persists_iff :
    (∀ p, strictImp access Set.univ p ⊆ strictImp access Set.univ (strictImp access Set.univ p) ∧
        (strictImp access Set.univ p)ᶜ ⊆
          strictImp access Set.univ (strictImp access Set.univ p)ᶜ) ↔
      ∀ w, ∀ v ∈ access w, access v = access w := by
  simp only [subset_strictImp_and_compl_iff, mem_strictImp, Set.inter_univ]
  exact ⟨fun h w v hv ↦ Set.Subset.antisymm ((h _ w v hv).2 subset_rfl) ((h _ w v hv).1 subset_rfl),
    fun h p w v hv ↦ by rw [h w v hv]⟩

/-- The truth and the falsity of a conditional are themselves necessary if and only if every world
accessible from a world has the same accessible worlds as it has and orders them strictly in the
same way. On total orderings this is [lewis-1973b]'s local absoluteness. -/
theorem forall_variablyStrictImp_persists_iff :
    (∀ p q, variablyStrictImp access ord p q ⊆
          strictImp access Set.univ (variablyStrictImp access ord p q) ∧
        (variablyStrictImp access ord p q)ᶜ ⊆
          strictImp access Set.univ (variablyStrictImp access ord p q)ᶜ) ↔
      ∀ w, ∀ v ∈ access w, access v = access w ∧
        ∀ a ∈ access v, ∀ b ∈ access v, (ord v).lt a b ↔ (ord w).lt a b := by
  simp only [subset_strictImp_and_compl_iff]
  have key (w v : W) := @Filter.forall_atBotOn_inter_eq_iff W W (ord v) id (access v) W (ord w) id
    (access w)
  exact ⟨fun h w v hv ↦ (key w v).1 fun p ↦ Filter.ext fun q ↦ h p q w v hv,
    fun h p q w v hv ↦ Filter.ext_iff.1 ((key w v).2 (h w v hv) p) q⟩

end Uniformity

/-! ### The consequence relation at a world

At a world the variably strict conditional relates each antecedent to its consequents. The
relation satisfies the rules of system P on every preorder, with no Limit Assumption
([burgess-1981]). The conditional of the closest worlds satisfies them when the preorder is
well-founded. -/

section Consequence

variable {access : I → Set W} {ord : I → Preorder W} {i : I}

theorem isPreferential_variablyStrictImp :
    Nonmonotonic.IsPreferential fun p q ↦ i ∈ variablyStrictImp access ord p q :=
  let := ord i
  (Nonmonotonic.isPreferential_atBotOn id).inter_left (access i)

/-- Rational monotonicity holds if and only if the preorder is negatively transitive on the
accessible worlds, which is the comparability of [lewis-1981]: worlds that are tied or incomparable
are interchangeable. -/
theorem isRational_variablyStrictImp_iff :
    (Nonmonotonic.IsRational fun p q ↦ i ∈ variablyStrictImp access ord p q) ↔
      ∀ a ∈ access i, ∀ b ∈ access i, ∀ c ∈ access i,
        (ord i).lt a b → (ord i).lt a c ∨ (ord i).lt c b :=
  let := ord i
  Nonmonotonic.isRational_atBotOn_inter_iff

theorem isRational_variablyStrictImp [Std.Total (ord i).le] :
    Nonmonotonic.IsRational fun p q ↦ i ∈ variablyStrictImp access ord p q :=
  let := ord i
  (Nonmonotonic.isRational_atBotOn id).inter_left (access i)

/-- On a well-founded preorder the conditional of the closest worlds is preferential. -/
theorem isPreferential_closestImp {ord : W → Preorder W} {w : W} (hwf : WellFounded (ord w).lt) :
    Nonmonotonic.IsPreferential fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isPreferential_minimals hwf

/-- On a well-founded total preorder the conditional of the closest worlds is rational. -/
theorem isRational_closestImp {ord : W → Preorder W} {w : W} (hwf : WellFounded (ord w).lt)
    [Std.Total (ord w).le] : Nonmonotonic.IsRational fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isRational_minimals hwf

theorem exists_not_isRational_closestImp :
    ∃ ord : Fin 3 → Preorder (Fin 3),
      ¬ Nonmonotonic.IsRational fun p q ↦ (0 : Fin 3) ∈ closestImp ord p q := by
  obtain ⟨p, hp⟩ := Nonmonotonic.exists_not_isRational_atBotOn
  refine ⟨fun _ ↦ p, ?_⟩
  let := p
  simp only [Filter.atBotOn_eq_principal_of_wellFoundedLT, Filter.mem_principal,
    minimalFor_id] at hp
  exact hp

end Consequence

end Conditional
