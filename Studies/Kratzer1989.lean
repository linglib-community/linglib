module

public import Linglib.Core.Order.OfLowerSets.Filter
public import Linglib.Semantics.Conditionals.VariablyStrict
public import Linglib.Semantics.Situation.Quantifier
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.Max
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Kratzer (1989): An Investigation of the Lumps of Thought

Kratzer evaluates counterfactuals over situations, the parts of worlds, with the worlds the maximal
situations. A proposition *lumps* another in a world if it is true there and the other is true in
every part of the world in which it is. At a world without parts, as in a possible-worlds semantics,
lumping is just joint truth. *If p, would q* is true if every way of adding true propositions to $p$
while preserving consistency reaches a set that implies $q$. This is the premise semantics of
Kratzer, and it is the variably strict conditional over the worlds ordered by the facts they verify.
It predicts that if Paula weren't buying apples, the Atlantic might be drying up, since the true
disjunction that Paula is buying apples or the Atlantic is drying up can be added. A proposition
brings along everything it lumps, and the disjunction lumps the purchase, which contradicts the
antecedent. Adding only sets closed under lumping, the Atlantic would not be drying up.

A second example turns on quantification. Paula and Otto are the only people in a room, and both are
painters. The premise semantics predicts that if Clara, a sculptor, were in the room, she might be a
painter, since the truth that everyone in the room is a painter can be added. On its accidental
interpretation that truth lumps the propositions that Paula is in the room, that Otto is, and that
exactly two people are, and with Clara these are inconsistent.

## Main results

* `Kratzer1989.would_consistentPremiseSets_iff`: premise semantics is the variably strict
  conditional over the ordered worlds.
* `Kratzer1989.might_variablyStrictImp_atlantic`: without lumping the Atlantic might be drying up.
* `Kratzer1989.would_crucialSet_compl_ad`: with sets closed under lumping it would not be.
* `Kratzer1989.Room.might_consistentPremiseSets_painter`: without lumping Clara might be a
  painter.
* `Kratzer1989.Room.would_crucialSet_compl_painter`: with sets closed under lumping she would not
  be.

## Implementation notes

* The set `F` of propositions relevant at a world is a parameter. The paper requires its members to
  be true in the world and persistent, among further conditions left open, and says the two closure
  conditions must be relativized to it; `ClosedUnderLumping` and `ClosedUnderConsequence` are stated
  relative to `F`.
* The model has three worlds, the actual one, one where only Paula's purchase differs, and one where
  the Atlantic dries, and two parts of the actual world, one supporting only the purchase and one
  supporting only the Atlantic's calm. The second is what keeps the calm from lumping the purchase.
  The relevant propositions are (9a), (9b), and (9d); the moon disjunction (9e) runs in parallel.
* The room has three worlds: the actual one, and two where Clara is in the room too, as a sculptor
  in one and as a painter in the other. The parts of the actual world are the room, Paula in it,
  Otto in it, and Clara the sculptor outside it. The relevant propositions are (11a) to (11d) and
  that Clara is a sculptor, which the paper gives in the scenario and not in its list. Without it
  nothing true excludes that she is a painter, and *might* would hold with lumping as well.

## TODO

* Closure under logical consequence is idle in the Paula example. The paper motivates it with the
  King Ludwig example of §5.2, which needs the non-accidental generalizations of §5.
* The asymmetry of §4.5, between two counterfactuals about who is in a room and who is bored.

## References

* [kratzer-1989]
* [kratzer-2012] — chapter 5, the revised version of the paper
* [kratzer-1981-partition]
* [lewis-1981]
-/

@[expose] public section

open scoped Preorder

namespace Kratzer1989

open Set Conditional Situation

section Situations

variable {S : Type*} [Preorder S] {F A B : Set (Set S)} {p q : Set S} {w : S}
  {𝒜 : Set (Set (Set S))}

/-! ### Counterfactuals over premise sets

Both analyses of the paper evaluate *if p, would q* and *if p, might q* against a family of
premise sets, and differ only in the family. -/

/-- *Would q* over the premise sets `𝒜`: every premise set has an extension in `𝒜` that
logically implies `q`. -/
def Would (𝒜 : Set (Set (Set S))) (q : Set S) : Prop := ∀ A ∈ 𝒜, ∃ A' ∈ 𝒜, A ⊆ A' ∧ Follows A' q

/-- *Might q* over the premise sets `𝒜`: some premise set has `q` compatible with all of its
extensions in `𝒜`. -/
def Might (𝒜 : Set (Set (Set S))) (q : Set S) : Prop :=
  ∃ A ∈ 𝒜, ∀ A' ∈ 𝒜, A ⊆ A' → IsCompatible q A'

-- §4.2
theorem might_iff_not_would_compl : Might 𝒜 q ↔ ¬ Would 𝒜 qᶜ := by
  simp only [Might, Would, isCompatible_iff_not_follows_compl, not_forall, not_exists, not_and,
    exists_prop]

/-- The premise sets of the analysis of §4.2: the ways of adding propositions of `F` to the
antecedent `p` while preserving consistency. -/
def consistentPremiseSets (F : Set (Set S)) (p : Set S) : Set (Set (Set S)) :=
  {A | A ⊆ insert p F ∧ p ∈ A ∧ IsConsistent A}

/-- The counterfactual of §4.2, the premise semantics of [kratzer-1981-partition] (§4.6), is the
variably strict conditional over the worlds ordered by which facts relevant to the world of
evaluation they verify, as [lewis-1981] showed of premise semantics in general. -/
theorem would_consistentPremiseSets_iff {F : S → Set (Set S)} :
    Would (consistentPremiseSets (F w) p) q ↔
      w ∈ variablyStrictImp (fun _ ↦ worlds S) (fun v ↦ ≤[F v]) p q := by
  rw [mem_variablyStrictImp, Filter.atBotOn_ofLowerSets, Filter.mem_atBotOn_satisfied_iff]
  refine ⟨fun h B hB ⟨u, ⟨hu, hup⟩, huB⟩ ↦ ?_, fun h A ⟨hA, hpA, u, hu, huA⟩ ↦ ?_⟩
  · obtain ⟨A', ⟨hA', hpA', v, hv, hvA'⟩, hBA', hA'q⟩ := h (insert p B)
      ⟨insert_subset_insert hB, mem_insert p B, u, hu, forall_mem_insert.2 ⟨hup, huB⟩⟩
    refine ⟨{c ∈ F w | c ∈ A'}, sep_subset _ _, ⟨v, ⟨hv, hvA' p hpA'⟩, fun c hc ↦ hvA' c hc.2⟩,
      fun c hc ↦ ⟨hB hc, hBA' (mem_insert_of_mem p hc)⟩, fun x ⟨hx, hxp⟩ hxD ↦ hA'q ⟨hx, ?_⟩⟩
    intro c hc
    rcases hA' hc with rfl | hcF
    · exact hxp
    · exact hxD c ⟨hcF, hc⟩
  · obtain ⟨D, hD, ⟨v, ⟨hv, hvp⟩, hvD⟩, hAD, hDq⟩ :=
      h {c ∈ F w | c ∈ A} (sep_subset _ _) ⟨u, ⟨hu, huA p hpA⟩, fun c hc ↦ huA c hc.2⟩
    refine ⟨insert p D, ⟨insert_subset_insert hD, mem_insert p D, v, hv,
      forall_mem_insert.2 ⟨hvp, hvD⟩⟩, fun c hc ↦ ?_, fun x ⟨hx, hxD⟩ ↦
      hDq x ⟨hx, hxD p (mem_insert p D)⟩ fun c hc ↦ hxD c (mem_insert_of_mem p hc)⟩
    rcases hA hc with rfl | hcF
    · exact mem_insert _ D
    · exact mem_insert_of_mem p (hAD ⟨hcF, hc⟩)

theorem might_consistentPremiseSets_iff {F : S → Set (Set S)} :
    Might (consistentPremiseSets (F w) p) q ↔
      w ∈ might (variablyStrictImp (fun _ ↦ worlds S) (fun v ↦ ≤[F v])) p q :=
  might_iff_not_would_compl.trans (not_congr would_consistentPremiseSets_iff)

/-! ### The crucial set (§4.6) -/

/-- `A` is (weakly) closed under lumping in `w` relative to `F`: whatever in `F` a member of `A`
lumps in `w` is in `A`. -/
def ClosedUnderLumping (F A : Set (Set S)) (w : S) : Prop := ∀ p ∈ A, ∀ q ∈ F, Lumps p q w → q ∈ A

/-- `A` is (strongly) closed under logical consequence relative to `F`: whatever in `F` a subset
of `A` logically implies is in `A`. -/
def ClosedUnderConsequence (F A : Set (Set S)) : Prop := ∀ B ⊆ A, ∀ q ∈ F, Follows B q → q ∈ A

-- Since consequence is monotone in the premises, strong closure under logical consequence is
-- closure under the consequences of the whole set
theorem closedUnderConsequence_iff : ClosedUnderConsequence F A ↔ ∀ q ∈ F, Follows A q → q ∈ A :=
  ⟨fun h q hq ↦ h A subset_rfl q hq, fun h _ hB q hq hBq ↦ h q hq (hBq.mono hB)⟩

/-- `A` belongs to the crucial set `F_{w,p}`: it is a consistent subset of `F ∪ {p}` containing
`p`, closed under lumping in `w`, whose members other than `p` are closed under logical
consequence. -/
structure IsCrucial (F : Set (Set S)) (w : S) (p : Set S) (A : Set (Set S)) : Prop where
  subset : A ⊆ insert p F
  /-- Condition (i). -/
  consistent : IsConsistent A
  /-- Condition (ii). -/
  antecedent_mem : p ∈ A
  /-- Condition (iii). -/
  closedUnderLumping : ClosedUnderLumping F A w
  /-- Condition (iv). -/
  closedUnderConsequence : ClosedUnderConsequence F (A \ {p})

/-- The crucial set `F_{w,p}`. -/
def crucialSet (F : Set (Set S)) (w : S) (p : Set S) : Set (Set (Set S)) := {A | IsCrucial F w p A}

@[simp] theorem mem_crucialSet : A ∈ crucialSet F w p ↔ IsCrucial F w p A := Iff.rfl

-- §4.2
theorem crucialSet_subset_consistentPremiseSets : crucialSet F w p ⊆ consistentPremiseSets F p :=
  fun _ h ↦ ⟨h.subset, h.antecedent_mem, h.consistent⟩

end Situations

/-! ### Paula's apples -/

/-- The situations: three worlds and two parts of the actual world. -/
inductive Sit
  | actual
  | noApples
  | atlantic
  | purchase
  | calm
  deriving DecidableEq, Fintype

/-- Parthood: the two partial situations are parts of the actual world. -/
protected def Sit.le (a b : Sit) : Prop :=
  a = b ∨ ((a = .purchase ∨ a = .calm) ∧ b = .actual)

instance : DecidableRel Sit.le := fun _ _ ↦ by unfold Sit.le; infer_instance

instance : PartialOrder Sit where
  le := Sit.le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Sit) (· ≤ ·) := fun a b ↦ inferInstanceAs (Decidable (Sit.le a b))

instance (s : Sit) : Decidable (IsMax s) := inferInstanceAs (Decidable (∀ b, s ≤ b → b ≤ s))

/-- (9a): Paula is buying a pound of apples. -/
def pa : Set Sit := {.purchase, .actual}

/-- The Atlantic Ocean is drying up. -/
def ad : Set Sit := {.atlantic}

/-- (9b): the Atlantic Ocean is not drying up. -/
def notAd : Set Sit := {.calm, .actual, .noApples}

/-- (9d): Paula is buying a pound of apples or the Atlantic Ocean is drying up. -/
def paOrAd : Set Sit := pa ∪ ad

/-- The antecedent of (10a): Paula is not buying a pound of apples. -/
def notPa : Set Sit := {.noApples, .atlantic}

/-- The propositions relevant at the actual world: (9a), (9b), and (9d). -/
def facts : Set (Set Sit) := {pa, notAd, paOrAd}

/-- Decide a claim about the situations and propositions. -/
scoped macro "decide_sit" : tactic =>
  `(tactic| ((try simp only [pa, ad, notAd, paOrAd, notPa, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_sInter, Set.sInter_insert,
      Set.sInter_singleton, mem_worlds, Set.mem_compl_iff]) <;> decide))

-- §4.6
theorem actual_mem_and_isUpperSet_of_mem_facts :
    ∀ q ∈ facts, Sit.actual ∈ q ∧ IsUpperSet q := by
  simp only [facts, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, IsUpperSet]
  decide_sit

-- §4.4
theorem lumps_paOrAd_pa : Lumps paOrAd pa Sit.actual := ⟨by decide_sit, by decide_sit⟩

-- §2
theorem not_follows_paOrAd_pa : ¬ Follows {paOrAd} pa := fun h ↦
  absurd (h ⟨(by decide : IsMax Sit.atlantic), by decide_sit⟩) (by decide_sit)

-- §2
theorem not_lumps_notAd_pa : ¬ Lumps notAd pa Sit.actual := fun h ↦
  (by decide_sit : Sit.calm ∉ pa) (h.localImpl (by decide) (by decide_sit))

theorem not_lumps_notAd_paOrAd : ¬ Lumps notAd paOrAd Sit.actual := fun h ↦
  (by decide_sit : Sit.calm ∉ paOrAd) (h.localImpl (by decide) (by decide_sit))

/-! ### The analysis of §4.2 and its failure (§4.3) -/

-- §4.3: adding the disjunction to the antecedent keeps the premises consistent and makes the
-- Atlantic's drying compatible with every extension
theorem might_consistentPremiseSets_atlantic : Might (consistentPremiseSets facts notPa) ad := by
  refine ⟨{notPa, paOrAd}, ⟨by simp [facts, insert_subset_iff], by simp,
    ⟨.atlantic, by decide_sit⟩⟩, ?_⟩
  rintro A' ⟨_, hp, s, hw, hs⟩ hAA'
  have hpaOrAd : s ∈ paOrAd := hs paOrAd (hAA' (by simp))
  have hnotPa : s ∈ notPa := hs notPa hp
  obtain rfl : s = .atlantic := by
    revert hnotPa hpaOrAd; clear hs hw hp hAA'; revert s; decide_sit
  refine ⟨.atlantic, by decide_sit, fun t ht ↦ ?_⟩
  rcases mem_insert_iff.mp ht with rfl | ht
  · decide_sit
  · exact hs t ht

/-- The variably strict conditional over the worlds ordered by the facts they verify predicts
(10a): if Paula weren't buying a pound of apples, the Atlantic Ocean might be drying up. -/
theorem might_variablyStrictImp_atlantic :
    Sit.actual ∈ might (variablyStrictImp (fun _ ↦ worlds Sit)
      (fun _ ↦ ≤[facts])) notPa ad :=
  might_consistentPremiseSets_iff (F := fun _ ↦ facts).1 might_consistentPremiseSets_atlantic

/-! ### The repair (§4.4) -/

theorem isCrucial_notPa_notAd : IsCrucial facts Sit.actual notPa {notPa, notAd} where
  subset := by simp [facts, insert_subset_iff]
  consistent := ⟨.noApples, by decide_sit⟩
  antecedent_mem := by simp
  closedUnderLumping := by
    rintro q hq r hr hl
    rcases mem_insert_iff.mp hq with rfl | rfl
    · exact absurd hl.holds (by decide_sit)
    · rcases hr with rfl | rfl | rfl
      · exact absurd hl not_lumps_notAd_pa
      · simp
      · exact absurd hl not_lumps_notAd_paOrAd
  closedUnderConsequence := by
    rintro B hB r hr hBr
    have hB' : B ⊆ {notAd} := fun t ht ↦ by
      obtain ⟨rfl | rfl, hne⟩ := hB ht
      · exact absurd rfl hne
      · rfl
    have h := hBr.mono hB'
    rcases hr with rfl | rfl | rfl
    · exact absurd (h ⟨(by decide : IsMax Sit.noApples), by decide_sit⟩) (by decide_sit)
    · refine ⟨by simp, fun h ↦ ?_⟩
      exact absurd (congrArg (Sit.calm ∈ ·) h) (by decide_sit)
    · exact absurd (h ⟨(by decide : IsMax Sit.noApples), by decide_sit⟩) (by decide_sit)

-- §4.4
theorem not_might_crucialSet_atlantic : ¬ Might (crucialSet facts Sit.actual notPa) ad := by
  rintro ⟨A, hA, hall⟩
  have hpa : pa ∉ A := fun h ↦ by
    obtain ⟨s, hw, hs⟩ := hA.consistent
    have h₁ := hs pa h
    have h₂ := hs notPa hA.antecedent_mem
    revert h₁ h₂; clear hs hw; revert s; decide_sit
  have hpaOrAd : paOrAd ∉ A := fun h ↦
    hpa (hA.closedUnderLumping paOrAd h pa (by simp [facts]) lumps_paOrAd_pa)
  have hsub : A ⊆ {notPa, notAd} := by
    intro t ht
    rcases hA.subset ht with rfl | rfl | rfl | rfl
    · simp
    · exact absurd ht hpa
    · simp
    · exact absurd ht hpaOrAd
  obtain ⟨s, hw, hs⟩ := hall _ isCrucial_notPa_notAd hsub
  have h₁ := hs ad (mem_insert _ _)
  have h₂ := hs notAd (by simp)
  revert h₁ h₂; clear hs hw; revert s; decide_sit

/-- Adding only premise sets closed under lumping, if Paula weren't buying a pound of apples,
the Atlantic Ocean would not be drying up. -/
theorem would_crucialSet_compl_ad : Would (crucialSet facts Sit.actual notPa) adᶜ :=
  not_not.mp (might_iff_not_would_compl.not.mp not_might_crucialSet_atlantic)

/-! ### Exactly two (§3.5) -/

section ExactlyTwo

variable {S X : Type*} [PartialOrder S] {c : ClosureOperator S} {α β : X → Set S}

/-- (D9): *exactly two* on its accidental interpretation is true in `s` when two individuals satisfy
the restrictor and the scope in `s` and no others do in the world of `s`. -/
def accidentalExactlyTwo (c : ClosureOperator S) (α β : X → Set S) : Set S :=
  {s | ∃ x y, x ≠ y ∧ s ∈ α x ∩ β x ∧ s ∈ α y ∩ β y ∧ ∀ z, c s ∈ α z ∩ β z → z = x ∨ z = y}

theorem isUpperSet_accidentalExactlyTwo (hc : IsWorldMap c) (hα : ∀ x, IsUpperSet (α x))
    (hβ : ∀ x, IsUpperSet (β x)) : IsUpperSet (accidentalExactlyTwo c α β) :=
  fun _ _ h ⟨x, y, hxy, hx, hy, hz⟩ ↦
    ⟨x, y, hxy, ((hα x).inter (hβ x)) h hx, ((hα y).inter (hβ y)) h hy, hc.eq_of_le h ▸ hz⟩

end ExactlyTwo

/-! ### The room of painters -/

/-- The people. -/
inductive Person
  | paula
  | otto
  | clara
  deriving DecidableEq, Fintype

namespace Room

/-- The situations: three worlds and four parts of the actual world. -/
inductive Sit
  | actual
  | withSculptor
  | withPainter
  | room
  | paula
  | otto
  | clara
  deriving DecidableEq, Fintype

/-- Parthood: Paula in the room and Otto in the room are parts of the room, and the room and Clara
are parts of the actual world. -/
protected def Sit.le (a b : Sit) : Prop :=
  a = b ∨ ((a = .room ∨ a = .paula ∨ a = .otto ∨ a = .clara) ∧ b = .actual) ∨
    ((a = .paula ∨ a = .otto) ∧ b = .room)

instance : DecidableRel Sit.le := fun _ _ ↦ by unfold Sit.le; infer_instance

instance : PartialOrder Sit where
  le := Sit.le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Sit) (· ≤ ·) := fun a b ↦ inferInstanceAs (Decidable (Sit.le a b))

instance (s : Sit) : Decidable (IsMax s) := inferInstanceAs (Decidable (∀ b, s ≤ b → b ≤ s))

/-- The world of a situation. -/
def world : ClosureOperator Sit :=
  .mk' (fun | .withSculptor => .withSculptor | .withPainter => .withPainter | _ => .actual)
    (by unfold Monotone; decide) (by decide) (by decide)

theorem isWorldMap_world : IsWorldMap world := fun s ↦
  world.isClosed_iff.trans <| by revert s; decide

/-- The people in the room in a situation. -/
def inRoom : Person → Set Sit
  | .paula => {.actual, .withSculptor, .withPainter, .room, .paula}
  | .otto => {.actual, .withSculptor, .withPainter, .room, .otto}
  | .clara => {.withSculptor, .withPainter}

/-- The painters in a situation. -/
def painter : Person → Set Sit
  | .paula => inRoom .paula
  | .otto => inRoom .otto
  | .clara => {.withPainter}

/-- Clara is a sculptor. -/
def sculptor : Set Sit := {.actual, .withSculptor, .clara}

/-- (11c): exactly two persons are in the room. -/
def exactlyTwo : Set Sit := accidentalExactlyTwo world (fun _ : Person ↦ univ) inRoom

/-- (11d): all persons in the room are painters. -/
def allPainters : Set Sit := accidentalUniversal world inRoom painter

/-- The propositions relevant at the actual world: (11a) to (11d), and that Clara is a sculptor. -/
def facts : Set (Set Sit) := {inRoom .paula, inRoom .otto, exactlyTwo, allPainters, sculptor}

instance (x : Person) : DecidablePred (· ∈ inRoom x) := by
  cases x <;> unfold inRoom <;> infer_instance

instance (x : Person) : DecidablePred (· ∈ painter x) := by
  cases x <;> unfold painter <;> infer_instance

instance : DecidablePred (· ∈ sculptor) := by unfold sculptor; infer_instance

instance : DecidablePred (· ∈ exactlyTwo) := fun s ↦
  inferInstanceAs (Decidable (∃ x y : Person, x ≠ y ∧ (True ∧ s ∈ inRoom x) ∧
    (True ∧ s ∈ inRoom y) ∧ ∀ z, True ∧ world s ∈ inRoom z → z = x ∨ z = y))

instance : DecidablePred (· ∈ allPainters) := fun s ↦
  inferInstanceAs (Decidable (∀ x, world s ∈ inRoom x → s ∈ inRoom x ∧ s ∈ painter x))

theorem isUpperSet_inRoom : ∀ x, IsUpperSet (inRoom x) := by unfold IsUpperSet; decide

theorem isUpperSet_painter : ∀ x, IsUpperSet (painter x) := by unfold IsUpperSet; decide

theorem actual_mem_and_isUpperSet_of_mem_facts :
    ∀ q ∈ facts, Sit.actual ∈ q ∧ IsUpperSet q := by
  simp only [facts, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨⟨by decide, isUpperSet_inRoom _⟩, ⟨by decide, isUpperSet_inRoom _⟩,
    ⟨by decide, isUpperSet_accidentalExactlyTwo isWorldMap_world (fun _ ↦ isUpperSet_univ)
      isUpperSet_inRoom⟩,
    ⟨by decide, isUpperSet_accidentalUniversal isWorldMap_world isUpperSet_inRoom
      isUpperSet_painter⟩, by decide, by unfold IsUpperSet; decide⟩

/-! ### The painters and lumping (§4.3, §4.4) -/

/-- Without lumping, if Clara were in the room, she might be a painter: adding that all persons in
the room are painters keeps the premises consistent. -/
theorem might_consistentPremiseSets_painter :
    Might (consistentPremiseSets facts (inRoom .clara)) (painter .clara) := by
  refine ⟨{inRoom .clara, allPainters}, ⟨by simp [facts, insert_subset_iff], by simp,
    .withPainter, by simp only [mem_worlds]; decide, by simp; decide⟩, ?_⟩
  rintro A' ⟨_, -, s, hw, hs⟩ hAA'
  have hall : s ∈ allPainters := hs allPainters (hAA' (by simp))
  have hp : s ∈ painter .clara :=
    (mem_accidentalUniversal_of_mem_worlds isWorldMap_world hw).1 hall _
      (hs (inRoom .clara) (hAA' (by simp)))
  exact ⟨s, hw, forall_mem_insert.2 ⟨hp, hs⟩⟩

-- §4.4: (11d) lumps (11a) and (11b), as an accidental universal does its instances, and (11c)
theorem lumps_allPainters_inRoom {x : Person} (hx : Sit.actual ∈ inRoom x) :
    Lumps allPainters (inRoom x) Sit.actual :=
  lumps_accidentalUniversal_restrictor isWorldMap_world (by simp only [mem_worlds]; decide)
    (by decide : Sit.actual ∈ allPainters) hx

theorem lumps_allPainters_exactlyTwo : Lumps allPainters exactlyTwo Sit.actual :=
  ⟨by decide, by decide⟩

-- With Clara the propositions that (11d) lumps are inconsistent
theorem not_isConsistent_lumped :
    ¬ IsConsistent {inRoom .clara, inRoom .paula, inRoom .otto, exactlyTwo} := by
  rintro ⟨s, -, hs⟩
  simp only [mem_sInter, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hs
  revert s; decide

theorem isCrucial_sculptor : IsCrucial facts Sit.actual (inRoom .clara)
    {inRoom .clara, inRoom .paula, inRoom .otto, sculptor} where
  subset := by simp [facts, insert_subset_iff]
  consistent := ⟨.withSculptor, by simp only [mem_worlds]; decide, by simp; decide⟩
  antecedent_mem := by simp
  closedUnderLumping := by
    have h₁ (q : Set Sit)
        (hq : q ∈ ({inRoom .clara, inRoom .paula, inRoom .otto, sculptor} : Set (Set Sit))) :
        ¬ Lumps q exactlyTwo Sit.actual ∧ ¬ Lumps q allPainters Sit.actual := by
      have key : ∀ s ≤ Sit.actual, s ∈ q → s ∉ exactlyTwo ∧ s ∉ allPainters →
          ¬ Lumps q exactlyTwo Sit.actual ∧ ¬ Lumps q allPainters Sit.actual :=
        fun s hs hsq h ↦ ⟨fun hl ↦ h.1 (hl.localImpl hs hsq), fun hl ↦ h.2 (hl.localImpl hs hsq)⟩
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨fun hl ↦ absurd hl.holds (by decide), fun hl ↦ absurd hl.holds (by decide)⟩
      · exact key .paula (by decide) (by decide) (by decide)
      · exact key .otto (by decide) (by decide) (by decide)
      · exact key .clara (by decide) (by decide) (by decide)
    rintro q hq r (rfl | rfl | rfl | rfl | rfl) hl
    · simp
    · simp
    · exact absurd hl (h₁ q hq).1
    · exact absurd hl (h₁ q hq).2
    · simp
  closedUnderConsequence := by
    rintro B hB r hr hBr
    have h : Sit.withSculptor ∈ r := hBr ⟨by simp only [mem_worlds]; decide, fun q hq ↦ by
      rcases (hB hq).1 with rfl | rfl | rfl | rfl <;> decide⟩
    refine ⟨?_, fun hrp ↦ ?_⟩
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · simp
    · have := (actual_mem_and_isUpperSet_of_mem_facts r hr).1
      rw [mem_singleton_iff.1 hrp] at this
      exact absurd this (by decide)

-- §4.4
theorem not_might_crucialSet_painter :
    ¬ Might (crucialSet facts Sit.actual (inRoom .clara)) (painter .clara) := by
  rintro ⟨A, hA, hall⟩
  have h₂ : exactlyTwo ∉ A := fun h ↦ by
    obtain ⟨s, -, hs⟩ := hA.consistent
    have h₁ := hs _ h
    have h₂ := hs _ hA.antecedent_mem
    revert h₁ h₂; clear hs; revert s; decide
  have h₃ : allPainters ∉ A := fun h ↦
    h₂ (hA.closedUnderLumping _ h _ (by simp [facts]) lumps_allPainters_exactlyTwo)
  obtain ⟨s, -, hs⟩ := hall _ isCrucial_sculptor fun t ht ↦ by
    rcases hA.subset ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact absurd ht h₂
    · exact absurd ht h₃
    · simp
  have h₁ := hs (painter .clara) (mem_insert _ _)
  have h₂ := hs sculptor (by simp)
  revert h₁ h₂; clear hs; revert s; decide

/-- Adding only premise sets closed under lumping, if Clara were in the room, she would not be a
painter. -/
theorem would_crucialSet_compl_painter :
    Would (crucialSet facts Sit.actual (inRoom .clara)) (painter .clara)ᶜ :=
  not_not.mp (might_iff_not_would_compl.not.mp not_might_crucialSet_painter)

end Room

end Kratzer1989
