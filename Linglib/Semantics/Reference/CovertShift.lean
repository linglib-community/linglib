module

public import Linglib.Semantics.Reference.Determiner

/-!
# Covert type shifts

A bare nominal denotes a property, and it becomes an argument by a *covert type shift*, which makes
a quantifier of the property. The definite shift ι gives the unique member, the existential shift ∃
quantifies over the members, and kind formation ∩ gives a kind, of which a predicate of objects
holds through its instances. The bare plural in *dogs bark* undergoes ∩, and the bare noun of
Mandarin can undergo ι.

A determiner *lexicalizes* a shift if it denotes the quantifier of the shift. By the *Blocking
Principle* a covert shift is not available where a determiner lexicalizes it, so that English *a*
blocks ∃ for a bare singular. Among the available shifts a bare nominal takes the highest-ranked.
Chierchia ranks ∩ above ι and ∃, and Dayal ranks both ∩ and ι above ∃.

## Main definitions

* `CovertShift`: the covert type shifts.
* `CovertShift.quantifier`: the quantifier that a shift makes of a restrictor.
* `Determiner.Entry.Lexicalizes`: a determiner lexicalizes a shift.
* `Determiner.Inventory.Blocks`, `Determiner.Inventory.Available`: a shift is blocked, or available,
  for a nominal.

## Main results

* `Determiner.Entry.not_lexicalizes_down`: no determiner lexicalizes ∩.
* `CovertShift.maximalFor_available_eq_down_iff_ne_exists`: the two rankings agree where the
  determiners block the definite shifts.

## Implementation notes

A two-tier ranking is the predicate of its upper tier, with `Prop` ordered by implication, so a
shift applies if it is `MaximalFor` the ranking among the available ones. Chierchia's ranking is
`(· = .down)` and Dayal's is `(· ≠ .exists)`. The anaphoric definite ι^x of Jenks postdates both
rankings, and Moroney is the first to make it a covert shift. It introduces no quantificational
force, so Dayal's ranking puts it with ∩ and ι, and Chierchia's with ι.

Whether ∩ is defined for a nominal is a proposition `down` that the consumer supplies. It depends on
the nominal's denotation and not on its number and countability alone, since a plural property
anchored to particular entities has no kind. The quantifier of ∩ is taken at one situation and does
not record that restriction.

`Determiner.Entry.Lexicalizes` quantifies over models `(E W : Type)` inside a proposition, so the
models are in the lowest universe. A quantificational determiner is not counted as denoting the
quantifier of a shift, since *some* leaves ∃ to the bare plural. A definite determiner that also
forms kind terms, as Dayal analyses the Romance one, is a reading that the entries do not record.

## References

* [chierchia-1998]
* [dayal-2004]
* [jenks-2018]
* [moroney-2021]
-/

@[expose] public section

/-- The **covert type shifts** are kind formation ∩, the definite ι, and the existential ∃ of
[chierchia-1998], and the anaphoric definite ι^x of [jenks-2018]. -/
inductive CovertShift where
  | down
  | iota
  | iotaAnaphoric
  | exists
  deriving DecidableEq, Repr, Fintype

/-! ### The quantifier of a shift -/

namespace CovertShift

variable {E W : Type}

/-- The **quantifier of a covert shift** at a restrictor. The shifts ι and ι^x give the individual
of the definite, ∃ gives the existential over the restrictor, and ∩ gives the existential over the
parts of its largest member. -/
def quantifier [PartialOrder E] (τ : CovertShift) (R : (ℕ → E) → W → Set E) (d : ℕ) :
    (ℕ → E) → W → Quantifier E :=
  match τ with
  | .iota => (Definite.maximal R).quantifier
  | .iotaAnaphoric => (Definite.anaphoric R d).quantifier
  | .exists => fun g s ↦ Quantifier.Det.some (R g s)
  | .down => fun g s V ↦ ∃ x ∈ Definite.maximal R g s, Quantifier.Det.some (Set.Iic x) V

end CovertShift

namespace Determiner.Entry

open scoped Denotes

/-- A determiner **lexicalizes** a covert shift if it denotes the quantifier that the shift makes of
every restrictor, on every model of individuals ordered by part-of. -/
def Lexicalizes (e : Entry) (τ : CovertShift) : Prop :=
  ∀ (E W : Type) [PartialOrder E] (R : (ℕ → E) → W → Set E) (d : ℕ),
    e.DenotesQuantifier R d (τ.quantifier R d)

/-- The restrictor true of everything, with two satisfiers in `Bool`, one above the other. -/
private abbrev top : (ℕ → Bool) → Unit → Set Bool := fun _ _ ↦ Set.univ

/-- The restrictor true of the larger of the two alone. -/
private abbrev one : (ℕ → Bool) → Unit → Set Bool := fun _ _ ↦ {true}

private theorem mem_maximal_top {g : ℕ → Bool} {x : Bool} :
    x ∈ Definite.maximal top g () ↔ x = true :=
  Definite.mem_maximal.trans
    ⟨fun h ↦ le_antisymm (Bool.le_true x) (h.2 (Set.mem_univ true)),
      fun h ↦ h ▸ ⟨trivial, fun b _ ↦ Bool.le_true b⟩⟩

private theorem mem_maximal_one {g : ℕ → Bool} {x : Bool} :
    x ∈ Definite.maximal one g () ↔ x = true :=
  Definite.mem_maximal.trans ⟨fun h ↦ h.1, fun h ↦ h ▸ isGreatest_singleton⟩

private theorem maximal_ne_anaphoric : Definite.maximal top ≠ Definite.anaphoric top 0 := by
  intro h
  have hm : false ∈ Definite.anaphoric top 0 (fun _ ↦ false) () :=
    Definite.mem_anaphoric.2 ⟨trivial, rfl⟩
  rw [← h, mem_maximal_top] at hm
  exact absurd hm (by decide)

private theorem ofStrength_quantifier_ne_some (p : Definite.Strength) :
    (Definite.ofStrength p top 0).quantifier ≠ fun g s ↦ Quantifier.Det.some (top g s) := by
  intro h
  have hs : (Definite.ofStrength p top 0).quantifier (fun _ ↦ true) () {false} :=
    (congrFun (congrFun (congrFun h fun _ ↦ true) ()) {false}).mpr ⟨false, trivial, rfl⟩
  obtain ⟨x, hx, hxf⟩ := hs
  cases p
  · exact absurd ((mem_maximal_top.1 hx).symm.trans hxf) (by decide)
  · exact absurd ((Definite.mem_anaphoric.1 hx).2.symm.trans hxf) (by decide)

theorem lexicalizes_article_iota_iff (a : Article) :
    (article a).Lexicalizes .iota ↔ .uniqueness ∈ a.strengths := by
  refine ⟨fun h ↦ ?_, fun h _ _ _ R d ↦ .inl ⟨_, ⟨_, h, rfl⟩, rfl⟩⟩
  rcases h Bool Unit top 0 with ⟨_, ⟨p, hp, rfl⟩, hk⟩ | ⟨-, hk⟩
  · cases p
    · exact hp
    · exact absurd (Definite.quantifier_injective hk).symm maximal_ne_anaphoric
  · exact absurd hk (ofStrength_quantifier_ne_some .uniqueness)

theorem lexicalizes_article_iotaAnaphoric_iff (a : Article) :
    (article a).Lexicalizes .iotaAnaphoric ↔ .familiarity ∈ a.strengths := by
  refine ⟨fun h ↦ ?_, fun h _ _ _ R d ↦ .inl ⟨_, ⟨_, h, rfl⟩, rfl⟩⟩
  rcases h Bool Unit top 0 with ⟨_, ⟨p, hp, rfl⟩, hk⟩ | ⟨-, hk⟩
  · cases p
    · exact absurd (Definite.quantifier_injective hk) maximal_ne_anaphoric
    · exact hp
  · exact absurd hk (ofStrength_quantifier_ne_some .familiarity)

theorem lexicalizes_article_exists_iff (a : Article) :
    (article a).Lexicalizes .exists ↔ ∃ δ ∈ a.definiteness, δ < .definite := by
  refine ⟨fun h ↦ ?_, fun h _ _ _ R d ↦ .inr ⟨h, rfl⟩⟩
  rcases h Bool Unit top 0 with ⟨_, ⟨p, -, rfl⟩, hk⟩ | ⟨h, -⟩
  · exact absurd hk (ofStrength_quantifier_ne_some p)
  · exact h

/-- An article does not lexicalize ∩, since it reaches the largest member of a restrictor and not
its parts. -/
theorem not_lexicalizes_article_down (a : Article) : ¬ (article a).Lexicalizes .down := by
  intro h
  have hd : CovertShift.quantifier .down one 0 (fun _ ↦ true) () {false} :=
    ⟨true, mem_maximal_one.2 rfl, false, Set.mem_Iic.2 (Bool.le_true false), rfl⟩
  rcases h Bool Unit one 0 with ⟨_, ⟨p, -, rfl⟩, hk⟩ | ⟨-, hk⟩
  · obtain ⟨x, hx, hxf⟩ := (congrFun (congrFun (congrFun hk fun _ ↦ true) ()) {false}).mpr hd
    cases p
    · exact absurd ((mem_maximal_one.1 hx).symm.trans hxf) (by decide)
    · exact absurd ((Definite.mem_anaphoric.1 hx).2.symm.trans hxf) (by decide)
  · obtain ⟨x, hx, hxf⟩ := (congrFun (congrFun (congrFun hk fun _ ↦ true) ()) {false}).mp hd
    exact absurd ((show x = true from hx).symm.trans hxf) (by decide)

private theorem quantifier_unit (τ : CovertShift) :
    τ.quantifier (fun (_ : ℕ → Unit) (_ : Unit) ↦ Set.univ) 0 (fun _ ↦ ()) () Set.univ := by
  have hm : () ∈ Definite.maximal (fun (_ : ℕ → Unit) (_ : Unit) ↦ Set.univ) (fun _ ↦ ()) () :=
    Definite.mem_maximal.2 ⟨trivial, fun _ _ ↦ le_rfl⟩
  cases τ
  · exact ⟨(), hm, (), Set.mem_Iic.2 le_rfl, trivial⟩
  · exact ⟨(), hm, trivial⟩
  · exact ⟨(), Definite.mem_anaphoric.2 ⟨trivial, rfl⟩, trivial⟩
  · exact ⟨(), trivial, trivial⟩

/-- A demonstrative lexicalizes no covert shift, since it denotes nothing where no referent is in
the vicinity. -/
theorem not_lexicalizes_demonstrative (dem : DemonstrativePronoun) (τ : CovertShift) :
    ¬ (demonstrative dem).Lexicalizes τ := fun h ↦ by
  obtain ⟨x, hx, -⟩ := (congrFun (congrFun (congrFun (h Unit Unit _ 0 ∅) fun _ ↦ ()) ())
    Set.univ).mpr (quantifier_unit τ)
  simpa using (DemonstrativePronoun.mem_denote.1 hx).1

/-- A possessive lexicalizes no covert shift, since it denotes nothing under the empty possession
relation. -/
theorem not_lexicalizes_possessive (p : PossessiveDeterminer) (τ : CovertShift) :
    ¬ (possessive p).Lexicalizes τ := fun h ↦ by
  obtain ⟨x, hx, -⟩ := (congrFun (congrFun (congrFun
    (h Unit Unit _ 0 (fun _ _ ↦ ()) fun _ _ _ _ ↦ False) fun _ ↦ ()) ()) Set.univ).mpr
    (quantifier_unit τ)
  rw [PossessiveDeterminer.denote_apply] at hx
  exact (Definite.mem_possessive.1 hx).1.2

theorem not_lexicalizes_quantifier (q : QuantificationalDeterminer) (τ : CovertShift) :
    ¬ (quantifier q).Lexicalizes τ :=
  fun h ↦ h Unit Unit (fun _ _ ↦ Set.univ) 0

theorem lexicalizes_iota_iff (e : Entry) : e.Lexicalizes .iota ↔ .uniqueness ∈ e.strengths := by
  cases e with
  | article a => exact lexicalizes_article_iota_iff a
  | demonstrative dem => exact iff_of_false (not_lexicalizes_demonstrative dem _) (by simp)
  | quantifier q => exact iff_of_false (not_lexicalizes_quantifier q _) (by simp)
  | possessive p => exact iff_of_false (not_lexicalizes_possessive p _) (by simp)

theorem lexicalizes_iotaAnaphoric_iff (e : Entry) :
    e.Lexicalizes .iotaAnaphoric ↔ .familiarity ∈ e.strengths := by
  cases e with
  | article a => exact lexicalizes_article_iotaAnaphoric_iff a
  | demonstrative dem => exact iff_of_false (not_lexicalizes_demonstrative dem _) (by simp)
  | quantifier q => exact iff_of_false (not_lexicalizes_quantifier q _) (by simp)
  | possessive p => exact iff_of_false (not_lexicalizes_possessive p _) (by simp)

theorem lexicalizes_exists_iff (e : Entry) :
    e.Lexicalizes .exists ↔ ∃ d ∈ e.definiteness, d < .definite := by
  cases e with
  | article a => exact lexicalizes_article_exists_iff a
  | demonstrative dem =>
    exact iff_of_false (not_lexicalizes_demonstrative dem _) (by simp [definiteness])
  | quantifier q => exact iff_of_false (not_lexicalizes_quantifier q _) (by simp [definiteness])
  | possessive p =>
    exact iff_of_false (not_lexicalizes_possessive p _) (by simp [definiteness])

/-- No determiner lexicalizes ∩. -/
theorem not_lexicalizes_down (e : Entry) : ¬ e.Lexicalizes .down := by
  cases e with
  | article a => exact not_lexicalizes_article_down a
  | demonstrative dem => exact not_lexicalizes_demonstrative dem _
  | quantifier q => exact not_lexicalizes_quantifier q _
  | possessive p => exact not_lexicalizes_possessive p _

instance (e : Entry) : DecidablePred e.Lexicalizes
  | .down => isFalse (not_lexicalizes_down e)
  | .iota => decidable_of_iff _ (lexicalizes_iota_iff e).symm
  | .iotaAnaphoric => decidable_of_iff _ (lexicalizes_iotaAnaphoric_iff e).symm
  | .exists => decidable_of_iff _ (lexicalizes_exists_iff e).symm

end Determiner.Entry

namespace Determiner.Inventory


/-- An inventory lexicalizes a covert shift if one of its determiners does. -/
def Lexicalizes (ds : Inventory) (τ : CovertShift) : Prop := ∃ e ∈ ds, e.Lexicalizes τ

instance (ds : Inventory) : DecidablePred ds.Lexicalizes := fun _ ↦ by
  unfold Lexicalizes; infer_instance

theorem not_lexicalizes_down (ds : Inventory) : ¬ ds.Lexicalizes .down :=
  fun ⟨e, _, h⟩ ↦ e.not_lexicalizes_down h

theorem lexicalizes_exists_iff (ds : Inventory) :
    ds.Lexicalizes .exists ↔ ∃ e ∈ ds, ∃ d ∈ e.definiteness, d < .definite :=
  exists_congr fun e ↦ and_congr_right fun _ ↦ e.lexicalizes_exists_iff

theorem lexicalizes_iota_iff (ds : Inventory) :
    ds.Lexicalizes .iota ↔ .uniqueness ∈ ds.strengths :=
  (exists_congr fun e ↦ and_congr_right fun _ ↦ e.lexicalizes_iota_iff).trans mem_strengths.symm

theorem lexicalizes_iotaAnaphoric_iff (ds : Inventory) :
    ds.Lexicalizes .iotaAnaphoric ↔ .familiarity ∈ ds.strengths :=
  (exists_congr fun e ↦ and_congr_right fun _ ↦ e.lexicalizes_iotaAnaphoric_iff).trans
    mem_strengths.symm

/-- A covert shift is **blocked** for a nominal of number `num` if a determiner whose domain holds
such nominals lexicalizes it. This is the Blocking Principle of [chierchia-1998], (39a) of
[dayal-2004]. English *a* selects the singular, so it blocks ∃ for a bare singular and leaves ∃ to a
bare plural or a mass noun. -/
def Blocks (ds : Inventory) (num : Number) (τ : CovertShift) : Prop :=
  ∃ e ∈ ds, e.Selects num ∧ e.Lexicalizes τ

instance (ds : Inventory) (num : Number) : DecidablePred (ds.Blocks num) := fun _ ↦ by
  unfold Blocks; infer_instance

variable {ds : Inventory} {num : Number} {τ : CovertShift}

theorem Blocks.lexicalizes (h : ds.Blocks num τ) : ds.Lexicalizes τ :=
  let ⟨e, he, _, h⟩ := h; ⟨e, he, h⟩

theorem not_blocks_down (ds : Inventory) (num : Number) : ¬ ds.Blocks num .down :=
  fun h ↦ ds.not_lexicalizes_down h.lexicalizes

theorem blocks_iff_lexicalizes (h : ∀ e ∈ ds, e.Lexicalizes τ → e.numberRestriction = none) :
    ds.Blocks num τ ↔ ds.Lexicalizes τ :=
  ⟨Blocks.lexicalizes, fun ⟨e, he, hl⟩ ↦ ⟨e, he, fun n hn ↦ by simp [h e he hl] at hn, hl⟩⟩

end Determiner.Inventory

/-! ### Availability and ranking -/

namespace Determiner.Inventory

/-- A covert shift is **available** to a bare nominal of number `num` in a language with the
determiners `ds` if it is defined for the nominal and no determiner blocks it for that number. The
proposition `down` states that ∩ is defined, which it is not for a singular count noun or for a
property anchored to particular entities, such as *parts of this machine* ([dayal-2004]'s fn. 1). -/
def Available (ds : Inventory) (num : Number) (down : Prop) (τ : CovertShift) : Prop :=
  (τ = .down → down) ∧ ¬ ds.Blocks num τ

instance (ds : Inventory) (num : Number) (down : Prop) [Decidable down] :
    DecidablePred (ds.Available num down) :=
  fun _ ↦ by unfold Available; infer_instance

variable {ds : Inventory} {num : Number} {down : Prop} {τ : CovertShift}

theorem available_iff_of_ne_down (h : τ ≠ .down) : ds.Available num down τ ↔ ¬ ds.Blocks num τ :=
  and_iff_right fun h' ↦ absurd h' h

end Determiner.Inventory

namespace CovertShift

private theorem maximalFor_prop_iff {ι : Type*} {P T : ι → Prop} {i : ι} :
    MaximalFor P T i ↔ P i ∧ (T i ∨ ∀ j, P j → ¬ T j) :=
  ⟨fun ⟨hi, h⟩ ↦ ⟨hi, or_iff_not_imp_left.2 fun hT _ hj hTj ↦ hT (h hj (fun _ ↦ hTj) hTj)⟩,
    fun ⟨hi, h⟩ ↦ ⟨hi, fun j hj _ hTj ↦ h.resolve_right fun h' ↦ h' j hj hTj⟩⟩

variable {A : CovertShift → Prop} {τ : CovertShift}

theorem maximalFor_eq_down_iff :
    MaximalFor A (· = .down) τ ↔ A τ ∧ (τ = .down ∨ ¬ A .down) := by
  rw [maximalFor_prop_iff]
  exact and_congr_right fun _ ↦ or_congr_right
    ⟨fun h hd ↦ h _ hd rfl, fun h _ hj hd ↦ h (hd ▸ hj)⟩

theorem maximalFor_ne_exists_iff :
    MaximalFor A (· ≠ .exists) τ ↔ A τ ∧ (τ ≠ .exists ∨ ∀ σ, A σ → σ = .exists) := by
  simp [maximalFor_prop_iff]

instance [DecidablePred A] : DecidablePred (MaximalFor A (· = CovertShift.down)) := fun _ ↦
  decidable_of_iff _ maximalFor_eq_down_iff.symm

instance [DecidablePred A] : DecidablePred (MaximalFor A (· ≠ CovertShift.exists)) := fun _ ↦
  decidable_of_iff _ maximalFor_ne_exists_iff.symm

open Determiner.Inventory

variable {ds : Determiner.Inventory} {num : Number} {down : Prop}

@[simp] theorem maximalFor_available_ne_exists_down :
    MaximalFor (ds.Available num down) (· ≠ .exists) .down ↔ down := by
  simp [maximalFor_ne_exists_iff, Available, not_blocks_down]

@[simp] theorem maximalFor_available_ne_exists_iota :
    MaximalFor (ds.Available num down) (· ≠ .exists) .iota ↔ ¬ ds.Blocks num .iota := by
  simp [maximalFor_ne_exists_iff, Available]

@[simp] theorem maximalFor_available_ne_exists_exists :
    MaximalFor (ds.Available num down) (· ≠ .exists) .exists ↔
      ¬ ds.Blocks num .exists ∧ ¬ down ∧ ds.Blocks num .iota ∧ ds.Blocks num .iotaAnaphoric := by
  simp only [maximalFor_ne_exists_iff, Available, ne_eq, not_true_eq_false, false_or]
  refine ⟨fun ⟨⟨_, h⟩, h'⟩ ↦ ⟨h, fun hd ↦ ?_, not_not.1 fun hι ↦ ?_, not_not.1 fun hx ↦ ?_⟩,
    fun ⟨h, hd, hι, hx⟩ ↦ ⟨⟨nofun, h⟩, fun σ ⟨hσ, hb⟩ ↦ ?_⟩⟩
  · exact absurd (h' .down ⟨fun _ ↦ hd, ds.not_blocks_down num⟩) nofun
  · exact absurd (h' .iota ⟨nofun, hι⟩) nofun
  · exact absurd (h' .iotaAnaphoric ⟨nofun, hx⟩) nofun
  · cases σ <;> simp_all

@[simp] theorem maximalFor_available_eq_down_down :
    MaximalFor (ds.Available num down) (· = .down) .down ↔ down := by
  simp [maximalFor_eq_down_iff, Available, not_blocks_down]

@[simp] theorem maximalFor_available_eq_down_iota :
    MaximalFor (ds.Available num down) (· = .down) .iota ↔ ¬ ds.Blocks num .iota ∧ ¬ down := by
  simp [maximalFor_eq_down_iff, Available, not_blocks_down]

@[simp] theorem maximalFor_available_eq_down_exists :
    MaximalFor (ds.Available num down) (· = .down) .exists ↔ ¬ ds.Blocks num .exists ∧ ¬ down := by
  simp [maximalFor_eq_down_iff, Available, not_blocks_down]

/-- If the determiners block ι and ι^x, as a definite article used anaphorically does, the two
rankings select the same shifts. -/
theorem maximalFor_available_eq_down_iff_ne_exists (hι : ds.Blocks num .iota)
    (hx : ds.Blocks num .iotaAnaphoric) :
    MaximalFor (ds.Available num down) (· = .down) τ ↔
      MaximalFor (ds.Available num down) (· ≠ .exists) τ := by
  cases τ
  case iotaAnaphoric =>
    simp [maximalFor_eq_down_iff, maximalFor_ne_exists_iff, Available, hx]
  all_goals simp [hι, hx]

end CovertShift
