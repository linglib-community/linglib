/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Probe.Agree
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.UpperLower.Closure

/-!
# Probes specified by features

In Deal's theory a probe is specified by features, as in `[INT:f, SAT:g]`. Each of its two
conditions lists bundles of features, and a goal meets the condition when it bears every feature of
one of them. Over goals that expose sets of features a specification denotes a probe, and the join
of two specifications denotes the join of their probes. Where the features form a geometry,
interaction with a feature copies the features it dominates.

A goal that bears a feature marked for *dynamic interaction* changes the interaction condition for
the goals after it, which narrows to the features that the marked feature dominates.

## Main definitions

* `Minimalist.Probe.Spec`: interaction and satisfaction conditions, each a finite set of feature
  bundles presenting the upper set of bundles containing one of them.
* `Minimalist.Probe.Spec.ofFeatures`: the conditions met by bearing any one of some features.
* `Minimalist.Probe.Spec.ofGeometry`, `Minimalist.Probe.Spec.relativized`: `[INT:f, SAT:g]` over a
  feature geometry, interaction copying `f` and the features it dominates.
* `Minimalist.Probe.Spec.agree`: Agree over goals exposing feature sets, with dynamic interaction.

## Main results

* `Minimalist.Probe.Spec.agree_empty`: without dynamic interaction a specification Agrees as the
  probe it denotes.
* `Minimalist.Probe.Spec.sup_toProbe_int`, `Minimalist.Probe.Spec.sup_toProbe_sat`: the join of two
  specifications is a disjunctive probe, so that `Minimalist.Probe.Spec.toProbeSupHom` preserves
  joins.
* `Minimalist.Probe.Spec.ofGeometry_toProbe_int_iff`: over a privative geometry, interacting with
  `[INT:f]` is bearing `f`.
* `Minimalist.Probe.Spec.relativized_toProbe_anti`: over a privative geometry, relativization
  reverses dominance.
* `Minimalist.Probe.Spec.subset_Ici_of_mem_dynamicUpdate`: dynamic interaction narrows the
  interaction condition to the features a dynamic feature dominates.
* `Minimalist.Probe.Spec.foldl_dynamicUpdate`, `Minimalist.Probe.Spec.mem_agree_interacted_iff`: the
  interaction condition a goal meets is the one the last goal before it bearing a dynamic feature
  sets, so the goals Agree flags are fixed by their position in the search.

## Implementation notes

A specification is a presentation: its order and join are those of the lists of bundles, and two
specifications listing different bundles may present the same conditions. The meet of two
presentations presents no meet of conditions, so specifications are a join-semilattice only.

Movement, the M subfeatures of lines 5–6 and 9–10 of (30), is not modelled. Line 13 installs the
closure of one feature marked for dynamic interaction; when a goal bears several,
`Spec.dynamicUpdate` installs the features all of them dominate, which on a chain of features is the
closure of the most specific one.

## References

* [deal-2025a]
* [deal-2024]
-/

@[expose] public section

namespace Minimalist.Probe

variable {α F : Type*}

/-- A probe specification over a feature type, `[INT:int, SAT:sat]` in [deal-2025a]'s notation.
Each condition lists bundles of features, and a goal meets it when it bears every feature of one
of them, so that a condition presents the upper set of the bundles containing one of its own:
`[INT:Ā+D, SAT:D]` is `⟨{{Ā, D}}, {{D}}⟩`, and a condition listing several bundles is a
disjunction. -/
@[ext]
structure Spec (F : Type*) where
  /-- The bundles whose bearers the probe interacts with. -/
  int : Finset (Finset F)
  /-- The bundles whose bearers halt the probe's search. -/
  sat : Finset (Finset F)

namespace Spec

/-- A specification is the pair of its conditions. -/
def equivProd : Spec F ≃ Finset (Finset F) × Finset (Finset F) where
  toFun sp := (sp.int, sp.sat)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Specifications are ordered by inclusion of both conditions' bundles. -/
instance : PartialOrder (Spec F) := equivProd.partialOrder

theorem le_def {sp sp' : Spec F} : sp ≤ sp' ↔ sp.int ⊆ sp'.int ∧ sp.sat ⊆ sp'.sat := Iff.rfl

/-- The specification with no bundles, a head without that probe. -/
instance : OrderBot (Spec F) where
  bot := ⟨∅, ∅⟩
  bot_le _ := ⟨Finset.empty_subset _, Finset.empty_subset _⟩

@[simp] theorem bot_int : (⊥ : Spec F).int = ∅ := rfl
@[simp] theorem bot_sat : (⊥ : Spec F).sat = ∅ := rfl

/-- The join of two specifications lists the bundles of either, a disjunctive probe. -/
instance [DecidableEq F] : SemilatticeSup (Spec F) := equivProd.semilatticeSup

@[simp] theorem sup_int [DecidableEq F] (sp sp' : Spec F) : (sp ⊔ sp').int = sp.int ∪ sp'.int :=
  rfl
@[simp] theorem sup_sat [DecidableEq F] (sp sp' : Spec F) : (sp ⊔ sp').sat = sp.sat ∪ sp'.sat :=
  rfl

/-- The specification whose bundles are single features, interacting with a goal that bears a
feature of `int` and satisfied by one that bears a feature of `sat`. -/
def ofFeatures (int sat : Finset F) : Spec F := ⟨int.powersetCard 1, sat.powersetCard 1⟩

/-- The state of Agree for a specification, the features copied so far and the current
interaction condition. -/
structure State (F : Type*) where
  /-- The features copied to the probe so far. -/
  copied : Finset F
  /-- The current interaction condition. -/
  int : Finset (Finset F)

variable [DecidableEq F] (sp : Spec F) (feats : α → Finset F)

/-- The features of the interaction condition a goal bears, which Agree copies from it. -/
def intFeatures (a : α) : Finset F := feats a ∩ sp.int.sup id

/-- The probe a specification denotes over goals exposing feature sets, interacting with a goal
whose features lie in the upper set the interaction condition presents, and satisfied by one
whose features lie in the upper set the satisfaction condition presents. -/
def toProbe : Probe α where
  int a := feats a ∈ upperClosure (sp.int : Set (Finset F))
  sat a := feats a ∈ upperClosure (sp.sat : Set (Finset F))
  decInt a := decidable_of_iff (∃ m ∈ sp.int, m ⊆ feats a) (by simp [mem_upperClosure])
  decSat a := decidable_of_iff (∃ m ∈ sp.sat, m ⊆ feats a) (by simp [mem_upperClosure])

@[simp] theorem toProbe_int (a : α) :
    (sp.toProbe feats).int a ↔ ∃ m ∈ sp.int, m ⊆ feats a := by
  simp [toProbe, mem_upperClosure]

@[simp] theorem toProbe_sat (a : α) :
    (sp.toProbe feats).sat a ↔ ∃ m ∈ sp.sat, m ⊆ feats a := by
  simp [toProbe, mem_upperClosure]

variable {sp feats}

/-- The join interacts with a goal iff either specification does. -/
theorem sup_toProbe_int {sp' : Spec F} {a : α} :
    ((sp ⊔ sp').toProbe feats).int a ↔ (sp.toProbe feats).int a ∨ (sp'.toProbe feats).int a := by
  simp [or_and_right, exists_or]

/-- The join is satisfied by a goal iff either specification is. -/
theorem sup_toProbe_sat {sp' : Spec F} {a : α} :
    ((sp ⊔ sp').toProbe feats).sat a ↔ (sp.toProbe feats).sat a ∨ (sp'.toProbe feats).sat a := by
  simp [or_and_right, exists_or]

variable (feats) in
/-- The probe a specification denotes over goals exposing feature sets, as a join-preserving
map: the join of two specifications denotes the join of their probes. -/
def toProbeSupHom : SupHom (Spec F) (Probe α) where
  toFun sp := sp.toProbe feats
  map_sup' _ _ := Probe.ext (fun _ ↦ sup_toProbe_int) fun _ ↦ sup_toProbe_sat

@[simp] theorem toProbeSupHom_apply : toProbeSupHom feats sp = sp.toProbe feats := rfl

variable {int sat : Finset F} {a : α}

@[simp] theorem ofFeatures_toProbe_int :
    ((ofFeatures int sat).toProbe feats).int a ↔ (feats a ∩ int).Nonempty := by
  simp [ofFeatures, Finset.powersetCard_one, Finset.Nonempty, and_comm]

@[simp] theorem ofFeatures_toProbe_sat :
    ((ofFeatures int sat).toProbe feats).sat a ↔ (feats a ∩ sat).Nonempty := by
  simp [ofFeatures, Finset.powersetCard_one, Finset.Nonempty, and_comm]

@[simp] theorem ofFeatures_intFeatures :
    (ofFeatures int sat).intFeatures feats a = feats a ∩ int := by
  simp [intFeatures, ofFeatures, Finset.powersetCard_one, Finset.sup_map]

section Geometry

variable [Preorder F] [LocallyFiniteOrderTop F]

/-- The specification `[INT:f, SAT:g]` over a feature geometry, in which a feature is below the
features it dominates: interaction with `f` copies `f` and every feature it dominates, (8a) of
[deal-2024], and satisfaction is bearing `g`. -/
def ofGeometry (f g : F) : Spec F := ofFeatures (Finset.Ici f) {g}

/-- The relativized probe `[INT:f, SAT:f]`. -/
abbrev relativized (f : F) : Spec F := ofGeometry f f

variable {f g : F}

@[simp] theorem ofGeometry_intFeatures :
    (ofGeometry f g).intFeatures feats a = feats a ∩ Finset.Ici f :=
  ofFeatures_intFeatures

/-- When a goal bears every feature dominating one it bears, as in a privative geometry, it
interacts with `[INT:f]` exactly when it bears `f`. -/
theorem ofGeometry_toProbe_int_iff (hc : IsLowerSet (↑(feats a) : Set F)) :
    ((ofGeometry f g).toProbe feats).int a ↔ f ∈ feats a := by
  rw [ofGeometry, ofFeatures_toProbe_int]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hf ↦ ⟨f, Finset.mem_inter.2 ⟨hf, Finset.mem_Ici.2 le_rfl⟩⟩⟩
  rw [Finset.mem_inter, Finset.mem_Ici] at hx
  exact hc hx.2 hx.1

/-- `[SAT:g]` is satisfied by the goals bearing `g`. -/
theorem ofGeometry_toProbe_sat : ((ofGeometry f g).toProbe feats).sat a ↔ g ∈ feats a := by
  rw [ofGeometry, ofFeatures_toProbe_sat]
  simp [Finset.Nonempty]

/-- Over a privative geometry relativization reverses dominance: the probe relativized to a
feature is at least the probe relativized to a feature it dominates, so the higher in the
geometry a probe is relativized, the fewer goals it skips ([preminger-2014]). -/
theorem relativized_toProbe_anti (hc : ∀ a, IsLowerSet (↑(feats a) : Set F)) :
    Antitone fun f ↦ (relativized f).toProbe feats := fun _ _ h ↦
  ⟨fun a ha ↦ (ofGeometry_toProbe_int_iff (hc a)).2
      (hc a h ((ofGeometry_toProbe_int_iff (hc a)).1 ha)),
    fun a ha ↦ ofGeometry_toProbe_sat.2 (hc a h (ofGeometry_toProbe_sat.1 ha))⟩

end Geometry

variable (sp feats)

section Dynamic

variable [Preorder F] [LocallyFiniteOrderTop F] (dyn : Finset F)

/-- After a goal, the interaction condition becomes any one of the features dominated by every
feature of the goal marked for dynamic interaction, and stays unchanged if the goal bears none. -/
def dynamicUpdate (a : α) (int : Finset (Finset F)) : Finset (Finset F) :=
  if h : (feats a ∩ dyn).Nonempty then ((feats a ∩ dyn).inf' h Finset.Ici).powersetCard 1 else int

/-- Agree (30) of [deal-2025a] over goals exposing feature sets, `dyn` the features marked for
dynamic interaction. The probe interacts by the current interaction condition, which starts as
`sp.int`. -/
def agree (goals : List α) : Result α (State F) :=
  Dynamic.agree (fun st ↦ ({ sp with int := st.int } : Spec F).toProbe feats)
    (fun a st ↦ ⟨st.copied ∪ (feats a ∩ st.int.sup id), st.int⟩)
    (fun a st ↦ ⟨st.copied, dynamicUpdate feats dyn a st.int⟩) ⟨∅, sp.int⟩ goals

/-- A specification halts on the first goal bearing a satisfaction feature, whatever the dynamic
interaction. -/
theorem agree_satisfier (goals : List α) :
    (sp.agree feats dyn goals).satisfier = (sp.toProbe feats).search goals :=
  Dynamic.agree_satisfier (q := sp.toProbe feats) fun _ ↦ rfl

/-- Dynamic interaction narrows the interaction condition to the features that a dynamic feature
of the goal dominates. -/
theorem subset_Ici_of_mem_dynamicUpdate {a : α} {x : F} (hx : x ∈ feats a ∩ dyn)
    {int : Finset (Finset F)} {m : Finset F} (hm : m ∈ dynamicUpdate feats dyn a int) :
    m ⊆ Finset.Ici x := by
  unfold dynamicUpdate at hm
  split at hm
  · exact (Finset.mem_powersetCard.1 hm).1.trans (Finset.inf'_le _ hx)
  · exact (‹¬ (feats a ∩ dyn).Nonempty› ⟨x, hx⟩).elim

@[simp] theorem dynamicUpdate_empty (a : α) (int : Finset (Finset F)) :
    dynamicUpdate feats ∅ a int = int := by
  simp [dynamicUpdate]

/-- Without dynamic interaction, a specification Agrees as the probe it denotes, copying the
interaction-specified features of each interacting goal. -/
theorem agree_empty (goals : List α) :
    sp.agree feats ∅ goals =
      let r := (sp.toProbe feats).agree (fun a c ↦ c ∪ sp.intFeatures feats a) ∅ goals
      ⟨⟨r.state, sp.int⟩, r.interacted, r.satisfier⟩ := by
  simp only [agree, dynamicUpdate_empty]
  generalize (∅ : Finset F) = c
  induction goals generalizing c with
  | nil => rfl
  | cons a as ih =>
    rw [Dynamic.agree_cons, Probe.agree_cons]
    dsimp only [toProbe, intFeatures] at ih ⊢
    split_ifs <;> dsimp only <;> rw [ih]

/-- Without dynamic interaction, the features a specification copies are those of the interacting
goals it inspects, whatever their order. -/
theorem copied_agree_empty [DecidableEq α] (goals : List α) :
    (sp.agree feats ∅ goals).state.copied =
      (((sp.toProbe feats).inspectedList goals).filter ((sp.toProbe feats).int ·)).toFinset.sup
        (sp.intFeatures feats) := by
  rw [agree_empty]
  simpa using Probe.agree_sup_state (p := sp.toProbe feats) (s := ∅) (goals := goals)
    (sp.intFeatures feats)

theorem dynamicUpdate_eq_of_nonempty {a : α} (h : (feats a ∩ dyn).Nonempty)
    (int int' : Finset (Finset F)) :
    dynamicUpdate feats dyn a int = dynamicUpdate feats dyn a int' := by
  simp [dynamicUpdate, h]

theorem dynamicUpdate_eq_self {a : α} (h : ¬ (feats a ∩ dyn).Nonempty) (int : Finset (Finset F)) :
    dynamicUpdate feats dyn a int = int := by
  simp [dynamicUpdate, h]

/-- After a sequence of goals the interaction condition is the one the last goal bearing a dynamic
feature sets, and the initial condition if no goal bears one. -/
theorem foldl_dynamicUpdate (int : Finset (Finset F)) (l : List α) :
    l.foldl (fun i a ↦ dynamicUpdate feats dyn a i) int =
      ((l.filter fun a ↦ (feats a ∩ dyn).Nonempty).getLast?).elim int
        fun b ↦ dynamicUpdate feats dyn b int := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.filter_append]
    by_cases h : (feats a ∩ dyn).Nonempty
    · rw [dynamicUpdate_eq_of_nonempty feats dyn h _ int]
      simp [h]
    · simp [h, dynamicUpdate_eq_self feats dyn h]

private theorem mem_interacted_iff {a : α} (st : State F) (goals : List α) :
    a ∈ (Dynamic.agree (fun st ↦ ({ sp with int := st.int } : Spec F).toProbe feats)
      (fun a st ↦ ⟨st.copied ∪ (feats a ∩ st.int.sup id), st.int⟩)
      (fun a st ↦ ⟨st.copied, dynamicUpdate feats dyn a st.int⟩) st goals).interacted ↔
    ∃ l₁ l₂, goals = l₁ ++ a :: l₂ ∧ (∀ b ∈ l₁, ¬ (sp.toProbe feats).sat b) ∧
      feats a ∈
        upperClosure (↑(l₁.foldl (fun i b ↦ dynamicUpdate feats dyn b i) st.int) : Set _) := by
  induction goals generalizing st with
  | nil => simp
  | cons x xs ih =>
    rw [Dynamic.agree_cons]
    by_cases hs : (sp.toProbe feats).sat x
    · rw [ite_eq_left (show (({ sp with int := st.int } : Spec F).toProbe feats).sat x from hs)]
      dsimp only
      constructor
      · intro ha
        split_ifs at ha with hx
        · obtain rfl := List.mem_singleton.1 ha
          exact ⟨[], xs, rfl, by simp, hx⟩
        · simp at ha
      · rintro ⟨_ | ⟨y, l₁⟩, l₂, he, hl₁, ha⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj he
          rw [ite_eq_left (show (({ sp with int := st.int } : Spec F).toProbe feats).int x from ha)]
          exact List.mem_singleton_self _
        · obtain ⟨rfl, -⟩ := List.cons.inj he
          exact absurd hs (hl₁ _ (List.mem_cons_self ..))
    · rw [ite_eq_right (show ¬ (({ sp with int := st.int } : Spec F).toProbe feats).sat x from hs)]
      dsimp only
      rw [List.mem_append, ih]
      have hupd : ∀ st' : State F, st'.int = st.int →
          (dynamicUpdate feats dyn x st'.int) = dynamicUpdate feats dyn x st.int :=
        fun _ h ↦ h ▸ rfl
      constructor
      · rintro (ha | ⟨l₁, l₂, rfl, hl₁, ha⟩)
        · split_ifs at ha with hx
          · obtain rfl := List.mem_singleton.1 ha
            exact ⟨[], xs, rfl, by simp, hx⟩
          · simp at ha
        · refine ⟨x :: l₁, l₂, rfl, ?_, ?_⟩
          · rintro b (_ | ⟨_, hb⟩)
            · exact hs
            · exact hl₁ b hb
          · rw [List.foldl_cons]
            convert ha using 3
            split_ifs <;> rfl
      · rintro ⟨_ | ⟨y, l₁⟩, l₂, he, hl₁, ha⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj he
          left
          rw [ite_eq_left (show (({ sp with int := st.int } : Spec F).toProbe feats).int x from ha)]
          exact List.mem_singleton_self _
        · obtain ⟨rfl, rfl⟩ := List.cons.inj he
          right
          refine ⟨l₁, l₂, rfl, fun b hb ↦ hl₁ b (List.mem_cons_of_mem _ hb), ?_⟩
          rw [List.foldl_cons] at ha
          convert ha using 3
          split_ifs <;> rfl

/-- Agree with dynamic interaction flags a goal iff no goal before it satisfies the probe and it
bears a feature of the interaction condition the goals before it leave, which
`foldl_dynamicUpdate` reads off the last of them bearing a dynamic feature. -/
theorem mem_agree_interacted_iff {a : α} (goals : List α) :
    a ∈ (sp.agree feats dyn goals).interacted ↔
      ∃ l₁ l₂, goals = l₁ ++ a :: l₂ ∧ (∀ b ∈ l₁, ¬ (sp.toProbe feats).sat b) ∧
        feats a ∈
          upperClosure (↑(l₁.foldl (fun i b ↦ dynamicUpdate feats dyn b i) sp.int) : Set _) :=
  mem_interacted_iff sp feats dyn ⟨∅, sp.int⟩ goals

end Dynamic

end Spec

end Minimalist.Probe
