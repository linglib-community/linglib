module

public import Linglib.Semantics.Dynamic.FileChange.Basic
public import Linglib.Semantics.Dynamic.State.Basic

/-!
# Files as information states

The points of a file are total, and its cards are kept apart from them. The points of an information
state are partial, and each carries its own referents. Restricting each point of a file to the cards
gives an information state whose points all define exactly the cards. A file that something
satisfies can be recovered from its state, and false files are told apart by their cards alone.

Under this map the meet of files is the merge of states, adding a card is random assignment, and
existential closure is restriction. The difference keeps the points of the first file that do not
subsist in the second, so Heim's negation and conditional are those of Groenendijk, Stokhof and
Veltman. The join is not the union of states, which keeps a referent that only some points define:
it is the union restricted to the shared cards.

## Main definitions

* `File.toState`, `File.toStateHom`: the information state of a file.
* `File.equivSigmaUniformAt`: files are information states together with a base.

## Main results

* `File.toState_le_toState_iff`: on files that some point satisfies, the order of files is the order
  of their information states.
* `File.toState_inf`, `File.toState_restrict`, `File.toState_sup`, `File.toState_sdiff`: the
  operations on files as operations on information states.
* `FCP.toState_of_mem_neg`, `FCP.toState_of_mem_cond`: negation and the conditional on information
  states.

## References

* [heim-1982]
* [groenendijk-stokhof-veltman-1996]
* [kamp-vangenabith-reyle-2011]
-/

@[expose] public section

namespace DynamicSemantics

variable {W V M : Type*}

namespace File

variable {F G H : File W V M} {p q : Possibility W V M} {r : Possibility W V (Part M)} {x : V}

open Possibility

/-!
### The information state of a file

Each point of a file, restricted to the cards, is a partial possibility, and these form the
information state of the file. Every point of the state defines exactly the cards, so the state of a
file that something satisfies determines the file. A false file has the empty state, whatever its
cards.
-/

/-- The information state of a file consists of its points, each restricted to the cards. -/
def toState (F : File W V M) : State W V M := (·.res F.dom) '' F.sat

theorem mem_toState : r ∈ F.toState ↔ ∃ p ∈ F.sat, p.res F.dom = r := Iff.rfl

@[simp] theorem res_mem_toState : p.res F.dom ∈ F.toState ↔ p ∈ F.sat :=
  ⟨fun ⟨_, hq, h⟩ ↦ F.mem_sat_of_eqOn (res_eq_res_iff.1 h) hq, fun h ↦ ⟨p, h, rfl⟩⟩

@[simp] theorem toState_eq_empty_iff : F.toState = ∅ ↔ F.sat = ∅ := Set.image_eq_empty

theorem uniformAt_toState (F : File W V M) : State.UniformAt F.dom F.toState := by
  rintro _ ⟨_, _, rfl⟩
  rfl

theorem world_image_toState (F : File W V M) : Possibility.world '' F.toState = F.worlds :=
  Set.image_image _ _ _

theorem toState_mono : Monotone (toState : File W V M → State W V M) := fun _ _ h ↦
  State.le_def.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, res_mem_toState.2 (sat_mono h hp), res_le_res_iff.2 ⟨dom_anti h, .refl _ _⟩⟩

/-- The information state of a file, as a monotone map. -/
def toStateHom : File W V M →o State W V M := ⟨toState, toState_mono⟩

@[simp] theorem toStateHom_apply (F : File W V M) : toStateHom F = F.toState := rfl

/-- A file that some point satisfies lies below another exactly when its information state is at
least as informative. -/
theorem toState_le_toState_iff (hF : F.sat.Nonempty) : F.toState ≤ G.toState ↔ F ≤ G := by
  refine ⟨fun h ↦ ?_, fun h ↦ toState_mono h⟩
  have key : ∀ p ∈ F.sat, G.dom ⊆ F.dom ∧ p ∈ G.sat := fun p hp ↦ by
    obtain ⟨_, ⟨q, hq, rfl⟩, hle⟩ := State.le_def.1 h _ (res_mem_toState.2 hp)
    obtain ⟨hdom, he⟩ := res_le_res_iff.1 hle
    exact ⟨hdom, G.mem_sat_of_eqOn he hq⟩
  exact le_iff.2 ⟨(key _ hF.some_mem).1, fun p hp ↦ (key p hp).2⟩

theorem toState_inj (hF : F.sat.Nonempty) : F.toState = G.toState ↔ F = G := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have hG : G.sat.Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, ← toState_eq_empty_iff] at hF ⊢
    exact h ▸ hF
  exact ((toState_le_toState_iff hF).1 h.le).antisymm ((toState_le_toState_iff hG).1 h.ge)

theorem familiar_toState_iff (hF : F.sat.Nonempty) : F.toState.Familiar x ↔ x ∈ F.dom :=
  ⟨fun h ↦ h _ (res_mem_toState.2 hF.some_mem), fun h r hr ↦ (uniformAt_toState F r hr).ge h⟩

theorem novel_toState (hx : x ∉ F.dom) : F.toState.Novel x := fun r hr h ↦
  hx ((uniformAt_toState F r hr).le h)

theorem novel_toState_iff (hF : F.sat.Nonempty) : F.toState.Novel x ↔ x ∉ F.dom :=
  ⟨fun h ↦ h _ (res_mem_toState.2 hF.some_mem), novel_toState⟩

/-- The files are the information states together with a base: a set of cards and a state uniform at
it. -/
noncomputable def equivSigmaUniformAt [Nonempty M] :
    File W V M ≃ Σ X : Set V, {s : State W V M // State.UniformAt X s} where
  toFun F := ⟨F.dom, F.toState, uniformAt_toState F⟩
  invFun s :=
    { dom := s.1
      sat := {p | p.res s.1 ∈ s.2.1}
      mem_sat_of_eqOn := fun p q h (hp : p.res s.1 ∈ s.2.1) ↦
        show q.res s.1 ∈ s.2.1 from res_eq_res_iff.2 h ▸ hp }
  left_inv F := File.ext rfl <| Set.ext fun _ ↦ res_mem_toState
  right_inv s := Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| State.ext fun r ↦
    ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hr ↦ by
      obtain ⟨p, hp⟩ := exists_res_eq r
      rw [s.2.2 r hr] at hp
      exact ⟨p, show p.res s.1 ∈ s.2.1 from hp ▸ hr, hp⟩⟩

@[simp] theorem toState_top [Nonempty M] : (⊤ : File W V M).toState = ⊤ := State.ext fun r ↦ by
  rw [State.mem_top, ← funext_iff (g := fun _ ↦ ⊥)]
  refine ⟨fun ⟨p, _, h⟩ ↦ funext (domain_eq_empty_iff.1 (h ▸ rfl)), fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_res_eq r
  rw [domain_eq_empty_iff.2 (congrFun h)] at hp
  exact ⟨p, trivial, hp⟩

/-- The information state of a meet of files is the merge of their information states. -/
theorem toState_inf (F G : File W V M) : (F ⊓ G).toState = F.toState * G.toState := by
  classical
  ext r
  rw [State.mem_mul]
  constructor
  · rintro ⟨p, ⟨hF, hG⟩, rfl⟩
    exact ⟨_, res_mem_toState.2 hF, _, res_mem_toState.2 hG, isLUB_pair_iff.2
      ⟨res_le_res_iff.2 ⟨Set.subset_union_left, .refl _ _⟩,
        res_le_res_iff.2 ⟨Set.subset_union_right, .refl _ _⟩, subset_rfl⟩⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, h⟩
    obtain ⟨hpr, hqr, -⟩ := isLUB_pair_iff.1 h
    let t : Possibility W V M := ⟨p.world, F.dom.piecewise p.assignment q.assignment⟩
    have hpt : p.EqOn t F.dom := ⟨rfl, (Set.piecewise_eqOn _ _ _).symm⟩
    have htr : t.res (F ⊓ G).dom = r := by
      refine eq_of_le_of_domain_eq (res_le_iff.2 ⟨hpr.1, fun v hv ↦ ?_⟩)
        (domain_eq_of_isLUB h).symm
      by_cases hF : v ∈ F.dom
      · exact hpt.assignment_eqOn hF ▸ (res_le_iff.1 hpr).2 v hF
      · rw [show t.assignment v = _ from Set.piecewise_eq_of_notMem _ _ _ hF]
        exact (res_le_iff.1 hqr).2 v (hv.resolve_left hF)
    have hqt : q.EqOn t G.dom := ⟨hqr.1.trans hpr.1.symm, fun v hv ↦
      (mem_res_assignment.1 (htr.symm ▸ (res_le_iff.1 hqr).2 v hv :
        q.assignment v ∈ (t.res (F ⊓ G).dom).assignment v)).2.symm⟩
    exact ⟨t, ⟨F.mem_sat_of_eqOn hpt hp, G.mem_sat_of_eqOn hqt hq⟩, htr⟩

/-- Random assignment at a card that a file lacks gives the information state of the file with the
card added. -/
theorem randomAssign_toState [DecidableEq V] (hx : x ∉ F.dom) :
    F.toState.randomAssign x = (F ⊓ atomAt x fun _ _ ↦ True).toState := by
  have hdom : (F ⊓ atomAt x fun _ _ ↦ True).dom = insert x F.dom := by simp
  ext r
  simp only [mem_toState, hdom]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, m, rfl⟩
    have he := eqOn_update (p := p) hx m
    refine ⟨p.update x m, ⟨F.mem_sat_of_eqOn he hp, trivial⟩, ?_⟩
    rw [res_insert, res_eq_res_iff.2 he.symm]
    simp
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨_, res_mem_toState.2 hp, _, res_insert⟩

/-- The information state of an existential closure is the restriction of the information state. -/
theorem toState_restrict (F : File W V M) (X : Set V) :
    (F.restrict X).toState = F.toState.restrict X := by
  have key (p : Possibility W V M) : (p.res F.dom).restrict X = p.res (F.restrict X).dom := by
    rw [restrict_res, Set.inter_comm, dom_restrict]
  ext r
  constructor
  · rintro ⟨p, ⟨q, hq, h⟩, rfl⟩
    exact ⟨_, res_mem_toState.2 hq,
      (key q).trans (res_eq_res_iff.2 (h.mono Set.inter_subset_right))⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, ⟨q, hq, .refl _ _⟩, (key q).symm⟩

/-- The information state of a join of files is the union of their information states, restricted to
the cards that the files share. -/
theorem toState_sup (F G : File W V M) :
    (F ⊔ G).toState = State.restrict (F.dom ∩ G.dom) (F.toState ∪ G.toState) := by
  have h₁ : F ⊔ G = F.restrict (F.dom ∩ G.dom) ⊔ G.restrict (F.dom ∩ G.dom) := by
    rw [restrict_eq_sup F, restrict_eq_sup G, ← sup_sup_distrib_right, ← restrict_eq_sup,
      eq_comm, restrict_eq_self_iff, dom_sup]
  have h₂ : (F.restrict (F.dom ∩ G.dom)).dom = (G.restrict (F.dom ∩ G.dom)).dom := by
    ext; simp
  have h₃ {A B : File W V M} (h : A.dom = B.dom) : (A ⊔ B).toState = A.toState ∪ B.toState := by
    rw [toState, sat_sup, dom_sup, ← h, Set.inter_self, restrict_dom, h, restrict_dom,
      Set.image_union, ← h]
    simp only [toState, h]
    rfl
  rw [h₁, h₃ h₂, toState_restrict, toState_restrict]
  exact (Set.image_union _ _ _).symm

/-- When the second file has every card of the first, the information state of the difference keeps
the points of the first that do not subsist in the second, those that no point of the second
extends. -/
theorem toState_sdiff (h : F.dom ⊆ G.dom) :
    (F \ G).toState = {r ∈ F.toState | r ∉ lowerClosure G.toState} := by
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_sat_sdiff] at hp
    refine ⟨res_mem_toState.2 hp.1, ?_⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, hle⟩
    exact hp.2 q hq (res_le_res_iff.1 hle).2.symm
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    exact ⟨p, mem_sat_sdiff.2 ⟨hp, fun q hq he ↦
      hn ⟨_, res_mem_toState.2 hq, res_le_res_iff.2 ⟨h, he.symm⟩⟩⟩, rfl⟩

/-- When each file has every card of the one before, the information state of `F \ (G \ H)` keeps
the points of `F` whose every extension in `G` subsists in `H`. -/
theorem toState_sdiff_sdiff (h : F.dom ⊆ G.dom) (h' : G.dom ⊆ H.dom) :
    (F \ (G \ H)).toState =
      {r ∈ F.toState | ∀ q ∈ G.toState, r ≤ q → q ∈ lowerClosure H.toState} := by
  rw [toState_sdiff (G := G \ H) h, toState_sdiff h']
  ext r
  refine and_congr_right fun _ ↦
    ⟨fun hn q hq hrq ↦ by_contra fun hH ↦ hn ⟨q, ⟨hq, hH⟩, hrq⟩, ?_⟩
  rintro hn ⟨q, ⟨hq, hH⟩, hrq⟩
  exact hH (hn q hq hrq)

end File

/-! ### File change on information states -/

namespace FCP

variable {F F' : File W V M} {φ ψ : FCP W V M}

/-- Negation keeps the points of the input that do not subsist in the update, when the update
removes no card. This is the negation of [groenendijk-stokhof-veltman-1996], Def. 3.1. -/
theorem toState_of_mem_neg (hφ : φ.IsEliminative) (h : F' ∈ PartialUpdate.neg φ F) :
    ∃ G ∈ φ F, F'.toState = {r ∈ F.toState | r ∉ lowerClosure G.toState} := by
  obtain ⟨G, hG, rfl⟩ := PartialUpdate.mem_neg.mp h
  exact ⟨G, hG, File.toState_sdiff (File.dom_anti (hφ F G hG))⟩

/-- The conditional keeps the points of the input whose every extension in the update by the
antecedent subsists in the further update by the consequent, when neither update removes a card.
This is the conditional of [groenendijk-stokhof-veltman-1996], Fact 3.2. -/
theorem toState_of_mem_cond (hφ : φ.IsEliminative) (hψ : ψ.IsEliminative)
    (h : F' ∈ PartialUpdate.cond φ ψ F) :
    ∃ G ∈ φ F, ∃ H ∈ ψ G, F'.toState =
      {r ∈ F.toState | ∀ q ∈ G.toState, r ≤ q → q ∈ lowerClosure H.toState} := by
  obtain ⟨G, hG, H, hH, rfl⟩ := PartialUpdate.mem_cond.mp h
  exact ⟨G, hG, H, hH, File.toState_sdiff_sdiff (File.dom_anti (hφ F G hG))
    (File.dom_anti (hψ G H hH))⟩

end FCP

end DynamicSemantics
