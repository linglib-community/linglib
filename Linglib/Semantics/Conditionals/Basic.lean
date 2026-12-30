module

public import Mathlib.Basic.Rel
public import Mathlib.Order.Filter.Ker
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Linglib.Logic.Nonmonotonic.Selection.Basic

/-!
# Conditional operators

At a point of evaluation a conditional with antecedent `p` has a set of true consequents. When the
consequents are closed under weakening and conjunction they form a filter, and *if p, q* is true
if `q` belongs to the filter of `p`. The principles about a single antecedent are conditions on
that filter: conditional excluded middle says that it is trivial or an ultrafilter, and modus
ponens that it converges to the point of evaluation when the antecedent is true there.

A selection of antecedent-worlds gives the principal filter of the selected worlds, so that
*if p, q* is true if `q` holds at each of them. The *strict* conditional selects the accessible
antecedent-worlds.

## Main definitions

* `filterImp`: the conditional of a family of filters, one for each antecedent.
* `selectionImp`: the conditional of a family of selections of antecedent-worlds.
* `materialImp`, `strictImp`: the material and strict conditionals.
* `might`: the *might* counterfactual of a *would* conditional.

## Main results

* `forall_mem_filterImp_or_compl_iff`: conditional excluded middle for an antecedent.
* `forall_filterImp_subset_materialImp_iff`, `forall_inter_subset_filterImp_iff`: modus ponens and
  conjunctive sufficiency for an antecedent.
* `forall_mem_filterImp_of_sInter_subset_iff`: the consequents of an antecedent are closed under
  arbitrary conjunction if and only if its filter is principal.
* `selectionImp_eq_core`: the conditional of a selection is necessity along the relation to the
  selected worlds.

## Implementation notes

The filter of an antecedent is an encoding chosen here and not a definition of the works cited. It
covers the conditionals that quantify over selected worlds and Lewis's conditional, which selects
none.

## References

* [D. Lewis, *Counterfactuals* (1973)][lewis-1973b]
* [D. Lewis, *Adverbs of Quantification* (1975)][lewis-1975]
* [R. C. Stalnaker, *A Theory of Conditionals* (1968)][stalnaker-1968]
* [R. C. Stalnaker, *Indicative conditionals* (1975)][stalnaker-1975]
* [R. C. Stalnaker, *A Defense of Conditional Excluded Middle* (1981)][stalnaker-1981]
* [A. Kratzer, *The Notional Category of Modality* (1981)][kratzer-1981]
* [A. Kratzer, *Conditionals* (1986)][kratzer-1986]
* [C. Condoravdi, *Temporal Interpretation of Modals: Modals for the Present and for the Past*
  (2002)][condoravdi-2002]
* [K. von Fintel, *NPI Licensing, Strawson Entailment, and Context Dependency*
  (1999)][von-fintel-1999]
* [B. Grusdt, D. Lassiter and M. Franke, *Probabilistic Modeling of Rational Communication with
  Conditionals* (2022)][grusdt-lassiter-franke-2022]
* [T. Mizuno, *Strategies for Anderson Conditionals: Their Implications for the Typology of
  O-Marking and X-Marking* (2024)][mizuno-2024]
-/

@[expose] public section

namespace Conditional

open Filter Nonmonotonic

variable {I W : Type*} {access : I → Set W} {p p' q q' : Set W} {i : I} {w : W}

/-! ### Material conditional -/

/-- The **material conditional** is true wherever the antecedent fails or the consequent holds. -/
def materialImp (p q : Set W) : Set W := {w | w ∈ p → w ∈ q}

@[simp]
theorem mem_materialImp : w ∈ materialImp p q ↔ (w ∈ p → w ∈ q) := Iff.rfl

theorem contraposition : materialImp p q ⊆ materialImp qᶜ pᶜ :=
  fun _ h hq hp ↦ hq (h hp)

/-! ### Conditionals of a filter -/

section Filter

variable {F : I → Set W → Filter W} {r : Set W}

/-- The **conditional of a family of filters** is true at `i` if `q` belongs to the filter `F i p`
of the antecedent. -/
def filterImp (F : I → Set W → Filter W) (p q : Set W) : Set I := {i | q ∈ F i p}

@[simp]
theorem mem_filterImp : i ∈ filterImp F p q ↔ q ∈ F i p := Iff.rfl

theorem filterImp_mono_right (hq : q ⊆ q') : filterImp F p q ⊆ filterImp F p q' :=
  fun _ h ↦ mem_of_superset h hq

theorem filterImp_inter : filterImp F p (q ∩ r) = filterImp F p q ∩ filterImp F p r :=
  Set.ext fun _ ↦ inter_mem_iff

/-- Conditional excluded middle holds for an antecedent if and only if its filter is trivial or an
ultrafilter. -/
theorem forall_mem_filterImp_or_compl_iff :
    (∀ q, i ∈ filterImp F p q ∨ i ∈ filterImp F p qᶜ) ↔ F i p = ⊥ ∨ IsAtom (F i p) := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun h₀ ↦ ⟨h₀, fun G hG ↦ by_contra fun hne ↦ ?_⟩, ?_⟩
  · refine hG.not_ge fun q hq ↦ (h q).resolve_right fun hc ↦ hne ?_
    exact empty_mem_iff_bot.1 (Set.inter_compl_self q ▸ inter_mem hq (hG.le hc))
  · rintro (h | h) q
    · exact .inl (mem_filterImp.2 (h ▸ mem_bot))
    · exact (Ultrafilter.ofAtom (F i p) h).mem_or_compl_mem q

/-- The consequents of an antecedent are closed under arbitrary conjunction if and only if its
filter is principal. -/
theorem forall_mem_filterImp_of_sInter_subset_iff :
    (∀ (Γ : Set (Set W)) (q : Set W), ⋂₀ Γ ⊆ q →
        (∀ r ∈ Γ, i ∈ filterImp F p r) → i ∈ filterImp F p q) ↔ F i p = 𝓟 (F i p).ker := by
  refine ⟨fun h ↦ le_antisymm (le_principal_iff.2 ?_) (giPrincipalKer.gc.l_u_le _),
    fun h Γ q hq hΓ ↦ ?_⟩
  · exact h {r | r ∈ F i p} _ subset_rfl fun _ ↦ id
  · rw [mem_filterImp, h, mem_principal]
    exact (Set.subset_sInter fun r hr _ hv ↦ mem_ker.1 hv r (hΓ r hr)).trans hq

/-- Modus ponens holds for an antecedent if and only if its filter at each antecedent-world is
coarser than the principal filter of that world. -/
theorem forall_filterImp_subset_materialImp_iff {F : W → Set W → Filter W} :
    (∀ q, filterImp F p q ⊆ materialImp p q) ↔ ∀ w ∈ p, pure w ≤ F w p :=
  ⟨fun h _ hw q hq ↦ h q hq hw, fun h _ w hq hw ↦ h w hw hq⟩

/-- Conjunctive sufficiency holds for an antecedent if and only if its filter at each
antecedent-world is finer than the principal filter of that world. -/
theorem forall_inter_subset_filterImp_iff {F : W → Set W → Filter W} :
    (∀ q, p ∩ q ⊆ filterImp F p q) ↔ ∀ w ∈ p, F w p ≤ pure w :=
  ⟨fun h _ hw q hq ↦ h q ⟨hw, hq⟩, fun h _ w hw ↦ h w hw.1 hw.2⟩

end Filter

/-! ### Conditionals of a selection

Conditional excluded middle holds if at most one world is selected, and modus ponens if an
antecedent-world is among the worlds selected at it. The principles that relate antecedents, such
as antecedent strengthening, depend on how the selection varies with the antecedent. -/

section Selection

variable {D : I → Selection W} {r : Set W}

/-- The **conditional of a family of selections** is true at `i` if `q` holds at every world that
the selection at `i` selects from `p`. With one world selected it is the conditional of
[stalnaker-1968]. -/
def selectionImp (D : I → Selection W) (p q : Set W) : Set I :=
  filterImp (fun i p ↦ 𝓟 ((D i).select p)) p q

@[simp]
theorem mem_selectionImp : i ∈ selectionImp D p q ↔ (D i).select p ⊆ q := Iff.rfl

/-- The conditional of a selection is necessity along the relation of `i` to the worlds selected
for the antecedent. -/
theorem selectionImp_eq_core :
    selectionImp D p q = SetRel.core {x | x.2 ∈ (D x.1).select p} q := rfl

theorem selectionImp_mono_right (hq : q ⊆ q') : selectionImp D p q ⊆ selectionImp D p q' :=
  filterImp_mono_right hq

theorem selectionImp_inter : selectionImp D p (q ∩ r) = selectionImp D p q ∩ selectionImp D p r :=
  filterImp_inter

theorem selectionImp_eq_univ_of_subset (h : p ⊆ q) : selectionImp D p q = Set.univ :=
  Set.eq_univ_of_forall fun i ↦ ((D i).select_subset p).trans h

theorem selectionImp_eq_univ (h : ∀ i, (D i).select p ⊆ q) : selectionImp D p q = Set.univ :=
  Set.eq_univ_of_forall h

theorem selectionImp_anti_left (hD : ∀ i, (D i).select p' ⊆ (D i).select p) :
    selectionImp D p q ⊆ selectionImp D p' q :=
  fun i h ↦ (hD i).trans h

theorem mem_selectionImp_union (hD : (D i).select (p ∪ p') ⊆ (D i).select p ∪ (D i).select p')
    (hp : i ∈ selectionImp D p q) (hp' : i ∈ selectionImp D p' q) : i ∈ selectionImp D (p ∪ p') q :=
  fun _ hv ↦ (hD hv).elim (hp ·) (hp' ·)

theorem mem_selectionImp_or (h : ((D i).select p).Subsingleton)
    (hq : i ∈ selectionImp D p (q ∪ r)) :
    i ∈ selectionImp D p q ∨ i ∈ selectionImp D p r := by
  rcases h.eq_empty_or_singleton with h0 | ⟨v, hv⟩
  · exact .inl (by simp [h0])
  · simpa only [mem_selectionImp, hv, Set.singleton_subset_iff, Set.mem_union] using hq

theorem mem_selectionImp_or_compl (h : ((D i).select p).Subsingleton) :
    i ∈ selectionImp D p q ∨ i ∈ selectionImp D p qᶜ :=
  mem_selectionImp_or h (by simp)

theorem not_mem_selectionImp_and_compl {v v' : W} (hv : v ∈ (D i).select p)
    (hv' : v' ∈ (D i).select p) (hq : v ∈ q) (hq' : v' ∉ q) :
    i ∉ selectionImp D p q ∧ i ∉ selectionImp D p qᶜ :=
  ⟨fun h ↦ hq' (h hv'), fun h ↦ h hv hq⟩

theorem forall_mem_selectionImp_or_compl_iff :
    (∀ r : Set W, i ∈ selectionImp D p r ∨ i ∈ selectionImp D p rᶜ) ↔
      ((D i).select p).Subsingleton := by
  refine ⟨fun h v hv u hu ↦ ?_, fun h _ ↦ mem_selectionImp_or_compl h⟩
  rcases forall_mem_filterImp_or_compl_iff.1 h with h | h
  · exact absurd hv ((principal_eq_bot_iff.1 h) ▸ Set.notMem_empty v)
  · exact pure_injective <| ((h.le_iff_eq (pure_neBot.ne)).1 (pure_le_principal v |>.2 hv)).trans
      ((h.le_iff_eq (pure_neBot.ne)).1 (pure_le_principal u |>.2 hu)).symm

theorem selectionImp_subset_materialImp {D : W → Selection W} (hD : ∀ w ∈ p, w ∈ (D w).select p) :
    selectionImp D p q ⊆ materialImp p q :=
  fun w h hp ↦ h (hD w hp)

theorem materialImp_eq_selectionImp :
    materialImp p q = selectionImp (fun w ↦ Selection.restrict {w}) p q :=
  Set.ext fun _ ↦ ⟨fun h _ hv ↦
      (Set.mem_singleton_iff.1 hv.1) ▸ h ((Set.mem_singleton_iff.1 hv.1) ▸ hv.2),
    fun h hp ↦ h ⟨rfl, hp⟩⟩

end Selection

/-! ### Strict conditional -/

/-- The **strict conditional** over an accessibility map is true at `i` if the consequent holds at
every accessible antecedent-world. The evaluation points may differ from the worlds quantified over,
as for a historical modal base evaluated at world-time indices ([condoravdi-2002]). -/
def strictImp (access : I → Set W) (p q : Set W) : Set I :=
  selectionImp (fun i ↦ .restrict (access i)) p q

@[simp]
theorem mem_strictImp : i ∈ strictImp access p q ↔ access i ∩ p ⊆ q := Iff.rfl

theorem mem_strictImp_forall :
    i ∈ strictImp access p q ↔ ∀ w ∈ access i, w ∈ p → w ∈ q :=
  ⟨fun h _ hw hp ↦ h ⟨hw, hp⟩, fun h w hw ↦ h w hw.1 hw.2⟩

theorem strictImp_mono_right (hq : q ⊆ q') :
    strictImp access p q ⊆ strictImp access p q' :=
  selectionImp_mono_right hq

theorem strictImp_anti_left (hp : p' ⊆ p) :
    strictImp access p q ⊆ strictImp access p' q :=
  selectionImp_anti_left fun _ ↦ Set.inter_subset_inter_right _ hp

theorem strictImp_union_left :
    strictImp access (p ∪ p') q = strictImp access p q ∩ strictImp access p' q :=
  Set.ext fun _ ↦ by
    simp only [mem_strictImp, Set.inter_union_distrib_left, Set.union_subset_iff,
      Set.mem_inter_iff]

theorem mem_strictImp_of_subset (h : access i ⊆ q) :
    i ∈ strictImp access p q :=
  Set.inter_subset_left.trans h

theorem not_subset_of_mem_strictImp
    (hm : i ∈ strictImp access p q) (hq : ¬ access i ⊆ q) :
    ¬ access i ⊆ p :=
  fun hp ↦ hq (fun _ hw ↦ hm ⟨hw, hp hw⟩)

theorem strict_implies_material {R : W → Set W} (h_refl : w ∈ R w)
    (h : w ∈ strictImp R p q) : w ∈ materialImp p q :=
  fun hp ↦ h ⟨h_refl, hp⟩

/-- A proposition is necessary wherever it is true and impossible wherever it is false if and only
if its truth value at a world is its truth value at every world accessible from there. -/
theorem subset_strictImp_and_compl_iff {access : W → Set W} :
    p ⊆ strictImp access Set.univ p ∧ pᶜ ⊆ strictImp access Set.univ pᶜ ↔
      ∀ w, ∀ v ∈ access w, (v ∈ p ↔ w ∈ p) :=
  ⟨fun h _ _ hv ↦
      ⟨fun hp ↦ by_contra fun hw ↦ h.2 hw ⟨hv, trivial⟩ hp, fun hw ↦ h.1 hw ⟨hv, trivial⟩⟩,
    fun h ↦ ⟨fun w hw v hv ↦ (h w v hv.1).2 hw, fun w hw v hv hp ↦ hw ((h w v hv.1).1 hp)⟩⟩

/-! ### *Might* -/

/-- The ***might* counterfactual** of a *would* conditional `op` is *not (if p, would not q)*
([lewis-1973b] §1.5). -/
def might (op : Set W → Set W → Set W) (p q : Set W) : Set W := (op p qᶜ)ᶜ

@[simp]
theorem mem_might {op : Set W → Set W → Set W} : w ∈ might op p q ↔ w ∉ op p qᶜ := Iff.rfl

instance {op : Set W → Set W → Set W} [Decidable (w ∈ op p qᶜ)] : Decidable (w ∈ might op p q) :=
  inferInstanceAs (Decidable (w ∉ _))

end Conditional
