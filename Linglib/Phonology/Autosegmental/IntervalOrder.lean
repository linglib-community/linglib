/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.IntervalOrder.Extension
public import Linglib.Core.Order.IntervalOrder.Representation
public import Linglib.Core.Relation.ReflTransGen
public import Linglib.Phonology.Autosegmental.Hull

/-!
# Representations in time

Read in time, the order of each tier is precedence and an association line is overlap. A *reading*
of a representation sends its positions to events so that the order of each tier goes to a
precedence and each line to a relation between events. A representation has an *interval order* if
some interval order on its positions extends the order of each tier and leaves associated positions
incomparable, which is to say that it has a reading in intervals of a line of time.

If a position precedes the start of a line, it ends before the other end of the line does. The
precedences and overlaps that a representation states are *consistent* if no chain of such steps
returns to the position it starts from, and a representation has an interval order if and only if
they are. Two crossing lines are a chain of two steps that returns, so a representation with an
interval order obeys the No-Crossing Constraint. A chain between tiers that form a forest can return
only by way of two crossing lines, so there the converse holds. Around a cycle of three tiers, lines
that cross none pairwise can form a chain of three steps that returns.

A reading in intervals does not tell a representation from its hull: a position that overlaps two
slots overlaps every slot between them, whether or not a line says so. On a forest of tiers, the
representations whose lines are exactly the overlaps of a reading in intervals are those that obey
the No-Crossing Constraint and are their own hulls.

## Main definitions

* `Autosegmental.AR.IsReading`: a map of the positions reads the tiers as a precedence and the lines
  as a relation.
* `Autosegmental.AR.HasIntervalOrder`: the representation has an interval order.

## Main results

* `AR.hasIntervalOrder_iff_exists_isReading`: a representation has an interval order exactly when it
  has a reading in intervals.
* `Autosegmental.AR.hasIntervalOrder_iff_forall_not_transGen`: a representation has an interval
  order exactly when the precedences and overlaps it states are consistent.
* `Autosegmental.AR.HasIntervalOrder.noCrossing`: a representation with an interval order obeys the
  NCC.
* `Autosegmental.AR.noCrossing_iff_hasIntervalOrder_of_isAcyclic`: on a forest of tiers the converse
  holds, and `AR.noCrossing_iff_hasIntervalOrder_of_card_le_two` on at most two tiers.
* `Autosegmental.AR.exists_noCrossing_not_hasIntervalOrder`: on a cycle of three tiers it fails.
* `Autosegmental.AR.IsReading.hull`: a reading in intervals of a representation is a reading of its
  hull.
* `AR.noCrossing_and_hull_eq_iff_exists_isReading`: on a forest of tiers, the NCC and equality with
  the hull characterize the representations whose lines are the overlaps of a reading.

## Implementation notes

A representation fixes precedence only within tiers, so a floating tone and a toneless timing slot
can be ordered either way: a representation has interval orders, generally many, and is not one. The
least precedence it forces is not an interval order in general, since two tiers without lines form a
`2 + 2`. The reading built on a forest of tiers orders such a pair by an arbitrary linear order of
the tiers.

## References

* [sagey-1988]
* [bird-klein-1990]
* [fishburn-1970]
-/

@[expose] public section

namespace Autosegmental

open NonemptyInterval Relation

namespace AR

variable {ι : Type*} {τ : ι → Type*}

/-! ### Readings -/

section Reading

variable {E : Type*} {X : AR τ} {prec ov ov' : E → E → Prop} {I : X.Pos → E}

variable (X prec ov I) in
/-- `I` reads `X` in the events `E`: it sends the order of each tier to the precedence `prec`
and each line to the relation `ov`. -/
structure IsReading : Prop where
  /-- The order of each tier is precedence. -/
  prec_of_lt : ∀ ⦃v w⦄, v < w → prec (I v) (I w)
  /-- Each line is in the relation. -/
  ov_of_adj : ∀ ⦃v w⦄, X.assoc.Adj v w → ov (I v) (I w)

theorem IsReading.mono (h : X.IsReading prec ov I) (hov : ∀ ⦃a b⦄, ov a b → ov' a b) :
    X.IsReading prec ov' I :=
  ⟨h.prec_of_lt, fun _ _ hvw ↦ hov (h.ov_of_adj hvw)⟩

/-- A reading obeys the No-Crossing Constraint when its relation joins no two precedences
crosswise. -/
theorem IsReading.noCrossing (h : X.IsReading prec ov I)
    (hc : ∀ ⦃w x y z⦄, prec w x → prec y z → ov w z → ov x y → False) : X.NoCrossing :=
  noCrossing_iff_not_lt_of_adj.2 fun _ _ _ _ h₁ h₂ hv hw ↦
    hc (h.prec_of_lt hv) (h.prec_of_lt hw) (h.ov_of_adj h₁) (h.ov_of_adj h₂)

end Reading

/-! ### Interval orders -/

variable (X : AR τ) in
/-- `X` has an interval order: an interval order on its positions that extends the order of
each tier and leaves associated positions incomparable. -/
def HasIntervalOrder : Prop :=
  ∃ r : X.Pos → X.Pos → Prop, IsIntervalOrder X.Pos r ∧ (∀ ⦃v w⦄, v < w → r v w) ∧
    ∀ ⦃v w⦄, X.assoc.Adj v w → ¬ r w v

variable {X : AR τ}

/-- A reading in intervals, with precedence and overlap, gives an interval order. -/
theorem IsReading.hasIntervalOrder {T : Type*} [LinearOrder T] {I : X.Pos → NonemptyInterval T}
    (h : X.IsReading Precedes (IncompRel Precedes) I) : X.HasIntervalOrder :=
  ⟨InvImage Precedes I, isIntervalOrder_precedes.invImage I, h.prec_of_lt,
    fun _ _ hvw ↦ (h.ov_of_adj hvw).2⟩

/-- A representation has an interval order exactly when it has a reading in the intervals of some
line of time, with precedence and overlap. -/
theorem hasIntervalOrder_iff_exists_isReading.{u} {ι : Type u} {τ : ι → Type*} {X : AR τ} :
    X.HasIntervalOrder ↔ ∃ (T : Type u) (_ : LinearOrder T) (I : X.Pos → NonemptyInterval T),
      X.IsReading Precedes (IncompRel Precedes) I :=
  ⟨fun ⟨r, _, hlt, hadj⟩ ↦ ⟨_, inferInstance, IsIntervalOrder.toInterval r,
      fun _ _ hvw ↦ IsIntervalOrder.precedes_toInterval_iff.2 (hlt hvw),
      fun _ _ hvw ↦ IsIntervalOrder.incompRel_precedes_toInterval_iff.2 ⟨hadj hvw.symm, hadj hvw⟩⟩,
    fun ⟨_, _, _, h⟩ ↦ h.hasIntervalOrder⟩

/-- A representation has an interval order exactly when the precedences and overlaps it states
are consistent ([bird-klein-1990]): no chain of steps, each from a position to a later one on its
tier and then along a line or not, returns to the position it starts from. -/
theorem hasIntervalOrder_iff_forall_not_transGen : X.HasIntervalOrder ↔
    ∀ v, ¬ TransGen (Relation.Comp (· < ·) (ReflGen X.assoc.Adj)) v v :=
  exists_isIntervalOrder_iff

instance [Fintype ι] [DecidableEq ι] : Decidable X.HasIntervalOrder :=
  decidable_of_iff' _ hasIntervalOrder_iff_forall_not_transGen

/-- A representation with an interval order obeys the No-Crossing Constraint ([sagey-1988]): two
crossing lines would make the order of their tiers a `2 + 2`. -/
theorem HasIntervalOrder.noCrossing (h : X.HasIntervalOrder) : X.NoCrossing := by
  obtain ⟨r, hr, hlt, hadj⟩ := h
  exact (IsReading.mk (I := id) (ov := IncompRel r) hlt
    fun _ _ hvw ↦ ⟨hadj hvw.symm, hadj hvw⟩).noCrossing
      fun _ _ _ _ hwx hyz hwz hxy ↦ (hr.two_plus_two hwx hyz).elim hwz.1 hxy.2

/-! ### Convexity -/

section Convex

variable {E : Type*} {prec : E → E → Prop} [IsTrans E prec] {I : X.Pos → E}

/-- In a reading under a transitive precedence, with incomparability for the lines, a position
associated with two positions of a tier is incomparable to every position between them. -/
theorem IsReading.incompRel_of_adj_of_adj (h : X.IsReading prec (IncompRel prec) I)
    {v w₁ w w₂ : X.Pos} (h₁ : X.assoc.Adj v w₁) (h₂ : X.assoc.Adj v w₂) (hle₁ : w₁ ≤ w)
    (hle₂ : w ≤ w₂) : IncompRel prec (I v) (I w) := by
  obtain rfl | hlt₁ := hle₁.eq_or_lt
  · exact h.ov_of_adj h₁
  obtain rfl | hlt₂ := hle₂.eq_or_lt
  · exact h.ov_of_adj h₂
  exact ⟨fun hp ↦ (h.ov_of_adj h₂).1 (_root_.trans hp (h.prec_of_lt hlt₂)),
    fun hp ↦ (h.ov_of_adj h₁).2 (_root_.trans (h.prec_of_lt hlt₁) hp)⟩

/-- A reading of a representation under a transitive precedence, with incomparability for the
lines, is a reading of its hull. A position associated
with two slots and not with one between them has a reading ([sagey-1988]), and in it the
position overlaps the slot between ([bird-klein-1990]'s convexity). -/
theorem IsReading.hull [DecidableEq ι] (h : X.IsReading prec (IncompRel prec) I) (m : ι) :
    (X.hull m).IsReading prec (IncompRel prec) I where
  prec_of_lt := h.prec_of_lt
  ov_of_adj := by
    have key {i : ι} {p : Fin (X.word m).length} {q : Fin (X.word i).length}
        (hl : (X.hull m).Link m i p q) : IncompRel prec (I ⟨m, p⟩) (I ⟨i, q⟩) := by
      obtain ⟨q₁, q₂, h₁, h₂, hle₁, hle₂⟩ := link_hull_left.1 hl
      exact h.incompRel_of_adj_of_adj h₁.adj h₂.adj (Sigma.mk_le_mk_iff.2 hle₁)
        (Sigma.mk_le_mk_iff.2 hle₂)
    rintro ⟨i, p⟩ ⟨j, q⟩ (hl : (X.hull m).Link i j p q)
    obtain rfl | hi := eq_or_ne i m
    · exact key hl
    obtain rfl | hj := eq_or_ne j m
    · exact (key hl.symm).symm
    · exact h.ov_of_adj ((link_hull_of_ne hi hj).1 hl)

/-- If lines join only tiers adjacent in `G`, a representation whose lines are the overlaps
between adjacent tiers in a reading in intervals is its own hull at every tier. -/
theorem IsReading.hull_eq [DecidableEq ι] (h : X.IsReading prec (IncompRel prec) I)
    {G : SimpleGraph ι} (hX : X.assoc ≤ G.comap Sigma.fst)
    (hov : ∀ ⦃v w : X.Pos⦄, G.Adj v.1 w.1 → IncompRel prec (I v) (I w) → X.assoc.Adj v w)
    (m : ι) :
    X.hull m = X := by
  refine ((hullClosure m).le_closure X).antisymm' <| le_iff_link.2 ⟨rfl, fun i j p q hl ↦
    hov (v := ⟨i, p, hl.lt_left⟩) (w := ⟨j, q, hl.lt_right⟩) ?_ ((h.hull m).ov_of_adj hl.adj)⟩
  have key {i p q} (hl : (X.hull m).Link m i p q) : G.Adj m i :=
    let ⟨_, _, h, _⟩ := link_hull_left.1 hl
    hX h.adj
  obtain rfl | hi := eq_or_ne i m
  · exact key hl
  obtain rfl | hj := eq_or_ne j m
  · exact (key hl.symm).symm
  · exact hX ((link_hull_of_ne hi hj).1 hl).adj

end Convex

/-! ### Forests of tiers -/

section Forest

private theorem fst_eq_of_le {v w : X.Pos} (h : v ≤ w) : v.1 = w.1 := (Sigma.le_def.1 h).1

private theorem lt_or_le_of_fst_eq {v w : X.Pos} (h : v.1 = w.1) : v < w ∨ w ≤ v := by
  obtain ⟨i, p⟩ := v
  obtain ⟨j, q⟩ := w
  obtain rfl : i = j := h
  simpa using lt_or_ge p q

private theorem le_total_of_fst_eq {v w : X.Pos} (h : v.1 = w.1) : v ≤ w ∨ w ≤ v :=
  (lt_or_le_of_fst_eq h).imp_left le_of_lt

variable (X) in
/-- A line joins `v` or a later position to `w` or an earlier one, so that `w` cannot precede
`v`. -/
private def Reaches (v w : X.Pos) : Prop := ∃ v' w', v ≤ v' ∧ X.assoc.Adj v' w' ∧ w' ≤ w

private theorem Reaches.mono {v v' w w' : X.Pos} (h : X.Reaches v w) (hv : v' ≤ v)
    (hw : w ≤ w') : X.Reaches v' w' :=
  let ⟨a, b, ha, hab, hb⟩ := h
  ⟨a, b, hv.trans ha, hab, hb.trans hw⟩

private theorem reaches_of_adj {v w : X.Pos} (h : X.assoc.Adj v w) : X.Reaches v w :=
  ⟨v, w, le_rfl, h, le_rfl⟩

private theorem NoCrossing.not_reaches (h : X.NoCrossing) {v v' w w' : X.Pos} (hv : v < v')
    (hw : w < w') (h₁ : X.Reaches v' w) : ¬ X.Reaches w' v := fun h₂ ↦
  let ⟨_, _, ha, hab, hb⟩ := h₁
  let ⟨_, _, hc, hcd, hd⟩ := h₂
  noCrossing_iff_not_lt_of_adj.1 h hcd.symm hab (hd.trans_lt (hv.trans_le ha))
    (hb.trans_lt (hw.trans_le hc))

section Before

variable [LinearOrder ι] {v v' w w' : X.Pos}

variable (X) in
/-- A position is before a later one on its tier, and before `w` on another tier when no line
keeps it from preceding `w` and either a line keeps `w` from preceding it or its tier is the
first of the two. -/
private def Before (v w : X.Pos) : Prop :=
  v < w ∨ v.1 ≠ w.1 ∧ ¬ X.Reaches w v ∧ (X.Reaches v w ∨ v.1 < w.1)

private theorem Before.mono (h : X.Before v w) (hv : v' ≤ v) (hw : w ≤ w') : X.Before v' w' := by
  obtain h | ⟨hne, hr, h⟩ := h
  · exact .inl ((hv.trans_lt h).trans_le hw)
  · rw [← fst_eq_of_le hv, fst_eq_of_le hw] at *
    exact .inr ⟨hne, fun h ↦ hr (h.mono hw hv), h.imp_left (·.mono hv hw)⟩

private theorem Before.lt (h : X.Before v w) (he : v.1 = w.1) : v < w :=
  h.resolve_right fun h ↦ h.1 he

private theorem Before.asymm (h : X.Before v w) : ¬ X.Before w v := by
  rintro (h' | ⟨hne, hr, h'⟩)
  · exact (h.lt (fst_eq_of_le h'.le).symm).asymm h'
  · obtain ⟨-, hr', h⟩ := h.resolve_left fun h ↦ hne (fst_eq_of_le h.le).symm
    exact lt_asymm (h.resolve_left hr) (h'.resolve_left hr')

/-- Any two tiers of a representation without crossing lines are interval ordered by precedence
of positions. The No-Crossing Constraint is the case of two pairs of positions, one on each
tier. -/
private theorem NoCrossing.isIntervalOrder_before (h : X.NoCrossing) (i j : ι) :
    IsIntervalOrder {v : X.Pos // v.1 = i ∨ v.1 = j} fun v w ↦ X.Before v w where
  irrefl v hv := hv.asymm hv
  two_plus_two := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (hab : X.Before a b) (hcd : X.Before c d)
    change X.Before a d ∨ X.Before c b
    by_cases hac : a.1 = c.1
    · obtain h | h := le_total_of_fst_eq hac
      exacts [.inl (hcd.mono h le_rfl), .inr (hab.mono h le_rfl)]
    by_cases hbd : b.1 = d.1
    · obtain h | h := le_total_of_fst_eq hbd
      exacts [.inl (hab.mono le_rfl h), .inr (hcd.mono le_rfl h)]
    by_cases hab' : a.1 = b.1
    · have hcd' : c.1 = d.1 := by grind
      have hr := h.not_reaches (hab.lt hab') (hcd.lt hcd')
      have hab := (hab.lt hab').le
      have hcd := (hcd.lt hcd').le
      have h₁ : X.Reaches d a → X.Reaches c b := (·.mono hcd hab)
      have h₂ : X.Reaches b c → X.Reaches a d := (·.mono hab hcd)
      have := lt_or_gt_of_ne hac
      unfold Before
      grind
    · obtain had | hda := lt_or_le_of_fst_eq (show a.1 = d.1 by grind)
      · exact .inl (.inl had)
      obtain hcb | hbc := lt_or_le_of_fst_eq (show c.1 = b.1 by grind)
      · exact .inr (.inl hcb)
      exact ((hab.mono le_rfl hbc).asymm (hcd.mono le_rfl hda)).elim

end Before

/-- On a forest of tiers, a representation without crossing lines has an interval order in which
positions of adjacent tiers are incomparable only when lines keep each from preceding the
other. -/
private theorem NoCrossing.exists_isIntervalOrder {G : SimpleGraph ι} (hG : G.IsAcyclic)
    (h : X.NoCrossing) : ∃ r, IsIntervalOrder X.Pos r ∧ (∀ ⦃v w⦄, v < w → r v w) ∧
      ∀ ⦃v w⦄, G.Adj v.1 w.1 → (¬ r v w ∧ ¬ r w v ↔ X.Reaches v w ∧ X.Reaches w v) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨r, hr, hrp⟩ := exists_isIntervalOrder_of_isAcyclic (f := Sigma.fst) hG
    (fun v w hvw ↦ (lt_or_le_of_fst_eq hvw).imp .inl fun h ↦ h.eq_or_lt.imp .symm .inl)
    fun i j _ ↦ h.isIntervalOrder_before i j
  refine ⟨r, hr, fun v w hvw ↦ (hrp (.inl (fst_eq_of_le hvw.le))).2 (.inl hvw), fun v w hvw ↦ ?_⟩
  have hv : ¬ v < w := fun h ↦ hvw.ne (fst_eq_of_le h.le)
  have hw : ¬ w < v := fun h ↦ hvw.ne (fst_eq_of_le h.le).symm
  rw [hrp (.inr hvw), hrp (.inr hvw.symm)]
  have := hvw.ne
  have := lt_or_gt_of_ne hvw.ne
  unfold Before
  have := @lt_asymm _ _ v.1 w.1
  tauto

variable {G : SimpleGraph ι}

/-- If lines join only tiers adjacent in a forest, a representation obeys the No-Crossing
Constraint iff it has an interval order. -/
theorem noCrossing_iff_hasIntervalOrder_of_isAcyclic (hG : G.IsAcyclic)
    (hX : X.assoc ≤ G.comap Sigma.fst) : X.NoCrossing ↔ X.HasIntervalOrder :=
  ⟨fun h ↦
    let ⟨r, hr, hlt, hadj⟩ := h.exists_isIntervalOrder hG
    ⟨r, hr, hlt, fun _ _ hvw ↦
      ((hadj (hX hvw)).2 ⟨reaches_of_adj hvw, reaches_of_adj hvw.symm⟩).2⟩,
    HasIntervalOrder.noCrossing⟩

/-- On at most two tiers, which always form a forest, a representation obeys the No-Crossing
Constraint iff it has an interval order. -/
theorem noCrossing_iff_hasIntervalOrder_of_card_le_two (h : ENat.card ι ≤ 2) :
    X.NoCrossing ↔ X.HasIntervalOrder :=
  noCrossing_iff_hasIntervalOrder_of_isAcyclic (.of_card_le_two h)
    X.assoc_le_completeMultipartiteGraph

/-- If lines join only tiers adjacent in a forest, the lines of a representation are the overlaps
between adjacent tiers in some reading in intervals iff it obeys the No-Crossing Constraint and
each position is associated with an interval of each tier. -/
theorem noCrossing_and_hull_eq_iff_exists_isReading.{u} {ι : Type u} {τ : ι → Type*} {X : AR τ}
    [DecidableEq ι] {G : SimpleGraph ι} (hG : G.IsAcyclic) (hX : X.assoc ≤ G.comap Sigma.fst) :
    (X.NoCrossing ∧ ∀ m, X.hull m = X) ↔
      ∃ (T : Type u) (_ : LinearOrder T) (I : X.Pos → NonemptyInterval T),
        X.IsReading Precedes (IncompRel Precedes) I ∧
          ∀ ⦃v w⦄, G.Adj v.1 w.1 → IncompRel Precedes (I v) (I w) → X.assoc.Adj v w := by
  refine ⟨fun ⟨h, hhull⟩ ↦ ?_, fun ⟨T, _, I, h, hov⟩ ↦
    ⟨h.hasIntervalOrder.noCrossing, h.hull_eq hX hov⟩⟩
  obtain ⟨r, hr, hlt, hadj⟩ := h.exists_isIntervalOrder hG
  refine ⟨_, inferInstance, IsIntervalOrder.toInterval r,
    ⟨fun _ _ hvw ↦ IsIntervalOrder.precedes_toInterval_iff.2 (hlt hvw), fun _ _ hvw ↦
      IsIntervalOrder.incompRel_precedes_toInterval_iff.2
        ((hadj (hX hvw)).2 ⟨reaches_of_adj hvw, reaches_of_adj hvw.symm⟩)⟩, fun v w hvw ho ↦ ?_⟩
  -- the lines `a b` and `d c` run on either side of `v` and `w`
  obtain ⟨⟨a, b, hva, hab, hbw⟩, c, d, hwc, hcd, hdv⟩ :=
    (hadj hvw).1 (IsIntervalOrder.incompRel_precedes_toInterval_iff.1 ho)
  have conv {x y y₁ y₂ : X.Pos} (h₁ : X.assoc.Adj x y₁) (h₂ : X.assoc.Adj x y₂) (hy₁ : y₁ ≤ y)
      (hy₂ : y ≤ y₂) : X.assoc.Adj x y := by
    obtain ⟨j, q₁, q, hq₁⟩ := hy₁
    obtain ⟨_, _, q₂, hq₂⟩ := hy₂
    exact (hull_eq_self_iff x.1 X).1 (hhull _) j x.2 |>.out h₁ h₂ ⟨hq₁, hq₂⟩
  obtain hda | rfl := (hdv.trans hva).lt_or_eq
  · have hbc : ¬ b < c := noCrossing_iff_not_lt_of_adj.1 h hcd.symm hab hda
    obtain rfl := hbw.eq_or_lt.resolve_right fun h ↦ hbc (h.trans_le hwc)
    obtain rfl := hwc.eq_or_lt.resolve_right hbc
    exact (conv hcd hab.symm hdv hva).symm
  · obtain rfl : v = d := hva.antisymm hdv
    exact conv hab hcd.symm hbw hwc

end Forest

/-- On a cycle of three tiers the converse fails. With each tier's first position linked to the
next tier's second, no two lines cross, yet each first position precedes a position associated
with the first position of another tier, and the third such step returns. -/
theorem exists_noCrossing_not_hasIntervalOrder :
    ∃ X : AR fun _ : Fin 3 ↦ Unit, X.NoCrossing ∧ ¬ X.HasIntervalOrder :=
  ⟨fromRel (fun _ ↦ [(), ()]) fun i j p q ↦ p = 0 ∧ q = 1 ∧ j = i + 1, by decide +kernel⟩

end AR

end Autosegmental
