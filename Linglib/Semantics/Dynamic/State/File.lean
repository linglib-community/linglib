module

public import Linglib.Semantics.Dynamic.State.Possibility
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Order.Closure
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Files

A *file* records what a discourse has established. It has a set of *cards*, one for each individual
mentioned so far, and a *satisfaction set*, the pairs of a world and a sequence of individuals that
fit every entry. After *A dog barked* the file has a card for the dog, and a point satisfies it if
the individual on that card is a dog that barked at the world of the point.

One file lies below another if it has every card of the other and its points all satisfy the other.
A file is *true* in a world if some sequence satisfies it there. The *existential closure* of a file
off a set of cards forgets the cards outside the set.

## Main definitions

* `File`: a set of cards and the set of points that satisfy it.
* `File.atom`: the file of an atomic formula.
* `File.restrict`, `File.restrictClosure`: the existential closure off a set of cards.
* `File.worlds`, `File.worldsHom`: the worlds in which a file is true.

## Main results

* `File.restrict_eq_sup`: existential closure is a join with a file that has no points.
* `File.sdiff_sdiff_of_le`: the double difference is an existential closure.

## Implementation notes

The condition tying the satisfaction set to the cards is stated for all other cards at once, where
Heim's changes one card at a time. This is the form under which a file is its own existential
closure off its cards.

The difference of files is not a co-Heyting difference, since `F \ F` keeps the cards of `F`.

The points are possibilities with total assignments, Heim's pairs of a world and a sequence.

## References

* [heim-1982]
-/

@[expose] public section

namespace DynamicSemantics

variable {W V M : Type*}

/-! ### Files -/

/-- A **file** is a set of cards and a set of points, its satisfaction set, that does not
distinguish points that agree on the cards. -/
@[ext]
structure File (W V M : Type*) where
  /-- The cards of the file. -/
  dom : Set V
  /-- The satisfaction set of the file, the points that fit every entry. -/
  sat : Set (Possibility W V M)
  /-- A point that agrees on the cards with a point of the satisfaction set belongs to it. -/
  mem_sat_of_eqOn ⦃p q : Possibility W V M⦄ : p.EqOn q dom → p ∈ sat → q ∈ sat

namespace File

variable {ι : Type*} {F G H : File W V M} {X Y : Set V} {p q : Possibility W V M} {x : V}

theorem mem_sat_congr (h : p.EqOn q F.dom) : p ∈ F.sat ↔ q ∈ F.sat :=
  ⟨F.mem_sat_of_eqOn h, F.mem_sat_of_eqOn h.symm⟩

/-- `F ≤ G` if `F` has every card of `G` and every point of `F` satisfies `G`. -/
instance : PartialOrder (File W V M) :=
  .lift (fun F ↦ (OrderDual.toDual F.dom, F.sat)) fun _ _ h ↦
    let ⟨hdom, hsat⟩ := Prod.mk.inj h
    File.ext (OrderDual.toDual_inj.mp hdom) hsat

theorem le_iff : F ≤ G ↔ G.dom ⊆ F.dom ∧ F.sat ⊆ G.sat := Iff.rfl

theorem dom_anti : Antitone (dom : File W V M → Set V) := fun _ _ ⟨h, _⟩ ↦ h

theorem sat_mono : Monotone (sat : File W V M → Set (Possibility W V M)) :=
  fun _ _ ⟨_, h⟩ ↦ h

@[gcongr] theorem dom_subset_dom (h : F ≤ G) : G.dom ⊆ F.dom := dom_anti h

@[gcongr] theorem sat_subset_sat (h : F ≤ G) : F.sat ⊆ G.sat := sat_mono h

/-- The meet of two files has the cards of both and the points that satisfy both. -/
instance : SemilatticeInf (File W V M) where
  inf F G :=
    { dom := F.dom ∪ G.dom
      sat := F.sat ∩ G.sat
      mem_sat_of_eqOn := fun _ _ h ⟨hF, hG⟩ ↦
        ⟨F.mem_sat_of_eqOn (h.mono Set.subset_union_left) hF,
          G.mem_sat_of_eqOn (h.mono Set.subset_union_right) hG⟩ }
  inf_le_left _ _ := ⟨Set.subset_union_left, Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨Set.subset_union_right, Set.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ :=
    ⟨Set.union_subset (dom_anti h₁) (dom_anti h₂), Set.subset_inter (sat_mono h₁) (sat_mono h₂)⟩

@[simp] theorem dom_inf (F G : File W V M) : (F ⊓ G).dom = F.dom ∪ G.dom := rfl

@[simp] theorem sat_inf (F G : File W V M) : (F ⊓ G).sat = F.sat ∩ G.sat := rfl

/-- The initial file has no cards, and every point satisfies it. The absurd file has every card,
and no point satisfies it. -/
instance : BoundedOrder (File W V M) where
  top := ⟨∅, Set.univ, fun _ _ _ _ ↦ trivial⟩
  le_top _ := ⟨Set.empty_subset _, Set.subset_univ _⟩
  bot := ⟨Set.univ, ∅, fun _ _ _ h ↦ h.elim⟩
  bot_le _ := ⟨Set.subset_univ _, Set.empty_subset _⟩

@[simp] theorem dom_top : (⊤ : File W V M).dom = ∅ := rfl

@[simp] theorem sat_top : (⊤ : File W V M).sat = Set.univ := rfl

@[simp] theorem dom_bot : (⊥ : File W V M).dom = Set.univ := rfl

@[simp] theorem sat_bot : (⊥ : File W V M).sat = ∅ := rfl

/-! ### Atomic files -/

/-- The file of an atomic formula has the variables of the formula as its cards. A point satisfies
it if the values of the variables stand in the predicate at the world of the point. -/
def atom (ζ : W → (ι → M) → Prop) (args : ι → V) : File W V M where
  dom := Set.range args
  sat := {p | ζ p.world (p.assignment ∘ args)}
  mem_sat_of_eqOn p q h hp := by
    have hq : q.assignment ∘ args = p.assignment ∘ args :=
      funext fun k ↦ (h.assignment_eqOn ⟨k, rfl⟩).symm
    change ζ q.world (q.assignment ∘ args)
    rw [hq, ← h.world_eq]
    exact hp

@[simp] theorem dom_atom (ζ : W → (ι → M) → Prop) (args : ι → V) :
    (atom ζ args).dom = Set.range args := rfl

@[simp] theorem mem_sat_atom {ζ : W → (ι → M) → Prop} {args : ι → V} :
    p ∈ (atom ζ args).sat ↔ ζ p.world (p.assignment ∘ args) := Iff.rfl

/-- The file of a one-place predicate at the card `x`. -/
def atomAt (x : V) (N : W → M → Prop) : File W V M :=
  atom (fun w m ↦ N w (m ())) fun _ : Unit ↦ x

@[simp] theorem dom_atomAt (x : V) (N : W → M → Prop) : (atomAt x N).dom = {x} :=
  Set.range_const

@[simp] theorem mem_sat_atomAt {N : W → M → Prop} :
    p ∈ (atomAt x N).sat ↔ N p.world (p.assignment x) := Iff.rfl

theorem le_atomAt_iff {N : W → M → Prop} :
    F ≤ atomAt x N ↔ x ∈ F.dom ∧ F.sat ⊆ (atomAt x N).sat := by
  rw [le_iff, dom_atomAt, Set.singleton_subset_iff]

theorem mem_dom_of_forall_mem_sat {N : W → M → Prop}
    (h : ∀ p ∈ F.sat, N p.world (p.assignment x)) (hN : ∃ p ∈ F.sat, ∃ m, ¬ N p.world m) :
    x ∈ F.dom := by
  classical
  by_contra hx
  obtain ⟨p, hp, m, hm⟩ := hN
  exact hm (by simpa using h _ (F.mem_sat_of_eqOn (Possibility.eqOn_update hx m) hp))

/-! ### Existential closure -/

/-- The **existential closure** of a file off the cards in `X` keeps the cards in `X`. A point
satisfies it if it agrees on `X` with a point that satisfies the file. -/
def restrict (F : File W V M) (X : Set V) : File W V M where
  dom := F.dom ∩ X
  sat := {p | ∃ q ∈ F.sat, q.EqOn p X}
  mem_sat_of_eqOn := by
    classical
    rintro p p' h ⟨q, hq, hqp⟩
    refine ⟨⟨q.world, X.piecewise p'.assignment q.assignment⟩,
      F.mem_sat_of_eqOn (p := q) ⟨rfl, fun v hv ↦ ?_⟩ hq,
      hqp.world_eq.trans h.world_eq, fun v hv ↦ Set.piecewise_eq_of_mem _ _ _ hv⟩
    by_cases hX : v ∈ X
    · exact ((hqp.assignment_eqOn hX).trans (h.assignment_eqOn ⟨hv, hX⟩)).trans
        (Set.piecewise_eq_of_mem _ _ _ hX).symm
    · exact (Set.piecewise_eq_of_notMem _ _ _ hX).symm

@[simp] theorem dom_restrict (F : File W V M) (X : Set V) : (F.restrict X).dom = F.dom ∩ X := rfl

@[simp] theorem mem_sat_restrict : p ∈ (F.restrict X).sat ↔ ∃ q ∈ F.sat, q.EqOn p X := Iff.rfl

theorem le_restrict (F : File W V M) (X : Set V) : F ≤ F.restrict X :=
  ⟨Set.inter_subset_left, fun p hp ↦ ⟨p, hp, .refl _ _⟩⟩

theorem restrict_le_iff (h : G.dom ⊆ X) : F.restrict X ≤ G ↔ F ≤ G :=
  ⟨(le_restrict F X).trans, fun hFG ↦ ⟨Set.subset_inter (dom_anti hFG) h,
    fun _ ⟨_, hq, hqp⟩ ↦ G.mem_sat_of_eqOn (hqp.mono h) (sat_mono hFG hq)⟩⟩

@[simp] theorem restrict_eq_self_iff : F.restrict X = F ↔ F.dom ⊆ X :=
  ⟨fun h ↦ h ▸ Set.inter_subset_right,
    fun h ↦ ((restrict_le_iff h).mpr le_rfl).antisymm (le_restrict F X)⟩

theorem restrict_dom (F : File W V M) : F.restrict F.dom = F :=
  restrict_eq_self_iff.mpr subset_rfl

/-- Existential closure off the cards in `X`, as a closure operator on files. -/
def restrictClosure (X : Set V) : ClosureOperator (File W V M) :=
  .mk₂ (·.restrict X) (le_restrict · X) fun _ _ h ↦ (restrict_le_iff Set.inter_subset_right).mpr h

@[simp] theorem restrictClosure_apply (X : Set V) (F : File W V M) :
    restrictClosure X F = F.restrict X := rfl

theorem isClosed_restrictClosure_iff : (restrictClosure X).IsClosed F ↔ F.dom ⊆ X :=
  (restrictClosure X).isClosed_iff.trans restrict_eq_self_iff

theorem restrict_mono (X : Set V) : Monotone (restrict · X : File W V M → File W V M) :=
  (restrictClosure X).monotone

@[gcongr] theorem restrict_le_restrict (h : F ≤ G) : F.restrict X ≤ G.restrict X :=
  restrict_mono X h

@[gcongr] theorem restrict_le_restrict_of_subset (h : X ⊆ Y) : F.restrict Y ≤ F.restrict X :=
  le_iff.mpr ⟨Set.inter_subset_inter_right _ h, fun _ ⟨q, hq, hqp⟩ ↦ ⟨q, hq, hqp.mono h⟩⟩

/-! ### Joins -/

/-- The join of two files has the cards they share and the points that agree on those cards with
a point of either. -/
instance : Lattice (File W V M) where
  __ := (inferInstance : SemilatticeInf (File W V M))
  sup F G :=
    { dom := F.dom ∩ G.dom
      sat := (F.restrict G.dom).sat ∪ (G.restrict F.dom).sat
      mem_sat_of_eqOn := fun _ _ h hp ↦ hp.imp
        ((F.restrict G.dom).mem_sat_of_eqOn h)
        ((G.restrict F.dom).mem_sat_of_eqOn (h.mono (Set.inter_comm G.dom F.dom).subset)) }
  le_sup_left F _ :=
    le_iff.mpr ⟨Set.inter_subset_left, fun _ hp ↦ .inl (sat_mono (le_restrict F _) hp)⟩
  le_sup_right _ G :=
    le_iff.mpr ⟨Set.inter_subset_right, fun _ hp ↦ .inr (sat_mono (le_restrict G _) hp)⟩
  sup_le _ _ _ hF hG := le_iff.mpr ⟨Set.subset_inter (dom_anti hF) (dom_anti hG), Set.union_subset
    (sat_mono ((restrict_le_iff (dom_anti hG)).mpr hF))
    (sat_mono ((restrict_le_iff (dom_anti hF)).mpr hG))⟩

@[simp] theorem dom_sup (F G : File W V M) : (F ⊔ G).dom = F.dom ∩ G.dom := rfl

theorem sat_sup (F G : File W V M) :
    (F ⊔ G).sat = (F.restrict G.dom).sat ∪ (G.restrict F.dom).sat := rfl

/-- Existential closure off the cards in `X` is the join with the file that has the cards in `X`
and no points. -/
theorem restrict_eq_sup (F : File W V M) (X : Set V) :
    F.restrict X = F ⊔ (⊥ : File W V M).restrict X :=
  File.ext (by simp) (by rw [sat_sup]; ext p; simp)

theorem bot_restrict_sup_bot_restrict (X Y : Set V) :
    (⊥ : File W V M).restrict X ⊔ (⊥ : File W V M).restrict Y =
      (⊥ : File W V M).restrict (X ∩ Y) :=
  File.ext (by simp) (by rw [sat_sup]; ext p; simp)

theorem restrict_restrict (F : File W V M) (X Y : Set V) :
    (F.restrict X).restrict Y = F.restrict (X ∩ Y) := by
  rw [restrict_eq_sup (F.restrict X), restrict_eq_sup F X, restrict_eq_sup F (X ∩ Y), sup_assoc,
    bot_restrict_sup_bot_restrict]

/-! ### Arbitrary meets -/

/-- The meet of a set of files has the cards of all of them and the points that satisfy all of
them. -/
instance : InfSet (File W V M) where
  sInf S :=
    { dom := ⋃ F ∈ S, F.dom
      sat := ⋂ F ∈ S, F.sat
      mem_sat_of_eqOn := fun _ _ h hp ↦ Set.mem_iInter₂.mpr fun F hF ↦
        F.mem_sat_of_eqOn (h.mono (Set.subset_biUnion_of_mem (u := dom) hF))
          (Set.mem_iInter₂.mp hp F hF) }

@[simp] theorem dom_sInf (S : Set (File W V M)) : (sInf S).dom = ⋃ F ∈ S, F.dom := rfl

@[simp] theorem sat_sInf (S : Set (File W V M)) : (sInf S).sat = ⋂ F ∈ S, F.sat := rfl

protected theorem isGLB_sInf (S : Set (File W V M)) : IsGLB S (sInf S) :=
  ⟨fun _ hF ↦ le_iff.mpr
      ⟨Set.subset_biUnion_of_mem (u := dom) hF, Set.biInter_subset_of_mem (t := sat) hF⟩,
    fun _ hG ↦ le_iff.mpr ⟨Set.iUnion₂_subset fun _ hF ↦ dom_anti (hG hF),
      Set.subset_iInter₂ fun _ hF ↦ sat_mono (hG hF)⟩⟩

/-- Files form a complete lattice. -/
instance : CompleteLattice (File W V M) where
  __ := (inferInstance : Lattice (File W V M))
  __ := (inferInstance : BoundedOrder (File W V M))
  __ := completeLatticeOfInf (File W V M) File.isGLB_sInf

/-! ### Cards and satisfaction sets as maps -/

/-- The cards of a file, as a lattice homomorphism to the order dual of the sets of cards. -/
def domHom : BoundedLatticeHom (File W V M) (Set V)ᵒᵈ where
  toFun F := OrderDual.toDual F.dom
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem domHom_apply (F : File W V M) : domHom F = OrderDual.toDual F.dom := rfl

/-- The satisfaction set of a file, as a homomorphism of meets. -/
def satHom : InfTopHom (File W V M) (Set (Possibility W V M)) where
  toFun := sat
  map_inf' _ _ := rfl
  map_top' := rfl

@[simp] theorem satHom_apply (F : File W V M) : satHom F = F.sat := rfl

/-! ### The world set -/

/-- The **world set** of a file is the set of worlds in which it is true, those at which some
sequence satisfies it. -/
def worlds (F : File W V M) : Set W := Possibility.world '' F.sat

@[simp] theorem mem_worlds {w : W} : w ∈ F.worlds ↔ ∃ p ∈ F.sat, p.world = w := Iff.rfl

theorem worlds_mono : Monotone (worlds : File W V M → Set W) :=
  fun _ _ h ↦ Set.image_mono (sat_mono h)

@[gcongr] theorem worlds_subset_worlds (h : F ≤ G) : F.worlds ⊆ G.worlds := worlds_mono h

@[simp] theorem worlds_bot : (⊥ : File W V M).worlds = ∅ := Set.image_empty _

@[simp] theorem worlds_restrict (F : File W V M) (X : Set V) : (F.restrict X).worlds = F.worlds :=
  Set.Subset.antisymm (by rintro _ ⟨_, ⟨q, hq, hqp⟩, rfl⟩; exact ⟨q, hq, hqp.world_eq⟩)
    (worlds_mono (le_restrict F X))

theorem worlds_sup (F G : File W V M) : (F ⊔ G).worlds = F.worlds ∪ G.worlds := by
  rw [worlds, sat_sup, Set.image_union]
  exact congrArg₂ _ (worlds_restrict F _) (worlds_restrict G _)

/-- The world set of a file, as a homomorphism of joins. -/
def worldsHom : SupBotHom (File W V M) (Set W) where
  toFun := worlds
  map_sup' := worlds_sup
  map_bot' := worlds_bot

@[simp] theorem worldsHom_apply (F : File W V M) : worldsHom F = F.worlds := rfl

/-! ### Difference -/

/-- The difference of two files keeps the cards of the first and its points that no point of the
second agrees with on those cards. -/
instance : SDiff (File W V M) where
  sdiff F G :=
    { dom := F.dom
      sat := F.sat \ (G.restrict F.dom).sat
      mem_sat_of_eqOn := fun _ _ h ⟨hp, hnp⟩ ↦ ⟨F.mem_sat_of_eqOn h hp, fun hq ↦ hnp <|
        (G.restrict F.dom).mem_sat_of_eqOn (h.symm.mono Set.inter_subset_right) hq⟩ }

@[simp] theorem dom_sdiff (F G : File W V M) : (F \ G).dom = F.dom := rfl

theorem sat_sdiff (F G : File W V M) : (F \ G).sat = F.sat \ (G.restrict F.dom).sat := rfl

@[simp] theorem mem_sat_sdiff :
    p ∈ (F \ G).sat ↔ p ∈ F.sat ∧ ∀ q ∈ G.sat, ¬ q.EqOn p F.dom := by
  simp [sat_sdiff]

theorem sdiff_le (F G : File W V M) : F \ G ≤ F := le_iff.mpr ⟨subset_rfl, Set.sdiff_subset⟩

@[gcongr] theorem sdiff_le_sdiff_left (h : G ≤ H) : F \ H ≤ F \ G :=
  le_iff.mpr ⟨subset_rfl, _root_.sdiff_le_sdiff_left (sat_mono (restrict_mono F.dom h))⟩

theorem sat_sdiff_of_dom_subset (h : G.dom ⊆ F.dom) : (F \ G).sat = F.sat \ G.sat := by
  rw [sat_sdiff, restrict_eq_self_iff.mpr h]

/-- The double difference of a file and one below it is the existential closure of the lower file
off the cards of the upper. -/
theorem sdiff_sdiff_of_le (h : G ≤ F) : F \ (F \ G) = G.restrict F.dom := by
  refine File.ext (Set.inter_eq_right.2 (dom_anti h)).symm ?_
  have hd : (F \ G).dom ⊆ F.dom := subset_rfl
  rw [sat_sdiff_of_dom_subset hd, sat_sdiff, sdiff_sdiff_right_self]
  exact Set.inter_eq_right.2 fun _ ⟨_, hq, he⟩ ↦ F.mem_sat_of_eqOn he (sat_mono h hq)

theorem mem_sat_sdiff_sdiff :
    p ∈ (F \ (G \ H)).sat ↔
      p ∈ F.sat ∧ ∀ q ∈ G.sat, q.EqOn p F.dom → ∃ r ∈ H.sat, r.EqOn q G.dom := by
  simp only [mem_sat_sdiff, and_imp]
  exact and_congr_right fun _ ↦ forall₂_congr fun q hq ↦
    ⟨fun h hqp ↦ by_contra fun hne ↦ h (fun r hr hrq ↦ hne ⟨r, hr, hrq⟩) hqp,
      fun h hno hqp ↦ let ⟨r, hr, hrq⟩ := h hqp; hno r hr hrq⟩

end File

end DynamicSemantics
