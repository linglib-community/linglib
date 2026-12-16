module

public import Linglib.Data.Examples.Heim1999
public import Linglib.Semantics.Degree.Superlative
public import Linglib.Semantics.Focus.Particles

/-!
# Heim (1999): Notes on Superlatives

*John climbed the highest mountain* may compare mountains, on its absolute reading, or climbers, on
its comparative reading. Heim weighs two accounts of the second. Both use one entry for *-est*,
which holds of `x`, a degree property and a comparison class when `x` has the property to some
degree to which nothing else in the class has it. On the in-situ theory *-est* stays inside the
definite description and the context supplies the class of mountains climbed by the people compared.
On the movement theory the description is indefinite and *-est* applies to the climbers, over the
degrees `d` such that `y` climbed a mountain `d` high.

The moved superlative says that John climbed a mountain higher than every mountain anybody else
climbed. If John climbed the highest of the mountains climbed, the in-situ reading is true, and the
moved one is true exactly when nobody else climbed that mountain. In the other direction, the moved
reading leaves open that John climbed two mountains of that height, of which neither is the highest.
When nobody shares a mountain with John and John's finitely many mountains differ in height, the two
readings are equivalent.

Under an attitude verb the theories come apart. Asked how high a mountain they want to climb, Mary,
John and Bill each name a height, with no mountain in mind. Moved above *want*, *-est* compares the
heights wanted. The reading on which John wants to outclimb the others is false in the same
situation, and there is no mountain that John wants to climb.

Last, Heim turns to an entry with no argument for an individual: *-est* holds of a degree property
and a class of such properties when the property has a degree that no other in the class has. This
is the first entry with the degree properties themselves for individuals. The two agree when no two
individuals compared have the same degree property. Properties identified with their sets of degrees
do not meet that condition when two people are equally tall, and *John is tallest* then says only
that nobody is taller than John. With properties of worlds and degrees it is enough that the two
differ in height at some world.

## Implementation notes

The definite description is an existential over what John climbed, since the superlative has at most
one member in its class and the description is therefore unique when it denotes. In the survey each
person climbs one mountain at each world, no two people the same one, and a person's wishes are the
worlds where the mountain is at least as high as the height named.

## TODO

* The association of *-est* with focus, on the in-situ theory and with the two-place entry.
* The absolute and comparative readings of the description inside and outside the attitude verb, and
  the choice of class with which the in-situ theory comes closest to the reading of the survey.
* The definiteness effect with *have* and the island constraints on the movement.

## References

* [heim-1999]
-/

@[expose] public section

namespace Heim1999

open Set Quantifier Quantifier.Det

variable {α M D W : Type*}

/-! ### The superlative in place and moved -/

section Climbing

variable [LinearOrder D] (climbed : α → Set M) (height : M → D) (C : Set α) (j : α)

/-- The degrees `d` such that `y` climbed a mountain `d` high. -/
def climbedHigh (y : α) : Set D := scopeDegrees (Det.some (climbed y)) (Iic ∘ height)

/-- (30): `j` climbed the highest of the mountains climbed by a member of `C`. -/
def InSitu : Prop := ∃ m ∈ climbed j, Superlative (Iic ∘ height) (⋃ y ∈ C, climbed y) m

/-- (31): `j` is superlative in `C` for climbing a mountain `d` high. -/
def Moved : Prop := Superlative (climbedHigh climbed height) C j

variable {climbed height C j} {m : M}

theorem isLowerSet_climbedHigh (y : α) : IsLowerSet (climbedHigh climbed height y) :=
  isLowerSet_scopeDegrees (monotone_some _) fun _ ↦ IsLowerSet.Iic _

/-- The moved superlative says that John climbed a higher mountain than anybody else did. -/
theorem moved_iff :
    Moved climbed height C j ↔
      ∃ m ∈ climbed j, ∀ y ∈ C, y ≠ j → ∀ n ∈ climbed y, height n < height m := by
  simp only [Moved, Superlative, climbedHigh, scopeDegrees_some, mem_iUnion, Function.comp_apply,
    mem_Iic, exists_prop, not_exists, not_and, not_le]
  exact ⟨fun ⟨_, ⟨m, hm, hd⟩, h⟩ ↦ ⟨m, hm, fun y hy hne n hn ↦ (h y hy hne n hn).trans_le hd⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨height m, ⟨m, hm, le_rfl⟩, h⟩⟩

/-- If John climbed the highest of the mountains climbed, the moved superlative is true exactly when
nobody else climbed that mountain. -/
theorem moved_iff_of_superlative (hj : j ∈ C) (hm : m ∈ climbed j)
    (h : Superlative (Iic ∘ height) (⋃ y ∈ C, climbed y) m) :
    Moved climbed height C j ↔ ∀ y ∈ C, y ≠ j → m ∉ climbed y := by
  have h' {y n} (hy : y ∈ C) (hn : n ∈ climbed y) (hne : n ≠ m) : height n < height m :=
    superlative_Iic.1 h n (mem_biUnion hy hn) hne
  refine moved_iff.trans ⟨fun ⟨n, hn, hlt⟩ y hy hne hmy ↦ ?_, fun hs ↦
    ⟨m, hm, fun y hy hne n hn ↦ h' hy hn fun e ↦ hs y hy hne (e ▸ hn)⟩⟩
  have hmn := hlt y hy hne m hmy
  exact (h' hj hn fun e ↦ (e ▸ hmn).false).asymm hmn

/-- The superlative in place and the moved one are equivalent when nobody else climbed a mountain
John climbed and John climbed finitely many, all of different heights. -/
theorem inSitu_iff_moved (hj : j ∈ C) (hd : ∀ y ∈ C, y ≠ j → Disjoint (climbed j) (climbed y))
    (hfin : (climbed j).Finite) (hinj : InjOn height (climbed j)) :
    InSitu climbed height C j ↔ Moved climbed height C j := by
  refine ⟨fun ⟨m, hm, h⟩ ↦ (moved_iff_of_superlative hj hm h).2 fun y hy hne ↦
    disjoint_left.1 (hd y hy hne) hm, fun h ↦ ?_⟩
  obtain ⟨m₀, hm₀, h₀⟩ := moved_iff.1 h
  obtain ⟨m, hm, hmax⟩ := hfin.exists_maximalFor height _ ⟨m₀, hm₀⟩
  have hle {n} (hn : n ∈ climbed j) : height n ≤ height m := (le_total _ _).elim id (hmax hn)
  refine ⟨m, hm, superlative_Iic.2 fun n hn hne ↦ ?_⟩
  obtain ⟨y, hy, hny⟩ := mem_iUnion₂.1 hn
  obtain rfl | hyj := eq_or_ne y j
  · exact (hle hny).lt_of_ne fun e ↦ hne (hinj hny hm e)
  · exact (h₀ y hy hyj n hny).trans_le (hle hm₀)

end Climbing

/-- Where Bill and John climbed the same mountain and nothing else, the in-situ reading is true and
the moved one false, so only on the moved reading is (32) coherent, which most speakers find it hard
to accept. -/
theorem shared_mountain :
    InSitu (fun _ : Bool ↦ {()}) (fun _ ↦ 6000) univ true ∧
      ¬ Moved (fun _ : Bool ↦ {()}) (fun _ ↦ 6000) univ true ∧
      Examples.ex_32.judgment = .variable := by
  refine ⟨⟨(), rfl, superlative_Iic.2 fun _ _ h ↦ absurd rfl h⟩, ?_, rfl⟩
  simp [moved_iff]

-- John climbed two mountains of one height: the moved reading is true, the in-situ one false
theorem two_highest :
    Moved (fun _ : Unit ↦ (univ : Set Bool)) (fun _ ↦ 6000) univ () ∧
      ¬ InSitu (fun _ : Unit ↦ (univ : Set Bool)) (fun _ ↦ 6000) univ () := by
  simp [moved_iff, InSitu]

/-! ### Attitude verbs -/

/-- The people asked in the survey of (18). -/
inductive Respondent where
  | mary | john | bill
  deriving DecidableEq

namespace Respondent

/-- The height each person asked names, in metres. -/
def named : Respondent → ℕ
  | mary => 4000
  | john => 6000
  | bill => 1000

/-- The mountain `y` climbs at the world `w`, which gives the height each person climbs. -/
def climbs (w : Respondent → ℕ) (y : Respondent) : Set (Respondent × ℕ) := {(y, w y)}

/-- The worlds that conform to what `y` wants. -/
def wants (y : Respondent) : Set (Respondent → ℕ) := {w | named y ≤ w y}

/-- The degrees `d` such that `y` wants to climb a mountain `d` high, whichever it is. -/
def wantsHigh (y : Respondent) : Set ℕ :=
  scopeDegrees (every (wants y)) fun w ↦ climbedHigh (climbs w) Prod.snd y

theorem wantsHigh_eq : wantsHigh = Iic ∘ named := by
  ext y d
  simp only [wantsHigh, climbedHigh, mem_scopeDegrees, every, climbs, wants]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ⟨(y, w y), rfl, le_trans (α := ℕ) h hw⟩⟩
  obtain ⟨_, rfl, hd⟩ := h (show named ∈ _ from le_refl (named y))
  exact hd

/-- In the survey *-est* moved above *want* makes (18) true, as it is judged. John's wishes are not
to climb a higher mountain than the others, and there is no mountain he wants to climb. -/
theorem john_wants_highest :
    (Superlative wantsHigh univ john ↔ Examples.ex_18.verdict = some true) ∧
      (¬ ∀ w ∈ wants john, Moved (climbs w) Prod.snd univ john) ∧
      ¬ ∃ m, ∀ w ∈ wants john, m ∈ climbs w john := by
  refine ⟨iff_of_true ?_ rfl, fun h ↦ ?_, fun ⟨m, h⟩ ↦ ?_⟩
  · rw [wantsHigh_eq, superlative_Iic]
    rintro (_ | _ | _) - h
    exacts [by decide, absurd rfl h, by decide]
  · have := h (fun _ ↦ 6000) (le_refl 6000)
    simp only [climbs, moved_iff, mem_singleton_iff, exists_eq_left, forall_eq, lt_irrefl] at this
    exact this mary (mem_univ _) (by decide)
  · have h₁ := h (fun _ ↦ 6000) (le_refl 6000)
    have h₂ := h (fun _ ↦ 7000) (show 6000 ≤ 7000 by decide)
    simp only [climbs, mem_singleton_iff] at h₁ h₂
    simp [h₁] at h₂

end Respondent

/-! ### The entry without an individual argument -/

section TwoPlace

variable {P : α → Set D} {C : Set α} {x : α}

/-- (64): the superlative holds of `x` when there is a degree to which only `x` has the property. -/
theorem superlative_iff_exists_only (hx : x ∈ C) :
    Superlative P C x ↔ ∃ d, Focus.only (· = ·) C P x d = .true := by
  simp only [Superlative, Focus.only_eq_true_iff, Focus.mem_atLeast, Focus.mem_atMost]
  grind

/-- (67): the entry (65), which is the first entry with degree properties for individuals, agrees
with it when nobody else compared has the degree property of `x`. -/
theorem superlative_id_iff (h : ∀ y ∈ C, P y = P x → y = x) :
    Superlative id (P '' C) (P x) ↔ Superlative P C x :=
  superlative_image h

/-- With degree properties identified with sets of degrees, the entry (65) says of a measure only
that nothing in the class measures above `x`. -/
theorem superlative_id_Iic_iff [LinearOrder D] {μ : α → D} :
    Superlative id ((Iic ∘ μ) '' C) (Iic (μ x)) ↔ ∀ y ∈ C, μ y ≤ μ x := by
  refine ⟨fun ⟨d, hd, h⟩ y hy ↦ le_of_not_gt fun hlt ↦ ?_, fun h ↦ ⟨μ x, le_refl (μ x), ?_⟩⟩
  · exact h _ (mem_image_of_mem _ hy) (Iic_injective.ne hlt.ne') (le_trans (mem_Iic.1 hd) hlt.le)
  · exact forall_mem_image.2 fun y hy hne hle ↦ hne (congrArg Iic ((h y hy).antisymm hle))

/-- With degree properties as relations between worlds and degrees, the entry (65) agrees with the
first at a world `w` when everybody else compared differs from `x` in degrees at some world. -/
theorem superlative_slice_iff {P : α → Set (W × D)} (w : W) (h : ∀ y ∈ C, P y = P x → y = x) :
    Superlative (fun Q : Set (W × D) ↦ {d | (w, d) ∈ Q}) (P '' C) (P x) ↔
      Superlative (fun y ↦ {d | (w, d) ∈ P y}) C x :=
  superlative_image h

/-- (33): where John and Bill are equally tall John is not the tallest, as is natural to say, but
the entry (65) over sets of degrees holds of John's. -/
theorem equally_tall :
    (¬ Superlative (Iic ∘ fun _ : Bool ↦ 6) univ true ↔ Examples.ex_33.judgment = .acceptable) ∧
      Superlative id ((Iic ∘ fun _ : Bool ↦ 6) '' univ) (Iic 6) :=
  ⟨iff_of_true (by simp) rfl, superlative_id_Iic_iff (x := true).2 fun _ _ ↦ le_rfl⟩

end TwoPlace

end Heim1999
