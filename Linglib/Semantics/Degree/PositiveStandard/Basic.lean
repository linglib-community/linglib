module

public import Linglib.Semantics.Degree.Boundedness.Order
public import Linglib.Semantics.Degree.PositiveStandard.Defs
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# Interpretive Economy

Interpretive Economy is the principle that the truth conditions of a sentence depend on the context
only where the conventional meanings of its parts do not determine them. A gradable predicate whose
scale has an endpoint therefore takes the endpoint as its standard, and only one whose scale is open
takes a standard from the context.

A standard on a scale `D` is an upper set `U` of degrees, and the positive form of a measure
`μ : α → D` holds of the individuals in `μ ⁻¹' U`. The scale alone determines `U` if every order
automorphism of `D` maps `U` to itself.

A closed scale admits both endpoint standards. *Opaque* and *transparent* take the maximum in one
sentence and the minimum in another.

Examples [kennedy-2007]: (67a); (67b)

## Main definitions

* `UpperSet.IsInvariant`: a standard that every order automorphism maps to itself.
* `PositiveStandard.standards`: the standards of a kind on a scale.
* `PositiveStandard.IsAbsolute`: a kind whose standards are invariant on every scale.
* `PositiveStandard.Complementary`: two kinds whose standards partition the degrees.
* `Boundedness.Admits`: the kinds of standard that Interpretive Economy allows a scale.

## Main results

* `UpperSet.isInvariant_iff_of_exists_orderIso`: the invariant standards of a linear order whose
  automorphisms are transitive between the endpoints.
* `PositiveStandard.complementary_iff_dual`: two kinds are complementary iff the first is absolute
  and the second is its dual.
* `Boundedness.admits_iff_of_not_isAbsolute`: only an open scale admits a kind that is not absolute.
* `Boundedness.le_of_mem_standards_defaultStandard`: on a scale with an endpoint, the default
  standard is the strongest admitted one.

## Implementation notes

Kennedy states Interpretive Economy as a directive to maximize the contribution of conventional
meaning. Here the conventional meaning of a scale contributes the standards that every automorphism
fixes. `Boundedness.Admits` is evaluated on `Boundedness.DegreeShape`, the integers with endpoints
adjoined, since on an order with few automorphisms every standard is invariant.

A predicate whose lexical entry fixes a standard need not meet the condition. Kennedy notes that
*bald* has a closed scale and behaves as a relative adjective.

## References

* [kennedy-2007]
* [kennedy-mcnally-2005]
* [kennedy-levin-2008]
* [lassiter-2017]
* [beltrama-2025]
* [morzycki-2012]
-/

@[expose] public section

/-! ### Invariant standards -/

namespace UpperSet

section Invariant
variable {D : Type*}

/-- A standard `U` is **invariant** if every order automorphism of the scale maps `U` to itself. -/
def IsInvariant [Preorder D] (U : UpperSet D) : Prop := ∀ f : D ≃o D, UpperSet.map f U = U

variable [PartialOrder D] {U : UpperSet D} {m : D}

theorem isInvariant_bot : IsInvariant (⊥ : UpperSet D) := fun f ↦ map_bot (UpperSet.map f)

theorem isInvariant_top : IsInvariant (⊤ : UpperSet D) := fun f ↦ map_top (UpperSet.map f)

theorem isInvariant_Ioi_of_isBot (hm : IsBot m) : IsInvariant (UpperSet.Ioi m) := fun f ↦ by
  rw [UpperSet.map_Ioi, le_antisymm (by simpa using f.monotone (hm (f.symm m))) (hm (f m))]

theorem isInvariant_Ici_of_isTop (hm : IsTop m) : IsInvariant (UpperSet.Ici m) := fun f ↦ by
  rw [UpperSet.map_Ici, le_antisymm (hm (f m)) (by simpa using f.monotone (hm (f.symm m)))]

theorem IsInvariant.apply_mem (hU : IsInvariant U) (f : D ≃o D) {x : D} (hx : x ∈ U) :
    f x ∈ U := by
  rw [← hU f, UpperSet.mem_map]
  simpa using hx

theorem not_isInvariant_Ioi {D : Type*} [LinearOrder D] {x : D} (f : D ≃o D) (h : f x ≠ x) :
    ¬ IsInvariant (UpperSet.Ioi x) :=
  fun hU ↦ h (Set.Ioi_injective (congrArg ((↑) : UpperSet D → Set D)
    ((UpperSet.map_Ioi f x).symm.trans (hU f))))

theorem not_isInvariant_Ici {x : D} (f : D ≃o D) (h : f x ≠ x) : ¬ IsInvariant (UpperSet.Ici x) :=
  fun hU ↦ h (UpperSet.Ici_injective ((UpperSet.map_Ici f x).symm.trans (hU f)))

end Invariant

section Homogeneous
variable {D : Type*} [LinearOrder D] {U : UpperSet D}

/-- If the automorphisms of a linear order carry any degree strictly between the endpoints to any
other, and there is such a degree, then the invariant standards are the set of all degrees, the
empty set, and the minimum and maximum standards. -/
theorem isInvariant_iff_of_exists_orderIso (hI : ∃ x : D, ¬ IsBot x ∧ ¬ IsTop x)
    (h : ∀ x y : D, ¬ IsBot x → ¬ IsTop x → ¬ IsBot y → ¬ IsTop y → ∃ f : D ≃o D, f x = y) :
    IsInvariant U ↔
      U = ⊥ ∨ U = ⊤ ∨ (∃ m, IsBot m ∧ U = .Ioi m) ∨ ∃ m, IsTop m ∧ U = .Ici m := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨x, hxb, hxt⟩ := hI
    by_cases hA : ∃ y ∈ U, ¬ IsBot y ∧ ¬ IsTop y
    · obtain ⟨y, hyU, hyb, hyt⟩ := hA
      -- with one degree between the endpoints, `U` holds every degree that is not least
      have hnb : ∀ z, ¬ IsBot z → z ∈ U := fun z hz ↦ by
        by_cases hzt : IsTop z
        · exact U.upper (hzt y) hyU
        · obtain ⟨f, rfl⟩ := h y z hyb hyt hz hzt
          exact hU.apply_mem f hyU
      by_cases hB : ∃ m : D, IsBot m
      · obtain ⟨m, hm⟩ := hB
        by_cases hmU : m ∈ U
        · exact .inl (SetLike.ext fun z ↦ by simpa using U.upper (hm z) hmU)
        · refine .inr (.inr (.inl ⟨m, hm, SetLike.ext fun z ↦ ?_⟩))
          simp only [UpperSet.mem_Ioi_iff]
          refine ⟨fun hz ↦ (hm z).lt_of_ne ?_, fun hz ↦ hnb z fun hz' ↦ hz.ne' ?_⟩
          · rintro rfl; exact hmU hz
          · exact le_antisymm (hz' m) (hm z)
      · push Not at hB
        exact .inl (SetLike.ext fun z ↦ by simpa using hnb z (hB z))
    · push Not at hA
      -- with none, `U` holds only greatest degrees, since `x` follows a least one
      have hb : ∀ z ∈ U, IsTop z := fun z hz ↦ by
        by_cases hzb : IsBot z
        · exact absurd (hA x (U.upper (hzb x) hz) hxb) hxt
        · exact hA z hz hzb
      by_cases hT : ∃ t, t ∈ U
      · obtain ⟨t, ht⟩ := hT
        refine .inr (.inr (.inr ⟨t, hb t ht, SetLike.ext fun z ↦ ?_⟩))
        simp only [UpperSet.mem_Ici_iff]
        exact ⟨fun hz ↦ hb z hz t, fun hz ↦ U.upper hz ht⟩
      · push Not at hT
        exact .inr (.inl (SetLike.ext fun z ↦ by simpa using fun h' ↦ hT z h'))
  · rintro (rfl | rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [isInvariant_bot, isInvariant_top, isInvariant_Ioi_of_isBot hm,
      isInvariant_Ici_of_isTop hm]

theorem exists_isInvariant_ne_iff_of_exists_orderIso (hI : ∃ x : D, ¬ IsBot x ∧ ¬ IsTop x)
    (h : ∀ x y : D, ¬ IsBot x → ¬ IsTop x → ¬ IsBot y → ¬ IsTop y → ∃ f : D ≃o D, f x = y) :
    (∃ U : UpperSet D, U.IsInvariant ∧ U ≠ ⊥ ∧ U ≠ ⊤) ↔ (∃ m : D, IsBot m) ∨ ∃ m : D, IsTop m := by
  obtain ⟨x, hxb, hxt⟩ := hI
  refine ⟨fun ⟨U, hU, hb, ht⟩ ↦ ?_, ?_⟩
  · rcases (isInvariant_iff_of_exists_orderIso ⟨x, hxb, hxt⟩ h).1 hU with
      h' | h' | ⟨m, hm, -⟩ | ⟨m, hm, -⟩
    exacts [(hb h').elim, (ht h').elim, .inl ⟨m, hm⟩, .inr ⟨m, hm⟩]
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · refine ⟨.Ioi m, isInvariant_Ioi_of_isBot hm, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · simpa using congrArg (m ∈ ·) h'
      · exact UpperSet.notMem_top (h' ▸ (hm x).lt_of_ne fun h ↦ hxb (h ▸ hm) : x ∈ (⊤ : UpperSet D))
    · refine ⟨.Ici m, isInvariant_Ici_of_isTop hm, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · exact hxt fun z ↦ (hm z).trans (by simpa using congrArg (x ∈ ·) h')
      · simpa using congrArg (m ∈ ·) h'

end Homogeneous

end UpperSet

/-! ### Kinds of standard -/

/-- The standards of kind `s` on the scale `D` are upper sets of `D`. The minimum standard is
`Ioi m` for a least degree `m`, and the maximum standard is `Ici m` for a greatest degree `m`. For
any degree `θ`, the set `Ioi θ` is an excess standard and `Ici θ` a necessity standard, and both
are contextual and extreme standards. -/
def PositiveStandard.standards (s : PositiveStandard) (D : Type*) [Preorder D] :
    Set (UpperSet D) :=
  match s with
  | .minEndpoint => {U | ∃ m, IsBot m ∧ U = .Ioi m}
  | .maxEndpoint => {U | ∃ m, IsTop m ∧ U = .Ici m}
  | .excess => {U | ∃ θ, U = .Ioi θ}
  | .necessity => {U | ∃ θ, U = .Ici θ}
  | .contextual | .extreme => {U | ∃ θ, U = .Ioi θ ∨ U = .Ici θ}

namespace PositiveStandard

theorem standards_minEndpoint {D : Type*} [PartialOrder D] [OrderBot D] :
    minEndpoint.standards D = {UpperSet.Ioi ⊥} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hm, hU⟩ ↦ hU.trans (congrArg _ (isBot_iff_eq_bot.1 hm)),
    fun hU ↦ ⟨⊥, isBot_bot, hU⟩⟩

/-- A set of degrees is a standard of the dual of a kind `s` on the reversed scale iff its
complement is a standard of kind `s` on the scale. -/
theorem mem_standards_dual_iff {D : Type*} [LinearOrder D] {s : PositiveStandard}
    {V : UpperSet Dᵒᵈ} :
    V ∈ s.dual.standards Dᵒᵈ ↔
      ∃ U ∈ s.standards D, IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V) := by
  open OrderDual in
  have key (U : UpperSet D) (V : UpperSet Dᵒᵈ) :
      IsCompl (U : Set D) (toDual ⁻¹' V) ↔ (V : Set Dᵒᵈ) = ofDual ⁻¹' (U : Set D)ᶜ := by
    rw [← compl_eq_iff_isCompl, eq_comm]
    exact ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by rw [h]; rfl⟩
  simp only [key]
  cases s
  case minEndpoint =>
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨.Ioi (ofDual m), ⟨_, fun x ↦ hm (toDual x), rfl⟩, by ext x; simp⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
      exact ⟨toDual m, fun x ↦ hm (ofDual x), SetLike.coe_injective (by rw [h]; ext x; simp)⟩
  case maxEndpoint =>
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨.Ici (ofDual m), ⟨_, fun x ↦ hm (toDual x), rfl⟩, by ext x; simp⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
      exact ⟨toDual m, fun x ↦ hm (ofDual x), SetLike.coe_injective (by rw [h]; ext x; simp)⟩
  case excess =>
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨.Ioi (ofDual θ), ⟨_, rfl⟩, by ext x; simp⟩
    · rintro ⟨_, ⟨θ, rfl⟩, h⟩
      exact ⟨toDual θ, SetLike.coe_injective (by rw [h]; ext x; simp)⟩
  case necessity =>
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨.Ici (ofDual θ), ⟨_, rfl⟩, by ext x; simp⟩
    · rintro ⟨_, ⟨θ, rfl⟩, h⟩
      exact ⟨toDual θ, SetLike.coe_injective (by rw [h]; ext x; simp)⟩
  all_goals
    constructor
    · rintro ⟨θ, rfl | rfl⟩
      · exact ⟨.Ici (ofDual θ), ⟨_, .inr rfl⟩, by ext x; simp⟩
      · exact ⟨.Ioi (ofDual θ), ⟨_, .inl rfl⟩, by ext x; simp⟩
    · rintro ⟨_, ⟨θ, rfl | rfl⟩, h⟩
      · exact ⟨toDual θ, .inr (SetLike.coe_injective (by rw [h]; ext x; simp))⟩
      · exact ⟨toDual θ, .inl (SetLike.coe_injective (by rw [h]; ext x; simp))⟩

/-- A kind of standard is **absolute** if its standards are invariant on every scale. -/
def IsAbsolute (s : PositiveStandard) : Prop :=
  ∀ (D : Type) [LinearOrder D], ∀ U ∈ s.standards D, U.IsInvariant

/-- The absolute standards are the minimum and the maximum. -/
theorem isAbsolute_iff {s : PositiveStandard} :
    s.IsAbsolute ↔ s = .minEndpoint ∨ s = .maxEndpoint := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : ¬ (UpperSet.Ici (0 : ℤ)).IsInvariant :=
      UpperSet.not_isInvariant_Ici (OrderIso.addRight 1) (by simp)
    cases s
    case minEndpoint => exact .inl rfl
    case maxEndpoint => exact .inr rfl
    case excess =>
      exact absurd (h ℤ _ ⟨0, rfl⟩) (UpperSet.not_isInvariant_Ioi (OrderIso.addRight 1) (by simp))
    case necessity => exact absurd (h ℤ _ ⟨0, rfl⟩) h0
    all_goals exact absurd (h ℤ _ ⟨0, .inr rfl⟩) h0
  · rintro (rfl | rfl) D _ _ ⟨m, hm, rfl⟩
    exacts [UpperSet.isInvariant_Ioi_of_isBot hm, UpperSet.isInvariant_Ici_of_isTop hm]

instance : DecidablePred IsAbsolute := fun _ ↦ decidable_of_iff _ isAbsolute_iff.symm

/-- Two kinds of standard `s` and `t` are **complementary** if, on every scale, a standard of kind
`s` and a standard of kind `t` on the reversed scale, where the antonym measures, partition the
degrees ([kennedy-2007] (47)). -/
def Complementary (s t : PositiveStandard) : Prop :=
  ∀ (D : Type) [LinearOrder D], ∀ U ∈ s.standards D, ∀ V ∈ t.standards Dᵒᵈ,
    IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V)

section IsCompl
variable {D : Type*} [LinearOrder D] {U : UpperSet D} {V : UpperSet Dᵒᵈ}

theorem isCompl_of_mem_standards_minEndpoint (hU : U ∈ minEndpoint.standards D)
    (hV : V ∈ maxEndpoint.standards Dᵒᵈ) : IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V) := by
  obtain ⟨m, hm, rfl⟩ := hU
  obtain ⟨m', hm', rfl⟩ := hV
  obtain rfl : OrderDual.ofDual m' = m := le_antisymm (OrderDual.toDual_le.1 (hm' _)) (hm _)
  have hV : OrderDual.toDual ⁻¹' (UpperSet.Ici m' : Set _) = Set.Iic (OrderDual.ofDual m') := rfl
  rw [hV, UpperSet.coe_Ioi, ← Set.compl_Ioi]
  exact isCompl_compl

theorem isCompl_of_mem_standards_maxEndpoint (hU : U ∈ maxEndpoint.standards D)
    (hV : V ∈ minEndpoint.standards Dᵒᵈ) : IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V) := by
  obtain ⟨m, hm, rfl⟩ := hU
  obtain ⟨m', hm', rfl⟩ := hV
  obtain rfl : OrderDual.ofDual m' = m := le_antisymm (hm _) (OrderDual.le_toDual.1 (hm' _))
  have hV : OrderDual.toDual ⁻¹' (UpperSet.Ioi m' : Set _) = Set.Iio (OrderDual.ofDual m') := rfl
  rw [hV, UpperSet.coe_Ici, ← Set.compl_Ici]
  exact isCompl_compl

end IsCompl

theorem complementary_iff {s t : PositiveStandard} :
    s.Complementary t ↔
      s = .minEndpoint ∧ t = .maxEndpoint ∨ s = .maxEndpoint ∧ t = .minEndpoint := by
  constructor
  · intro h
    -- a standard of each kind on a closed scale and on its reversal, with four degrees as tests
    let rep : PositiveStandard → UpperSet (WithTop (WithBot ℤ))
      | .minEndpoint => .Ioi ⊥
      | .maxEndpoint => .Ici ⊤
      | .necessity => .Ici ((0 : ℤ) : WithBot ℤ)
      | _ => .Ioi ((0 : ℤ) : WithBot ℤ)
    let drep : PositiveStandard → UpperSet (WithTop (WithBot ℤ))ᵒᵈ
      | .minEndpoint => .Ioi ⊥
      | .maxEndpoint => .Ici ⊤
      | .necessity => .Ici (OrderDual.toDual ((2 : ℤ) : WithBot ℤ))
      | _ => .Ioi (OrderDual.toDual ((2 : ℤ) : WithBot ℤ))
    have hrep (s : PositiveStandard) : rep s ∈ s.standards _ := by
      cases s
      exacts [⟨_, .inl rfl⟩, ⟨⊥, isBot_bot, rfl⟩, ⟨⊤, isTop_top, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
        ⟨_, .inl rfl⟩]
    have hdrep (t : PositiveStandard) : drep t ∈ t.standards _ := by
      cases t
      exacts [⟨_, .inl rfl⟩, ⟨⊥, isBot_bot, rfl⟩, ⟨⊤, isTop_top, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
        ⟨_, .inl rfl⟩]
    have hx := fun x ↦ Set.ext_iff.1 (h _ _ (hrep s) _ (hdrep t)).compl_eq x
    have h0 := hx ((0 : ℤ) : WithBot ℤ)
    have h1 := hx ((1 : ℤ) : WithBot ℤ)
    have h2 := hx ((-1 : ℤ) : WithBot ℤ)
    have h3 := hx ((3 : ℤ) : WithBot ℤ)
    cases s <;> cases t <;>
      simp only [rep, drep, UpperSet.coe_Ioi, UpperSet.coe_Ici, Set.mem_Ioi, Set.mem_Ici,
        Set.mem_compl_iff, Set.mem_preimage] at h0 h1 h2 h3 <;>
      first | (exfalso; revert h0 h1 h2 h3; decide) | simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) D _ U hU V hV
    exacts [isCompl_of_mem_standards_minEndpoint hU hV,
      isCompl_of_mem_standards_maxEndpoint hU hV]

/-- Two kinds of standard are complementary iff the first is absolute and the second is its dual, so
only the minimum and the maximum are complementary. -/
theorem complementary_iff_dual {s t : PositiveStandard} :
    s.Complementary t ↔ s.IsAbsolute ∧ t = s.dual := by
  rw [complementary_iff, isAbsolute_iff]
  cases s <;> cases t <;> simp [dual]

instance : DecidableRel Complementary := fun _ _ ↦ decidable_of_iff _ complementary_iff.symm

end PositiveStandard

/-! ### Interpretive Economy -/

namespace Boundedness

variable {b : Boundedness} {s : PositiveStandard}

theorem exists_isInvariant_ne_iff :
    (∃ U : UpperSet b.DegreeShape, U.IsInvariant ∧ U ≠ ⊥ ∧ U ≠ ⊤) ↔ b ≠ .open_ := by
  rw [UpperSet.exists_isInvariant_ne_iff_of_exists_orderIso b.exists_not_isBot_not_isTop
    b.exists_orderIso_degreeShape, exists_isBot_degreeShape, exists_isTop_degreeShape]
  cases b <;> decide

/-- By Interpretive Economy ([kennedy-2007] (66)), a scale **admits** a kind of standard if it has a
standard of that kind and, when it has an invariant standard other than all degrees and none, its
standards of that kind are all invariant. -/
structure Admits (b : Boundedness) (s : PositiveStandard) : Prop where
  /-- The scale has a standard of the kind. -/
  nonempty : (s.standards b.DegreeShape).Nonempty
  /-- If the scale has a nontrivial invariant standard, its standards of the kind are invariant. -/
  isInvariant : (∃ U : UpperSet b.DegreeShape, U.IsInvariant ∧ U ≠ ⊥ ∧ U ≠ ⊤) →
    ∀ U ∈ s.standards b.DegreeShape, U.IsInvariant

private theorem exists_orderIso_apply_ne (b : Boundedness) :
    ∃ (x : b.DegreeShape) (f : b.DegreeShape ≃o b.DegreeShape), f x ≠ x := by
  cases b
  · exact ⟨(0 : ℤ), OrderIso.addRight 1, by simp⟩
  · exact ⟨((0 : ℤ) : WithBot ℤ), (OrderIso.addRight 1).withBotCongr, by simp⟩
  · exact ⟨((0 : ℤ) : WithTop ℤ), (OrderIso.addRight 1).withTopCongr, by simp⟩
  · exact ⟨(((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)),
      (OrderIso.addRight 1).withBotCongr.withTopCongr, by simp⟩

private theorem admits_iff_of_standards
    (h : ∀ x, .Ioi x ∈ s.standards b.DegreeShape ∨ .Ici x ∈ s.standards b.DegreeShape) :
    b.Admits s ↔ b = .open_ := by
  obtain ⟨x, f, hf⟩ := b.exists_orderIso_apply_ne
  refine ⟨fun hs ↦ by_contra fun hb ↦ ?_, fun hb ↦ ⟨?_, fun hU ↦ ?_⟩⟩
  · have hU := hs.isInvariant (exists_isInvariant_ne_iff.2 hb)
    exact (h x).elim (fun hx ↦ UpperSet.not_isInvariant_Ioi f hf (hU _ hx))
      fun hx ↦ UpperSet.not_isInvariant_Ici f hf (hU _ hx)
  · exact (h x).elim (⟨_, ·⟩) (⟨_, ·⟩)
  · exact (exists_isInvariant_ne_iff.1 hU hb).elim

/-- A scale admits a kind of standard that is not absolute iff the scale is open. -/
theorem admits_iff_of_not_isAbsolute (hs : ¬ s.IsAbsolute) : b.Admits s ↔ b = .open_ := by
  cases s
  case minEndpoint | maxEndpoint => exact absurd (by decide) hs
  case necessity => exact admits_iff_of_standards fun x ↦ .inr ⟨x, rfl⟩
  case excess => exact admits_iff_of_standards fun x ↦ .inl ⟨x, rfl⟩
  all_goals exact admits_iff_of_standards fun x ↦ .inl ⟨x, .inl rfl⟩

@[simp] theorem admits_contextual : b.Admits .contextual ↔ b = .open_ :=
  admits_iff_of_not_isAbsolute (by decide)

@[simp] theorem admits_minEndpoint : b.Admits .minEndpoint ↔ b.HasMin := by
  rw [← exists_isBot_degreeShape]
  exact ⟨fun ⟨⟨_, m, hm, _⟩, _⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨⟨_, m, hm, rfl⟩,
    fun _ _ ⟨_, hm', hU⟩ ↦ hU ▸ UpperSet.isInvariant_Ioi_of_isBot hm'⟩⟩

@[simp] theorem admits_maxEndpoint : b.Admits .maxEndpoint ↔ b.HasMax := by
  rw [← exists_isTop_degreeShape]
  exact ⟨fun ⟨⟨_, m, hm, _⟩, _⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨⟨_, m, hm, rfl⟩,
    fun _ _ ⟨_, hm', hU⟩ ↦ hU ▸ UpperSet.isInvariant_Ici_of_isTop hm'⟩⟩

instance (b : Boundedness) : (s : PositiveStandard) → Decidable (b.Admits s)
  | .minEndpoint => decidable_of_iff _ admits_minEndpoint.symm
  | .maxEndpoint => decidable_of_iff _ admits_maxEndpoint.symm
  | .contextual | .necessity | .excess | .extreme =>
    decidable_of_iff _ (admits_iff_of_not_isAbsolute (by decide)).symm

theorem not_admits_contextual_of_ne_open (h : b ≠ .open_) :
    ¬ b.Admits .contextual :=
  mt admits_contextual.1 h

/-- Every scale admits its default standard. -/
theorem admits_defaultStandard (b : Boundedness) : b.Admits b.defaultStandard := by
  cases b <;> decide

/-- On a scale with an endpoint, the default standard entails every admitted standard. On a closed
scale the maximum therefore entails the minimum ([kennedy-2007]). -/
theorem le_of_mem_standards_defaultStandard (hb : b ≠ .open_) (hs : b.Admits s)
    {U V : UpperSet b.DegreeShape} (hU : U ∈ s.standards b.DegreeShape)
    (hV : V ∈ b.defaultStandard.standards b.DegreeShape) : U ≤ V := by
  obtain ⟨x, hxb, -⟩ := b.exists_not_isBot_not_isTop
  have hs' := by_contra fun h ↦ hb ((admits_iff_of_not_isAbsolute h).1 hs)
  rcases PositiveStandard.isAbsolute_iff.1 hs' with rfl | rfl <;> cases b <;>
    simp [HasMin, HasMax] at hs hb
  all_goals
    obtain ⟨m, hm, rfl⟩ := hU
    obtain ⟨t, ht, rfl⟩ := hV
  · rw [le_antisymm (hm t) (ht m)]
  · exact Set.Ici_subset_Ioi.2 ((hm t).lt_of_ne fun h ↦ hxb fun y ↦ (ht x).trans (h ▸ hm y))
  · rw [le_antisymm (ht m) (hm t)]
  · rw [le_antisymm (ht m) (hm t)]

/-- The default standards of a scale and its dual are complementary iff the scale has exactly one
endpoint. On a closed scale both are the maximum, as for *full* and *empty*. -/
theorem complementary_defaultStandard_dual_iff :
    b.defaultStandard.Complementary b.dual.defaultStandard ↔
      b = .lowerClosed ∨ b = .upperClosed := by
  cases b <;> decide

/-- The default standard of a scale is absolute iff the scale has an endpoint. -/
theorem isAbsolute_defaultStandard_iff : b.defaultStandard.IsAbsolute ↔ b ≠ .open_ := by
  cases b <;> decide

/-- A scale with a minimum adjoined admits the minimum standard, admits the maximum standard iff the
original scale has a maximum, and admits no other ([kennedy-levin-2008] (23), (25)). -/
theorem admits_withMin_iff :
    b.withMin.Admits s ↔ s = .minEndpoint ∨ s = .maxEndpoint ∧ b.HasMax := by
  cases b <;> cases s <;> decide

end Boundedness
