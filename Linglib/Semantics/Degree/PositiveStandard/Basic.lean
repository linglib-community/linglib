module

public import Linglib.Semantics.Degree.Boundedness.Order
public import Linglib.Semantics.Degree.PositiveStandard.Defs
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# Interpretive Economy

Interpretive Economy is the principle that the truth conditions of a sentence rest on the
conventional meanings of its parts as far as they can, and on the context only where those do not
suffice. The scale of a gradable predicate is part of its conventional meaning, so a predicate whose
scale has an endpoint takes the endpoint as its standard, and only one whose scale is open takes a
standard from the context.

A standard on a scale `D` is an upper set of its degrees, and the positive form of a measure
`μ : α → D` at a standard `U` is the preimage `μ ⁻¹' U`. The minimum standard is the set
`UpperSet.Ioi m` of degrees above a least degree `m`, the maximum standard the set `UpperSet.Ici m`
of degrees from a greatest one, and a threshold standard `UpperSet.Ioi θ` or `UpperSet.Ici θ` for
any degree `θ`.

A scale fixes a standard when every order automorphism of its degrees maps the standard to itself.
On a linear order whose automorphisms carry any degree strictly between the endpoints to any
other, the standards fixed are all degrees, none, and the two endpoint standards. Interpretive
Economy admits a kind of standard on a scale when the scale has a standard of that kind and, if
the scale fixes a standard other than all degrees and none, fixes every standard of that kind.

A scale with both endpoints admits both endpoint standards. *Opaque* and *transparent* take the
maximum in one sentence and the minimum in another.

Examples [kennedy-2007]: (67a); (67b)

## Main definitions

* `UpperSet.IsInvariant`: a standard every order automorphism maps to itself.
* `PositiveStandard.standards`: the standards of a kind on a scale.
* `PositiveStandard.IsAbsolute`: every scale fixes every standard of the kind.
* `PositiveStandard.Complementary`: on every scale a standard of one kind and a standard of the
  other on the reversed scale partition the degrees.
* `Boundedness.Admits`: Interpretive Economy, on the canonical scale of a boundedness.

## Main results

* `UpperSet.isInvariant_iff_of_exists_orderIso`: the invariant standards of a linear order whose
  automorphisms are transitive between the endpoints.
* `Boundedness.admits_iff_of_not_isAbsolute`: a kind of standard that is not absolute is admitted
  exactly on an open scale.
* `Boundedness.le_of_mem_standards_defaultStandard`: off the open scale, the default standard is
  the strongest admitted one.
* `PositiveStandard.mem_standards_dual_iff`: the standards of the dual kind on the reversed scale
  are the complements of the standards of the kind.
* `PositiveStandard.complementary_iff`: only the minimum and the maximum are complementary.
* `PositiveStandard.complementary_iff_dual`: two kinds are complementary exactly when the one is
  absolute and the other is its dual.
* `Boundedness.admits_defaultStandard`: Interpretive Economy admits the default standard.
* `PositiveStandard.isCompl_of_mem_standards_minEndpoint`: on any linear order a minimum standard
  and a maximum standard on the reversed order partition the degrees.

## Implementation notes

Kennedy states Interpretive Economy as a directive to maximize the contribution of conventional
meaning. Here the standards that the conventional meaning of a scale contributes are those every
automorphism fixes, the usual rendering of what a structure alone determines. `Boundedness.Admits`
is one condition for every kind, so which kinds a scale admits is proved. The condition is evaluated
on `Boundedness.DegreeShape`, the integers with endpoints adjoined, since on an order with few
automorphisms every standard is invariant.

On a totally closed scale both endpoint standards are admitted; `Boundedness.defaultStandard`
takes the maximum, the stronger of the two.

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

/-- A standard is invariant when every order automorphism of the degrees maps it to itself. -/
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

/-- Where an automorphism carries any degree strictly between the endpoints to any other, the
invariant standards are the trivial ones and the endpoint ones. -/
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

/-- Under the same hypothesis, some standard other than all degrees and none is invariant exactly
when the order has an endpoint. -/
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

/-- The standards of a kind on a scale. A minimum standard is the set of degrees above a least
degree and a maximum standard the set from a greatest one. An excess standard is the set of degrees
above some degree and a necessity standard the set from some degree, and a contextual or extreme
standard is either. -/
def PositiveStandard.standards (s : PositiveStandard) (D : Type*) [Preorder D] :
    Set (UpperSet D) :=
  match s with
  | .minEndpoint => {U | ∃ m, IsBot m ∧ U = .Ioi m}
  | .maxEndpoint => {U | ∃ m, IsTop m ∧ U = .Ici m}
  | .excess => {U | ∃ θ, U = .Ioi θ}
  | .necessity => {U | ∃ θ, U = .Ici θ}
  | .contextual | .extreme => {U | ∃ θ, U = .Ioi θ ∨ U = .Ici θ}

namespace PositiveStandard

/-- A scale with a least degree has one minimum standard, the degrees above it. -/
theorem standards_minEndpoint {D : Type*} [PartialOrder D] [OrderBot D] :
    minEndpoint.standards D = {UpperSet.Ioi ⊥} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hm, hU⟩ ↦ hU.trans (congrArg _ (isBot_iff_eq_bot.1 hm)),
    fun hU ↦ ⟨⊥, isBot_bot, hU⟩⟩

/-- The standards of the dual kind on the reversed scale are the complements of the standards of
the kind. -/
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

/-- A kind of standard is **absolute** when every scale fixes every standard of the kind. -/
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

/-- Two kinds of standard are complementary when on every scale a standard of the one and a
standard of the other on the reversed scale, where the antonym measures, partition the degrees
([kennedy-2007] (47)). -/
def Complementary (s t : PositiveStandard) : Prop :=
  ∀ (D : Type) [LinearOrder D], ∀ U ∈ s.standards D, ∀ V ∈ t.standards Dᵒᵈ,
    IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V)

section IsCompl
variable {D : Type*} [LinearOrder D] {U : UpperSet D} {V : UpperSet Dᵒᵈ}

/-- A minimum standard and a maximum standard on the reversed scale partition the degrees. -/
theorem isCompl_of_mem_standards_minEndpoint (hU : U ∈ minEndpoint.standards D)
    (hV : V ∈ maxEndpoint.standards Dᵒᵈ) : IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V) := by
  obtain ⟨m, hm, rfl⟩ := hU
  obtain ⟨m', hm', rfl⟩ := hV
  obtain rfl : OrderDual.ofDual m' = m := le_antisymm (OrderDual.toDual_le.1 (hm' _)) (hm _)
  have hV : OrderDual.toDual ⁻¹' (UpperSet.Ici m' : Set _) = Set.Iic (OrderDual.ofDual m') := rfl
  rw [hV, UpperSet.coe_Ioi, ← Set.compl_Ioi]
  exact isCompl_compl

/-- A maximum standard and a minimum standard on the reversed scale partition the degrees. -/
theorem isCompl_of_mem_standards_maxEndpoint (hU : U ∈ maxEndpoint.standards D)
    (hV : V ∈ minEndpoint.standards Dᵒᵈ) : IsCompl (U : Set D) (OrderDual.toDual ⁻¹' V) := by
  obtain ⟨m, hm, rfl⟩ := hU
  obtain ⟨m', hm', rfl⟩ := hV
  obtain rfl : OrderDual.ofDual m' = m := le_antisymm (hm _) (OrderDual.le_toDual.1 (hm' _))
  have hV : OrderDual.toDual ⁻¹' (UpperSet.Ioi m' : Set _) = Set.Iio (OrderDual.ofDual m') := rfl
  rw [hV, UpperSet.coe_Ici, ← Set.compl_Ici]
  exact isCompl_compl

end IsCompl

/-- Only the minimum and the maximum standards are complementary: any other pair leaves a gap or
an overlap on some scale. -/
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

/-- Two kinds of standard are complementary exactly when the one is absolute and the other is its
dual. -/
theorem complementary_iff_dual {s t : PositiveStandard} :
    s.Complementary t ↔ s.IsAbsolute ∧ t = s.dual := by
  rw [complementary_iff, isAbsolute_iff]
  cases s <;> cases t <;> simp [dual]

instance : DecidableRel Complementary := fun _ _ ↦ decidable_of_iff _ complementary_iff.symm

end PositiveStandard

/-! ### Interpretive Economy -/

namespace Boundedness

variable {b : Boundedness} {s : PositiveStandard}

/-- The canonical scale of a boundedness fixes a standard other than all degrees and none exactly
when it has an endpoint. -/
theorem exists_isInvariant_ne_iff :
    (∃ U : UpperSet b.DegreeShape, U.IsInvariant ∧ U ≠ ⊥ ∧ U ≠ ⊤) ↔ b ≠ .open_ := by
  rw [UpperSet.exists_isInvariant_ne_iff_of_exists_orderIso b.exists_not_isBot_not_isTop
    b.exists_orderIso_degreeShape, exists_isBot_degreeShape, exists_isTop_degreeShape]
  cases b <;> decide

/-- Interpretive Economy ([kennedy-2007] (66)) admits a kind of standard on a scale when the scale
has a standard of that kind and, if the scale fixes a standard other than all degrees and none,
fixes every standard of that kind. -/
structure Admits (b : Boundedness) (s : PositiveStandard) : Prop where
  /-- The scale has a standard of the kind. -/
  nonempty : (s.standards b.DegreeShape).Nonempty
  /-- If the scale fixes a nontrivial standard, it fixes every standard of the kind. -/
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

/-- A kind with a standard at every threshold is admitted exactly on an open scale. -/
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

/-- A kind of standard that is not absolute is admitted exactly on an open scale. -/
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

theorem admits_defaultStandard (b : Boundedness) : b.Admits b.defaultStandard := by
  cases b <;> decide

/-- Off the open scale the default standard is the strongest admitted one: every standard of an
admitted kind is entailed by the default standard. On a totally closed scale this is the
preference for the maximum, which entails the minimum ([kennedy-2007]). -/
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

/-- The default standards of a scale and its dual are complementary exactly when the scale has one
endpoint. An open scale gives both poles a contextual standard and a totally closed one gives both
the maximum, as for *full* and *empty*. -/
theorem complementary_defaultStandard_dual_iff :
    b.defaultStandard.Complementary b.dual.defaultStandard ↔
      b = .lowerClosed ∨ b = .upperClosed := by
  cases b <;> decide

/-- A scale is **relative** when its default standard is not absolute, as for *tall*, *expensive*
and *big*. -/
def IsRelative (b : Boundedness) : Prop := ¬ b.defaultStandard.IsAbsolute

instance : DecidablePred IsRelative :=
  fun b ↦ inferInstanceAs (Decidable ¬ b.defaultStandard.IsAbsolute)

/-- The relative scales are the open ones. -/
theorem isRelative_iff : b.IsRelative ↔ b = .open_ := by
  cases b <;> decide

/-- A scale with a least degree adjoined admits the minimum standard, and the maximum iff the
original scale has one ([kennedy-levin-2008] (23), (25)). -/
theorem admits_withMin_iff :
    b.withMin.Admits s ↔ s = .minEndpoint ∨ s = .maxEndpoint ∧ b.HasMax := by
  cases b <;> cases s <;> decide

end Boundedness
