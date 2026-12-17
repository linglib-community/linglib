module

public import Mathlib.Data.PFun
public import Linglib.Semantics.Dynamic.Update.Consequence

/-!
# Partial updates

A partial update `PartialUpdate α := α →. α` is a partial function on states, and a state admits the
update when the update is defined there. The states may be of any type: Heim's context change
potentials are partial updates of sets of worlds, and her file change potentials partial updates of
files. Sequencing is the composition of partial functions, so Karttunen's satisfaction law for
conjunction is the domain condition of composition and holds by construction.

Where states are ordered by information, an update is eliminative when its outputs lie below its
input. Where they have a difference, negation takes the difference of a state and its update, and
the conditional is the negation of the antecedent followed by the negated consequent.

## Main definitions

* `PartialUpdate.seq`: sequencing, the composition of partial functions.
* `PartialUpdate.IsEliminative`: an update never loses information.
* `PartialUpdate.supports`: a state supports an update of which it is a fixed point.
* `PartialUpdate.Presupposes`: every state admitting the first update supports the second.
* `PartialUpdate.neg`, `PartialUpdate.cond`: Heim's negation and conditional.

## Main results

* `PartialUpdate.admits_seq`: the satisfaction law.
* `PartialUpdate.seq_eq_kleisliComp`: sequencing is Kleisli composition for `Part`.
* `PartialUpdate.entails_bind_iff_seq_eq`: entailment is absorption under sequencing.
* `PartialUpdate.cond_eq_neg_seq_neg`: the conditional from negation and sequencing.

## References

* [heim-1982]
* [heim-1983]
* [heim-1992]
* [karttunen-1974-presupposition]
* [beaver-2001]
* [beaver-krahmer-2001]
* [veltman-1996]
* [groenendijk-stokhof-1990]
* [moggi-1991]
* [shan-2001]
-/

@[expose] public section

namespace DynamicSemantics

/-- A partial update of states of type `α`. The domain condition is the presupposition;
`Part.Dom` is [heim-1983]'s admittance. -/
abbrev PartialUpdate (α : Type*) := α →. α

namespace PartialUpdate

variable {α : Type*} {φ ψ χ : PartialUpdate α} {s : α}

/-- `u.Admits s` says the update is defined at `s` ([heim-1983]'s "s admits u",
    [karttunen-1974-presupposition]'s satisfaction). This is `Part.Dom`. -/
def Admits (u : PartialUpdate α) (s : α) : Prop := (u s).Dom

/-- Sequencing, dynamic conjunction, is `s[φ ∧ ψ] = s[φ][ψ]`. This is
    `PFun.comp`; the projection behavior of conjunction is the
    composition law of partial functions. -/
def seq (φ ψ : PartialUpdate α) : PartialUpdate α := ψ.comp φ

/-- Sequencing is Kleisli composition for the `Part` monad, since a partial update is
    definitionally a Kleisli arrow `α → Part α`. This is the effect view of dynamic
    semantics with partiality as the effect ([moggi-1991], [shan-2001]). -/
theorem seq_eq_kleisliComp (φ ψ : α → Part α) :
    (seq φ ψ : α → Part α) = φ >=> ψ := rfl

/-! ### Eliminativity -/

/-- A partial update is *eliminative* if its defined outputs are at least as informative as the
input, as [heim-1982]'s principle (A) requires of a satisfaction set
([groenendijk-stokhof-1990]'s `↓`-direction). -/
def IsEliminative [LE α] (φ : PartialUpdate α) : Prop := ∀ s, ∀ s' ∈ φ s, s' ≤ s

/-- A total update is eliminative as a partial one exactly when it lies below the identity. -/
@[simp] theorem isEliminative_lift [Preorder α] {f : α → α} :
    IsEliminative (PFun.lift f) ↔ f ≤ id :=
  ⟨fun h s ↦ h s _ (Part.mem_some _), fun h s _ hs ↦ Part.mem_some_iff.1 hs ▸ h s⟩

theorem isEliminative_id [Preorder α] : IsEliminative (PFun.id α) :=
  fun _ _ h ↦ le_of_eq (Part.mem_some_iff.mp h)

theorem IsEliminative.seq [Preorder α] (hφ : φ.IsEliminative) (hψ : ψ.IsEliminative) :
    (seq φ ψ).IsEliminative := fun s s' h ↦ by
  obtain ⟨t, ht, hs'⟩ := Part.mem_bind_iff.mp h
  exact (hψ t s' hs').trans (hφ s t ht)

/-! ### Support and entailment -/

/-- `s` supports `φ` when the update changes nothing ([heim-1992]'s `c + φ = c`,
[veltman-1996]'s acceptance). -/
def supports (s : α) (φ : PartialUpdate α) : Prop := s ∈ φ s

theorem supports_iff_mem : supports s φ ↔ s ∈ φ s := Iff.rfl

theorem supports_iff_eq_some : supports s φ ↔ φ s = Part.some s := Part.eq_some_iff.symm

theorem supports.seq_apply (h : supports s φ) (ψ : PartialUpdate α) : seq φ ψ s = ψ s := by
  rw [seq, PFun.comp_apply, supports_iff_eq_some.1 h, Part.bind_some]

theorem supports_iff_isFixedPt :
    supports s φ ↔ Function.IsFixedPt (· >>= φ) (pure s : Part α) :=
  supports_iff_eq_some.trans <| by rw [Function.IsFixedPt, pure_bind]; rfl

/-- Dynamic entailment between partial updates, every defined update with `φ` supporting `ψ`
([veltman-1996]'s acceptance consequence; [heim-1982]'s entailment between file change
potentials), is `Entails` of their extensions along `Part.bind`. It is absorption, sequencing
`ψ` after `φ` changing nothing. -/
theorem entails_bind_iff_seq_eq : Entails [(· >>= φ)] (· >>= ψ) ↔ seq φ ψ = φ := by
  rw [entails_singleton_iff, seq_eq_kleisliComp]
  refine ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ funext fun x ↦ ?_⟩
  · simpa [Bind.kleisliRight] using congrFun h (pure s)
  · simp only [Function.comp_apply, bind_assoc]
    exact congrArg (x >>= ·) h

theorem entails_bind_iff : Entails [(· >>= φ)] (· >>= ψ) ↔ ∀ s, ∀ s' ∈ φ s, supports s' ψ := by
  rw [entails_bind_iff_seq_eq]
  refine ⟨fun h s s' hs' ↦ ?_, fun h ↦ funext fun s ↦ Part.ext fun t ↦ ?_⟩
  · have hs'' : s' ∈ seq φ ψ s := by rw [h]; exact hs'
    obtain ⟨t, ht, hst⟩ := Part.mem_bind_iff.mp hs''
    exact Part.mem_unique ht hs' ▸ hst
  · rw [seq, PFun.comp_apply, Part.mem_bind_iff]
    refine ⟨fun ⟨s', hs', ht⟩ ↦ ?_, fun ht ↦ ⟨t, ht, h s t ht⟩⟩
    rw [supports_iff_eq_some.1 (h s s' hs'), Part.mem_some_iff] at ht
    exact ht ▸ hs'

/-! ### Presupposition -/

/-- `φ` presupposes `ψ` when every state admitting `φ` supports `ψ`. This is [heim-1983]'s
presupposition when `ψ` is the update of a plain proposition (`presupposes_ofProp_iff`), and
[beaver-2001]'s presupposition between sentences. -/
def Presupposes (φ ψ : PartialUpdate α) : Prop := ∀ s, φ.Admits s → supports s ψ

theorem supports.admits (h : supports s φ) : φ.Admits s := Part.dom_iff_mem.2 ⟨s, h⟩

/-- Presupposition composes. -/
theorem Presupposes.trans (h₁ : Presupposes φ ψ) (h₂ : Presupposes ψ χ) : Presupposes φ χ :=
  fun s hs ↦ h₂ s (h₁ s hs).admits

theorem Presupposes.seq_left (h : Presupposes φ ψ) : Presupposes (seq φ χ) ψ :=
  fun s ⟨hs, _⟩ ↦ h s hs

/-! ### The satisfaction law -/

/-- The Karttunen satisfaction law ([karttunen-1974-presupposition]), that `s` admits `φ ∧ ψ`
    iff `s` admits `φ` and `s[φ]` admits `ψ`, holds by construction as the domain condition of
    `Part.bind`. -/
theorem admits_seq (φ ψ : PartialUpdate α) (s : α) :
    (seq φ ψ).Admits s ↔ ∃ h : φ.Admits s, ψ.Admits ((φ s).get h) :=
  Iff.rfl

theorem admits_seq_iff (φ ψ : PartialUpdate α) (s : α)
    (h : φ.Admits s) :
    (seq φ ψ).Admits s ↔ ψ.Admits ((φ s).get h) :=
  ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨h, hb⟩⟩

theorem _root_.PFun.image_comp {α β γ : Type*} (f : α →. β) (g : β →. γ) (s : Set α) :
    (g.comp f).image s = g.image (f.image s) := by
  ext c
  simp only [PFun.mem_image, PFun.comp_apply, Part.mem_bind_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hc⟩
    exact ⟨b, ⟨a, ha, hb⟩, hc⟩
  · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩
    exact ⟨a, ha, b, hb, hc⟩

/-- The states reachable after two updates in sequence are the image of the image
([beaver-krahmer-2001]'s §5.3). -/
theorem image_seq (φ ψ : PartialUpdate α) (s : Set α) :
    (seq φ ψ).image s = ψ.image (φ.image s) :=
  PFun.image_comp φ ψ s

/-! ### Negation and the conditional -/

section SDiff

variable [SDiff α]

/-- Negation is `s[¬φ] = s \ s[φ]`, defined iff `s[φ]` is ([heim-1983]). -/
def neg (φ : PartialUpdate α) : PartialUpdate α := fun s ↦ (φ s).map (s \ ·)

/-- The conditional is `s[if φ, ψ] = s \ (s[φ] \ s[φ][ψ])`, defined iff `s[φ]` and `s[φ][ψ]`
are ([heim-1983]). -/
def cond (φ ψ : PartialUpdate α) : PartialUpdate α :=
  fun s ↦ (φ s).bind fun sφ ↦ (ψ sφ).map fun sφψ ↦ s \ (sφ \ sφψ)

@[simp] theorem admits_neg (φ : PartialUpdate α) (s : α) : (neg φ).Admits s ↔ φ.Admits s :=
  Iff.rfl

theorem admits_cond (φ ψ : PartialUpdate α) (s : α) :
    (cond φ ψ).Admits s ↔ ∃ h : φ.Admits s, ψ.Admits ((φ s).get h) :=
  Iff.rfl

theorem mem_neg {s t : α} : t ∈ neg φ s ↔ ∃ u ∈ φ s, s \ u = t := Part.mem_map_iff _

theorem mem_cond {s t : α} : t ∈ cond φ ψ s ↔ ∃ u ∈ φ s, ∃ v ∈ ψ u, s \ (u \ v) = t := by
  simp only [cond, Part.mem_bind_iff, Part.mem_map_iff]

/-- The conditional is the negation of the antecedent followed by the negated consequent. -/
theorem cond_eq_neg_seq_neg (φ ψ : PartialUpdate α) : cond φ ψ = neg (seq φ (neg ψ)) := by
  funext s
  simp only [cond, neg, seq, PFun.comp_apply, Part.map_bind, Part.map_map]
  rfl

end SDiff

end PartialUpdate

end DynamicSemantics
