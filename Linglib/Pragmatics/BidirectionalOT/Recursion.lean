module

public import Linglib.Pragmatics.BidirectionalOT.Basic

/-!
# The mutual recursion of the two principles

In the *weak* version of bidirection, as Blutner states it, the speaker's side is evaluated against
the pairs the hearer's side keeps and the hearer's against those the speaker's keeps. `Q` collects
the pairs that `I` does not block for the speaker, the Q-principle, and `I` the pairs that `Q` does
not block for the hearer, the I-principle.

The recursion has a solution for every pair of preferences, as a fixed point of a monotone map. When
each of the two has a transitive preference well-founded on the generator, the two sides of a
solution meet in a set kept by weak bidirection. So such a set exists even where the preference of
either is not well-founded, and the speaker and the hearer rank the pairs against each other. It is
then a stable matching of forms with meanings, and need not be the only one.

## Main definitions

* `BidirectionalOT.IsWeakSolution`: a solution of the mutual recursion.

## Main results

* `BidirectionalOT.IsWeakSolution.eq_of_forall_not_hearer`: when the hearer has no preferences, the
  mutual recursion is one step of the speaker's side.
* `BidirectionalOT.IsWeakSolution.unique`: a well-founded preference gives the mutual recursion at
  most one solution.
* `BidirectionalOT.IsWeakSolution.inter_upperPolar_inter`: when each of the two has a transitive and
  well-founded preference, weak bidirection keeps the pairs satisfying both principles.
* `BidirectionalOT.exists_inter_upperPolar_eq`: weak bidirection then keeps some set.
* `BidirectionalOT.inter_upperPolar_eq_iff_exists_isWeakSolution`: the sets it keeps are then
  exactly the sets in which the two sides of a solution meet.
* `BidirectionalOT.IsWeakSolution.inter_eq_superoptimalSet`: when the preference of either is
  well-founded as well, the pairs satisfying both principles are the super-optimal pairs.

## References

* [blutner-2000]
* [jaeger-2002]
* [gale-shapley-1962]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### Blutner's mutual recursion -/

section Weak

variable (pairs : Set (F × M)) (P : Preferences F M)

/-- In the weak version of bidirection `Q` collects the pairs that `I` does not block for the
speaker and `I` the pairs that `Q` does not block for the hearer. -/
def IsWeakSolution (Q I : Set (F × M)) : Prop :=
  pairs ∩ upperPolar P.speakerᶜ I = Q ∧ pairs ∩ upperPolar P.hearerᶜ Q = I

theorem exists_isWeakSolution : ∃ Q I, IsWeakSolution pairs P Q I :=
  let Φ : Set (F × M) →o Set (F × M) :=
    ⟨fun S ↦ pairs ∩ upperPolar P.speakerᶜ (pairs ∩ upperPolar P.hearerᶜ S), fun _ _ h ↦
      Set.inter_subset_inter_right _
        (upperPolar_anti _ (Set.inter_subset_inter_right _ (upperPolar_anti _ h)))⟩
  ⟨Φ.gfp, pairs ∩ upperPolar P.hearerᶜ Φ.gfp, Φ.map_gfp, rfl⟩

namespace IsWeakSolution

variable {pairs P} {Q I Q' I' : Set (F × M)} {p : F × M}

theorem mem_left (h : IsWeakSolution pairs P Q I) :
    p ∈ Q ↔ p ∈ pairs ∧ ∀ q ∈ I, ¬ P.speaker q p := by
  conv_lhs => rw [← h.1]
  exact Iff.rfl

theorem mem_right (h : IsWeakSolution pairs P Q I) :
    p ∈ I ↔ p ∈ pairs ∧ ∀ q ∈ Q, ¬ P.hearer q p := by
  conv_lhs => rw [← h.2]
  exact Iff.rfl

theorem left_subset (h : IsWeakSolution pairs P Q I) : Q ⊆ pairs := fun _ hx ↦ (h.mem_left.1 hx).1

theorem right_subset (h : IsWeakSolution pairs P Q I) : I ⊆ pairs := fun _ hx ↦ (h.mem_right.1 hx).1

theorem strongOptimalSet_subset_inter (h : IsWeakSolution pairs P Q I) :
    strongOptimalSet pairs P ⊆ Q ∩ I := fun _ hp ↦
  have hp := mem_strongOptimalSet.1 hp
  ⟨h.mem_left.2 ⟨hp.1, fun q hq ↦ hp.2.1 q (h.right_subset hq)⟩,
    h.mem_right.2 ⟨hp.1, fun q hq ↦ hp.2.2 q (h.left_subset hq)⟩⟩

/-- When the hearer has no preferences, the hearer's side keeps the whole generator and the
speaker's side the strongly optimal pairs. -/
theorem eq_of_forall_not_hearer (hh : ∀ q p, ¬ P.hearer q p) (h : IsWeakSolution pairs P Q I) :
    I = pairs ∧ Q = strongOptimalSet pairs P := by
  obtain rfl : I = pairs := Set.ext fun p ↦ h.mem_right.trans (and_iff_left fun q _ ↦ hh q p)
  exact ⟨rfl, Set.ext fun p ↦ h.mem_left.trans <| (and_congr_right fun _ ↦
    (and_iff_left fun q _ ↦ hh q p).symm).trans mem_strongOptimalSet.symm⟩

/-- With a well-founded preference, the mutual recursion has at most one solution. -/
theorem unique (hwf : pairs.WellFoundedOn P.any) (h : IsWeakSolution pairs P Q I)
    (h' : IsWeakSolution pairs P Q' I') : Q = Q' ∧ I = I' := by
  obtain rfl : Q = Q' := Set.WellFoundedOn.eq_of_inter_upperPolar_compl_eq (r := P.speaker)
    (r' := P.hearer) hwf (by rw [h.2, h.1]) (by rw [h'.2, h'.1])
  exact ⟨rfl, h.2.symm.trans h'.2⟩

variable [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]

/-- When each of the two has a transitive preference well-founded on the generator, the pairs
satisfying both principles are a set kept by weak bidirection. The
preference of either need not be well-founded. -/
theorem inter_upperPolar_inter (hs : pairs.WellFoundedOn P.speaker)
    (hh : pairs.WellFoundedOn P.hearer) (h : IsWeakSolution pairs P Q I) :
    pairs ∩ upperPolar P.anyᶜ (Q ∩ I) = Q ∩ I := by
  ext p
  have hs' : (∀ q ∈ Q ∩ I, ¬ P.speaker q p) ↔ ∀ q ∈ I, ¬ P.speaker q p := by
    refine ⟨fun hp q hq hqp ↦ ?_, fun hp q hq ↦ hp q hq.2⟩
    obtain ⟨s, hsI, hsp, hmin⟩ := hs.exists_rel_forall_not h.right_subset ⟨q, hq, hqp⟩
    exact hp s ⟨h.mem_left.2 ⟨h.right_subset hsI, hmin⟩, hsI⟩ hsp
  have hh' : (∀ q ∈ Q ∩ I, ¬ P.hearer q p) ↔ ∀ q ∈ Q, ¬ P.hearer q p := by
    refine ⟨fun hp q hq hqp ↦ ?_, fun hp q hq ↦ hp q hq.1⟩
    obtain ⟨s, hsQ, hsp, hmin⟩ := hh.exists_rel_forall_not h.left_subset ⟨q, hq, hqp⟩
    exact hp s ⟨hsQ, h.mem_right.2 ⟨h.left_subset hsQ, hmin⟩⟩ hsp
  rw [upperPolar_compl_any]
  exact (and_congr_right fun _ ↦ and_congr hs' hh').trans <|
    and_and_left.trans (and_congr h.mem_left.symm h.mem_right.symm)

/-- When each of the two has transitive preferences and preference is well-founded on the
generator, the pairs satisfying both principles of the mutual recursion are exactly the
super-optimal pairs. -/
theorem inter_eq_superoptimalSet (hwf : pairs.WellFoundedOn P.any)
    (h : IsWeakSolution pairs P Q I) : Q ∩ I = superoptimalSet pairs P :=
  eq_superoptimalSet pairs P hwf
    (h.inter_upperPolar_inter (hwf.mono (fun _ _ ↦ Or.inl) subset_rfl)
      (hwf.mono (fun _ _ ↦ Or.inr) subset_rfl))

end IsWeakSolution

/-- Weak bidirection keeps some set whenever each of the two has a transitive preference
well-founded on the generator, as when each ranks finitely many pairs: the mutual recursion has a
solution for every pair of preferences, and its two sides meet in such a set. -/
theorem exists_inter_upperPolar_eq [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]
    (hs : pairs.WellFoundedOn P.speaker) (hh : pairs.WellFoundedOn P.hearer) :
    ∃ V, pairs ∩ upperPolar P.anyᶜ V = V :=
  let ⟨_, _, h⟩ := exists_isWeakSolution pairs P
  ⟨_, h.inter_upperPolar_inter hs hh⟩

variable {pairs P} in
/-- When each of the two has a transitive preference, every set kept by weak bidirection is
where the two sides of a solution of the mutual recursion meet: the hearer's side is what the set
leaves unblocked for the hearer. -/
theorem exists_isWeakSolution_inter_eq [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]
    {V : Set (F × M)} (hV : pairs ∩ upperPolar P.anyᶜ V = V) :
    ∃ Q I, IsWeakSolution pairs P Q I ∧ Q ∩ I = V := by
  obtain ⟨hVG, hint, hext⟩ := inter_upperPolar_eq_iff.1 hV
  set I := pairs ∩ upperPolar P.hearerᶜ V
  have hVI : V ⊆ I := fun p hp ↦ ⟨hVG hp, fun q hq h ↦ hint p hp q hq (.inr h)⟩
  have hmem {p} : p ∈ V ↔ p ∈ pairs ∩ upperPolar P.speakerᶜ I ∧ p ∈ I := by
    refine ⟨fun hp ↦ ⟨⟨hVG hp, fun q hqI hqp ↦ ?_⟩, hVI hp⟩, fun ⟨hpQ, hpI⟩ ↦ ?_⟩
    · by_cases hqV : q ∈ V
      · exact hint p hp q hqV (.inl hqp)
      · obtain ⟨v, hv, hvq | hvq⟩ := hext q hqI.1 hqV
        · exact hint p hp v hv (.inl (_root_.trans hvq hqp))
        · exact hqI.2 hv hvq
    · by_contra hpV
      obtain ⟨q, hq, h | h⟩ := hext p hpI.1 hpV
      · exact hpQ.2 (hVI hq) h
      · exact hpI.2 hq h
  refine ⟨_, I, ⟨rfl, Set.ext fun p ↦ ⟨fun hp ↦ ⟨hp.1, fun v hv hvp ↦ ?_⟩, fun hp ↦
    ⟨hp.1, fun q hqQ hqp ↦ ?_⟩⟩⟩, Set.ext fun _ ↦ hmem.symm⟩
  · exact hp.2 (hmem.1 hv).1 hvp
  · exact hp.2 (hmem.2 ⟨hqQ, hqQ.1, fun v hv hvq ↦ hp.2 hv (_root_.trans hvq hqp)⟩) hqp

variable {pairs P} in
/-- When each of the two has a transitive preference well-founded on the generator, the sets
kept by weak bidirection are exactly the sets in which the two sides of a solution of the mutual
recursion meet. -/
theorem inter_upperPolar_eq_iff_exists_isWeakSolution [IsTrans (F × M) P.speaker]
    [IsTrans (F × M) P.hearer] (hs : pairs.WellFoundedOn P.speaker)
    (hh : pairs.WellFoundedOn P.hearer) {V : Set (F × M)} :
    pairs ∩ upperPolar P.anyᶜ V = V ↔ ∃ Q I, IsWeakSolution pairs P Q I ∧ Q ∩ I = V :=
  ⟨exists_isWeakSolution_inter_eq, fun ⟨_, _, h, hV⟩ ↦ hV ▸ h.inter_upperPolar_inter hs hh⟩

/-- On a finite generator weak bidirection keeps some set under any two strict rankings, by the
speaker and by the hearer. -/
theorem exists_inter_upperPolar_eq_of_finite [IsStrictOrder (F × M) P.speaker]
    [IsStrictOrder (F × M) P.hearer] (h : pairs.Finite) : ∃ V, pairs ∩ upperPolar P.anyᶜ V = V :=
  exists_inter_upperPolar_eq pairs P h.wellFoundedOn h.wellFoundedOn

end Weak

end BidirectionalOT
