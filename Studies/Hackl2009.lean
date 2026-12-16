module

public import Linglib.Data.Examples.Hackl2009
public import Linglib.Semantics.Quantifier.Counting
public import Studies.Heim1999

/-!
# Hackl (2009): *Most* versus *more than half*

*Most* is the superlative of *many*. In *John climbed most mountains* the things compared are
pluralities of mountains, the nonempty subsets of the set `A` of mountains, and their degrees are
the numbers up to their cardinality. The sentence says that John climbed some plurality that is
superlative among the pluralities of mountains.

What this amounts to depends on when two pluralities count as different. If they are different
whenever they are not equal, only the whole of `A` outnumbers all the others, and *most* means
*all*. If they are different only when they do not overlap, a plurality is superlative when it
outnumbers every plurality disjoint from it, and the sentence says that the mountains John climbed
outnumber those he did not, which is the proportional determiner.

The superlative also presupposes that the class has another member. A plurality with something
disjoint from it is not the whole of `A`, so the sentence then says that the mountains climbed
outnumber the others and that there are at least three. *Most of the two mountains* can therefore
not be true. The presupposition concerns the plurality and not all that John climbed, and it leaves
open that he climbed every mountain.

*Fewest* has no such reading. A plurality with fewer members than every plurality disjoint from it
would have fewer than one member. When the superlative is moved out of the noun phrase the
climbers are compared, and *John climbed the most mountains* says that John climbed more mountains
than anybody else did.

## Implementation notes

Pluralities that do not overlap are the pluralities of a class that depends on the one compared, so
the superlative is the one for individuals and takes no relation of difference as an argument. The
sets of pluralities are sets of sets, in place of the sums of a lattice of individuals.

## TODO

* The comparison of *most* with *more than half* in verification, by self-paced counting.
* The German and crosslinguistic evidence that *most* is a superlative.

## References

* [hackl-2009]
* [heim-1999]
-/

@[expose] public section

namespace Hackl2009

open Set Quantifier Heim1999

variable {α β : Type*} {A B X : Set α}

/-- The pluralities of members of `A`. -/
def pluralities (A : Set α) : Set (Set α) := {X | X ⊆ A ∧ X.Nonempty}

/-- The pluralities of members of `A` that do not overlap with `X`. -/
def rivals (A X : Set α) : Set (Set α) := {Y ∈ pluralities A | Disjoint X Y}

/-- A plurality outnumbers those it does not overlap with when it outnumbers its complement. -/
theorem superlative_rivals_iff (hA : A.Finite) (hX : X ∈ pluralities A) :
    Superlative (Iic ∘ ncard) (rivals A X) X ↔ (A \ X).ncard < X.ncard := by
  have hpos : 0 < X.ncard := (ncard_pos (hA.subset hX.1)).2 hX.2
  rw [superlative_Iic]
  refine ⟨fun h ↦ ?_, fun h Y hY _ ↦ (ncard_le_ncard (subset_sdiff.2 ⟨hY.1.1, hY.2.symm⟩)
    hA.sdiff).trans_lt h⟩
  obtain he | hne := (A \ X).eq_empty_or_nonempty
  · simpa [he] using hpos
  · refine h _ ⟨⟨sdiff_subset, hne⟩, disjoint_sdiff_right⟩ fun e ↦ ?_
    obtain ⟨a, ha⟩ := hX.2
    exact (e.symm ▸ ha : a ∈ A \ X).2 ha

/-- (44): with pluralities different when they do not overlap, *John climbed most mountains*, that
some plurality of mountains that John climbed is superlative, is the proportional *most*. -/
theorem exists_superlative_rivals_iff (hA : A.Finite) :
    (∃ X ∈ pluralities A, X ⊆ B ∧ Superlative (Iic ∘ ncard) (rivals A X) X) ↔ Det.most A B := by
  rw [Det.most_apply]
  constructor
  · rintro ⟨X, hX, hXB, h⟩
    exact ((ncard_le_ncard (sdiff_subset_sdiff_right hXB) hA.sdiff).trans_lt
      ((superlative_rivals_iff hA hX).1 h)).trans_le
      (ncard_le_ncard (subset_inter hX.1 hXB) (hA.inter_of_left B))
  · intro h
    have hX : A ∩ B ∈ pluralities A := ⟨inter_subset_left, nonempty_of_ncard_ne_zero (by omega)⟩
    exact ⟨_, hX, inter_subset_right, (superlative_rivals_iff hA hX).2 (by rwa [sdiff_self_inter])⟩

/-- With the presupposition that some plurality does not overlap with the one compared, *most*
requires at least three members of `A` besides its proportional truth conditions. -/
theorem exists_superlative_rivals_nonempty_iff (hA : A.Finite) :
    (∃ X ∈ pluralities A, X ⊆ B ∧ (rivals A X).Nonempty ∧
      Superlative (Iic ∘ ncard) (rivals A X) X) ↔ Det.most A B ∧ 3 ≤ A.ncard := by
  constructor
  · rintro ⟨X, hX, hXB, ⟨Y, hY⟩, h⟩
    refine ⟨(exists_superlative_rivals_iff hA).1 ⟨X, hX, hXB, h⟩, ?_⟩
    have h₁ := (superlative_rivals_iff hA hX).1 h
    have h₂ : 0 < (A \ X).ncard :=
      (ncard_pos hA.sdiff).2 (hY.1.2.mono (subset_sdiff.2 ⟨hY.1.1, hY.2.symm⟩))
    have := ncard_sdiff_add_ncard_of_subset hX.1 hA
    omega
  · rintro ⟨h, h3⟩
    rw [Det.most_apply] at h
    have hAB := ncard_inter_add_ncard_sdiff_eq_ncard A B hA
    obtain ⟨X, hXs, hXc⟩ := exists_subset_card_eq (s := A ∩ B) (n := A.ncard / 2 + 1) (by omega)
    have hXA := hXs.trans inter_subset_left
    have hX : X ∈ pluralities A := ⟨hXA, nonempty_of_ncard_ne_zero (by omega)⟩
    have hc := ncard_sdiff_add_ncard_of_subset hXA hA
    exact ⟨X, hX, hXs.trans inter_subset_right,
      ⟨A \ X, ⟨sdiff_subset, nonempty_of_ncard_ne_zero (by omega)⟩, disjoint_sdiff_right⟩,
      (superlative_rivals_iff hA hX).2 (by omega)⟩

/-- (43): of two mountains John cannot have climbed most, which is odd to say. -/
theorem most_of_two (h : A.ncard = 2) :
    (¬ ∃ X ∈ pluralities A, X ⊆ B ∧ (rivals A X).Nonempty ∧
      Superlative (Iic ∘ ncard) (rivals A X) X) ∧ Examples.ex_43.judgment = .questionable := by
  refine ⟨fun hX ↦ ?_, rfl⟩
  have := ((exists_superlative_rivals_nonempty_iff (finite_of_ncard_ne_zero (by omega))).1 hX).2
  omega

/-- With pluralities different whenever they are not equal, *most* is *all*. -/
theorem exists_superlative_pluralities_iff (hA : A.Finite) :
    (∃ X ∈ pluralities A, X ⊆ B ∧ Superlative (Iic ∘ ncard) (pluralities A) X) ↔
      A.Nonempty ∧ A ⊆ B := by
  simp only [superlative_Iic]
  constructor
  · rintro ⟨X, hX, hXB, h⟩
    have hAn := hX.2.mono hX.1
    obtain rfl : A = X := by_contra fun hne ↦
      (h A ⟨subset_rfl, hAn⟩ hne).not_ge (ncard_le_ncard hX.1 hA)
    exact ⟨hAn, hXB⟩
  · exact fun ⟨hn, hAB⟩ ↦ ⟨A, ⟨subset_rfl, hn⟩, hAB, fun Y hY hne ↦
      ncard_lt_ncard (hY.1.ssubset_of_ne hne) hA⟩

/-- (45): no plurality with a rival is superlative for *few*, so *fewest* is not proportional. -/
theorem not_superlative_few (hX : X ∈ pluralities A) (hXf : X.Finite)
    (hr : (rivals A X).Nonempty) : ¬ Superlative (Ici ∘ ncard) (rivals A X) X := by
  rw [superlative_Ici]
  obtain ⟨Y, hY, hd⟩ := hr
  obtain ⟨a, ha⟩ := hY.2
  have haX : a ∉ X := disjoint_right.1 hd ha
  intro h
  have h₁ := h {a} ⟨⟨singleton_subset_iff.2 (hY.1 ha), singleton_nonempty a⟩,
    disjoint_singleton_right.2 haX⟩ fun e ↦ haX (e ▸ rfl)
  have := (ncard_pos hXf).2 hX.2
  rw [ncard_singleton] at h₁
  omega

/-- (42b): the superlative of *many* moved out of the noun phrase says that John climbed more
mountains than anybody else. -/
theorem moved_ncard_iff {climbed : β → Set α} {C : Set β} {j : β} (hf : ∀ y, (climbed y).Finite)
    (hj : (climbed j).Nonempty) :
    Moved (fun y ↦ pluralities (climbed y)) ncard C j ↔
      ∀ y ∈ C, y ≠ j → (climbed y).ncard < (climbed j).ncard := by
  rw [moved_iff]
  constructor
  · rintro ⟨X, hX, h⟩ y hy hne
    obtain he | hn := (climbed y).eq_empty_or_nonempty
    · simpa [he] using (ncard_pos (hf j)).2 hj
    · exact (h y hy hne _ ⟨subset_rfl, hn⟩).trans_le (ncard_le_ncard hX.1 (hf j))
  · exact fun h ↦ ⟨_, ⟨subset_rfl, hj⟩, fun y hy hne Y hY ↦
      (ncard_le_ncard hY.1 (hf y)).trans_lt (h y hy hne)⟩

end Hackl2009
