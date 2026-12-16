module

public import Linglib.Phonology.Hiatus
public import Linglib.Phonology.OptimalityTheory.Candidate.Deletion
public import Linglib.Phonology.OptimalityTheory.Evaluation
public import Linglib.Phonology.Segmental.PHOIBLE
public import Mathlib.Tactic.DeriveFintype

/-!
# Casali (2011): hiatus resolution

Casali's survey of vowel hiatus sets out the form that analyses in Optimality Theory share. A
constraint against hiatus, NOHIATUS, competes with constraints that the repairs violate: elision
violates MAX, epenthesis DEP and coalescence UNIFORMITY. To a first approximation the repair a
language uses is the one whose constraint is ranked lowest.

We take an arbitrary form with a hiatus at some position, and the candidates that keep the hiatus,
elide its first vowel, merge its vowels, or insert a consonant between them. Each candidate
violates one constraint of its own, beyond the marks of any other hiatus in the form, so under
every ranking there is one winner, the candidate whose constraint is ranked lowest. Hiatus survives
when NOHIATUS is that constraint.

## Implementation notes

The violations are counted from the form and from the correspondence of each candidate. The
candidates are four of the six in the survey's tableau. The other two, diphthong formation and
glide formation, violate NODIPH and a constraint against a consonant and a glide, and differ from
the faithful candidate in syllabification, which forms do not record. Elision here is of the
first vowel, as in the tableau; which vowel elides is the subject of [casali-1997].

## TODO

* Diphthong formation and glide formation, which need syllabified forms.

## References

* [casali-2011]
* [casali-1997]
-/

@[expose] public section

namespace Casali2011

open Phonology OptimalityTheory OptimalityTheory.Correspondence

/-- The candidates for a form with a hiatus: the faithful one and three repairs. -/
inductive Outcome
  | faithful
  | elide
  | coalesce
  | epenthesize
  deriving DecidableEq, Fintype

/-- The constraints of tableau (30) that the candidates violate. -/
inductive Con
  | noHiatus
  | max
  | uniformity
  | dep
  deriving DecidableEq, Fintype

variable {fm : List Segment} {k : ℕ} {v c : Segment}

/-- The candidate of each outcome for the form `fm` with a hiatus at `k`, where `v` is the vowel
that coalescence gives and `c` the consonant that epenthesis inserts. -/
def cand (h : Hiatus.At fm k) (v c : Segment) : Outcome → Coindexation BinaryRole Segment
  | .faithful => .identity fm
  | .elide => .eraseIdx fm ⟨k, (Nat.lt_succ_self k).trans h.lt_length⟩
  | .coalesce => .coalesce fm k v
  | .epenthesize => .insertIdx fm ⟨k + 1, h.lt_length.trans (Nat.lt_succ_self _)⟩ c

/-- The violations of a candidate: NOHIATUS counts the hiatuses of its output, and the other
constraints read its correspondence. -/
def marks (x : Coindexation BinaryRole Segment) : Con → ℕ
  | .noHiatus => Hiatus.count (x.string .rhs)
  | .max => (x.rel .lhs .rhs).maxViol
  | .uniformity => (x.rel .lhs .rhs).uniformityViol
  | .dep => (x.rel .lhs .rhs).depViol

/-- The constraint that each outcome violates. -/
def cost : Outcome ≃ Con where
  toFun | .faithful => .noHiatus | .elide => .max | .coalesce => .uniformity | .epenthesize => .dep
  invFun | .noHiatus => .faithful | .max => .elide | .uniformity => .coalesce | .dep => .epenthesize
  left_inv o := by cases o <;> rfl
  right_inv i := by cases i <;> rfl

theorem marks_cand (h : Hiatus.At fm k) (hv : v.IsVowel) (hc : ¬ c.IsVowel) (o : Outcome) :
    marks (cand h v c o) =
      Pi.single (cost o) 1 + Pi.single Con.noHiatus (Hiatus.count fm - 1) := by
  have hk := h.lt_length
  have h₁ := h.count_eraseIdx
  have h₂ := h.count_take_append_cons_drop hv
  have h₃ := h.count_insertIdx hc
  funext i
  cases o <;> cases i <;>
    simp [marks, cand, cost, Coindexation.maxViol_eraseIdx, Coindexation.depViol_eraseIdx,
      Coindexation.uniformityViol_eraseIdx, Coindexation.maxViol_insertIdx,
      Coindexation.depViol_insertIdx, Coindexation.uniformityViol_insertIdx,
      Coindexation.maxViol_coalesce, Coindexation.depViol_coalesce (Nat.lt_of_succ_lt hk),
      Coindexation.uniformityViol_coalesce hk, -List.append_assoc] <;> omega

/-- An outcome is the sole winner for a form with a hiatus iff the constraint it violates is ranked
below the three others. -/
theorem optimal_eq_singleton_iff {n : ℕ} (σ : Ranking.Enumeration Con n) (h : Hiatus.At fm k)
    (hv : v.IsVowel) (hc : ¬ c.IsVowel) (o : Outcome) :
    σ.optimal (fun o ↦ marks (cand h v c o)) Finset.univ = {o} ↔
      ∀ i ≠ cost o, σ.Dominates i (cost o) := by
  rw [σ.optimal_eq_singleton_iff_of_single cost.injective.injOn
    (fun o _ ↦ marks_cand h hv hc o) (Finset.mem_univ o)]
  simp [cost.surjective.forall]

/-- Under every ranking the winner is the outcome that violates the lowest-ranked constraint. -/
theorem optimal_eq_singleton {n : ℕ} (σ : Ranking.Enumeration Con (n + 1)) (h : Hiatus.At fm k)
    (hv : v.IsVowel) (hc : ¬ c.IsVowel) :
    σ.optimal (fun o ↦ marks (cand h v c o)) Finset.univ = {cost.symm (σ (Fin.last n))} := by
  rw [optimal_eq_singleton_iff σ h hv hc, Equiv.apply_symm_apply]
  intro i hi
  rw [Ranking.Enumeration.Dominates, Equiv.symm_apply_apply, Fin.lt_last_iff_ne_last]
  exact fun h ↦ hi (σ.symm_apply_eq.1 h)

/-! ### The tableau for /ku abo/ -/

/-- The input /ku abo/ of tableau (30). -/
def kuabo : List Segment :=
  [.ofChart .«k», .ofChart .«u», .ofChart .«a», .ofChart .«b», .ofChart .«o»]

theorem at_kuabo : Hiatus.At kuabo 1 := by decide

/-- The candidates of tableau (30), with [o] from coalescence and an inserted glottal stop. -/
def kuaboCand : Outcome → Coindexation BinaryRole Segment :=
  cand at_kuabo (.ofChart .«o») (.ofChart .«ʔ»)

theorem string_kuaboCand (o : Outcome) : (kuaboCand o).string .rhs = match o with
    | .faithful => kuabo
    | .elide => [.ofChart .«k», .ofChart .«a», .ofChart .«b», .ofChart .«o»]
    | .coalesce => [.ofChart .«k», .ofChart .«o», .ofChart .«b», .ofChart .«o»]
    | .epenthesize =>
      [.ofChart .«k», .ofChart .«u», .ofChart .«ʔ», .ofChart .«a», .ofChart .«b»,
        .ofChart .«o»] := by
  cases o <;> simp [kuaboCand, cand, kuabo]

/-- With DEP ranked lowest, /ku abo/ surfaces with an inserted glottal stop. -/
theorem optimal_kuabo :
    (Ranking.ofList [Con.noHiatus, .max, .uniformity, .dep]).optimal
      (fun o ↦ marks (kuaboCand o)) Finset.univ = {.epenthesize} :=
  (optimal_eq_singleton_iff _ at_kuabo (by decide) (by decide) _).2 (by decide)

end Casali2011
