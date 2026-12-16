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
violates MAX, epenthesis DEP, coalescence UNIFORMITY, and glide formation \*CG, which bans a
consonant before a glide. To a first approximation the repair a language uses is the one whose
constraint is ranked lowest.

We take an arbitrary form with a hiatus at some position, and the candidates that keep the hiatus,
elide its first vowel, merge its vowels, make its first vowel a glide, or insert a consonant between
them. After a consonant, as in /ku abo/, each candidate violates one constraint of its own, beyond
marks that all of them share. So under every ranking there is one winner, the candidate whose
constraint is ranked lowest, and hiatus survives when that constraint is NOHIATUS. Where no
consonant precedes, as in /u abo/, glide formation violates none of the constraints, and it wins
under every ranking.

## Implementation notes

The violations are counted from the form and from the correspondence of each candidate. The
candidates are five of the six in the survey's tableau. The sixth, diphthong formation, violates
NODIPH and differs from the faithful candidate only in syllabification, which forms do not record.
Elision here is of the first vowel, as in the tableau; which vowel elides is the subject of
[casali-1997].

The glide is the first vowel made [−syllabic], its other features unchanged, so it is fixed by the
form. Coalescence and epenthesis take the segment they introduce as a parameter. \*CG reads a
consonant as a [+consonantal] segment and a glide as a [−syllabic, −consonantal] one.

## TODO

* Diphthong formation, which needs syllabified forms.

## References

* [casali-2011]
* [casali-1997]
-/

@[expose] public section

namespace Casali2011

open Phonology OptimalityTheory OptimalityTheory.Correspondence

/-- The candidates for a form with a hiatus: the faithful one and four repairs. -/
inductive Outcome
  | faithful
  | elide
  | coalesce
  | glide
  | epenthesize
  deriving DecidableEq, Fintype

/-- The constraints of tableau (30) that the candidates violate. -/
inductive Con
  | noHiatus
  | max
  | uniformity
  | noCG
  | dep
  deriving DecidableEq, Fintype

variable {fm : List Segment} {k : ℕ} {v c : Segment}

/-- The candidate of each outcome for the form `fm` with a hiatus at `k`, where `v` is the vowel
that coalescence gives and `c` the consonant that epenthesis inserts. -/
def cand (h : Hiatus.At fm k) (v c : Segment) : Outcome → Coindexation BinaryRole Segment
  | .faithful => .identity fm
  | .elide => .eraseIdx fm ⟨k, (Nat.lt_succ_self k).trans h.lt_length⟩
  | .coalesce => .coalesce fm k v
  | .glide => .parallel fm (fm.modify k (·.setFeature .syllabic false))
  | .epenthesize => .insertIdx fm ⟨k + 1, h.lt_length.trans (Nat.lt_succ_self _)⟩ c

/-- The constraint \*CG, against a consonantal segment before a glide, a [−syllabic, −consonantal]
segment. -/
def noCG : Constraint (List Segment) :=
  Constraint.ofForbiddenPairs fun x y ↦
    x.IsConsonantal ∧ y .syllabic = false ∧ y .consonantal = false

/-- The violations of a candidate: NOHIATUS and \*CG read its output, and the other constraints
its correspondence. -/
def marks (x : Coindexation BinaryRole Segment) : Con → ℕ
  | .noHiatus => Hiatus.count (x.string .rhs)
  | .max => (x.rel .lhs .rhs).maxViol
  | .uniformity => (x.rel .lhs .rhs).uniformityViol
  | .noCG => noCG (x.string .rhs)
  | .dep => (x.rel .lhs .rhs).depViol

/-- The constraint that each outcome violates, glide formation after a consonant. -/
def cost : Outcome ≃ Con where
  toFun
    | .faithful => .noHiatus
    | .elide => .max
    | .coalesce => .uniformity
    | .glide => .noCG
    | .epenthesize => .dep
  invFun
    | .noHiatus => .faithful
    | .max => .elide
    | .uniformity => .coalesce
    | .noCG => .glide
    | .dep => .epenthesize
  left_inv o := by cases o <;> rfl
  right_inv i := by cases i <;> rfl

/-- The marks that every candidate but glide formation incurs: those of the other hiatuses of the
form, and its sequences of a consonant and a glide. -/
def common (fm : List Segment) : Con → ℕ :=
  Pi.single .noHiatus (Hiatus.count fm - 1) + Pi.single .noCG (noCG fm)

/-- The hiatus at `k` follows a consonantal segment. -/
abbrev AfterC (fm : List Segment) (k : ℕ) : Prop :=
  ∃ x ∈ (fm.take k).getLast?, x.IsConsonantal

theorem noCG_cand (h : Hiatus.At fm k) (hv : v.IsVowel) (o : Outcome) :
    noCG ((cand h v c o).string .rhs) =
      noCG fm + if o = .glide ∧ AfterC fm k then 1 else 0 := by
  obtain ⟨l, a, b, r, rfl, rfl, ha, hb⟩ := Hiatus.at_iff_exists_append.1 h
  have nG {x : Segment} (hx : x.IsVowel) : x .syllabic = true := hx.1
  have nC {x : Segment} (hx : x.IsVowel) : ¬ x.IsConsonantal := by
    simp [Segment.IsConsonantal, hx.2]
  have hd {x y : Segment} (hx : x.IsVowel) (hy : y.IsVowel) (w : List Segment) :
      noCG (x :: w) = noCG (y :: w) :=
    Constraint.ofForbiddenPairs_congr_head _ (by simp [nC hx, nC hy]) w
  have key {x : Segment} (hx : x.IsVowel) (w : List Segment) :
      noCG (l ++ x :: w) = noCG l + noCG (x :: w) := by
    rw [noCG, Constraint.ofForbiddenPairs_split, Constraint.ofForbiddenPairs_concat]
    simp [nG hx]
  have hab : noCG (a :: b :: r) = noCG (b :: r) := by simp [noCG, nC ha]
  cases o
  · simp [cand]
  · simp [cand, List.eraseIdx_append_of_length_le, key ha, key hb, hab]
  · simp [cand, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right l.length 2), key ha,
      key hv, hab, hd hv hb]
  · rw [key ha, hab]
    simp [cand, List.modify_eq_take_cons_drop, noCG, Constraint.ofForbiddenPairs_append_cons_cons,
      Constraint.ofForbiddenPairs_concat, nG hb, Segment.setFeature, ha.2, AfterC]
    omega
  · rw [key ha, hab]
    simp [cand, List.insertIdx_append_of_length_le, List.insertIdx_succ_cons, key ha]
    simp [noCG, nC ha, nG hb]

theorem marks_cand (h : Hiatus.At fm k) (hv : v.IsVowel) (hc : ¬ c.IsVowel) {o : Outcome}
    (ho : o = .glide → AfterC fm k) :
    marks (cand h v c o) = Pi.single (cost o) 1 + common fm := by
  have hk := h.lt_length
  have h₁ := h.count_eraseIdx
  have h₂ := h.count_take_append_cons_drop hv
  have h₃ := h.count_insertIdx hc
  have h₄ := h.count_modify
  have h₅ := noCG_cand (c := c) h hv o
  funext i
  cases i
  case noCG => cases o <;> simp_all [marks, common, cost, Nat.add_comm]
  all_goals cases o
  case noHiatus.glide =>
    obtain ⟨x, hx, hxc⟩ := ho rfl
    have : ¬ ∃ x ∈ (fm.take k).getLast?, x.IsVowel := by
      rintro ⟨y, hy, hyv⟩
      obtain rfl := Option.mem_unique hx hy
      simp [Segment.IsConsonantal, hyv.2] at hxc
    rw [ite_eq_right this] at h₄
    simp [marks, cand, common, cost]
    omega
  all_goals
    simp [marks, cand, cost, common, Coindexation.maxViol_eraseIdx, Coindexation.depViol_eraseIdx,
      Coindexation.uniformityViol_eraseIdx, Coindexation.maxViol_insertIdx,
      Coindexation.depViol_insertIdx, Coindexation.uniformityViol_insertIdx,
      Coindexation.maxViol_coalesce, Coindexation.depViol_coalesce (Nat.lt_of_succ_lt hk),
      Coindexation.uniformityViol_coalesce hk, Coindexation.maxViol_parallel,
      Coindexation.depViol_parallel, -List.append_assoc]
  all_goals omega

theorem marks_glide_le (h : Hiatus.At fm k) (hv : v.IsVowel) (hC : ¬ AfterC fm k) :
    marks (cand h v c .glide) ≤ common fm := by
  have h₄ := h.count_modify
  have h₅ := noCG_cand (c := c) h hv .glide
  rw [ite_eq_right (by simp [hC])] at h₅
  intro i
  cases i
  case noCG => simp [marks, common, h₅]
  all_goals
    simp [marks, cand, common, Coindexation.maxViol_parallel, Coindexation.depViol_parallel]
  omega

variable {n : ℕ}

/-- After a consonant, an outcome is the sole winner iff the constraint it violates is ranked below
the four others. -/
theorem optimal_eq_singleton_iff (σ : Ranking.Enumeration Con n) (h : Hiatus.At fm k)
    (hv : v.IsVowel) (hc : ¬ c.IsVowel) (hC : AfterC fm k) (o : Outcome) :
    σ.optimal (fun o ↦ marks (cand h v c o)) Finset.univ = {o} ↔
      ∀ i ≠ cost o, σ.Dominates i (cost o) := by
  rw [σ.optimal_eq_singleton_iff_of_single cost.injective.injOn
    (fun _ _ ↦ marks_cand h hv hc fun _ ↦ hC) (Finset.mem_univ o)]
  simp [cost.surjective.forall]

/-- After a consonant, the winner under every ranking is the outcome that violates the
lowest-ranked constraint. -/
theorem optimal_eq_singleton (σ : Ranking.Enumeration Con (n + 1)) (h : Hiatus.At fm k)
    (hv : v.IsVowel) (hc : ¬ c.IsVowel) (hC : AfterC fm k) :
    σ.optimal (fun o ↦ marks (cand h v c o)) Finset.univ = {cost.symm (σ (Fin.last n))} := by
  rw [optimal_eq_singleton_iff σ h hv hc hC, Equiv.apply_symm_apply]
  intro i hi
  rw [Ranking.Enumeration.Dominates, Equiv.symm_apply_apply, Fin.lt_last_iff_ne_last]
  exact fun h ↦ hi (σ.symm_apply_eq.1 h)

/-- Where no consonant precedes the hiatus, glide formation wins under every ranking. -/
theorem optimal_eq_glide (σ : Ranking.Enumeration Con n) (h : Hiatus.At fm k)
    (hv : v.IsVowel) (hc : ¬ c.IsVowel) (hC : ¬ AfterC fm k) :
    σ.optimal (fun o ↦ marks (cand h v c o)) Finset.univ = {.glide} := by
  refine Ranking.Enumeration.optimal_eq_singleton_of_forall_lt (Finset.mem_univ _) fun o _ ho ↦ ?_
  simp only [marks_cand h hv hc fun h ↦ absurd h ho]
  exact (marks_glide_le h hv hC).trans_lt (Pi.lt_def.2 ⟨fun i ↦ by simp, cost o, by simp⟩)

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
    | .glide => [.ofChart .«k», (Segment.ofChart .«u»).setFeature .syllabic false, .ofChart .«a»,
        .ofChart .«b», .ofChart .«o»]
    | .epenthesize =>
      [.ofChart .«k», .ofChart .«u», .ofChart .«ʔ», .ofChart .«a», .ofChart .«b»,
        .ofChart .«o»] := by
  cases o <;> simp [kuaboCand, cand, kuabo]

/-- With DEP ranked lowest, /ku abo/ surfaces with an inserted glottal stop. -/
theorem optimal_kuabo :
    (Ranking.ofList [Con.noHiatus, .max, .noCG, .uniformity, .dep]).optimal
      (fun o ↦ marks (kuaboCand o)) Finset.univ = {.epenthesize} :=
  (optimal_eq_singleton_iff _ at_kuabo (by decide) (by decide) (by decide) _).2 (by decide)

theorem at_uabo : Hiatus.At kuabo.tail 0 := by decide

/-- With no consonant before the hiatus, as in /u abo/, the first vowel surfaces as a glide under
every ranking. -/
theorem optimal_uabo {n : ℕ} (σ : Ranking.Enumeration Con n) :
    σ.optimal (fun o ↦ marks (cand at_uabo (.ofChart .«o») (.ofChart .«ʔ») o)) Finset.univ =
      {.glide} :=
  optimal_eq_glide σ at_uabo (by decide) (by decide) (by decide)

end Casali2011
