module

public import Linglib.Core.Data.List.InsertIdx
public import Linglib.Phonology.Hiatus
public import Linglib.Phonology.OptimalityTheory.Candidate.Deletion
public import Linglib.Phonology.OptimalityTheory.Evaluation
public import Linglib.Phonology.Segmental.PHOIBLE
public import Studies.Casali1997
public import Mathlib.Tactic.DeriveFintype

/-!
# Casali (2011): hiatus resolution

Casali's survey of vowel hiatus sets out the form that analyses in Optimality Theory share. A
constraint against hiatus, NOHIATUS, competes with constraints that the repairs violate: elision
violates MAX, epenthesis DEP, coalescence UNIFORMITY, diphthong formation NODIPH, and glide
formation \*CG, which bans a consonant before a glide. To a first approximation the repair a
language uses is the one whose constraint is ranked lowest.

We take an arbitrary syllabified form with a hiatus and the six candidates of the survey's tableau.
Where the first vowel follows a consonant in its syllable, as in /ku abo/, each candidate violates
one constraint of its own, beyond marks that all of them share. So under every ranking there is one
winner, the candidate whose constraint is ranked lowest, and hiatus survives when that constraint is
NOHIATUS. Where no consonant precedes, as in /u abo/, glide formation violates none of the
constraints, and it wins under every ranking.

The survey then asks whether it is hiatus or the lack of an onset that drives the repairs. Both
results hold alike with ONSET in place of NOHIATUS, so the choice of repair does not tell the two
constraints apart. A form that begins with a vowel does: ONSET forces epenthesis at its start when
ranked above DEP, and NOHIATUS never does.

For the choice between the two vowels the survey turns to [casali-1997], where MAX constraints
protect the vowels of prominent positions. Elision of either vowel violates the constraints of the
tableau alike, so in a ranking of all the constraints together the choice is the one that the
earlier analysis makes. After a consonant, a vowel then elides only where every constraint that
another candidate violates dominates every MAX constraint that protects the elided vowel, so that a
vowel in a prominent position can resist elision though general MAX is ranked lowest.

## Implementation notes

The input has no syllables. A candidate is a correspondence, which the faithfulness constraints
read, with a syllabified form of its output, which the markedness constraints read. Each repair
leaves the two vowels, or what remains of them, in the syllable of the first vowel, except that an
inserted consonant begins the syllable of the second. The tableau has elision of the first vowel
alone, and `tableau30` leaves out the candidate that elides the second.

The glide is the first vowel made [−syllabic], its other features unchanged, so it is fixed by the
form. Coalescence and epenthesis take the segment they introduce as a parameter. \*CG reads a
consonant as a [+consonantal] segment and a glide as a [−syllabic, −consonantal] one.

## TODO

* The /VʔV/ sequences that pattern with hiatus in Chickasaw.

## References

* [casali-2011]
* [casali-1997]
-/

@[expose] public section

namespace Casali2011

open Phonology Phonology.Hiatus Prosody OptimalityTheory OptimalityTheory.Correspondence
open Data.Hiatus (ElidedVowel)

/-- The candidates for a form with a hiatus: the faithful one and the repairs, with elision of
either vowel. -/
inductive Outcome
  | faithful
  | diphthong
  | elide (e : ElidedVowel)
  | glide
  | coalesce
  | epenthesize
  deriving DecidableEq, Fintype

/-- The constraints of tableau (30), with `hiatus` the one that drives the repairs. -/
inductive Con
  | hiatus
  | noDiph
  | max
  | noCG
  | uniformity
  | dep
  deriving DecidableEq, Fintype

/-- A candidate: a correspondence from the input to the output and the syllables of the output. -/
structure Candidate where
  /-- The correspondence from the input to the output. -/
  corr : Coindexation BinaryRole Segment
  /-- The syllabified output. -/
  output : List SyllabifiedSegment
  /-- The two have the same output string. -/
  map_segment_output : output.map (·.segment) = corr.string .rhs

/-- The constraint \*CG, against a consonantal segment before a glide, a [−syllabic, −consonantal]
segment. -/
def noCG : Constraint (List SyllabifiedSegment) :=
  Constraint.ofForbiddenPairs fun x y ↦
    x.segment.IsConsonantal ∧ y.segment .syllabic = false ∧ y.segment .consonantal = false

/-- The violations of a candidate, where `d` is the constraint that drives the repairs. -/
def marks (d : Constraint (List SyllabifiedSegment)) (x : Candidate) : Con → ℕ
  | .hiatus => d x.output
  | .noDiph => noDiph x.output
  | .max => (x.corr.rel .lhs .rhs).maxViol
  | .noCG => noCG x.output
  | .uniformity => (x.corr.rel .lhs .rhs).uniformityViol
  | .dep => (x.corr.rel .lhs .rhs).depViol

/-! ### The candidates -/

/-- The vowel `a` made non-syllabic. -/
abbrev glideOf (a : Segment) : Segment := a.setFeature .syllabic false

variable (l r : List SyllabifiedSegment) (a b v c : Segment) (i : Bool)

/-- The input whose vowels `a` and `b` come together between `l` and `r`. -/
abbrev input : List Segment := l.map (·.segment) ++ a :: b :: r.map (·.segment)

/-- The syllabified output of each outcome. The faithful one is `l`, the vowel `a`, the vowel `b`
at the start of a syllable, and `r`; `v` is the vowel that coalescence gives and `c` the consonant
that epenthesis inserts. -/
def output : Outcome → List SyllabifiedSegment
  | .faithful => l ++ ⟨a, i⟩ :: ⟨b, true⟩ :: r
  | .diphthong => l ++ ⟨a, i⟩ :: ⟨b, false⟩ :: r
  | .elide .first => l ++ ⟨b, i⟩ :: r
  | .elide .second => l ++ ⟨a, i⟩ :: r
  | .glide => l ++ ⟨glideOf a, i⟩ :: ⟨b, false⟩ :: r
  | .coalesce => l ++ ⟨v, i⟩ :: r
  | .epenthesize => l ++ ⟨a, i⟩ :: ⟨c, true⟩ :: ⟨b, false⟩ :: r

/-- The position in the input of the vowel that `e` elides. -/
def elided : ElidedVowel → ℕ
  | .first => l.length
  | .second => l.length + 1

theorem elided_lt (e : ElidedVowel) : elided l e < (input l r a b).length := by
  cases e <;> simp [elided]

/-- The correspondence of each outcome. -/
def corr : Outcome → Coindexation BinaryRole Segment
  | .faithful | .diphthong => .identity (input l r a b)
  | .elide e => .eraseIdx (input l r a b) ⟨elided l e, elided_lt l r a b e⟩
  | .glide => .parallel (input l r a b) (input l r (glideOf a) b)
  | .coalesce => .coalesce (input l r a b) l.length v
  | .epenthesize => .insertIdx (input l r a b) ⟨l.length + 1, by simp⟩ c

/-- The candidate of each outcome. -/
def cand (o : Outcome) : Candidate where
  corr := corr l r a b v c o
  output := output l r a b v c i o
  map_segment_output := by
    have hl : l.length = (l.map (·.segment)).length := by simp
    rcases o with _ | _ | (_ | _) | _ | _ | _ <;> simp only [corr, output, input, elided,
      Coindexation.string_identity, Coindexation.eraseIdx_string_rhs,
      Coindexation.string_parallel_rhs,
      Coindexation.coalesce_string_rhs, Coindexation.insertIdx_string_rhs, hl]
    case coalesce => simp [List.drop_append]
    all_goals simp [List.eraseIdx_append_of_length_le, List.insertIdx_append_of_length_le,
      List.insertIdx_succ_cons]

/-- The constraint that each outcome violates, glide formation after a consonant. -/
def cost : Outcome → Con
  | .faithful => .hiatus
  | .diphthong => .noDiph
  | .elide _ => .max
  | .glide => .noCG
  | .coalesce => .uniformity
  | .epenthesize => .dep

/-- The candidates of tableau (30), where elision is of the first vowel. -/
def tableau30 : Finset Outcome := {.elide .second}ᶜ

/-- The candidate of tableau (30) that violates each constraint. -/
def repair : Con → Outcome
  | .hiatus => .faithful
  | .noDiph => .diphthong
  | .max => .elide .first
  | .noCG => .glide
  | .uniformity => .coalesce
  | .dep => .epenthesize

@[simp] theorem cost_repair (j : Con) : cost (repair j) = j := by cases j <;> rfl

theorem repair_mem (j : Con) : repair j ∈ tableau30 := by cases j <;> decide

theorem repair_cost : ∀ o ∈ tableau30, repair (cost o) = o := by decide

/-! ### The violations -/

/-- The marks that every candidate but glide formation incurs, those of the rest of the form. -/
def common (d : Constraint (List SyllabifiedSegment)) : Con → ℕ
  | .hiatus => d (l ++ ⟨a, i⟩ :: ⟨b, false⟩ :: r)
  | .noDiph => noDiph (l ++ ⟨a, i⟩ :: ⟨b, true⟩ :: r)
  | .noCG => noCG (l ++ ⟨a, i⟩ :: ⟨b, true⟩ :: r)
  | _ => 0

variable {l r a b v c i} {d : Constraint (List SyllabifiedSegment)}

section pairs

variable {R : SyllabifiedSegment → SyllabifiedSegment → Prop} [DecidableRel R]

private theorem pairs_split (x y : SyllabifiedSegment) (w : List SyllabifiedSegment)
    (h : ∀ z, R z x ↔ R z y) :
    Constraint.ofForbiddenPairs R (l ++ x :: w) =
      Constraint.ofForbiddenPairs R (l ++ [y]) + Constraint.ofForbiddenPairs R (x :: w) := by
  rw [Constraint.ofForbiddenPairs_split, Constraint.ofForbiddenPairs_congr_last _ h]

/-- The violations of a ban on pairs in each output, when the ban treats vowels alike. -/
private theorem pairs_output
    (h₁ : ∀ z i, R z ⟨a, i⟩ ↔ R z ⟨b, i⟩) (h₂ : ∀ z i, R z ⟨v, i⟩ ↔ R z ⟨b, i⟩)
    (h₃ : ∀ z i j, R ⟨v, i⟩ z ↔ R ⟨b, j⟩ z) (h₄ : ∀ z i j, R ⟨b, i⟩ z ↔ R ⟨b, j⟩ z)
    (h₅ : ∀ z i j, R ⟨a, i⟩ z ↔ R ⟨b, j⟩ z) (o : Outcome) :
    Constraint.ofForbiddenPairs R (output l r a b v c i o) =
      Constraint.ofForbiddenPairs R
        (l ++ [⟨if o = .glide then glideOf a else a, i⟩]) +
      Constraint.ofForbiddenPairs R (⟨b, true⟩ :: r) +
      match o with
      | .faithful => if R ⟨a, i⟩ ⟨b, true⟩ then 1 else 0
      | .diphthong => if R ⟨a, i⟩ ⟨b, false⟩ then 1 else 0
      | .glide => if R ⟨glideOf a, i⟩ ⟨b, false⟩ then 1 else 0
      | .epenthesize =>
        (if R ⟨a, i⟩ ⟨c, true⟩ then 1 else 0) + if R ⟨c, true⟩ ⟨b, false⟩ then 1 else 0
      | _ => 0 := by
  have hb (i : Bool) : Constraint.ofForbiddenPairs R (⟨b, i⟩ :: r) =
      Constraint.ofForbiddenPairs R (⟨b, true⟩ :: r) :=
    Constraint.ofForbiddenPairs_congr_head _ (h₄ · i true) r
  have hv : Constraint.ofForbiddenPairs R (⟨v, i⟩ :: r) =
      Constraint.ofForbiddenPairs R (⟨b, true⟩ :: r) :=
    Constraint.ofForbiddenPairs_congr_head _ (h₃ · i true) r
  have ha : Constraint.ofForbiddenPairs R (⟨a, i⟩ :: r) =
      Constraint.ofForbiddenPairs R (⟨b, true⟩ :: r) :=
    Constraint.ofForbiddenPairs_congr_head _ (h₅ · i true) r
  rcases o with _ | _ | (_ | _) | _ | _ | _
  case elide.first => simp [output, pairs_split ⟨b, i⟩ ⟨a, i⟩ r fun z ↦ (h₁ z i).symm, hb i]
  case elide.second =>
    rw [output, Constraint.ofForbiddenPairs_split, ha]
    simp
  case coalesce =>
    simp [output, pairs_split ⟨v, i⟩ ⟨a, i⟩ r fun z ↦ (h₂ z i).trans (h₁ z i).symm, hv]
  all_goals
    simp only [output]
    rw [Constraint.ofForbiddenPairs_split]
    simp only [Constraint.ofForbiddenPairs_cons_cons, hb false, reduceCtorEq, ite_true, ite_false]
    omega

end pairs

private theorem not_isConsonantal {x : Segment} (hx : x.IsVowel) : ¬ x.IsConsonantal := by
  simp [Segment.IsConsonantal, hx.2]

private theorem not_isVowel_glideOf : ¬ (glideOf a).IsVowel := fun h ↦ by
  simp [Segment.IsVowel, Segment.IsSyllabic, Segment.setFeature] at h

/-- A consonant precedes the first vowel. -/
abbrev AfterC (l : List SyllabifiedSegment) : Prop := ∃ x ∈ l.getLast?, x.segment.IsConsonantal

private theorem not_vowel_of_afterC (hC : AfterC l) : ¬ ∃ x ∈ l.getLast?, x.segment.IsVowel := by
  obtain ⟨x, hx, hxc⟩ := hC
  rintro ⟨y, hy, hyv⟩
  obtain rfl := Option.mem_unique hx hy
  exact not_isConsonantal hyv hxc

section marks

variable (ha : a.IsVowel) (hb : b.IsVowel) (hv : v.IsVowel) (hc : ¬ c.IsSyllabic)
include ha hb hv hc

theorem noHiatus_output (o : Outcome) (ho : o = .glide → i = false) :
    noHiatus (output l r a b v c i o) =
      noHiatus (output l r a b v c i .diphthong) + if o = .faithful then 1 else 0 := by
  have hg := not_isVowel_glideOf (a := a)
  have hc' : ¬ c.IsVowel := fun h ↦ hc h.1
  unfold noHiatus
  rw [pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp)
    (by simp [ha, hb]),
    pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp)
    (by simp [ha, hb])]
  cases o <;> simp [ha, hb, hg, hc', Constraint.ofForbiddenPairs_concat]
  simp [ho rfl]

theorem noDiph_output (o : Outcome) (ho : o = .glide → AfterC l) :
    noDiph (output l r a b v c i o) =
      noDiph (output l r a b v c i .faithful) + if o = .diphthong then 1 else 0 := by
  have hg := not_isVowel_glideOf (a := a)
  have hc' : ¬ c.IsVowel := fun h ↦ hc h.1
  unfold noDiph
  rw [pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp)
    (by simp [ha, hb]),
    pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp)
    (by simp [ha, hb])]
  cases o <;> simp [ha, hb, hg, hc', Constraint.ofForbiddenPairs_concat]
  have := not_vowel_of_afterC (ho rfl)
  simp_all

omit hc in
theorem noCG_output (o : Outcome) :
    noCG (output l r a b v c i o) =
      noCG (output l r a b v c i .faithful) + if o = .glide ∧ AfterC l then 1 else 0 := by
  have h₁ := not_isConsonantal ha
  have h₂ := not_isConsonantal hb
  have h₃ := not_isConsonantal hv
  have sa : a .syllabic = true := ha.1
  have sb : b .syllabic = true := hb.1
  have sv : v .syllabic = true := hv.1
  unfold noCG
  rw [pairs_output (by simp [sa, sb]) (by simp [sv, sb]) (by simp [h₃, h₂]) (by simp)
      (by simp [h₁, h₂]),
    pairs_output (by simp [sa, sb]) (by simp [sv, sb]) (by simp [h₃, h₂]) (by simp)
      (by simp [h₁, h₂])]
  cases o <;> simp [h₁, sa, sb, Constraint.ofForbiddenPairs_concat, Segment.setFeature, ha.2,
    AfterC]
  omega

theorem onset_output (o : Outcome) (ho : o = .glide → i = false) :
    onset (output l r a b v c i o) =
      onset (output l r a b v c i .diphthong) + if o = .faithful then 1 else 0 := by
  rcases o with _ | _ | (_ | _) | _ | _ | _ <;> simp [output, ha.1, hb.1, hv.1, hc]
  · omega
  · simp [ho rfl]

/-- The marks of a candidate are one on its own constraint and those that all share. -/
theorem marks_cand (hd : d = noHiatus ∨ d = onset) {o : Outcome}
    (ho : o = .glide → AfterC l ∧ i = false) :
    marks d (cand l r a b v c i o) = Pi.single (cost o) 1 + common l r a b i d := by
  have h₁ : d (output l r a b v c i o) =
      d (output l r a b v c i .diphthong) + if o = .faithful then 1 else 0 := by
    rcases hd with rfl | rfl
    exacts [noHiatus_output ha hb hv hc o fun h ↦ (ho h).2,
      onset_output ha hb hv hc o fun h ↦ (ho h).2]
  have h₂ := noDiph_output (r := r) (i := i) ha hb hv hc o fun h ↦ (ho h).1
  have h₃ := noCG_output (c := c) (l := l) (r := r) (i := i) ha hb hv o
  funext j
  cases j
  case hiatus => simp only [marks, cand, h₁]; cases o <;> simp [common, cost, output, add_comm]
  case noDiph => simp only [marks, cand, h₂]; cases o <;> simp [common, cost, output, add_comm]
  case noCG =>
    simp only [marks, cand, h₃]
    cases o
    case glide => simp [common, cost, output, add_comm, (ho rfl).1]
    all_goals simp [common, cost, output]
  all_goals
    cases o <;> simp [marks, cand, corr, cost, common, Coindexation.maxViol_eraseIdx,
      Coindexation.depViol_eraseIdx, Coindexation.uniformityViol_eraseIdx,
      Coindexation.maxViol_insertIdx, Coindexation.depViol_insertIdx,
      Coindexation.uniformityViol_insertIdx, Coindexation.maxViol_coalesce,
      Coindexation.depViol_coalesce, Coindexation.uniformityViol_coalesce,
      Coindexation.maxViol_parallel, Coindexation.depViol_parallel]

omit hc in
theorem marks_glide_le (hd : d = noHiatus ∨ d = onset) (hC : ¬ AfterC l) :
    marks d (cand l r a b v c i .glide) ≤ common l r a b i d := by
  have hg := not_isVowel_glideOf (a := a)
  have h₃ := noCG_output (c := c) (l := l) (r := r) (i := i) ha hb hv .glide
  intro j
  cases j
  case hiatus =>
    rcases hd with rfl | rfl
    · simp [marks, cand, common, output, noHiatus, Constraint.ofForbiddenPairs_append_cons_cons,
        Constraint.ofForbiddenPairs_concat, hg]
    · simp [marks, cand, common, output, Segment.IsSyllabic, Segment.setFeature]
  case noDiph =>
    simp [marks, cand, common, output, noDiph, Constraint.ofForbiddenPairs_append_cons_cons,
      Constraint.ofForbiddenPairs_concat, hg]
    cases r <;> simp
  case noCG =>
    simp only [marks, cand, h₃]
    simp [common, output, hC]
  all_goals
    simp [marks, cand, corr, common, Coindexation.maxViol_parallel, Coindexation.depViol_parallel]

/-! ### The winners -/

variable {n : ℕ}

/-- After a consonant of its syllable, a candidate of tableau (30) is the sole winner iff the
constraint it violates is ranked below the five others. -/
theorem optimal_eq_singleton_iff (σ : Ranking.Enumeration Con n) (hd : d = noHiatus ∨ d = onset)
    (hC : AfterC l) {o : Outcome} (ho : o ∈ tableau30) :
    σ.optimal (fun o ↦ marks d (cand l r a b v c false o)) tableau30 = {o} ↔
      ∀ j ≠ cost o, σ.Dominates j (cost o) := by
  rw [σ.optimal_eq_singleton_iff_of_single
    (fun o ho o' ho' h ↦ by rw [← repair_cost o ho, h, repair_cost o' ho'])
    (fun _ _ ↦ marks_cand ha hb hv hc hd fun _ ↦ ⟨hC, rfl⟩) ho]
  refine ⟨fun h j hj ↦ ?_, fun h o' ho' hne ↦ h _ fun hc ↦ hne ?_⟩
  · simpa using h (repair j) (repair_mem j) fun h ↦ hj (by rw [← h, cost_repair])
  · rw [← repair_cost o' ho', hc, repair_cost o ho]

/-- After a consonant of its syllable, the winner of tableau (30) under every ranking is the
candidate that violates the lowest-ranked constraint, whether NOHIATUS or ONSET drives the
repairs. -/
theorem optimal_eq_singleton (σ : Ranking.Enumeration Con (n + 1))
    (hd : d = noHiatus ∨ d = onset) (hC : AfterC l) :
    σ.optimal (fun o ↦ marks d (cand l r a b v c false o)) tableau30 =
      {repair (σ (Fin.last n))} := by
  rw [optimal_eq_singleton_iff ha hb hv hc σ hd hC (repair_mem _), cost_repair]
  intro j hj
  rw [Ranking.Enumeration.Dominates, Equiv.symm_apply_apply, Fin.lt_last_iff_ne_last]
  exact fun h ↦ hj (σ.symm_apply_eq.1 h)

/-- Where no consonant precedes the hiatus, glide formation wins under every ranking, whether
NOHIATUS or ONSET drives the repairs. -/
theorem optimal_eq_glide (σ : Ranking.Enumeration Con n) (hd : d = noHiatus ∨ d = onset)
    (hC : ¬ AfterC l) :
    σ.optimal (fun o ↦ marks d (cand l r a b v c i o)) Finset.univ = {.glide} := by
  refine Ranking.Enumeration.optimal_eq_singleton_of_forall_lt (Finset.mem_univ _) fun o _ ho ↦ ?_
  simp only [marks_cand ha hb hv hc hd fun h ↦ absurd h ho]
  exact (marks_glide_le ha hb hv hd hC).trans_lt (Pi.lt_def.2 ⟨fun j ↦ by simp, cost o, by simp⟩)

/-! ### Which vowel elides -/

section positional

variable {ι : Type*} (P : ι → ℕ → Prop) [∀ p, DecidablePred (P p)]

/-- The marks of a candidate when MAX restricted to each class of positions `P p` joins the
constraints of tableau (30). -/
def joint (d : Constraint (List SyllabifiedSegment)) (x : Candidate) : Con ⊕ ι → ℕ
  | .inl j => marks d x j
  | .inr p => (x.corr.rel .lhs .rhs).maxViolOn fun k : Fin _ ↦ P p k

/-- `protects P k` holds of the MAX constraints that protect the position `k`, general MAX
among them. -/
def protects (k : ℕ) : Con ⊕ ι → Prop
  | .inl j => j = .max
  | .inr p => P p k

instance (k : ℕ) : DecidablePred (protects P k) := fun j ↦ by
  cases j <;> unfold protects <;> infer_instance

variable {P}

theorem joint_elide (hd : d = noHiatus ∨ d = onset) (e : ElidedVowel) :
    joint P d (cand l r a b v c i (.elide e)) =
      (fun j ↦ if protects P (elided l e) j then 1 else 0) +
        Sum.elim (common l r a b i d) 0 := by
  funext j
  rcases j with j | p
  · simp [joint, marks_cand ha hb hv hc hd (o := .elide e) (by simp), protects, cost,
      Pi.single_apply]
  · simpa [joint, protects, cand, corr] using
      Coindexation.maxViolOn_eraseIdx (s := input l r a b) (i := ⟨_, elided_lt l r a b e⟩) (P p)

theorem joint_of_cost_ne_max [DecidableEq ι] (hd : d = noHiatus ∨ d = onset) (hC : AfterC l)
    {o : Outcome} (ho : cost o ≠ .max) :
    joint P d (cand l r a b v c false o) =
      Pi.single (.inl (cost o)) 1 + Sum.elim (common l r a b false d) 0 := by
  have hm := marks_cand (r := r) ha hb hv hc hd (o := o) fun _ ↦ ⟨hC, rfl⟩
  funext j
  rcases j with j | p
  · simp [joint, hm, Pi.single_apply]
  · have h : (((cand l r a b v c false o).corr).rel .lhs .rhs).maxViol = 0 := by
      simpa [marks, common, ho.symm] using congrFun hm .max
    simpa [joint, h] using maxViolOn_le_maxViol (fun k : Fin _ ↦ P p k)
      ((cand l r a b v c false o).corr.rel .lhs .rhs)

/-- An elision beats a candidate that deletes nothing iff the constraint that the candidate
violates dominates every MAX constraint that protects the elided vowel. -/
theorem profile_elide_lt_iff [DecidableEq ι] (σ : Ranking.Enumeration (Con ⊕ ι) n)
    (hd : d = noHiatus ∨ d = onset) (hC : AfterC l) (e : ElidedVowel) {o : Outcome}
    (ho : cost o ≠ .max) :
    σ.profile (fun o ↦ joint P d (cand l r a b v c false o)) (.elide e) <
        σ.profile (fun o ↦ joint P d (cand l r a b v c false o)) o ↔
      ∀ j, protects P (elided l e) j → σ.Dominates (.inl (cost o)) j := by
  have hp : ¬ protects P (elided l e) (.inl (cost o)) := ho
  rw [Ranking.Enumeration.profile_lt_iff_forall_dominates (i := .inl (cost o))]
  · refine forall_congr' fun j ↦ imp_congr_left ?_
    simp only [joint_elide ha hb hv hc hd, joint_of_cost_ne_max ha hb hv hc hd hC ho,
      Pi.add_apply, Nat.add_lt_add_iff_right, Pi.single_apply]
    split_ifs <;> simp_all
  · intro j
    simp only [joint_elide ha hb hv hc hd, joint_of_cost_ne_max ha hb hv hc hd hC ho,
      Pi.add_apply, Nat.add_lt_add_iff_right, Pi.single_apply]
    split_ifs <;> simp_all

/-- After a consonant of its syllable, elision of the vowel `e` is the sole winner iff it wins
between the two elisions and every constraint that another candidate violates dominates every MAX
constraint that protects the elided vowel. -/
theorem optimal_eq_elide_iff [DecidableEq ι] (σ : Ranking.Enumeration (Con ⊕ ι) n)
    (hd : d = noHiatus ∨ d = onset) (hC : AfterC l) (e : ElidedVowel) :
    σ.optimal (fun o ↦ joint P d (cand l r a b v c false o)) Finset.univ = {.elide e} ↔
      σ.optimal (fun e ↦ joint P d (cand l r a b v c false (.elide e))) {.first, .second} = {e} ∧
        ∀ c' ≠ .max, ∀ j, protects P (elided l e) j → σ.Dominates (.inl c') j := by
  simp only [Ranking.Enumeration.optimal_eq_singleton_iff_profile_lt, Finset.mem_univ, true_and,
    true_implies]
  constructor
  · refine fun h ↦ ⟨⟨by cases e <;> simp, fun e' _ hne ↦ h (.elide e') (by simpa using hne)⟩,
      fun c' hc' ↦ ?_⟩
    have := (profile_elide_lt_iff (P := P) (r := r) ha hb hv hc σ hd hC e (o := repair c')
      (by simpa using hc')).1 (h _ fun h ↦ hc' (by rw [← cost_repair c', h]; rfl))
    simpa using this
  · rintro ⟨⟨-, h⟩, h'⟩ o ho
    by_cases hm : cost o = .max
    · obtain ⟨e', rfl⟩ : ∃ e', o = .elide e' := by cases o <;> simp_all [cost]
      exact h e' (by cases e' <;> simp) (by simpa using ho)
    · exact (profile_elide_lt_iff ha hb hv hc σ hd hC e hm).2 (h' _ hm)

/-- A vowel does not elide where a MAX constraint that protects it dominates the constraint of
another repair, however low general MAX is ranked. -/
theorem elide_notMem_optimal [DecidableEq ι] (σ : Ranking.Enumeration (Con ⊕ ι) n)
    (hd : d = noHiatus ∨ d = onset) (hC : AfterC l) (e : ElidedVowel) {p : ι}
    (hp : P p (elided l e)) {c' : Con} (hc' : c' ≠ .max) (h : σ.Dominates (.inr p) (.inl c')) :
    .elide e ∉ σ.optimal (fun o ↦ joint P d (cand l r a b v c false o)) Finset.univ := by
  refine Ranking.Enumeration.notMem_optimal_of_forall_dominates (d := repair c') (i := .inr p)
    (Finset.mem_univ _) ?_ fun j hj ↦ ?_ <;>
    simp only [joint_elide ha hb hv hc hd, joint_of_cost_ne_max ha hb hv hc hd hC
      (o := repair c') (by simpa using hc'), Pi.add_apply, Nat.add_lt_add_iff_right] at *
  · simp [protects, hp]
  · obtain rfl : j = .inl c' := by
      by_contra hne
      simp [hne] at hj
    exact h

end positional

/-- Between the two elisions, the constraints of tableau (30) decide nothing: where two morphs of
`ms` meet at the hiatus, the winner is that of [casali-1997] under the ranking's order of general
MAX and the positional MAX constraints. -/
theorem exists_optimal_elide_eq (ms : Morphology.Segmentation Segment) (k : ℕ)
    (h₁ : ms.last k = l.length) (h₂ : ms.start (k + 1) = l.length + 1)
    (σ : Ranking.Enumeration (Con ⊕ Casali1997.Prominence) n) (hd : d = noHiatus ∨ d = onset) :
    ∃ τ : Ranking (Option Casali1997.Prominence),
      (∀ p q, τ.Dominates p q ↔
        σ.Dominates (p.elim (.inl .max) .inr) (q.elim (.inl .max) .inr)) ∧
      σ.optimal (fun e ↦ joint (fun p ↦ Casali1997.protects ms (some p)) d
        (cand l r a b v c i (.elide e))) {.first, .second} = Casali1997.optimal ms k τ := by
  have hpos (e) : Casali1997.position ms k e = elided l e := by cases e <;> assumption
  obtain ⟨τ, hτ, h⟩ := Ranking.Enumeration.exists_optimal_comp σ
    (fun p : Option Casali1997.Prominence ↦ p.elim (.inl Con.max) .inr)
    (by rintro (_ | p) (_ | q) <;> simp)
  refine ⟨τ, hτ, ?_⟩
  simp only [joint_elide ha hb hv hc hd]
  rw [← h]
  · refine Ranking.Enumeration.optimal_congr_add
      (g := fun p ↦ Sum.elim (common l r a b i d) 0 (p.elim (.inl Con.max) .inr)) fun e _ ↦ ?_
    funext p
    simp only [Casali1997.marks, hpos]
    rcases p with _ | p <;> simp [protects, Casali1997.protects]
  · intro e _ e' _ j hj
    rcases j with j | p
    · have : j ≠ .max := fun h ↦ hj none (by simp [h])
      simp [protects, this]
    · exact absurd rfl (hj (some p))

end marks

/-! ### The tableau for /ku abo/ -/

/-- The candidates of tableau (30) for /ku abo/, with [o] from coalescence and an inserted glottal
stop. -/
def kuabo : Outcome → Candidate :=
  cand [⟨.ofChart .«k», true⟩] [⟨.ofChart .«b», true⟩, ⟨.ofChart .«o», false⟩]
    (.ofChart .«u») (.ofChart .«a») (.ofChart .«o») (.ofChart .«ʔ») false

/-- With DEP ranked lowest, /ku abo/ surfaces with an inserted glottal stop. -/
theorem optimal_kuabo :
    (Ranking.ofList [Con.hiatus, .max, .noDiph, .noCG, .uniformity, .dep]).optimal
      (fun o ↦ marks noHiatus (kuabo o)) tableau30 = {.epenthesize} :=
  (optimal_eq_singleton_iff (by decide) (by decide) (by decide) (by decide) _ (.inl rfl)
    (by decide) (by decide)).2 (by decide)

/-- With no consonant before the hiatus, as in /u abo/, the first vowel surfaces as a glide under
every ranking. -/
theorem optimal_uabo {n : ℕ} (σ : Ranking.Enumeration Con n) :
    σ.optimal (fun o ↦ marks noHiatus (cand [] [⟨.ofChart .«b», true⟩, ⟨.ofChart .«o», false⟩]
      (.ofChart .«u») (.ofChart .«a») (.ofChart .«o») (.ofChart .«ʔ») true o)) Finset.univ =
      {.glide} :=
  optimal_eq_glide (by decide) (by decide) (by decide) (by decide) σ (.inl rfl) (by decide)

/-- A prefix /ku/ before a root /abo/, of the shape of tableau (32). -/
def kuAbo : Morphology.Segmentation Segment :=
  [(.bound .before .affix, [.ofChart .«k», .ofChart .«u»]),
    (.root, [.ofChart .«a», .ofChart .«b», .ofChart .«o»])]

/-- At a juncture of a prefix and a root, as in tableau (32), no ranking prefers elision of the
second vowel to elision of the first. -/
theorem optimal_elide_kuAbo {n : ℕ} (σ : Ranking.Enumeration (Con ⊕ Casali1997.Prominence) n) :
    σ.optimal (fun e ↦ joint (fun p ↦ Casali1997.protects kuAbo (some p)) noHiatus
      (kuabo (.elide e))) {.first, .second} = {.first} := by
  obtain ⟨τ, -, h⟩ := exists_optimal_elide_eq (l := [⟨.ofChart .«k», true⟩])
    (r := [⟨.ofChart .«b», true⟩, ⟨.ofChart .«o», false⟩]) (a := .ofChart .«u»)
    (b := .ofChart .«a») (v := .ofChart .«o») (c := .ofChart .«ʔ») (i := false)
    (by decide) (by decide) (by decide) (by decide) kuAbo 0 (by decide) (by decide) σ (.inl rfl)
  refine h.trans (Casali1997.optimal_eq_singleton_of_ssubset (e' := .second) (by decide) ?_ τ)
  refine ssubset_iff_subset_not_subset.2
    ⟨(Casali1997.violations_first_subset_second_iff rfl rfl (by simp) (by simp)).2 ?_,
      mt (Casali1997.violations_second_subset_first_iff rfl rfl (by simp) (by simp)).1 ?_⟩ <;> simp

/-! ### NOHIATUS and ONSET -/

/-- The candidates for a form that begins with the vowel `a`: the faithful one, and for `true` the
one that inserts the consonant `c` before it. -/
def initialCand (r : List SyllabifiedSegment) (a c : Segment) : Bool → Candidate
  | false => ⟨.identity (a :: r.map (·.segment)), ⟨a, true⟩ :: r, by simp⟩
  | true => ⟨.insertIdx (a :: r.map (·.segment)) 0 c, ⟨c, true⟩ :: ⟨a, false⟩ :: r, by simp⟩

section initial

variable {n : ℕ} (σ : Ranking.Enumeration Con n) (ha : a.IsVowel) (hc : ¬ c.IsSyllabic)
include ha hc

private theorem marks_initialCand (e : Bool) : marks d (initialCand r a c e) =
    fun
      | .hiatus => d (initialCand r a c e).output
      | .noDiph => noDiph (⟨a, true⟩ :: r)
      | .noCG => noCG (⟨a, true⟩ :: r)
      | .dep => if e then 1 else 0
      | _ => 0 := by
  have hc' : ¬ c.IsVowel := fun h ↦ hc h.1
  have sa : a .syllabic = true := ha.1
  funext j
  cases e <;> cases j <;> cases r <;>
    simp [marks, initialCand, noDiph, noCG, hc', sa, Coindexation.maxViol_insertIdx,
      Coindexation.depViol_insertIdx, Coindexation.uniformityViol_insertIdx]

/-- With ONSET, a consonant is inserted before a word-initial vowel iff ONSET dominates DEP. -/
theorem optimal_initial_onset_iff :
    σ.optimal (fun e ↦ marks onset (initialCand r a c e)) Finset.univ = {true} ↔
      σ.Dominates .hiatus .dep := by
  rw [Ranking.Enumeration.optimal_eq_singleton_iff_pair (d := false) (by decide) (by decide)]
  refine Ranking.Enumeration.profile_lt_iff_dominates (fun j ↦ ?_) fun j ↦ ?_ <;>
    simp only [marks_initialCand ha hc] <;> cases j <;> simp [initialCand, ha.1, hc]

/-- With NOHIATUS, a word-initial vowel surfaces unchanged under every ranking. -/
theorem optimal_initial_noHiatus :
    σ.optimal (fun e ↦ marks noHiatus (initialCand r a c e)) Finset.univ = {false} := by
  have hc' : ¬ c.IsVowel := fun h ↦ hc h.1
  refine Ranking.Enumeration.optimal_eq_singleton_of_forall_lt (Finset.mem_univ _) fun e _ he ↦ ?_
  obtain rfl : e = true := by simpa using he
  simp only [marks_initialCand ha hc]
  refine Pi.lt_def.2 ⟨fun j ↦ ?_, .dep, by simp⟩
  cases j <;> cases r <;> simp [initialCand, noHiatus, hc']

end initial

end Casali2011
