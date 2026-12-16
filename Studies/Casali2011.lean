module

public import Linglib.Core.Data.List.InsertIdx
public import Linglib.Phonology.Hiatus
public import Linglib.Phonology.OptimalityTheory.Candidate.Deletion
public import Linglib.Phonology.OptimalityTheory.Evaluation
public import Linglib.Phonology.Segmental.PHOIBLE
public import Mathlib.Tactic.DeriveFintype

/-!
# Casali (2011): hiatus resolution

Casali's survey of vowel hiatus sets out the form that analyses in Optimality Theory share. A
constraint against hiatus, NOHIATUS, competes with constraints that the repairs violate: elision
violates MAX, epenthesis DEP, coalescence UNIFORMITY, diphthong formation NODIPH, and glide
formation \*CG, which bans a consonant before a glide. To a first approximation the repair a
language uses is the one whose constraint is ranked lowest.

We take an arbitrary syllabified form with a hiatus and its six candidates. Where the first vowel
follows a consonant in its syllable, as in /ku abo/, each candidate violates one constraint of its
own, beyond marks that all of them share. So under every ranking there is one winner, the candidate
whose constraint is ranked lowest, and hiatus survives when that constraint is NOHIATUS. Where no
consonant precedes, as in /u abo/, glide formation violates none of the constraints, and it wins
under every ranking.

The survey then asks whether it is hiatus or the lack of an onset that drives the repairs. Both
results hold alike with ONSET in place of NOHIATUS, so the choice of repair does not tell the two
constraints apart. A form that begins with a vowel does: ONSET forces epenthesis at its start when
ranked above DEP, and NOHIATUS never does.

## Implementation notes

The input has no syllables. A candidate is a correspondence, which the faithfulness constraints
read, with a syllabified form of its output, which the markedness constraints read. Each repair
leaves the two vowels, or what remains of them, in the syllable of the first vowel, except that an
inserted consonant begins the syllable of the second. Elision is of the first vowel, as in the
tableau; which vowel elides is the subject of [casali-1997].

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

/-- The candidates for a form with a hiatus: the faithful one and five repairs. -/
inductive Outcome
  | faithful
  | diphthong
  | elide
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
  | .elide => l ++ ⟨b, i⟩ :: r
  | .glide => l ++ ⟨glideOf a, i⟩ :: ⟨b, false⟩ :: r
  | .coalesce => l ++ ⟨v, i⟩ :: r
  | .epenthesize => l ++ ⟨a, i⟩ :: ⟨c, true⟩ :: ⟨b, false⟩ :: r

/-- The correspondence of each outcome. -/
def corr : Outcome → Coindexation BinaryRole Segment
  | .faithful | .diphthong => .identity (input l r a b)
  | .elide => .eraseIdx (input l r a b) ⟨l.length, by simp⟩
  | .glide => .parallel (input l r a b) (input l r (glideOf a) b)
  | .coalesce => .coalesce (input l r a b) l.length v
  | .epenthesize => .insertIdx (input l r a b) ⟨l.length + 1, by simp⟩ c

/-- The candidate of each outcome. -/
def cand (o : Outcome) : Candidate where
  corr := corr l r a b v c o
  output := output l r a b v c i o
  map_segment_output := by
    have hl : l.length = (l.map (·.segment)).length := by simp
    cases o <;> simp only [corr, output, input, Coindexation.string_identity,
      Coindexation.eraseIdx_string_rhs, Coindexation.string_parallel_rhs,
      Coindexation.coalesce_string_rhs, Coindexation.insertIdx_string_rhs, hl]
    case coalesce => simp [List.drop_append]
    all_goals simp [List.eraseIdx_append_of_length_le, List.insertIdx_append_of_length_le,
      List.insertIdx_succ_cons]

/-- The constraint that each outcome violates, glide formation after a consonant. -/
def cost : Outcome ≃ Con where
  toFun
    | .faithful => .hiatus
    | .diphthong => .noDiph
    | .elide => .max
    | .glide => .noCG
    | .coalesce => .uniformity
    | .epenthesize => .dep
  invFun
    | .hiatus => .faithful
    | .noDiph => .diphthong
    | .max => .elide
    | .noCG => .glide
    | .uniformity => .coalesce
    | .dep => .epenthesize
  left_inv o := by cases o <;> rfl
  right_inv i := by cases i <;> rfl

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
    (o : Outcome) :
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
  cases o
  case elide => simp [output, pairs_split ⟨b, i⟩ ⟨a, i⟩ r fun z ↦ (h₁ z i).symm, hb i]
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
  rw [pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp),
    pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp)]
  cases o <;> simp [ha, hb, hg, hc', Constraint.ofForbiddenPairs_concat]
  simp [ho rfl]

theorem noDiph_output (o : Outcome) (ho : o = .glide → AfterC l) :
    noDiph (output l r a b v c i o) =
      noDiph (output l r a b v c i .faithful) + if o = .diphthong then 1 else 0 := by
  have hg := not_isVowel_glideOf (a := a)
  have hc' : ¬ c.IsVowel := fun h ↦ hc h.1
  unfold noDiph
  rw [pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp),
    pairs_output (by simp [ha, hb]) (by simp [hv, hb]) (by simp [hv, hb]) (by simp)]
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
  rw [pairs_output (by simp [sa, sb]) (by simp [sv, sb]) (by simp [h₃, h₂]) (by simp),
    pairs_output (by simp [sa, sb]) (by simp [sv, sb]) (by simp [h₃, h₂]) (by simp)]
  cases o <;> simp [h₁, sa, sb, Constraint.ofForbiddenPairs_concat, Segment.setFeature, ha.2,
    AfterC]
  omega

theorem onset_output (o : Outcome) (ho : o = .glide → i = false) :
    onset (output l r a b v c i o) =
      onset (output l r a b v c i .diphthong) + if o = .faithful then 1 else 0 := by
  cases o <;> simp [output, ha.1, hb.1, hv.1, hc]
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

/-- After a consonant of its syllable, an outcome is the sole winner iff the constraint it violates
is ranked below the five others. -/
theorem optimal_eq_singleton_iff (σ : Ranking.Enumeration Con n) (hd : d = noHiatus ∨ d = onset)
    (hC : AfterC l) (o : Outcome) :
    σ.optimal (fun o ↦ marks d (cand l r a b v c false o)) Finset.univ = {o} ↔
      ∀ j ≠ cost o, σ.Dominates j (cost o) := by
  rw [σ.optimal_eq_singleton_iff_of_single cost.injective.injOn
    (fun _ _ ↦ marks_cand ha hb hv hc hd fun _ ↦ ⟨hC, rfl⟩) (Finset.mem_univ o)]
  simp [cost.surjective.forall]

/-- After a consonant of its syllable, the winner under every ranking is the outcome that violates
the lowest-ranked constraint, whether NOHIATUS or ONSET drives the repairs. -/
theorem optimal_eq_singleton (σ : Ranking.Enumeration Con (n + 1))
    (hd : d = noHiatus ∨ d = onset) (hC : AfterC l) :
    σ.optimal (fun o ↦ marks d (cand l r a b v c false o)) Finset.univ =
      {cost.symm (σ (Fin.last n))} := by
  rw [optimal_eq_singleton_iff ha hb hv hc σ hd hC, Equiv.apply_symm_apply]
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
      (fun o ↦ marks noHiatus (kuabo o)) Finset.univ = {.epenthesize} :=
  (optimal_eq_singleton_iff (by decide) (by decide) (by decide) (by decide) _ (.inl rfl)
    (by decide) _).2 (by decide)

/-- With no consonant before the hiatus, as in /u abo/, the first vowel surfaces as a glide under
every ranking. -/
theorem optimal_uabo {n : ℕ} (σ : Ranking.Enumeration Con n) :
    σ.optimal (fun o ↦ marks noHiatus (cand [] [⟨.ofChart .«b», true⟩, ⟨.ofChart .«o», false⟩]
      (.ofChart .«u») (.ofChart .«a») (.ofChart .«o») (.ofChart .«ʔ») true o)) Finset.univ =
      {.glide} :=
  optimal_eq_glide (by decide) (by decide) (by decide) (by decide) σ (.inl rfl) (by decide)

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
