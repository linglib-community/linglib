module

public import Linglib.Phonology.HarmonicGrammar.Ranking
public import Linglib.Data.PHOIBLE.Chart
public import Linglib.Data.Wordlist.Pater2009
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Linarith

/-!
# Pater (2009): Weighted constraints in generative linguistics

Pater compares two theories of constraint interaction on the same constraints. Optimality Theory
ranks them, and Harmonic Grammar gives them positive weights and minimizes the weighted sum of
violations. The two can differ only where one violation of a constraint is traded for several
violations of others.

Voiced obstruents in codas show no such difference. Each coda costs one violation of \*Coda-Voice
if it is voiced and one of Ident-Voice if it is not, so a word keeps all its voiced codas or none,
under weights as under rankings. Adding \*Voice, which every violation of \*Coda-Voice also
violates, lets the two markedness constraints gang up on Ident-Voice, but the gang effect is
vacuous: the language is still that of a ranking.

Japanese loanwords show a gang effect that is not vacuous. They keep a voiced geminate, as in
*web:u*, and two voiced obstruents, as in *bobu*, but optionally devoice a geminate beside another
voiced obstruent, as in *dog:u* ~ *dok:u*. A weighting of Ident-Voice below the sum of \*Vce-Gem
and OCP-Voice, and above each, devoices exactly these geminates, and no ranking does.

With a stress constraint that counts syllables, weights confine stress to a window of any size at
the edge of the word, where rankings have two languages.

## Implementation notes

A candidate for a word is the set of positions of the voiced obstruents it devoices, and the
markedness constraints are evaluated on the resulting word. Segments are PHOIBLE feature matrices,
which specify length. OCP-Voice counts pairs of successive voiced obstruents, whatever stands
between them, so *deibid:o* violates it twice. The analysis gives the variant with devoicing; the
optionality of devoicing belongs to the noisy version of the theory.

In the syllable and stress examples, a word of several obstruents is the joint system of its
obstruents, and a stress candidate is either the initial heavy syllable or the final syllable.

Pater states that a ranking can be matched by a weighting on any finite set of forms. That no
positive real weighting stresses the heavy syllable of every word, as a ranking does, is added here.

## TODO

The learning simulation with noisy weights, the truncation of Lardil nouns, and the trade-off
between NoCoda and Linearity are not formalized.

## References

* [pater-2009]
* [prince-2002b]
* [kawahara-2006]
* [ito-mester-1986]
* [moran-mccloy-2019]
-/

@[expose] public section

namespace Pater2009

open Finset OptimalityTheory Data.PHOIBLE

/-! ### Symmetric trade-offs -/

/-- The constraints on a voiced coda obstruent: \*Coda-Voice and Ident-Voice. -/
inductive CodaCon
  | codaVoice
  | ident
  deriving DecidableEq, Fintype

/-- (14): a word with `n` underlyingly voiced coda obstruents, each of which surfaces voiced
(`true`) or voiceless (`false`). -/
def codas (n : ℕ) : ConstraintSystem (Fin n) Bool CodaCon where
  gen _ := univ
  marks _ b k := match b, k with
    | true, .codaVoice => 1
    | false, .ident => 1
    | _, _ => 0

private theorem codas_sum_Iic_le {m : ℕ} (r : Ranking.Enumeration CodaCon m) {n : ℕ} (i : Fin n) :
    ∃ c, ∀ d k,
      ∑ p ∈ Iic k, (codas n).marks i c (r p) ≤ ∑ p ∈ Iic k, (codas n).marks i d (r p) := by
  obtain rfl : m = 2 := r.card_eq.symm
  simp only [codas]
  revert r
  decide

/-- The number of voiced codas in a word has no effect under weights, as it has none under
rankings: weights that descend along a ranking give every word the output of the ranking. -/
theorem weightedLanguage_codas {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] [DecidableLE M] {m : ℕ} (r : Ranking.Enumeration CodaCon m)
    {w : CodaCon → M} (hw : ∀ k, 0 < w k) (hr : StrictAnti (w ∘ r)) (n : ℕ) :
    (codas n).joint.weightedLanguage w () = (codas n).joint.language r () := by
  rw [ConstraintSystem.weightedLanguage_joint, ConstraintSystem.language_joint]
  congr 1
  funext i
  obtain ⟨c, hc⟩ := codas_sum_Iic_le r i
  exact r.argmin_eq_optimal_of_sum_Iic_le hw hr (mem_univ c) fun d _ ↦ hc d

/-! ### Vacuous gang effects -/

/-- The position of an obstruent in its syllable. -/
inductive Position
  | onset
  | coda
  deriving DecidableEq, Fintype

/-- The constraints on voicing: \*Coda-Voice, Ident-Voice, and \*Voice. -/
inductive VoiceCon
  | codaVoice
  | ident
  | voice
  deriving DecidableEq, Fintype

/-- An underlyingly voiced obstruent in each position, which surfaces voiced (`true`) or voiceless
(`false`). The joint system is the word */bad/*. -/
def voicing : ConstraintSystem Position Bool VoiceCon where
  gen _ := univ
  marks
    | .coda, true, .codaVoice => 1
    | _, false, .ident => 1
    | _, true, .voice => 1
    | _, _, _ => 0

section Weights

variable {w : VoiceCon → ℝ}

private theorem univ_voiceCon : (univ : Finset VoiceCon) = {.codaVoice, .ident, .voice} := rfl

theorem mem_weightedLanguage_onset {b : Bool} : b ∈ voicing.weightedLanguage w .onset ↔
    if b then w .voice ≤ w .ident else w .ident ≤ w .voice := by
  cases b <;> simp [ConstraintSystem.weightedLanguage, mem_argmin, voicing,
    Fintype.linearCombination_apply, univ_voiceCon]

theorem mem_weightedLanguage_coda {b : Bool} : b ∈ voicing.weightedLanguage w .coda ↔
    if b then w .codaVoice + w .voice ≤ w .ident else w .ident ≤ w .codaVoice + w .voice := by
  cases b <;> simp [ConstraintSystem.weightedLanguage, mem_argmin, voicing,
    Fintype.linearCombination_apply, univ_voiceCon]

-- No positive weighting devoices the onset of */bad/* and keeps its coda voiced.
theorem not_pad (hw : ∀ k, 0 < w k) {g : Position → Bool}
    (hg : g ∈ voicing.joint.weightedLanguage w ()) : ¬ (g .onset = false ∧ g .coda = true) := by
  rw [ConstraintSystem.weightedLanguage_joint, Fintype.mem_piFinset] at hg
  rintro ⟨ho, hc⟩
  have h₁ := mem_weightedLanguage_onset.1 (hg .onset)
  have h₂ := mem_weightedLanguage_coda.1 (hg .coda)
  simp only [ho, hc, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  linarith [hw .codaVoice]

/-- The gang effect of \*Coda-Voice and \*Voice on Ident-Voice is vacuous: a positive weighting
without ties gives every word, whatever the positions of its obstruents, the output of one
ranking. -/
theorem exists_language_eq_weightedLanguage (hw : ∀ k, 0 < w k) (h₁ : w .ident ≠ w .voice)
    (h₂ : w .ident ≠ w .codaVoice + w .voice) :
    ∃ r : Ranking VoiceCon, ∀ (n : ℕ) (f : Fin n → Position),
      (⟨voicing.gen ∘ f, voicing.marks ∘ f⟩ : ConstraintSystem _ _ _).joint.weightedLanguage w () =
        (⟨voicing.gen ∘ f, voicing.marks ∘ f⟩ : ConstraintSystem _ _ _).joint.language r () := by
  suffices h : ∃ r : Ranking VoiceCon, voicing.weightedLanguage w = voicing.language r by
    obtain ⟨r, hr⟩ := h
    refine ⟨r, fun n f ↦ ?_⟩
    rw [ConstraintSystem.weightedLanguage_joint, ConstraintSystem.language_joint]
    exact congrArg Fintype.piFinset (funext fun i ↦ congrFun hr (f i))
  have hpos := hw .codaVoice
  have key {r : Ranking VoiceCon} {a b : Bool} (ha : voicing.language r .onset = {a})
      (hb : voicing.language r .coda = {b})
      (ha' : voicing.weightedLanguage w .onset = {a})
      (hb' : voicing.weightedLanguage w .coda = {b}) :
      ∃ r : Ranking VoiceCon, voicing.weightedLanguage w = voicing.language r :=
    ⟨r, funext fun | .onset => ha'.trans ha.symm | .coda => hb'.trans hb.symm⟩
  rcases h₁.lt_or_gt with h | h
  · refine key (r := .ofList [.voice, .ident, .codaVoice]) (a := false) (b := false)
      (by decide) (by decide) ?_ ?_ <;> ext b <;>
      simp only [mem_weightedLanguage_onset, mem_weightedLanguage_coda, mem_singleton] <;>
      cases b <;> simp <;> linarith
  rcases h₂.lt_or_gt with h' | h'
  · refine key (r := .ofList [.codaVoice, .ident, .voice]) (a := true) (b := false)
      (by decide) (by decide) ?_ ?_ <;> ext b <;>
      simp only [mem_weightedLanguage_onset, mem_weightedLanguage_coda, mem_singleton] <;>
      cases b <;> simp <;> linarith
  · refine key (r := .ofList [.ident, .codaVoice, .voice]) (a := true) (b := true)
      (by decide) (by decide) ?_ ?_ <;> ext b <;>
      simp only [mem_weightedLanguage_onset, mem_weightedLanguage_coda, mem_singleton] <;>
      cases b <;> simp <;> linarith

end Weights

/-! ### Japanese loanwords -/

/-- A word, a string of segments specified for length. -/
abbrev Word := List FeatureMatrix

/-- A voiced obstruent. -/
def IsVoicedObstruent (m : FeatureMatrix) : Prop :=
  m .sonorant = some false ∧ m .periodicGlottalSource = some true

instance : DecidablePred IsVoicedObstruent := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The positions of the voiced obstruents of a word. -/
def voicedObstruents (x : Word) : Finset ℕ :=
  {i ∈ range x.length | ∃ m ∈ x[i]?, IsVoicedObstruent m}

/-- The positions of the voiced geminate obstruents of a word. -/
def voicedGeminates (x : Word) : Finset ℕ :=
  {i ∈ voicedObstruents x | ∃ m ∈ x[i]?, m .long = some true}

/-- The word with the segments at the positions in `s` devoiced. -/
def devoice (x : Word) (s : Finset ℕ) : Word :=
  x.mapIdx fun i m ↦ if i ∈ s then Function.update m .periodicGlottalSource (some false) else m

/-- \*Vce-Gem: a voiced geminate obstruent. -/
def vceGem : Constraint Word := fun x ↦ #(voicedGeminates x)

/-- OCP-Voice: a pair of successive voiced obstruents. -/
def ocpVoice : Constraint Word := fun x ↦ #(voicedObstruents x) - 1

/-- Ident-Voice: a segment whose voicing differs between the input `x` and the output. -/
def identVoice (x : Word) : Constraint Word := fun y ↦
  #{i ∈ range x.length |
    x[i]?.map (· .periodicGlottalSource) ≠ y[i]?.map (· .periodicGlottalSource)}

/-- The constraints of the analysis of loanwords. -/
inductive LoanCon
  | ident
  | vceGem
  | ocpVoice
  deriving DecidableEq, Fintype

/-- (22): the candidates for a word devoice some of its voiced obstruents. -/
def loanwords : ConstraintSystem Word (Finset ℕ) LoanCon where
  gen x := (voicedObstruents x).powerset
  marks x s
    | .ident => identVoice x (devoice x s)
    | .vceGem => vceGem (devoice x s)
    | .ocpVoice => ocpVoice (devoice x s)

section Marks

variable {x : Word} {s : Finset ℕ}

theorem getElem?_devoice (i : ℕ) : (devoice x s)[i]? = x[i]?.map fun m ↦
    (if i ∈ s then Function.update m .periodicGlottalSource (some false) else m :
      FeatureMatrix) := by
  simp [devoice]

theorem voicedObstruents_devoice : voicedObstruents (devoice x s) = voicedObstruents x \ s := by
  ext i
  have hl : (devoice x s).length = x.length := by simp [devoice]
  by_cases hi : i ∈ s <;>
    simp [voicedObstruents, getElem?_devoice, hl, hi, IsVoicedObstruent]

theorem voicedGeminates_devoice : voicedGeminates (devoice x s) = voicedGeminates x \ s := by
  ext i
  by_cases hi : i ∈ s <;>
    simp [voicedGeminates, voicedObstruents_devoice, getElem?_devoice, hi]

theorem identVoice_devoice (hs : s ⊆ voicedObstruents x) : identVoice x (devoice x s) = #s := by
  refine congrArg card (ext fun i ↦ ?_)
  by_cases hi : i ∈ s
  · obtain ⟨hr, m, hm, -, hv⟩ := mem_filter.1 (hs hi)
    rw [Option.mem_def] at hm
    simpa [getElem?_devoice, hi, hm, hv] using mem_range.1 hr
  · simp [getElem?_devoice, hi, Function.comp_def]

variable {w : LoanCon → ℝ}

theorem penalty_loanwords (hs : s ⊆ voicedObstruents x) :
    Fintype.linearCombination ℕ w (loanwords.marks x s) = #s * w .ident +
      (#(voicedGeminates x \ s) * w .vceGem +
        ((#(voicedObstruents x) - #s - 1 : ℕ) : ℝ) * w .ocpVoice) := by
  have hu : (univ : Finset LoanCon) = {.ident, .vceGem, .ocpVoice} := rfl
  simp [Fintype.linearCombination_apply, hu, loanwords, vceGem, ocpVoice, identVoice_devoice hs,
    voicedGeminates_devoice, voicedObstruents_devoice, card_sdiff_of_subset hs]

/-- Where Ident-Voice outweighs each of \*Vce-Gem and OCP-Voice but not their sum, a word with at
most one voiced geminate devoices it if the word has another voiced obstruent, and devoices nothing
otherwise. -/
theorem weightedLanguage_loanwords (ho : 0 < w .ocpVoice)
    (hgi : w .vceGem < w .ident) (hoi : w .ocpVoice < w .ident)
    (hi : w .ident < w .vceGem + w .ocpVoice) (hx : #(voicedGeminates x) ≤ 1) :
    loanwords.weightedLanguage w x =
      {if 1 < #(voicedObstruents x) then voicedGeminates x else ∅} := by
  have hsub : voicedGeminates x ⊆ voicedObstruents x := filter_subset _ _
  have hwin : (if 1 < #(voicedObstruents x) then voicedGeminates x else ∅) ⊆
      voicedObstruents x := by split_ifs <;> simp [hsub]
  refine argmin_eq_singleton_iff.2 ⟨mem_powerset.2 hwin, fun t ht hne ↦ ?_⟩
  replace ht := mem_powerset.1 ht
  rw [penalty_loanwords hwin, penalty_loanwords ht]
  have hcard := card_le_card ht
  -- devoicing `n` more obstruents removes at most `n` violations of OCP-Voice, which cost less
  have key {n a b : ℕ} (hab : a ≤ n + b) (hn : n ≠ 0) :
      (a : ℝ) * w .ocpVoice < n * w .ident + b * w .ocpVoice := by
    have hab' : (a : ℝ) ≤ n + b := mod_cast hab
    have hn' : (0 : ℝ) < n := mod_cast Nat.pos_of_ne_zero hn
    nlinarith [mul_pos hn' (sub_pos.2 hoi), mul_nonneg ho.le (sub_nonneg.2 hab')]
  obtain hG | ⟨j, hG⟩ := (Nat.le_one_iff_eq_zero_or_eq_one.1 hx).imp card_eq_zero.1 card_eq_one.1
  · simp only [hG, ite_self] at hne ⊢
    simpa using key (n := #t) (by omega) (card_ne_zero.2 (ne_empty_iff_nonempty.1 hne))
  have hj : j ∈ voicedObstruents x := hsub (by simp [hG])
  rw [hG] at hne ⊢
  split_ifs at hne ⊢ with hV
  · by_cases hjt : j ∈ t
    · have hlt : 1 < #t := (card_singleton j).symm.trans_lt
        (card_lt_card ((singleton_subset_iff.2 hjt).ssubset_of_ne hne.symm))
      have h := key (n := #t - 1) (a := #(voicedObstruents x) - 1 - 1)
        (b := #(voicedObstruents x) - #t - 1) (by omega) (by omega)
      rw [Nat.cast_sub hlt.le] at h
      simp only [Finset.sdiff_self, sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hjt),
        card_empty, card_singleton, Nat.cast_one, Nat.cast_zero] at h ⊢
      linarith
    · have hlt : #t < #(voicedObstruents x) := card_lt_card (ht.ssubset_of_ne fun e ↦ hjt (e ▸ hj))
      have h : ((#(voicedObstruents x) - 1 - 1 : ℕ) : ℝ) + 1 = #t +
          ((#(voicedObstruents x) - #t - 1 : ℕ) : ℝ) := by norm_cast; omega
      rw [Finset.sdiff_self, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hjt)]
      simp only [card_empty, card_singleton, Nat.cast_one, Nat.cast_zero]
      have h' := congrArg (· * w .ocpVoice) h
      simp only [add_mul] at h'
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #t) (sub_pos.2 hoi).le]
  · obtain rfl : t = {j} := by
      have hV' : voicedObstruents x = {j} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.2 hj) (by simpa using hV)).symm
      exact (subset_singleton_iff.1 (hV' ▸ ht)).resolve_left hne
    have h : #(voicedObstruents x) - 1 = 0 := by omega
    simp [h, hgi]

end Marks

/-- The weights of (22). -/
def weights : LoanCon → ℝ
  | .ident => 1.5
  | _ => 1

theorem weightedLanguage_weights {x : Word} (hx : #(voicedGeminates x) ≤ 1) :
    loanwords.weightedLanguage weights x =
      {if 1 < #(voicedObstruents x) then voicedGeminates x else ∅} :=
  weightedLanguage_loanwords (by norm_num [weights])
    (by norm_num [weights]) (by norm_num [weights]) (by norm_num [weights]) hx

/-! ### The loanwords -/

/-- The feature matrix of each glyph of the data. -/
def glyph? : String → Option FeatureMatrix
  | "a" => some .«a» | "e" => some .«e» | "i" => some .«i» | "iː" => some .«iː»
  | "o" => some .«o» | "u" => some .«u» | "b" => some .«b» | "bː" => some .«bː»
  | "d" => some .«d» | "dː" => some .«dː» | "ɡ" => some .«ɡ» | "ɡː" => some .«ɡː»
  | "p" => some .«p» | "pː" => some .«pː» | "t" => some .«t» | "tː" => some .«tː»
  | "k" => some .«k» | "kː" => some .«kː» | "s" => some .«s» | "h" => some .«h»
  | "m" => some .«m» | "n" => some .«n» | "r" => some .«r» | "w" => some .«w»
  | _ => none

/-- The word of a form. -/
def word (f : CLDF.Wordlist.Form Wordlist.Cell) : Word := f.segments.filterMap glyph?

theorem glyph?_isSome (l : Wordlist.Lexeme) :
    ∀ f ∈ l.forms (), ∀ g ∈ f.segments, (glyph? g).isSome := by
  revert l; decide +kernel

theorem card_voicedGeminates_le (l : Wordlist.Lexeme) :
    ∀ f ∈ l.forms (), #(voicedGeminates (word f)) ≤ 1 := by
  revert l; decide +kernel

private theorem devoicing_rows : ∀ e ∈ Wordlist.Relation.devoicing.rows,
    1 < #(voicedObstruents (word e.form)) ∧ #(voicedGeminates (word e.form)) ≤ 1 ∧
      devoice (word e.form) (voicedGeminates (word e.form)) = word e.target := by
  decide +kernel

private theorem other_forms (l : Wordlist.Lexeme) : ∀ f ∈ l.forms (),
    (∀ e ∈ Wordlist.Relation.devoicing.rows, e.form.id ≠ f.id) →
      #(voicedObstruents (word f)) ≤ 1 ∨ voicedGeminates (word f) = ∅ := by
  revert l; decide +kernel

-- Under the weights of (22), the output of each word that (21) gives with a devoiced variant is
-- that variant.
theorem weightedLanguage_devoicing : ∀ e ∈ Wordlist.Relation.devoicing.rows,
    (loanwords.weightedLanguage weights (word e.form)).image (devoice (word e.form)) =
      {word e.target} := by
  intro e he
  obtain ⟨hV, hG, h⟩ := devoicing_rows e he
  rw [weightedLanguage_weights hG, ite_eq_left hV, image_singleton, h]

-- Under the weights of (22), the output of every other word of the data is faithful.
theorem weightedLanguage_faithful (l : Wordlist.Lexeme) : ∀ f ∈ l.forms (),
    (∀ e ∈ Wordlist.Relation.devoicing.rows, e.form.id ≠ f.id) →
      (loanwords.weightedLanguage weights (word f)).image (devoice (word f)) = {word f} := by
  intro f hf hne
  have h : (if 1 < #(voicedObstruents (word f)) then voicedGeminates (word f) else ∅) = ∅ := by
    have := other_forms l f hf hne
    split_ifs with hV
    · exact this.resolve_left hV.not_ge
    · rfl
  rw [weightedLanguage_weights (card_voicedGeminates_le l f hf), h]
  rw [image_singleton]
  exact congrArg _ (List.ext_getElem? fun i ↦ by simp [getElem?_devoice])

/-! ### No ranking -/

-- A ranking that keeps the geminate of *web:u* and both voiced obstruents of *bobu* keeps
-- *dog:u* as it is.
theorem language_dogu {n : ℕ} (r : Ranking.Enumeration LoanCon n)
    (hweb : ∅ ∈ loanwords.language r (word Wordlist.web_u))
    (hbob : ∅ ∈ loanwords.language r (word Wordlist.bobu)) :
    loanwords.language r (word Wordlist.dog_u) = {∅} := by
  -- one devoiced obstruent against one voiced geminate, and against one pair of voiced obstruents
  have key {x : Word} {t : Finset ℕ} {k : LoanCon} (h : ∅ ∈ loanwords.language r x)
      (ht : t ∈ loanwords.gen x) (h₀ : loanwords.marks x ∅ = Pi.single k 1)
      (h₁ : loanwords.marks x t = Pi.single .ident 1) (hk : k ≠ .ident) :
      r.profileAddEquiv (Pi.single k 1) < r.profileAddEquiv (Pi.single .ident 1) := by
    have hle := (Ranking.Enumeration.mem_optimal_iff.1 h).2 t ht
    rw [r.profile_eq_profileAddEquiv, r.profile_eq_profileAddEquiv, h₀, h₁] at hle
    exact hle.lt_of_ne (r.profileAddEquiv.injective.ne fun e ↦ by
      simpa [hk] using congrFun e k)
  have hg := key (t := {2}) hweb (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (k := .vceGem) (by decide)
  have ho := key (t := {0}) hbob (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (k := .ocpVoice) (by decide)
  refine Ranking.Enumeration.optimal_eq_singleton_iff_profile_lt.2
    ⟨empty_mem_powerset _, fun t ht hne ↦ ?_⟩
  have h₀ : loanwords.marks (word Wordlist.dog_u) ∅ =
      Pi.single .vceGem 1 + Pi.single .ocpVoice 1 := by
    decide +kernel
  have h₁ : ∀ t ∈ loanwords.gen (word Wordlist.dog_u), t ≠ ∅ →
      Pi.single .ident 1 ≤ loanwords.marks (word Wordlist.dog_u) t := by decide +kernel
  rw [r.profile_eq_profileAddEquiv, r.profile_eq_profileAddEquiv, h₀]
  exact (r.profileAddEquiv_add_lt_single hg ho).trans_le (r.profileAddEquiv_monotone (h₁ t ht hne))

/-- No ranking gives the loanwords the outputs that the weights of (22) give them. -/
theorem language_ne_weightedLanguage {n : ℕ} (r : Ranking.Enumeration LoanCon n) :
    loanwords.language r ≠ loanwords.weightedLanguage weights := by
  intro h
  have hG (l : Wordlist.Lexeme) (f) (hf : f ∈ l.forms ()) :=
    weightedLanguage_weights (card_voicedGeminates_le l f hf)
  have hd := language_dogu r
    (by rw [h, hG .web_u _ (by simp [Wordlist.Lexeme.forms])]; decide +kernel)
    (by rw [h, hG .bobu _ (by simp [Wordlist.Lexeme.forms])]; decide +kernel)
  rw [h, hG .dog_u _ (by simp [Wordlist.Lexeme.forms])] at hd
  revert hd
  decide +kernel

/-! ### Unbounded trade-offs -/

/-- The constraints on stress: Weight-to-Stress and MainStressRight. -/
inductive StressCon
  | weightToStress
  | mainStressRight
  deriving DecidableEq, Fintype

/-- (30): a word of a heavy syllable, `n` light syllables, and a final light syllable, with stress
on the heavy syllable (`true`) or on the final one (`false`). -/
def stress : ConstraintSystem ℕ Bool StressCon where
  gen _ := univ
  marks n b k := match b, k with
    | true, .mainStressRight => n + 1
    | false, .weightToStress => 1
    | _, _ => 0

section Stress

variable {w : StressCon → ℝ} {n : ℕ}

theorem mem_weightedLanguage_stress {b : Bool} : b ∈ stress.weightedLanguage w n ↔
    if b then (n + 1) * w .mainStressRight ≤ w .weightToStress
    else w .weightToStress ≤ (n + 1) * w .mainStressRight := by
  have hu : (univ : Finset StressCon) = {.weightToStress, .mainStressRight} := rfl
  cases b <;> simp [ConstraintSystem.weightedLanguage, mem_argmin, stress,
    Fintype.linearCombination_apply, hu]

/-- (32): for every `N`, some positive weighting stresses the heavy syllable iff fewer than `N`
light syllables stand between it and the final syllable. -/
theorem exists_window (N : ℕ) : ∃ w : StressCon → ℝ, (∀ k, 0 < w k) ∧
    ∀ n, stress.weightedLanguage w n = {decide (n < N)} := by
  refine ⟨fun | .weightToStress => N + 1 / 2 | .mainStressRight => 1, ?_, fun n ↦ ?_⟩
  · rintro (_ | _) <;> positivity
  ext b
  rw [mem_weightedLanguage_stress, mem_singleton]
  by_cases h : n < N
  · have h' : (n : ℝ) + 1 ≤ N := mod_cast h
    cases b <;> simp [h] <;> linarith
  · have h' : (N : ℝ) ≤ n := mod_cast not_lt.1 h
    cases b <;> simp [h] <;> linarith

-- The constraints have infinitely many languages under positive weights.
theorem infinite_weightedLanguage :
    {L | ∃ w : StressCon → ℝ, (∀ k, 0 < w k) ∧ stress.weightedLanguage w = L}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun N n ↦ {decide (n < N)}) (fun M N h ↦ ?_)
    fun N ↦ (exists_window N).imp fun w hw ↦ ⟨hw.1, funext hw.2⟩
  refine eq_of_forall_lt_iff fun n ↦ ?_
  simpa using congrFun h n

-- (31): under rankings they have two, in which the heavy syllable is always stressed or never
-- is.
theorem language_stress {m : ℕ} (r : Ranking.Enumeration StressCon m) :
    (stress.language r = fun _ ↦ {true}) ∨ stress.language r = fun _ ↦ {false} := by
  have h (b : Bool) (i j : StressCon)
      (hi : ∀ n k, stress.marks n b k < stress.marks n (!b) k ↔ k = i)
      (hj : ∀ n k, stress.marks n (!b) k < stress.marks n b k ↔ k = j) (hr : r.Dominates i j) :
      stress.language r = fun _ ↦ {b} :=
    funext fun n ↦ (Ranking.Enumeration.optimal_eq_singleton_iff_pair (d := !b)
      (by ext c; cases b <;> cases c <;> simp [stress]) (by simp)).2
        ((Ranking.Enumeration.profile_lt_iff_dominates (hi n) (hj n)).2 hr)
  rcases trichotomous_of r.Dominates .weightToStress .mainStressRight with hr | hr | hr
  · exact .inl (h true _ _ (by rintro n (_ | _) <;> simp [stress])
      (by rintro n (_ | _) <;> simp [stress]) hr)
  · cases hr
  · exact .inr (h false _ _ (by rintro n (_ | _) <;> simp [stress])
      (by rintro n (_ | _) <;> simp [stress]) hr)

-- not in the paper: over unboundedly long words the ranking has no weighting in the reals
theorem weightedLanguage_ne_stress (hw : ∀ k, 0 < w k) :
    stress.weightedLanguage w ≠ fun _ ↦ {true} := by
  intro h
  obtain ⟨n, hn⟩ := Archimedean.arch (w .weightToStress) (hw .mainStressRight)
  have hmem : false ∈ stress.weightedLanguage w n := by
    rw [mem_weightedLanguage_stress]
    simp only [nsmul_eq_mul] at hn
    simp only [Bool.false_eq_true, ite_false]
    linarith [hw .mainStressRight]
  simp [h] at hmem

end Stress

end Pater2009
