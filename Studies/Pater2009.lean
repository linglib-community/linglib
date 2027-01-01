module

public import Linglib.Phonology.HarmonicGrammar.Ranking
public import Linglib.Phonology.OptimalityTheory.Correspondence.Order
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

The truncation of final vowels in Lardil, as in *yiliyili* ~ *yiliyil*, violates three constraints
to satisfy a fourth. A weighting gives it when the fourth outweighs the three together. Since
truncation always violates two of the three, the gang effect of all three is vacuous, and every
weighting again gives the language of a ranking.

With a stress constraint that counts syllables, weights confine stress to a window of any size at
the edge of the word, where rankings have two languages. NoCoda and Linearity, which count one
violation for each structure, show the same difference. A word such as *ekto*, *apekto*, or
*idapekto* loses its coda by one, two, or three reversals of segments, and weights set a bound of
any size on that number, where rankings set none or allow no reversal. If a candidate reverses at
most one pair, as in Harmonic Serialism, words that need two or more stay as they are in both
theories.

## Implementation notes

A candidate for a word is the set of positions of the voiced obstruents it devoices, and the
markedness constraints are evaluated on the resulting word. Segments are PHOIBLE feature matrices,
which specify length. OCP-Voice counts pairs of successive voiced obstruents, whatever stands
between them, so *deibid:o* violates it twice. The analysis gives the variant with devoicing; the
optionality of devoicing belongs to the noisy version of the theory.

A consonant that does not stand before a vowel counts as a coda, so that clusters are split between
syllables and a cluster at the beginning of a word violates NoCoda too. The candidates for a
Lardil noun are its full parse and the parse without the final vowel. Of the serial theory only the
candidate set of one step is formalized; where the input wins that step, the derivation ends there.

In the syllable and stress examples, a word of several obstruents is the joint system of its
obstruents, and a stress candidate is either the initial heavy syllable or the final syllable.

Pater states that a ranking can be matched by a weighting on any finite set of forms. That no
positive real weighting stresses the heavy syllable of every word, as a ranking does, is added here.

## TODO

The learning simulation with noisy weights is not formalized.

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

/-! ### Strict domination in Lardil -/

/-- A vowel, a syllabic segment. -/
def IsVowel (m : FeatureMatrix) : Prop := m .syllabic = some true

instance : DecidablePred IsVowel := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- The sequence of vowels (`true`) and consonants (`false`) of a word. -/
def skeleton (x : Word) : List Bool := x.map fun m ↦ decide (IsVowel m)

/-- The number of consonants that do not stand before a vowel. -/
def codaCount : List Bool → ℕ
  | [] => 0
  | a :: s => (if a = false ∧ s.head? ≠ some true then 1 else 0) + codaCount s

/-- NoCoda: a consonant that does not stand before a vowel. -/
def noCoda : Constraint Word := fun x ↦ codaCount (skeleton x)

/-- The constraints on the truncation of final vowels. -/
inductive LardilCon
  | freeV
  | align
  | parse
  | noCoda
  deriving DecidableEq, Fintype

/-- (26): a word is parsed in full (`false`) or, if it ends in a vowel, with that vowel unparsed
(`true`). -/
def truncation : ConstraintSystem Word Bool LardilCon where
  gen x := if (skeleton x).getLast? = some true then univ else {false}
  marks x b k := match k, b with
    | .freeV, false => if (skeleton x).getLast? = some true then 1 else 0
    | .align, true => 1
    | .parse, true => 1
    | .noCoda, true => noCoda x.dropLast
    | .noCoda, false => noCoda x
    | _, _ => 0

section Lardil

variable {x : Word} {w : LardilCon → ℝ}

private theorem codaCount_append_true (s : List Bool) :
    codaCount s = codaCount (s ++ [true]) + if s.getLast? = some false then 1 else 0 := by
  induction s with
  | nil => simp [codaCount]
  | cons a s ih => cases s <;> cases a <;> simp_all [codaCount]; omega

-- truncation creates a coda where a consonant stands before the final vowel
private theorem noCoda_dropLast (hx : (skeleton x).getLast? = some true) :
    noCoda x.dropLast =
      noCoda x + if (skeleton x).dropLast.getLast? = some false then 1 else 0 := by
  have h : skeleton x = (skeleton x).dropLast ++ [true] :=
    (List.dropLast_append_getLast? _ hx).symm
  have h' : skeleton x.dropLast = (skeleton x).dropLast := List.map_dropLast ..
  rw [noCoda, noCoda, h', codaCount_append_true, ← h]

theorem mem_weightedLanguage_truncation (hx : (skeleton x).getLast? = some true) {b : Bool} :
    b ∈ truncation.weightedLanguage w x ↔
      if b then w .align + w .parse +
          (if (skeleton x).dropLast.getLast? = some false then w .noCoda else 0) ≤ w .freeV
      else w .freeV ≤ w .align + w .parse +
          (if (skeleton x).dropLast.getLast? = some false then w .noCoda else 0) := by
  have hu : (univ : Finset LardilCon) = {.freeV, .align, .parse, .noCoda} := rfl
  cases b <;> simp only [ConstraintSystem.weightedLanguage, mem_argmin, truncation, hx,
    Fintype.linearCombination_apply, hu, noCoda_dropLast hx] <;> split_ifs <;>
    simp [add_mul] <;> first | contradiction | (constructor <;> intro h <;> linarith)

private theorem weightedLanguage_truncation_eq_language {n : ℕ}
    (r : Ranking.Enumeration LardilCon n)
    (hx : (skeleton x).getLast? ≠ some true) :
    truncation.weightedLanguage w x = truncation.language r x := by
  have h : truncation.gen x = {false} := by simp [truncation, hx]
  ext b
  simp only [ConstraintSystem.weightedLanguage, ConstraintSystem.language, h,
    Ranking.Enumeration.mem_optimal_iff, mem_argmin, mem_singleton]
  constructor <;> rintro ⟨rfl, -⟩ <;> simp

private theorem language_truncation {n : ℕ} (r : Ranking.Enumeration LardilCon n)
    (hx : (skeleton x).getLast? = some true) {b : Bool} (i : LardilCon)
    (hi : truncation.marks x b i < truncation.marks x (!b) i)
    (h : ∀ j, truncation.marks x (!b) j < truncation.marks x b j → r.Dominates i j) :
    truncation.language r x = {b} :=
  (Ranking.Enumeration.optimal_eq_singleton_iff_pair (d := !b)
    (by ext c; cases b <;> cases c <;> simp [truncation, hx]) (by simp)).2
    (Ranking.Enumeration.profile_lt_iff_exists_dominates.2 ⟨i, hi, h⟩)

/-- The gang effect of Align, Parse, and NoCoda on Free-V is vacuous: a positive weighting without
ties gives every word the output of one ranking. -/
theorem exists_language_eq_weightedLanguage_truncation (hw : ∀ k, 0 < w k)
    (h₁ : w .freeV ≠ w .align + w .parse) (h₂ : w .freeV ≠ w .align + w .parse + w .noCoda) :
    ∃ r : Ranking LardilCon, truncation.weightedLanguage w = truncation.language r := by
  have hn := hw .noCoda
  rcases h₁.lt_or_gt with h | h
  · refine ⟨.ofList [.align, .freeV, .parse, .noCoda], funext fun x ↦ ?_⟩
    by_cases hx : (skeleton x).getLast? = some true
    · rw [language_truncation (b := false) _ hx .align (by simp [truncation])
        (by rintro (_ | _ | _ | _) <;> simp [truncation, hx, noCoda_dropLast hx] ; decide)]
      ext b
      rw [mem_weightedLanguage_truncation hx]
      cases b <;> simp <;> split_ifs <;> linarith
    · exact weightedLanguage_truncation_eq_language _ hx
  rcases h₂.lt_or_gt with h' | h'
  · refine ⟨.ofList [.noCoda, .freeV, .align, .parse], funext fun x ↦ ?_⟩
    by_cases hx : (skeleton x).getLast? = some true
    · by_cases hc : (skeleton x).dropLast.getLast? = some false
      · rw [language_truncation (b := false) _ hx .noCoda
          (by simp [truncation, noCoda_dropLast hx, hc])
          (by rintro (_ | _ | _ | _) <;> simp [truncation, hx, noCoda_dropLast hx] ; decide)]
        ext b
        rw [mem_weightedLanguage_truncation hx]
        cases b <;> simp [hc] <;> linarith
      · rw [language_truncation (b := true) _ hx .freeV (by simp [truncation, hx])
          (by rintro (_ | _ | _ | _) <;> simp [truncation, hx, noCoda_dropLast hx, hc] <;> decide)]
        ext b
        rw [mem_weightedLanguage_truncation hx]
        cases b <;> simp [hc] <;> linarith
    · exact weightedLanguage_truncation_eq_language _ hx
  · refine ⟨.ofList [.freeV, .align, .parse, .noCoda], funext fun x ↦ ?_⟩
    by_cases hx : (skeleton x).getLast? = some true
    · rw [language_truncation (b := true) _ hx .freeV (by simp [truncation, hx])
        (by rintro (_ | _ | _ | _) <;> simp [truncation, hx, noCoda_dropLast hx] <;> intros <;>
          decide)]
      ext b
      rw [mem_weightedLanguage_truncation hx]
      cases b <;> simp <;> split_ifs <;> linarith
    · exact weightedLanguage_truncation_eq_language _ hx

/-- The Lardil noun /yiliyili/. -/
def yiliyili : Word := [.«j», .«i», .«l», .«i», .«j», .«i», .«l», .«i»]

-- (29): strict domination of Free-V is the condition that it outweighs the other three together
theorem weightedLanguage_yiliyili :
    truncation.weightedLanguage w yiliyili = {true} ↔
      w .align + w .parse + w .noCoda < w .freeV := by
  have hx : (skeleton yiliyili).getLast? = some true := by decide +kernel
  have hc : (skeleton yiliyili).dropLast.getLast? = some false := by decide +kernel
  rw [Finset.ext_iff, Bool.forall_bool, mem_weightedLanguage_truncation hx,
    mem_weightedLanguage_truncation hx]
  simp only [hc, ite_true, Bool.false_eq_true, ite_false, mem_singleton, iff_false, iff_true,
    not_le]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩

end Lardil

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

/-! ### NoCoda and Linearity -/

/-- The constraints on reordering: NoCoda and Linearity. -/
inductive ReorderCon
  | noCoda
  | linearity
  deriving DecidableEq, Fintype

/-- The word with the segment at position `i` moved to position `σ i`. -/
def reorder (x : Word) (σ : Equiv.Perm (Fin x.length)) : Word := List.ofFn (x.get ∘ σ.symm)

/-- (33): the pairs of positions that `σ` reverses. -/
def linearity {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  Correspondence.linearityViol (univ.filter fun p : Fin n × Fin n ↦ σ p.1 = p.2)

/-- (34): the candidates for a word are its reorderings. -/
def reordering (x : Word) : ConstraintSystem Unit (Equiv.Perm (Fin x.length)) ReorderCon where
  gen _ := univ
  marks _ σ
    | .noCoda => noCoda (reorder x σ)
    | .linearity => linearity σ

/-- (35): the candidates at one step of a serial derivation reverse at most one pair. -/
def serialReordering (x : Word) :
    ConstraintSystem Unit (Equiv.Perm (Fin x.length)) ReorderCon where
  gen _ := {σ | linearity σ ≤ 1}
  marks := (reordering x).marks

/-- The skeleton of `n` syllables VC and a syllable CV, as in *ekto*, *apekto*, and *idapekto*. -/
def vccv : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 => true :: false :: vccv n

-- the pairs of a vowel and a later consonant
private def vcPairs : List Bool → ℕ
  | [] => 0
  | a :: s => (if a then s.count false else 0) + vcPairs s

section Counting

private theorem count_le_of_codaCount_eq_zero : ∀ {s : List Bool}, codaCount s = 0 →
    s.count false ≤ s.count true ∧
      (s.count false = s.count true → 2 * vcPairs s + s.count false = s.count false ^ 2)
  | [], _ => by simp [vcPairs]
  | true :: s, h => by
    have := count_le_of_codaCount_eq_zero (s := s) (by simpa [codaCount] using h)
    simp only [List.count_cons_self, ne_eq, Bool.true_eq_false, not_false_eq_true,
      List.count_cons_of_ne]
    omega
  | [false], h => by simp [codaCount] at h
  | false :: false :: s, h => by simp [codaCount] at h
  | false :: true :: s, h => by
    have ⟨h₁, h₂⟩ := count_le_of_codaCount_eq_zero (s := s) (by simpa [codaCount] using h)
    have e₁ : (false :: true :: s).count false = s.count false + 1 := by simp
    have e₂ : (false :: true :: s).count true = s.count true + 1 := by simp
    have e₃ : vcPairs (false :: true :: s) = s.count false + vcPairs s := by simp [vcPairs]
    rw [e₁, e₂, e₃]
    refine ⟨by omega, fun h ↦ ?_⟩
    have := h₂ (by omega)
    linarith [add_sq (s.count false) 1]

private theorem count_vccv (b : Bool) (n : ℕ) : (vccv n).count b = n + 1 := by
  induction n <;> cases b <;> simp_all [vccv]

private theorem vcPairs_vccv (n : ℕ) : 2 * vcPairs (vccv n) + (n + 1) = (n + 1) ^ 2 + 2 * n := by
  induction n with
  | zero => simp [vccv, vcPairs]
  | succ n ih =>
    have : vcPairs (vccv (n + 1)) = n + 2 + vcPairs (vccv n) := by simp [vccv, vcPairs, count_vccv]
    rw [this]
    linarith [add_sq (n + 1) 1]

private theorem codaCount_vccv (n : ℕ) : codaCount (vccv (n + 1)) = 1 := by
  induction n <;> simp_all [vccv, codaCount]

private theorem vcPairs_ofFn {n : ℕ} (f : Fin n → Bool) : vcPairs (List.ofFn f) =
    ∑ i, ∑ j, if i < j ∧ f i = true ∧ f j = false then 1 else 0 := by
  induction n with
  | zero => simp [vcPairs]
  | succ n ih =>
    have hc (g : Fin n → Bool) : (List.ofFn g).count false = ∑ j, if g j = false then 1 else 0 := by
      rw [List.count, List.countP_ofFn]
      simp
    rw [List.ofFn_succ, vcPairs, ih, hc, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, lt_self_iff_false, Fin.succ_pos,
      Fin.not_lt_zero, false_and, ite_false, zero_add, true_and]
    congr 1
    split_ifs with h <;> simp [h]

end Counting

section Reordering

variable {x : Word} {n : ℕ} {σ : Equiv.Perm (Fin x.length)}

private theorem skeleton_reorder : skeleton (reorder x σ) =
    List.ofFn fun i ↦ decide (IsVowel (x.get (σ.symm i))) := by
  simp [skeleton, reorder, List.map_ofFn, Function.comp_def]

private theorem skeleton_eq_ofFn :
    skeleton x = List.ofFn fun i ↦ decide (IsVowel (x.get i)) := by
  refine List.ext_getElem (by simp [skeleton]) fun i _ _ ↦ by simp [skeleton]

private theorem linearity_eq_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    linearity σ = ∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0 := by
  rw [← Fintype.sum_prod_type', ← card_filter, linearity, Correspondence.linearityViol]
  refine card_bij' (fun p _ ↦ (p.1.1, p.2.1)) (fun p _ ↦ ((p.1, σ p.1), (p.2, σ p.2))) ?_ ?_ ?_ ?_
  all_goals simp +contextual

private theorem linearity_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    linearity σ = 0 ↔ σ = 1 := by
  rw [linearity, Correspondence.linearityViol_eq_zero_iff_of_graph (f := σ)
    (by ext ⟨a, b⟩; simp [Correspondence.rel, Function.graph])]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ monotone_id⟩
  have := Subsingleton.elim ((h.strictMono_of_injective σ.injective).orderIsoOfSurjective _
    σ.surjective) (OrderIso.refl _)
  exact Equiv.ext fun i ↦ congrArg (fun e : Fin n ≃o Fin n ↦ e i) this

-- the pairs of a vowel and a later consonant that a reordering loses are among those it reverses
private theorem le_linearity (hx : skeleton x = vccv n) (h : noCoda (reorder x σ) = 0) :
    n ≤ linearity σ := by
  have hle : vcPairs (skeleton x) ≤ vcPairs (skeleton (reorder x σ)) + linearity σ := by
    have hσ (F : Fin x.length → Fin x.length → ℕ) : ∑ i, ∑ j, F i j = ∑ i, ∑ j, F (σ i) (σ j) :=
      (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun i _ ↦ (Equiv.sum_comp σ _).symm)
    rw [skeleton_eq_ofFn, skeleton_reorder, vcPairs_ofFn, vcPairs_ofFn, linearity_eq_sum,
      hσ fun i j ↦ if i < j ∧ decide (IsVowel (x.get (σ.symm i))) = true ∧
        decide (IsVowel (x.get (σ.symm j))) = false then 1 else 0]
    simp only [← sum_add_distrib, Equiv.symm_apply_apply]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    rcases lt_trichotomy (σ i) (σ j) with h | h | h
    · simp only [h, h.not_gt, true_and, and_false, ite_false, add_zero]
      split_ifs <;> simp_all
    · simp [σ.injective h]
    · simp only [h, h.not_gt, false_and, and_true, ite_false]
      split_ifs <;> simp_all
  have hp (b : Bool) : (skeleton (reorder x σ)).count b = n + 1 := by
    rw [← count_vccv b n, ← hx, skeleton_reorder, skeleton_eq_ofFn]
    exact (Equiv.Perm.ofFn_comp_perm σ.symm fun i ↦ decide (IsVowel (x.get i))).count_eq b
  have h₁ := (count_le_of_codaCount_eq_zero h).2 (by rw [hp, hp])
  have h₂ := vcPairs_vccv n
  rw [hp] at h₁
  rw [hx] at hle
  omega

private theorem codaCount_eq_zero_iff {s : List Bool} :
    codaCount s = 0 ↔ ∀ i, s[i]? = some false → s[i + 1]? = some true := by
  induction s with
  | nil => simp [codaCount]
  | cons a s ih =>
    rw [codaCount, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h₀, h⟩ (_ | i)
      · cases a <;> simp_all [List.head?_eq_getElem?]
      · simpa using h i
    · intro h
      refine ⟨?_, fun i ↦ by simpa using h (i + 1)⟩
      have := h 0
      cases a <;> simp_all [List.head?_eq_getElem?]

private theorem vccv_getElem? (n i : ℕ) : (vccv n)[i]? =
    if i < 2 * n then some (decide (i % 2 = 0))
    else if i = 2 * n then some false else if i = 2 * n + 1 then some true else none := by
  induction n generalizing i with
  | zero => rcases i with _ | _ | i <;> simp [vccv]
  | succ n ih =>
    rcases i with _ | _ | i
    · simp [vccv]
    · simp [vccv]; omega
    · have h : (i + 1 + 1) % 2 = i % 2 := by omega
      simp only [vccv, List.getElem?_cons_succ, ih, h]
      split_ifs <;> first | rfl | omega

-- exchanging the two segments of each syllable VC
private theorem exists_reorder (hx : skeleton x = vccv n) :
    ∃ σ : Equiv.Perm (Fin x.length), noCoda (reorder x σ) = 0 ∧ linearity σ = n := by
  have hl : x.length = 2 * n + 2 := by
    have h₁ : (skeleton x).length = x.length := by simp [skeleton]
    have h₂ (n : ℕ) : (vccv n).length = 2 * n + 2 := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [vccv, List.length_cons, ih]; omega
    rw [← h₁, hx, h₂]
  let g (i : ℕ) : ℕ := if i < 2 * n then (if i % 2 = 0 then i + 1 else i - 1) else i
  have hg (i : ℕ) (hi : i < x.length) : g i < x.length := by grind
  have hgg : Function.Involutive fun i : Fin x.length ↦ (⟨g i, hg i i.2⟩ : Fin x.length) := by
    intro i; ext; grind
  have hσ : noCoda (reorder x hgg.toPerm) = 0 := by
    have key (i : ℕ) (hi : i < x.length) :
        (skeleton (reorder x hgg.toPerm))[i]? = (vccv n)[g i]? := by
      rw [skeleton_reorder, ← hx, skeleton_eq_ofFn, List.getElem?_ofFn, List.getElem?_ofFn]
      simp [hi, hg i hi]
    refine codaCount_eq_zero_iff.2 fun i hi ↦ ?_
    have hi' : i < x.length := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      simpa [skeleton, reorder] using this
    rw [key i hi', vccv_getElem?] at hi
    have : i + 1 < x.length := by grind
    rw [key _ this, vccv_getElem?]
    grind
  refine ⟨hgg.toPerm, hσ, (le_linearity hx hσ).antisymm' ?_⟩
  rw [linearity_eq_sum, ← Fintype.sum_prod_type', ← card_filter]
  refine (card_le_card_of_injOn (t := range n) (fun p ↦ p.1.1 / 2) ?_ ?_).trans_eq (card_range n)
  · rintro ⟨i, j⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.lt_def,
      Function.Involutive.coe_toPerm] at h
    simp only [coe_range, Set.mem_Iio]
    grind
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.lt_def,
      Function.Involutive.coe_toPerm] at h h' e
    simp only [Prod.mk.injEq, Fin.ext_iff]
    grind

private theorem noCoda_reorder_one : noCoda (reorder x 1) = noCoda x := by
  rw [noCoda, noCoda, skeleton_reorder, skeleton_eq_ofFn]
  rfl

variable {w : ReorderCon → ℝ}

private theorem penalty_reordering : Fintype.linearCombination ℕ w ((reordering x).marks () σ) =
    noCoda (reorder x σ) * w .noCoda + linearity σ * w .linearity := by
  have hu : (univ : Finset ReorderCon) = {.noCoda, .linearity} := rfl
  simp [Fintype.linearCombination_apply, hu, reordering]

-- a word of the shape of *apekto* has one coda, and every other candidate costs more
private theorem noCoda_le_one (hx : skeleton x = vccv n) : noCoda x ≤ 1 := by
  rw [noCoda, hx]
  cases n
  · simp [vccv, codaCount]
  · exact (codaCount_vccv _).le

/-- Weights set a bound of any size on reordering: for every `N`, some positive weighting removes
the coda of a word with `n` syllables VC before a final CV at the cost of `n` reversals if `n ≤ N`,
and leaves the word as it is if `N < n`. -/
theorem exists_reordering_bound (N : ℕ) : ∃ w : ReorderCon → ℝ, (∀ k, 0 < w k) ∧
    ∀ (x : Word) (n : ℕ), skeleton x = vccv n →
      if n ≤ N then ∀ σ ∈ (reordering x).weightedLanguage w (),
        noCoda (reorder x σ) = 0 ∧ linearity σ = n
      else (reordering x).weightedLanguage w () = {1} := by
  refine ⟨fun | .noCoda => N + 1 / 2 | .linearity => 1, ?_, fun x n hx ↦ ?_⟩
  · rintro (_ | _) <;> positivity
  split_ifs with h
  · intro σ hσ
    obtain ⟨τ, hτ, hτ'⟩ := exists_reorder hx
    have hle := (mem_argmin.1 hσ).2 τ (mem_univ _)
    rw [penalty_reordering, penalty_reordering, hτ, hτ'] at hle
    have hN : (n : ℝ) ≤ N := mod_cast h
    have hc : noCoda (reorder x σ) = 0 := by
      by_contra hc
      have h₁ : (1 : ℝ) ≤ noCoda (reorder x σ) := mod_cast Nat.one_le_iff_ne_zero.2 hc
      have h₂ : (0 : ℝ) ≤ linearity σ := Nat.cast_nonneg _
      push_cast at hle
      nlinarith
    refine ⟨hc, (le_linearity hx hc).antisymm' ?_⟩
    rw [hc] at hle
    simpa using hle
  · refine argmin_eq_singleton_iff.2 ⟨mem_univ _, fun σ _ hσ ↦ ?_⟩
    rw [penalty_reordering, penalty_reordering, noCoda_reorder_one, linearity_eq_zero_iff.2 rfl]
    have hN : (N : ℝ) + 1 ≤ n := mod_cast not_le.1 h
    have h₁ : (noCoda x : ℝ) ≤ 1 := mod_cast noCoda_le_one hx
    have h₀ : (0 : ℝ) ≤ noCoda x := Nat.cast_nonneg _
    have h₃ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    by_cases hc : noCoda (reorder x σ) = 0
    · have h₂ : (n : ℝ) ≤ linearity σ := mod_cast le_linearity hx hc
      simp only [hc]
      push_cast
      nlinarith
    · have h₂ : (1 : ℝ) ≤ noCoda (reorder x σ) := mod_cast Nat.one_le_iff_ne_zero.2 hc
      have h₄ : (1 : ℝ) ≤ linearity σ :=
        mod_cast Nat.one_le_iff_ne_zero.2 (linearity_eq_zero_iff.not.2 hσ)
      push_cast
      nlinarith

-- rankings remove the coda at any cost or at none
theorem language_reordering {m : ℕ} (r : Ranking.Enumeration ReorderCon m) :
    (∀ (x : Word) (n : ℕ), skeleton x = vccv n → ∀ σ ∈ (reordering x).language r (),
      noCoda (reorder x σ) = 0 ∧ linearity σ = n) ∨
    ∀ x : Word, (reordering x).language r () = {1} := by
  rcases trichotomous_of r.Dominates .noCoda .linearity with hr | hr | hr
  · refine .inl fun x n hx σ hσ ↦ ?_
    obtain ⟨τ, hτ, hτ'⟩ := exists_reorder hx
    have hle := (Ranking.Enumeration.mem_optimal_iff.1 hσ).2 τ (mem_univ _)
    have hc : noCoda (reorder x σ) = 0 := by
      by_contra hc
      refine hle.not_gt (Ranking.Enumeration.profile_lt_iff_exists_dominates.2
        ⟨.noCoda, by simpa [reordering, hτ] using Nat.pos_of_ne_zero hc, ?_⟩)
      rintro (_ | _) hj
      · simp [reordering, hτ] at hj
      · exact hr
    refine ⟨hc, (le_linearity hx hc).antisymm' (not_lt.1 fun hlt ↦ ?_)⟩
    refine hle.not_gt (Ranking.Enumeration.profile_lt_iff_exists_dominates.2
      ⟨.linearity, by simpa [reordering, hτ'] using hlt, ?_⟩)
    rintro (_ | _) hj
    · simp [reordering, hτ, hc] at hj
    · simp [reordering, hτ', hlt.not_gt] at hj
  · cases hr
  · refine .inr fun x ↦ Ranking.Enumeration.optimal_eq_singleton_iff_profile_lt.2
      ⟨mem_univ _, fun σ _ hσ ↦ Ranking.Enumeration.profile_lt_iff_exists_dominates.2
        ⟨.linearity, ?_, ?_⟩⟩
    · simpa [reordering, linearity_eq_zero_iff.2 rfl] using
        Nat.pos_of_ne_zero (linearity_eq_zero_iff.not.2 hσ)
    · rintro (_ | _) hj
      · exact hr
      · simp [reordering, linearity_eq_zero_iff.2 rfl] at hj

-- a single reversal that leaves a coda is worse than none
private theorem marks_one_le (hx : skeleton x = vccv n) (hn : 2 ≤ n)
    (hσ : σ ∈ (serialReordering x).gen ()) : noCoda x ≤ noCoda (reorder x σ) := by
  refine (noCoda_le_one hx).trans (Nat.one_le_iff_ne_zero.2 fun hc ↦ ?_)
  have := (le_linearity hx hc).trans (mem_filter.1 hσ).2
  omega

-- (35): where candidates reverse at most one pair, a word that needs two or more reversals to lose
-- its coda stays as it is under every positive weighting
theorem weightedLanguage_serialReordering (hw : ∀ k, 0 < w k) (hx : skeleton x = vccv n)
    (hn : 2 ≤ n) : (serialReordering x).weightedLanguage w () = {1} := by
  refine argmin_eq_singleton_iff.2
    ⟨by simp [serialReordering, linearity_eq_zero_iff.2 rfl], fun σ hσ hne ↦ ?_⟩
  change Fintype.linearCombination ℕ w ((reordering x).marks () 1) <
    Fintype.linearCombination ℕ w ((reordering x).marks () σ)
  rw [penalty_reordering, penalty_reordering, noCoda_reorder_one, linearity_eq_zero_iff.2 rfl]
  have h₁ : (noCoda x : ℝ) ≤ noCoda (reorder x σ) := mod_cast marks_one_le hx hn hσ
  have h₂ : (0 : ℝ) < linearity σ :=
    mod_cast Nat.pos_of_ne_zero (linearity_eq_zero_iff.not.2 hne)
  have := mul_le_mul_of_nonneg_right h₁ (hw .noCoda).le
  have := mul_pos h₂ (hw .linearity)
  simp only [Nat.cast_zero, zero_mul]
  linarith

-- and under every ranking
theorem language_serialReordering {m : ℕ} (r : Ranking.Enumeration ReorderCon m)
    (hx : skeleton x = vccv n) (hn : 2 ≤ n) : (serialReordering x).language r () = {1} := by
  refine Ranking.Enumeration.optimal_eq_singleton_iff_profile_lt.2
    ⟨by simp [serialReordering, linearity_eq_zero_iff.2 rfl], fun σ hσ hne ↦
      Ranking.Enumeration.profile_lt_iff_exists_dominates.2 ⟨.linearity, ?_, ?_⟩⟩
  · simpa [serialReordering, reordering, linearity_eq_zero_iff.2 rfl] using
      Nat.pos_of_ne_zero (linearity_eq_zero_iff.not.2 hne)
  · rintro (_ | _) hj
    · exact absurd hj (by
        simpa [serialReordering, reordering, noCoda_reorder_one] using marks_one_le hx hn hσ)
    · simp [serialReordering, reordering, linearity_eq_zero_iff.2 rfl] at hj

-- the words of (34) and the text below it
example : skeleton [.«e», .«k», .«t», .«o»] = vccv 1 := by decide +kernel

example : skeleton [.«a», .«p», .«e», .«k», .«t», .«o»] = vccv 2 := by decide +kernel

example : skeleton [.«i», .«d», .«a», .«p», .«e», .«k», .«t», .«o»] = vccv 3 := by decide +kernel

end Reordering

end Pater2009
