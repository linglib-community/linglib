module

public import Linglib.Morphology.Exponence.SubsetRule
public import Linglib.Morphology.Exponence.SupersetRule
public import Linglib.Morphology.Inflection.Paradigm.Basic
public import Linglib.Languages.German.Adjectives
public import Linglib.Languages.Slavic.Czech.Nouns
public import Studies.Blake1994
public import Linglib.Data.Wordlist.Caha2009
public import Linglib.Core.Combinatorics.SimpleGraph.Support
public import Linglib.Data.Languages
public import Linglib.Morphology.Word.UD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Grade
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Caha (2009): The Nanosyntax of Case

Universal Contiguity says that non-accidental case syncretism targets contiguous regions of a
sequence of cases that is the same in every language: nominative, accusative, genitive, dative,
instrumental, comitative. A paradigm is a function from the places of the sequence to forms, and
it is contiguous when each of its fibres, the sets of places that share a form, is an interval.
Of the $2^n - (n + 1)$ possible syncretisms of $n$ cases, $1 + 2 + \dots + (n - 1)$ are
contiguous.

Contiguity is what the Superset Principle generates. A lexical entry stores an initial span of
the sequence and spells out every case the span contains, the entry storing least winning; a
paradigm is spelled out in full by such a lexicon with no two entries alike in form exactly when
it is contiguous. Features that cross-classify the cases generate no such restriction: the
classes of two of them are not contiguous along any one order, and under the Elsewhere Condition
every set of cases is the syncretism of some paradigm.

The evidence formalized here is the Slavic declensions of chapter 8, each a column of one of the
tables. The order of the cases is a consequence of the syncretisms. We say that a syncretism is
replicated in a language when two different endings show it. The orders of the six cases along
which every replicated syncretism of Czech is contiguous, that of the accusative and the
instrumental aside, are the Slavic sequence, which has the prepositional between the genitive and
the dative, and its reverse. The Serbian tables, which have no exception, allow one more order
and its reverse, with the prepositional and the dative exchanged. That the cases lie on a line at
all is a consequence too: every graph on the six cases in which the contiguous columns' syncretisms
are connected has the lines of the Slavic sequence.

Of the 103 columns, 88 are contiguous along the Slavic sequence, and so generated. Fifteen are
not. Thirteen of them have a syncretism that the dissertation accounts for as a phonological
conflation of distinct underlying endings or as an accidental homophony of distinct entries. One
is a variant of a Ukrainian paradigm whose status it leaves open, and one is the Slovene 'lady',
whose accusative and instrumental coincide.

A conflation is a map on endings that is not injective, so that the image of a contiguous
paradigm need not be contiguous. The Czech adjectival endings are the pronominal endings with the
initial vowel lengthened, and lengthening merges *-em* with *-ím* and *-u* with *-ou*. An
underlying *-y* is *-i* after a Czech soft consonant, and an underlying *-ı* after a Ukrainian
one. A tone on the Slovene ending merges *-em* with *-im*. The accidental homophony of the Czech
'street' is between endings of two declensions, the pronominal one in the nominative and the
accusative and the nominal one in the other cases.

An entry spells out the smaller cases that have none of their own. A lexicon that loses its
entries for the prepositional therefore gives it the form of the dative, as in the innovative
Ukrainian adjectives, and one that loses its entries for the instrumental has no form for it.

The German language file gives a further test. The declensions of its determiners and adjectives are
contiguous along the first four places of the sequence, and the only other order of the four cases
along which they are is the reverse.

The summary of the Czech syncretisms lists the pairs of a case and the next case with its form in
some paradigm, and it calls non-accidental exactly the pairs that are adjacent. The literary
Czech noun paradigms of the tables are forms that the declension of the Czech language file gives
its nouns.

## Main definitions

* `sequence`, `slavicCase`: the Case sequence and the Slavic sequence
* `form`, `syncretism`: a paradigm's forms along the Slavic sequence, read from
  `Data/Wordlist/Caha2009`, and the places that share the form of a given one
* `IsReplicated`: a syncretism shown by two endings of a language
* `accounts`: the account of each paradigm with an offending syncretism
* `lengthen`, `soften`, `tone`: the phonological rules that conflate endings
* `Declines`: a noun of the Czech language file declining a paradigm of the tables at a place
* `germanCase`: the four German cases at their places of the sequence

## Implementation notes

* Two cells are syncretic when their forms are identical, whatever the tables shade. The Serbian
  prepositional and dative have the same ending throughout, and the one noun of the tables whose
  stress differs between them counts as distinguishing them.
* An order of the cases is an injective map from the places of the Slavic sequence to a linear
  order, and a syncretism is contiguous along it when no other case has a value between two of
  its values.
* The criterion of two markers is applied to Czech, whose tables segment the endings; many of the
  Slovene forms are printed whole.
* The data records the segmentation each table prints, and a cell has the number and gender that
  the column's heading states. Where the tables decline a word in two ways, the second
  paradigm's identifier ends in `_2`.

## TODO

* The conflation of the nominative and the instrumental plural of the Slovene 'traveller' is
  recorded and not derived. The evidence for it is a difference in tone and in the stem consonant
  of other nouns, whose paradigms the tables do not print.
* The accusative–instrumental syncretism of feminine singulars is accounted for as an accidental
  homophony on the paradigm of 'this'; whether the account is meant to cover 'lady' as well is
  not settled by the text, and the paradigm is listed without an account.

## References

* [caha-2009]
* [blake-1994]
* [short-1993-czech]
* [komarek-etal-1986]
-/

@[expose] public section

namespace Caha2009

open CLDF.Wordlist (Paradigm)
open Wordlist Morphology

/-! ### The Case sequence -/

/-- `sequence` is the Case sequence (10b): nominative, accusative, genitive, dative,
instrumental, comitative. -/
def sequence : Fin 6 → Case := ![.nom, .acc, .gen, .dat, .inst, .com]

-- (48)
theorem exists_position_lt {i j : Fin 6} (h : i < j) :
    ∃ p q, Blake1994.position (sequence i) = some p ∧ Blake1994.position (sequence j) = some q ∧
      p < q := by
  revert i j; decide

/-! ### The Slavic tables

Caha's paradigms are the columns of the tables of chapter 8, read from `Data/Wordlist/Caha2009`
with the segmentation and the locator each table prints. A paradigm's form at a place of the
Slavic sequence is its form in the cell of that case. -/

/-- `slavicCase i` is the case at the place `i` of the Slavic sequence, (6) for Russian and (13)
for Slovene: nominative, accusative, genitive, prepositional, dative, instrumental, the
prepositional as the locative. -/
def slavicCase : Fin 6 → Case := ![.nom, .acc, .gen, .loc, .dat, .inst]

/-- The row of the paradigm `p` at the place `i` of the Slavic sequence, the one in a cell of
that case. -/
def row (p : Paradigm Wordlist.Cell) (i : Fin 6) : Option (CLDF.Wordlist.Form Wordlist.Cell) :=
  p.forms.find? (·.cell.features.case.bind Case.fromUD = ↑(slavicCase i))

/-- `form p i` is the form the paradigm `p` gives the case at the place `i` of the Slavic
sequence. -/
def form (p : Paradigm Wordlist.Cell) : Morphology.Paradigm 6 String := fun i ↦
  ((row p i).map (·.form)).getD ""

/-- `ending p i` is the ending that the table segments off the form of `p` at the place `i`, its
morphs after the first, none where the form is printed whole. -/
def ending (p : Paradigm Wordlist.Cell) : Morphology.Paradigm 6 (List String) := fun i ↦
  ((row p i).map (·.morphs.tail)).getD []

/-- `stem p i` is the stem that the table segments off the form of `p` at the place `i`, its first
morph. -/
def stem (p : Paradigm Wordlist.Cell) : Morphology.Paradigm 6 String := fun i ↦
  ((row p i).bind (·.morphs.head?)).getD ""

-- every paradigm of the tables has a row at each place of the sequence
theorem isSome_row : ∀ p ∈ Wordlist.paradigms, ∀ i, (row p i).isSome := by
  decide +kernel

/-- `number p` is the number of the paradigm's cells. -/
def number (p : Paradigm Wordlist.Cell) : Option Number :=
  p.forms.head?.bind fun f ↦ f.cell.features.number.bind Number.fromUD

/-! ### Contiguity -/

/-- `syncretism p i` is the set of places at which the paradigm `p` has the form it has at `i`. -/
def syncretism (p : Paradigm Wordlist.Cell) (i : Fin 6) : Finset (Fin 6) :=
  {j | form p j = form p i}

theorem coe_syncretism (p : Paradigm Wordlist.Cell) (i : Fin 6) :
    (syncretism p i : Set (Fin 6)) = form p ⁻¹' {form p i} := by
  ext j; simp [syncretism]

theorem isContiguous_form_iff (p : Paradigm Wordlist.Cell) :
    IsContiguous (form p) ↔ ∀ i, (syncretism p i : Set (Fin 6)).OrdConnected := by
  simp only [isContiguous_iff_ordConnected_preimage_apply, coe_syncretism]

/-- An offending syncretism is accounted for as a phonological conflation of distinct forms or as
an accidental homophony of distinct lexical entries. -/
inductive Account
  | conflation
  | accidental
  deriving DecidableEq, Repr

/-- `accounts` pairs each paradigm that has an account with the account. -/
def accounts : List (Paradigm Wordlist.Cell × Account) :=
  [(slv_ta_n.paradigm, .conflation), (slv_potnik_pl.paradigm, .conflation),
    (slv_ta_f.paradigm, .accidental), (ukr_bezkrajij_msg_2.paradigm, .conflation),
    (ces_ulice_sg.paradigm, .accidental), (ces_muz_pl.paradigm, .conflation),
    (ces_dobry_fsg.paradigm, .conflation), (ces_vetsi_msg.paradigm, .conflation),
    (ces_vetsi_nsg.paradigm, .conflation), (ces_vul_pl.paradigm, .conflation),
    (ces_hoch_pl.paradigm, .conflation), (ces_hoch_pl_2.paradigm, .conflation),
    (ces_kluk_pl.paradigm, .conflation)]

/-- `offenders` lists the paradigms with an account, the Ukrainian variant of 'region' whose
status is left open (70), and the Slovene 'lady' of (16), whose accusative and instrumental are
both *gospó*. -/
def offenders : List (Paradigm Wordlist.Cell) :=
  accounts.map Prod.fst ++ [ukr_kraj_sg_2.paradigm, slv_gospa_sg.paradigm]

theorem not_isContiguous_iff :
    ∀ p ∈ Wordlist.paradigms, ¬ IsContiguous (form p) ↔ p ∈ offenders := by
  decide +kernel

/-- The paradigms of the tables that some lexicon of entries with distinct forms, each storing an
initial span of the sequence, spells out in full are all of them but the offenders. -/
theorem generable_form_iff {p : Paradigm Wordlist.Cell} (hp : p ∈ Wordlist.paradigms) :
    SupersetRule.Generable (form p) ↔ p ∉ offenders :=
  (SupersetRule.isContiguous_iff_generable _).symm.trans
    (not_iff_comm.1 (not_isContiguous_iff p hp)).symm

/-! ### The number of contiguous syncretisms

A syncretism is a set of at least two cases. Of the $2^n - (n + 1)$ syncretisms of $n$ cases,
$1 + 2 + \dots + (n - 1)$ are contiguous, (7): of the 57 of six cases, 15 (21). -/

section Counting

open Finset

theorem card_syncretisms (n : ℕ) : #{s : Finset (Fin n) | 1 < #s} + (n + 1) = 2 ^ n := by
  have h : ({s : Finset (Fin n) | ¬ 1 < #s} : Finset _) =
      powersetCard 0 univ ∪ powersetCard 1 univ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
    omega
  have hc : #({s : Finset (Fin n) | ¬ 1 < #s} : Finset _) = n + 1 := by
    rw [h, card_union_of_disjoint (disjoint_left.2 fun s h₀ h₁ ↦ by
      simp only [mem_powersetCard] at h₀ h₁; omega)]
    simp [add_comm]
  rw [← hc, card_filter_add_card_filter_not]
  simp

theorem card_ordConnected (n : ℕ) :
    #{s : Finset (Fin n) | 1 < #s ∧ (s : Set (Fin n)).OrdConnected} = ∑ i ∈ range n, i := by
  have h : ({s : Finset (Fin n) | 1 < #s ∧ (s : Set (Fin n)).OrdConnected} : Finset _) =
      (univ.sigma fun b : Fin n ↦ Iio b).image fun x ↦ Icc x.2 x.1 := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_sigma, mem_Iio, Sigma.exists]
    refine ⟨fun ⟨hs, hc⟩ ↦ ?_, ?_⟩
    · have hne : s.Nonempty := card_pos.1 (by omega)
      refine ⟨s.max' hne, s.min' hne, min'_lt_max'_of_card s hs, ?_⟩
      ext x
      exact ⟨fun hx ↦ hc.out (min'_mem _ _) (max'_mem _ _) (by simpa using hx),
        fun hx ↦ mem_Icc.2 ⟨min'_le _ _ hx, le_max' _ _ hx⟩⟩
    · rintro ⟨b, a, hab, rfl⟩
      exact ⟨one_lt_card.2 ⟨a, by simp [hab.le], b, by simp [hab.le], hab.ne⟩,
        by simpa using Set.ordConnected_Icc⟩
  rw [h, card_image_of_injOn, card_sigma]
  · simp [Fin.sum_univ_eq_sum_range (fun i ↦ i) n]
  · rintro ⟨b, a⟩ hx ⟨d, c⟩ hy hxy
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, mem_Iio, true_and] at hx hy hxy
    have h := Finset.ext_iff.1 hxy
    have h₁ := (h a).1 (by simp [hx.le])
    have h₂ := (h b).1 (by simp [hx.le])
    have h₃ := (h c).2 (by simp [hy.le])
    have h₄ := (h d).2 (by simp [hy.le])
    rw [mem_Icc] at h₁ h₂ h₃ h₄
    obtain rfl := h₁.1.antisymm h₃.1
    obtain rfl := h₂.2.antisymm h₄.2
    rfl

end Counting

/-! ### The order of the cases

Contiguity is relative to an order of the cases, and the syncretisms determine the order. A
syncretism counts as non-accidental in a language when at least two of its markers show it, (2),
a condition that mentions no order. The orders are the injective maps `f` from the places of the
Slavic sequence to a linear order. -/

section Order

variable {β : Type*} [LinearOrder β] {f : Fin 6 → β}

theorem exists_castSucc_succ_of_covBy {n : ℕ} (i j : Fin (n + 1)) (hij : i ⋖ j) :
    ∃ k : Fin n, k.castSucc = i ∧ k.succ = j := by
  have h := Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 hij)
  exact ⟨⟨i, by omega⟩, rfl, Fin.ext h⟩

theorem strictMono_or_strictAnti_of_pairs {n : ℕ} {f : Fin (n + 1) → β} (hf : f.Injective)
    (h : ∀ i : Fin n,
      (({i.castSucc, i.succ} : Finset (Fin (n + 1))) : Set (Fin (n + 1))).OrdConnectedAlong f) :
    StrictMono f ∨ StrictAnti f := by
  refine (Set.strictMono_or_strictAnti_iff_ordConnectedAlong hf).2 fun i j hij ↦ ?_
  obtain ⟨k, rfl, rfl⟩ := exists_castSucc_succ_of_covBy i j hij
  simpa using h k

/-- `IsReplicated l s` says that at least two different endings of the language `l` have `s` as
the set of places where they occur in a paradigm. -/
def IsReplicated (l : Glottocode) (s : Finset (Fin 6)) : Prop :=
  ∃ p ∈ Wordlist.paradigms, p.lexeme.languageId = l ∧ ∃ i, syncretism p i = s ∧
    ∃ q ∈ Wordlist.paradigms, q.lexeme.languageId = l ∧ ∃ j, syncretism q j = s ∧
      ending p i ≠ ending q j

instance (l : Glottocode) (s : Finset (Fin 6)) : Decidable (IsReplicated l s) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

-- p. 267: the one exception among the Czech syncretisms is that of accusative and instrumental
theorem IsReplicated.ordConnected {s : Finset (Fin 6)} (h : IsReplicated .czech s)
    (hs : s ≠ {1, 5}) : (s : Set (Fin 6)).OrdConnected := by
  have key : ∀ p ∈ Wordlist.paradigms, p.lexeme.languageId = .czech → ∀ i,
      (syncretism p i : Set (Fin 6)).OrdConnected ∨ syncretism p i = {1, 5} ∨
        ∀ q ∈ Wordlist.paradigms, q.lexeme.languageId = .czech → ∀ j,
          syncretism q j = syncretism p i → ending p i = ending q j := by
    decide +kernel
  obtain ⟨p, hp, hpl, i, rfl, q, hq, hql, j, hj, hne⟩ := h
  exact ((key p hp hpl i).resolve_right fun h ↦ h.elim hs fun h ↦ hne (h q hq hql j hj))

theorem isReplicated_czech : IsReplicated .czech {1, 5} ∧
    ∀ s ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 4}, {2, 3, 4, 5}} : Finset (Finset (Fin 6))),
      IsReplicated .czech s := by
  decide +kernel

/-- The orders of the cases along which every replicated syncretism of Czech is contiguous, that
of the accusative and the instrumental aside, are the Slavic sequence and its reverse. -/
theorem ordConnectedAlong_isReplicated_iff (hf : f.Injective) :
    (∀ s, IsReplicated .czech s → s ≠ {1, 5} → (s : Set (Fin 6)).OrdConnectedAlong f) ↔
      StrictMono f ∨ StrictAnti f := by
  refine ⟨fun h ↦ strictMono_or_strictAnti_of_pairs hf ?_, fun hf s hs hne ↦ hf.elim
    (fun hf ↦ (Set.ordConnectedAlong_iff_of_strictMono hf).2 (hs.ordConnected hne))
    fun hf ↦ (Set.ordConnectedAlong_iff_of_strictAnti hf).2 (hs.ordConnected hne)⟩
  have hr := isReplicated_czech.2
  have h₀₁ := h {0, 1} (hr _ (by decide)) (by decide)
  have h₁₂ := h {1, 2} (hr _ (by decide)) (by decide)
  have h₂₃ := h {2, 3} (hr _ (by decide)) (by decide)
  have h₃₄ := h {3, 4} (hr _ (by decide)) (by decide)
  have h₂₅ := h {2, 3, 4, 5} (hr _ (by decide)) (by decide)
  have h₄₅ : (({4, 5} : Finset (Fin 6)) : Set (Fin 6)).OrdConnectedAlong f := by
    have h (i j : Fin 6) (hij : i ≠ j) := hf.ne hij
    simp [Set.ordConnectedAlong_iff, Fin.forall_fin_succ] at h h₀₁ h₁₂ h₂₃ h₃₄ h₂₅ ⊢
    grind
  intro i
  fin_cases i
  exacts [h₀₁, h₁₂, h₂₃, h₃₄, h₄₅]

theorem exists_syncretism_eq_pair : ∀ i : Fin 5, ∃ p ∈ Wordlist.paradigms, p ∉ offenders ∧
    syncretism p i.castSucc = {i.castSucc, i.succ} := by
  decide +kernel

-- the orders along which every paradigm of the Slavic tables but the offenders is contiguous
theorem ordConnectedAlong_syncretism_iff (hf : f.Injective) :
    (∀ p ∈ Wordlist.paradigms, p ∉ offenders → ∀ i,
      (syncretism p i : Set (Fin 6)).OrdConnectedAlong f) ↔ StrictMono f ∨ StrictAnti f := by
  refine ⟨fun h ↦ strictMono_or_strictAnti_of_pairs hf fun i ↦ ?_, fun hf p hp hpo i ↦ ?_⟩
  · obtain ⟨p, hp, hpo, hs⟩ := exists_syncretism_eq_pair i
    exact hs ▸ h p hp hpo i.castSucc
  · have := (isContiguous_form_iff p).1 (not_not.1 (mt (not_isContiguous_iff p hp).1 hpo)) i
    exact hf.elim (fun hf ↦ (Set.ordConnectedAlong_iff_of_strictMono hf).2 this)
      fun hf ↦ (Set.ordConnectedAlong_iff_of_strictAnti hf).2 this

/-- The Slavic sequence, as the graph that joins each case to the next, is the least graph on the
cases in which the cases of every syncretism of the paradigms but the offenders are connected. That
the cases lie on a line is not assumed: every such graph has the lines of the sequence. -/
theorem isLeast_hasse_syncretism :
    IsLeast {G : SimpleGraph (Fin 6) | G.IsSupport
      {s | ∃ p ∈ Wordlist.paradigms, p ∉ offenders ∧ ∃ i, (syncretism p i : Set (Fin 6)) = s}}
      (SimpleGraph.hasse (Fin 6)) := by
  refine SimpleGraph.isLeast_isSupport_hasse_iff.2 ⟨?_, fun i j hij ↦ ?_⟩
  · rintro _ ⟨p, hp, hpo, i, rfl⟩
    exact ⟨⟨i, by simp [syncretism]⟩,
      (isContiguous_form_iff p).1 (not_not.1 (mt (not_isContiguous_iff p hp).1 hpo)) i⟩
  · obtain ⟨k, rfl, rfl⟩ := exists_castSucc_succ_of_covBy i j hij
    obtain ⟨p, hp, hpo, hs⟩ := exists_syncretism_eq_pair k
    exact ⟨p, hp, hpo, k.castSucc, by simp [hs]⟩

-- (7), p. 237: the Serbian tables have five syncretisms of two or more cases, contiguous both
-- along the Slavic sequence and with the prepositional and the dative exchanged
theorem syncretism_serbian :
    (∀ s ∈ ({{0, 1}, {1, 2}, {3, 4}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 6))),
      ∃ p ∈ Wordlist.paradigms, p.lexeme.languageId = .serbianCroatianBosnian ∧
        ∃ i, syncretism p i = s) ∧
    ∀ p ∈ Wordlist.paradigms, p.lexeme.languageId = .serbianCroatianBosnian → ∀ i,
      (syncretism p i : Set (Fin 6)).OrdConnected ∧
        ((syncretism p i).map (Equiv.swap 3 4).toEmbedding : Set (Fin 6)).OrdConnected := by
  decide +kernel

-- (7), p. 237: Serbian leaves the order of the prepositional and the dative open, and no other
theorem ordConnectedAlong_serbian_iff (hf : f.Injective) :
    (∀ p ∈ Wordlist.paradigms, p.lexeme.languageId = .serbianCroatianBosnian → ∀ i,
      (syncretism p i : Set (Fin 6)).OrdConnectedAlong f) ↔
      (StrictMono f ∨ StrictAnti f) ∨
        StrictMono (f ∘ Equiv.swap 3 4) ∨ StrictAnti (f ∘ Equiv.swap 3 4) := by
  constructor
  · intro h
    have hs := fun s hs ↦
      let ⟨p, hp, hpl, i, hi⟩ := syncretism_serbian.1 s hs
      hi ▸ h p hp hpl i
    have h₀₁ := hs {0, 1} (by decide)
    have h₁₂ := hs {1, 2} (by decide)
    have h₃₄ := hs {3, 4} (by decide)
    have h₂₄ := hs {2, 3, 4} (by decide)
    have h₃₅ := hs {3, 4, 5} (by decide)
    have key : (({2, 3} : Finset (Fin 6)) : Set (Fin 6)).OrdConnectedAlong f ∧
          (({4, 5} : Finset (Fin 6)) : Set (Fin 6)).OrdConnectedAlong f ∨
        (({2, 4} : Finset (Fin 6)) : Set (Fin 6)).OrdConnectedAlong f ∧
          (({3, 5} : Finset (Fin 6)) : Set (Fin 6)).OrdConnectedAlong f := by
      have h (i j : Fin 6) (hij : i ≠ j) := hf.ne hij
      simp [Set.ordConnectedAlong_iff, Fin.forall_fin_succ] at h h₀₁ h₁₂ h₂₄ h₃₄ h₃₅ ⊢
      grind
    refine key.imp (fun ⟨h₂₃, h₄₅⟩ ↦ strictMono_or_strictAnti_of_pairs hf fun i ↦ ?_)
      fun ⟨h₂₄, h₃₅⟩ ↦ strictMono_or_strictAnti_of_pairs (hf.comp (Equiv.injective _)) fun i ↦
        (Set.ordConnectedAlong_comp_equiv _).2 ?_
    · fin_cases i
      exacts [h₀₁, h₁₂, h₂₃, h₃₄, h₄₅]
    · rw [← Equiv.coe_toEmbedding, ← Finset.coe_map]
      fin_cases i
      exacts [h₀₁, h₁₂, h₂₄, Finset.pair_comm (3 : Fin 6) 4 ▸ h₃₄, h₃₅]
  · intro h p hp hpl i
    obtain ⟨h₁, h₂⟩ := syncretism_serbian.2 p hp hpl i
    rcases h with (h | h) | h
    · exact (Set.ordConnectedAlong_iff_of_strictMono h).2 h₁
    · exact (Set.ordConnectedAlong_iff_of_strictAnti h).2 h₁
    · have h₃ : ((Equiv.swap 3 4 : Equiv.Perm (Fin 6)) ''
          (syncretism p i : Set (Fin 6))).OrdConnectedAlong (f ∘ Equiv.swap 3 4) := by
        rw [Finset.coe_map] at h₂
        exact h.elim (fun h ↦ (Set.ordConnectedAlong_iff_of_strictMono h).2 h₂)
          fun h ↦ (Set.ordConnectedAlong_iff_of_strictAnti h).2 h₂
      have := (Set.ordConnectedAlong_comp_equiv (Equiv.swap 3 4 : Equiv.Perm (Fin 6))).2 h₃
      simpa [Function.comp_assoc, Function.comp_def] using this

end Order

/-! ### German

The declensions here are the German language file's, and the tables of chapter 8 are Slavic, so
this is a test of the sequence and not evidence the chapter gives for it. -/

section German

/-- `germanCase i` is the German case at the place `i` of the Case sequence. -/
def germanCase : Fin 4 → German.Case := ![.nom, .acc, .gen, .dat]

theorem label_germanCase (i : Fin 4) : (germanCase i).label = sequence (i.castLE (by decide)) := by
  revert i; decide

/-- The German declensions are contiguous along the Case sequence. -/
theorem isContiguous_german :
    ∀ d ∈ German.declensions, ∀ x, IsContiguous (d x ∘ germanCase) := by
  decide +kernel

theorem exists_german_eq_pair : ∀ i : Fin 3, ∃ d ∈ German.declensions, ∃ x, ∀ j,
    d x (germanCase j) = d x (germanCase i.castSucc) ↔
      j ∈ ({i.castSucc, i.succ} : Finset (Fin 4)) := by
  decide +kernel

/-- The orders of the four cases along which every syncretism of the German declensions is
contiguous are the Case sequence and its reverse. -/
theorem ordConnectedAlong_german_iff {β : Type*} [LinearOrder β] {f : Fin 4 → β}
    (hf : f.Injective) :
    (∀ d ∈ German.declensions, ∀ x i,
      {j | d x (germanCase j) = d x (germanCase i)}.OrdConnectedAlong f) ↔
      StrictMono f ∨ StrictAnti f := by
  refine ⟨fun h ↦ strictMono_or_strictAnti_of_pairs hf fun i ↦ ?_, fun hf d hd x i ↦ ?_⟩
  · obtain ⟨d, hd, x, hx⟩ := exists_german_eq_pair i
    exact (Set.ext hx : {j | _} = _) ▸ h d hd x i.castSucc
  · have := (isContiguous_iff_ordConnected_preimage_apply _).1 (isContiguous_german d hd x) i
    exact hf.elim (fun hf ↦ (Set.ordConnectedAlong_iff_of_strictMono hf).2 this)
      fun hf ↦ (Set.ordConnectedAlong_iff_of_strictAnti hf).2 this

end German

/-! ### Cross-classification

Were cases bundles of features that cross-classify, with a syncretism the class of cases sharing a
feature's value, no order would make all syncretisms contiguous, (27), (28). With the Elsewhere
Condition such a system has no contiguity at all, (29), (30): an elsewhere entry realizes any set
of cases, and an entry for each of the others realizes the rest. -/

section CrossClassification

variable {K : Type*} [DecidableEq K]

theorem not_ordConnectedAlong_feature {β : Type*} [LinearOrder β] {k l : K} (h : k ≠ l)
    (f : (K → Bool) → β) :
    ¬ ((∀ v, {c : K → Bool | c k = v}.OrdConnectedAlong f) ∧
      ∀ v, {c : K → Bool | c l = v}.OrdConnectedAlong f) :=
  Set.not_ordConnectedAlong_of_surjective f fun ⟨x, y⟩ ↦
    ⟨fun m ↦ if m = k then x else y, by simp [h.symm]⟩

variable [Fintype K]

/-- `bundle c` is the set of valued features of the case `c`. -/
def bundle (c : K → Bool) : Finset (K × Bool) := Finset.univ.image fun k ↦ (k, c k)

/-- Any set of cases that are bundles of cross-classifying features is the syncretism of some
paradigm, realized by a rule set with distinct exponents under the Elsewhere Condition. -/
theorem exists_realize_bundle_eq [Nonempty K] (S : Finset (K → Bool)) :
    ∃ v : RuleSet (SubsetRule (Finset (K × Bool)) (Option (K → Bool))), v.Antihomophonous ∧
      ∀ c, v.realize SubsetRule.card (bundle c) = some (if c ∈ S then none else some c) := by
  refine SubsetRule.exists_realize_eq_of_le_imp_eq (b := none) (grade_strictMono (𝕆 := ℕ))
    (fun c d h ↦ funext fun k ↦ ?_) (fun c h ↦ ?_) fun c d ↦ by split_ifs <;> simp_all
  · obtain ⟨_, -, hk⟩ := Finset.mem_image.1
      (h (Finset.mem_image_of_mem (fun k ↦ (k, c k)) (Finset.mem_univ k)))
    obtain ⟨rfl, hk⟩ := Prod.ext_iff.1 hk
    exact hk.symm
  · simp [bundle] at h

end CrossClassification

/-! ### The loss of an entry

An entry for a case spells out the smaller cases that have no entry of their own. Serbian has no
entry for the prepositional, which takes the form of the dative, (8). In Ukrainian the adjectival
prepositional in *-im* gives way to the *-omu* of the dative: that is the paradigm left by the
loss of the entry for the prepositional, where the loss of the entry for the instrumental would
leave the instrumental without a form. -/

section Loss

variable {E : Type*} {v : RuleSet (SupersetRule (Fin 6) E)}

theorem spellout_prep_eq_dat (h : ∀ e ∈ v, e.stored ≠ 3) :
    SupersetRule.spellout v 3 = SupersetRule.spellout v 4 :=
  SupersetRule.spellout_eq_of_covBy ⟨by decide, by decide⟩ h

-- the prepositional and the dative of the singular of (9) differ in stress
theorem prep_eq_dat_serbian : ∀ p ∈ Wordlist.paradigms,
    p.lexeme.languageId = .serbianCroatianBosnian →
      (form p 3 = form p 4 ↔ p ≠ srp_grad_sg.paradigm) := by
  decide +kernel

/-- A lexicon that spells out the Ukrainian hard adjective with the prepositional *-im* spells
out the variant with the prepositional *-omu* once it has lost the entries for the
prepositional. -/
theorem spellout_velykyj {v : RuleSet (SupersetRule (Fin 6) (List String))}
    (h : ∀ i, SupersetRule.spellout v i = some (ending ukr_velykyj_msg_2.paradigm i)) (i : Fin 6) :
    SupersetRule.spellout (v.filter (·.stored ≠ 3)) i =
      some (ending ukr_velykyj_msg.paradigm i) := by
  have hi : i = 3 ∨ ending ukr_velykyj_msg_2.paradigm i ≠ ending ukr_velykyj_msg_2.paradigm 3 ∧
      ending ukr_velykyj_msg.paradigm i = ending ukr_velykyj_msg_2.paradigm i := by
    revert i; decide +kernel
  obtain rfl | ⟨hi, he⟩ := hi
  · rw [SupersetRule.spellout_filter_stored_ne_self (c' := 4) ⟨by decide, by decide⟩, h]
    decide +kernel
  · rw [SupersetRule.spellout_filter_stored_ne (.inr (by simpa [h] using hi)), h, he]

theorem spellout_ins_eq_none :
    SupersetRule.spellout (v.filter (·.stored ≠ 5)) 5 = none :=
  SupersetRule.spellout_filter_stored_ne_of_isMax isMax_top

end Loss

/-! ### Adjectival lengthening

The adjectival inflection of Czech is the pronominal ending with its initial vowel lengthened,
(59). Lengthening is not injective: it sends the prepositional *-em* and the instrumental *-ím*
of the pronominal declension to one ending, and the accusative *-u* and the instrumental *-ou*
of the feminine to one. The adjectival paradigms with a syncretism of non-adjacent cases are
images under lengthening of pronominal paradigms that have none. -/

/-- `lengthen e` is the ending `e` with its initial vowel lengthened: *a* to *á*, *u* to *ou*, and
*e* and *i* to *í*, the lengthening of *e* being accompanied by raising. A long vowel is
unchanged. -/
def lengthen (e : String) : String :=
  match e.toList with
  | 'a' :: r => String.ofList ('á' :: r)
  | 'e' :: r => String.ofList ('í' :: r)
  | 'i' :: r => String.ofList ('í' :: r)
  | 'u' :: r => String.ofList ('o' :: 'u' :: r)
  | _ => e

/-- An ending with the initial vowel of its first morph lengthened. -/
def lengthenEnding : List String → List String
  | [] => []
  | e :: r => lengthen e :: r

-- the endings of the neuter comparative are the lengthened endings of 'it', (58), those of the
-- feminine 'good' the lengthened endings of 'that', note 26, and those of the neuter plural
-- comparative the lengthened endings of 'they', (63), (64), outside the nominative, where the
-- pronouns are suppletive
theorem ending_eq_lengthen :
    (∀ i, i ≠ 0 → ending ces_vetsi_nsg.paradigm i = lengthenEnding (ending ces_ono.paradigm i)) ∧
      (∀ i, ending ces_dobry_fsg.paradigm i = lengthenEnding (ending ces_ta.paradigm i)) ∧
      ∀ i, i ≠ 0 →
        ending ces_vetsi_npl.paradigm i = lengthenEnding (ending ces_ona_npl.paradigm i) := by
  decide +kernel

-- the pronominal paradigms are contiguous, and lengthening merges two of their endings
theorem isContiguous_pronominal :
    IsContiguous (form ces_ono.paradigm) ∧ IsContiguous (form ces_ta.paradigm) ∧
      IsContiguous (form ces_ona_npl.paradigm) := by
  decide +kernel

theorem lengthen_conflates :
    lengthen "em" = lengthen "ím" ∧ lengthen "u" = lengthen "ou" := by
  decide +kernel

-- (62): the possessive takes the pronominal endings without lengthening, and its prepositional
-- and instrumental differ
theorem ending_nase :
    (∀ i, i ≠ 0 → ending ces_nase_nsg.paradigm i = ending ces_ono.paradigm i) ∧
      ending ces_nase_nsg.paradigm 3 ≠ ending ces_nase_nsg.paradigm 5 := by
  decide +kernel

/-! ### Vowels after a soft consonant

An underlying *-y* is *-i* after a soft consonant. The process is seen where one declension has
stems of both kinds, (31), and it makes the instrumental plural *-y* of the masculines the same
as the nominative plural *-i* after a soft stem, (32). The two endings stay apart after a hard
stem, (35), and the instrumental plural in *-i* is found only after a soft one, (33). Likewise a
Ukrainian *ı* is *i* after a soft consonant, which makes the instrumental *-ım* of the adjectives
the same as the variant prepositional *-im* after a soft stem, (71), and not after a hard one,
(72). -/

/-- The soft consonants of Czech, after which *y* is *i*. The Ukrainian soft stem of the tables
ends in *j*, which is soft in both languages. -/
def softConsonants : List Char := ['ž', 'š', 'č', 'ř', 'c', 'j', 'ď', 'ť', 'ň']

/-- A stem is soft when it ends in a soft consonant. -/
def IsSoft (stem : String) : Prop :=
  match stem.toList.getLast? with
  | some c => c ∈ softConsonants
  | none => False

instance : DecidablePred IsSoft := fun stem ↦ by
  unfold IsSoft; split <;> infer_instance

/-- `soften stem e` is the ending `e` after `stem`: an initial *y*, or Ukrainian *ı*, is *i* after
a soft stem. -/
def soften (stem : String) : List String → List String
  | [] => []
  | e :: r =>
    (if IsSoft stem then
      match e.toList with
      | 'y' :: t | 'ı' :: t => String.ofList ('i' :: t)
      | _ => e
    else e) :: r

-- the endings of *Míša* are those of *vila* after its soft stem, (31), and the instrumental plural
-- of *muž* and of *stroj* is that of *vůl* after theirs, (32), (36)
theorem ending_eq_soften :
    (∀ i, ending ces_misa_sg.paradigm i =
        soften (stem ces_misa_sg.paradigm i) (ending ces_vila_sg.paradigm i)) ∧
      ∀ p ∈ [ces_muz_pl.paradigm, ces_stroj_pl.paradigm],
        ending p 5 = soften (stem p 5) (ending ces_vul_pl.paradigm 5) := by
  decide +kernel

-- after a soft stem the nominative and instrumental plural endings fall together, and after a
-- hard one they do not
theorem soften_conflates :
    soften "muž" ["y"] = soften "muž" ["i"] ∧ soften "vol" ["y"] ≠ soften "vol" ["i"] := by
  decide +kernel

-- the paradigm of *muž* with the instrumental plural of *vůl* is contiguous
theorem isContiguous_muz_underlying :
    IsContiguous
      (Function.update (ending ces_muz_pl.paradigm) 5 (ending ces_vul_pl.paradigm 5)) := by
  decide +kernel

-- (33): in the Czech plural paradigms of the tables, an instrumental in *-i* follows a soft stem
theorem isSoft_of_ins_i :
    ∀ p ∈ Wordlist.paradigms, p.lexeme.languageId = .czech → number p = some .plural →
      ending p 5 = ["i"] → IsSoft (stem p 5) := by
  decide +kernel

-- (34): a nominative plural in *-i* follows a stem that is not soft
theorem nom_i_not_isSoft :
    ending ces_vul_pl.paradigm 0 = ["i"] ∧ ¬ IsSoft (stem ces_vul_pl.paradigm 0) := by
  decide +kernel

-- (71), (72): the endings of the soft adjective are those of the hard one after its stem, in both
-- variants, and the hard paradigms are contiguous
theorem ending_bezkrajij :
    (∀ i, ending ukr_bezkrajij_msg.paradigm i =
        soften (stem ukr_bezkrajij_msg.paradigm i) (ending ukr_velykyj_msg.paradigm i)) ∧
      (∀ i, ending ukr_bezkrajij_msg_2.paradigm i =
        soften (stem ukr_bezkrajij_msg_2.paradigm i) (ending ukr_velykyj_msg_2.paradigm i)) ∧
      IsContiguous (form ukr_velykyj_msg.paradigm) ∧
      IsContiguous (form ukr_velykyj_msg_2.paradigm) := by
  decide +kernel

/-! ### The Slovene tone

The demonstrative 'this' has a tone on its endings, and 'that', which prefixes *tîs-* to it, has
none. Under the tone *e* and *i* are both *ê*, so that the prepositional *-em* and the
instrumental *-im* of 'that' are one ending in 'this', (19). -/

/-- `tone e` is the ending `e` with a tone on its initial vowel. -/
def tone (e : String) : String :=
  match e.toList with
  | 'o' :: r => String.ofList ('ô' :: r)
  | 'e' :: r | 'i' :: r => String.ofList ('ê' :: r)
  | _ => e

-- the forms of 'that' are segmented into the prefix, the stem and the ending
theorem ending_ta :
    (∀ i, ending slv_ta_n.paradigm i = (ending slv_tisti_n.paradigm i).tail.map tone) ∧
      tone "em" = tone "im" ∧ IsContiguous (form slv_tisti_n.paradigm) := by
  decide +kernel

/-! ### The two declensions of 'street'

The nominative and the accusative of 'street' have the pronominal endings of 'our', and its
other cases the nominal endings of 'stress', (41). The same holds of the Slovak cognate, (42),
where the endings from the two declensions have no form in common. The Czech *-e* and *-i* are
thus each two entries, one of either declension, (40). -/

theorem ending_ulice :
    (∀ i, ending ces_ulice_sg.paradigm i =
        if i < 2 then ending ces_nase_fsg.paradigm i else ending ces_zatez_sg.paradigm i) ∧
      ∀ i, ending slk_ulica_sg.paradigm i =
        if i < 2 then ending slk_nase_fsg.paradigm i else ending slk_tlac_sg.paradigm i := by
  decide +kernel

-- (40): the endings of 'street' are contiguous once told apart by declension, and those of the
-- Slovak cognate are contiguous as they stand
theorem isContiguous_ulice :
    IsContiguous (fun i ↦ (decide (i < 2), ending ces_ulice_sg.paradigm i)) ∧
      IsContiguous (form slk_ulica_sg.paradigm) := by
  decide +kernel

/-! ### The silent marker of the instrumental plural

The Czech plural marks the prepositional, the dative and the instrumental analytically, with a
marker after a vowel, (51). The instrumental plural in *-y* is analysed the same way, as the
accusative *-y* and a silent marker, (52). Pronunciation drops the silent marker, so the two
cells sound alike while their endings differ. -/

/-- The pronunciation of an ending leaves out its silent morphs. -/
def pronounce (e : List String) : List String := e.filter (· ≠ "ø")

-- in the analysed paradigm of *hoch* the instrumental ending is the accusative ending and the
-- silent marker, the two are pronounced alike, the paradigm of endings is contiguous, and its
-- forms are those of the paradigm as (35) prints it
theorem ending_hoch :
    ending ces_hoch_pl_2.paradigm 5 = ending ces_hoch_pl_2.paradigm 1 ++ ["ø"] ∧
      pronounce (ending ces_hoch_pl_2.paradigm 5) = pronounce (ending ces_hoch_pl_2.paradigm 1) ∧
      IsContiguous (ending ces_hoch_pl_2.paradigm) ∧
      form ces_hoch_pl_2.paradigm = form ces_hoch_pl.paradigm := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, funext fun i ↦ ?_⟩
  revert i; decide +kernel

-- (51), (52): the instrumental of each analysed plural paradigm has a marker after its vowel
theorem length_ending_ins :
    ∀ p ∈ [ces_zena_pl.paradigm, ces_pisen_pl.paradigm, ces_dobry_mpl.paradigm,
      ces_hoch_pl_2.paradigm], (ending p 5).length = 2 := by
  decide +kernel

/-! ### The Czech syncretisms -/

/-- `czechCase i` is the Czech case at the place `i` of the Slavic sequence. -/
def czechCase : Fin 6 → _root_.Czech.Case := ![.nom, .acc, .gen, .loc, .dat, .inst]

/-- `Adjacent c d` holds when `d` follows `c` in the Slavic sequence. -/
def Adjacent (c d : _root_.Czech.Case) : Prop :=
  ∃ i : Fin 5, czechCase i.castSucc = c ∧ czechCase i.succ = d

instance (c d : _root_.Czech.Case) : Decidable (Adjacent c d) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- `table67` is the summary of the Czech syncretisms (67), each with its account, `none` for
the non-accidental ones. -/
def table67 : List (_root_.Czech.Case × _root_.Czech.Case × Option Account) :=
  [(.nom, .acc, none), (.nom, .gen, some .accidental), (.nom, .inst, some .conflation),
    (.acc, .gen, none), (.acc, .loc, some .accidental), (.acc, .inst, some .conflation),
    (.gen, .loc, none), (.loc, .dat, none), (.loc, .inst, some .conflation), (.dat, .inst, none)]

-- (67)
theorem isNone_iff_adjacent : ∀ r ∈ table67, r.2.2 = none ↔ Adjacent r.1 r.2.1 := by
  decide

/-- `Recurs p i j` says that the form of `p` at `i` occurs next at `j`. -/
def Recurs (p : Paradigm Wordlist.Cell) (i j : Fin 6) : Prop :=
  i < j ∧ form p j = form p i ∧ ∀ k, i < k → k < j → form p k ≠ form p i

instance (p : Paradigm Wordlist.Cell) (i j : Fin 6) : Decidable (Recurs p i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- the pairs of (67) are those of a case and the next with its form in some Czech paradigm
theorem mem_table67_iff : ∀ i j : Fin 6,
    (czechCase i, czechCase j) ∈ table67.map (fun r ↦ (r.1, r.2.1)) ↔
      ∃ p ∈ Wordlist.paradigms, p.lexeme.languageId = .czech ∧ Recurs p i j := by
  decide +kernel

-- the account of a syncretism of cases that are not adjacent is that of the paradigms showing it
theorem mem_table67_of_mem_accounts : ∀ x ∈ accounts, x.1.lexeme.languageId = .czech →
    ∀ i j, Recurs x.1 i j → ¬ Adjacent (czechCase i) (czechCase j) →
      (czechCase i, czechCase j, some x.2) ∈ table67 := by
  decide +kernel

/-! ### Caha's Czech nouns and Short's declensions

Caha's Czech noun paradigms are those of the language file's declension classes, the classes of
[short-1993-czech]'s tables with the stem conditions of [komarek-etal-1986]: each form of the
literary paradigms is one of the forms the language file gives the noun. The plural of *kluk* 'boy'
depends on the stem conditions, since the tables alone would give *kluki* and *klukech* where Caha
has *kluci* and *klucích*. Caha's *hradu* and *městu* are the locative singular in *-u* that Short
describes beside the tables' *-ě* for the hard inanimates (p. 466) and the neuters (p. 467), and
his colloquial paradigms depart from the literary declension in the locative and the
instrumental. -/

/-- A noun of the language file declines a paradigm of the tables at a place of the sequence when
the paradigm's form there is one of the forms by which the Czech declension realizes the noun in
that case and the paradigm's number. -/
def Declines (n : _root_.Czech.Noun) (p : Paradigm Wordlist.Cell) (i : Fin 6) : Prop :=
  ∃ m : Number.SgPl, ↑m ∈ number p ∧
    _root_.Czech.Declension.segments (form p i) ∈
      _root_.Czech.declension.realize n (czechCase i, m)

instance (n : _root_.Czech.Noun) (p : Paradigm Wordlist.Cell) (i : Fin 6) :
    Decidable (Declines n p i) := by
  unfold Declines; infer_instance

/-- The literary paradigms of the tables that decline nouns of the language file, with the nouns. -/
def czechNouns : List (Paradigm Wordlist.Cell × _root_.Czech.Noun) :=
  [(ces_muz_sg.paradigm, _root_.Czech.muz), (ces_muz_pl.paradigm, _root_.Czech.muz),
    (ces_stroj_sg.paradigm, _root_.Czech.stroj), (ces_stroj_pl.paradigm, _root_.Czech.stroj),
    (ces_kost_sg.paradigm, _root_.Czech.kost), (ces_kost_pl.paradigm, _root_.Czech.kost),
    (ces_zena_sg.paradigm, _root_.Czech.zena), (ces_zena_pl.paradigm, _root_.Czech.zena),
    (ces_kluk_pl.paradigm, _root_.Czech.kluk)]

theorem declines_czechNouns : ∀ x ∈ czechNouns, ∀ i, Declines x.2 x.1 i := by
  decide +kernel

theorem kluk_pl_not_mem_table :
    _root_.Czech.Declension.segments (form ces_kluk_pl.paradigm 0) ∉
        (_root_.Czech.Declension.Class.chlap.endings (.nom, .plural)).map
          (_root_.Czech.kluk.stem ++ ·) ∧
      _root_.Czech.Declension.segments (form ces_kluk_pl.paradigm 3) ∉
        (_root_.Czech.Declension.Class.chlap.endings (.loc, .plural)).map
          (_root_.Czech.kluk.stem ++ ·) := by
  decide +kernel

theorem declines_hrad_mesto_iff (i : Fin 6) :
    (Declines _root_.Czech.hrad ces_hrad_sg.paradigm i ↔ czechCase i ≠ .loc) ∧
      (Declines _root_.Czech.mesto ces_mesto_sg.paradigm i ↔ czechCase i ≠ .loc) := by
  revert i; decide +kernel

theorem declines_colloquial_iff (i : Fin 6) :
    (Declines _root_.Czech.kluk ces_kluk_pl_colloquial.paradigm i ↔
        czechCase i ≠ .loc ∧ czechCase i ≠ .inst) ∧
      (Declines _root_.Czech.muz ces_muz_pl_colloquial.paradigm i ↔ czechCase i ≠ .inst) := by
  revert i; decide +kernel

end Caha2009
