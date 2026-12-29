module

public import Studies.ElliottNicolaeSauerland2022
public import Linglib.Semantics.Questions.Hamblin.Matching
public import Linglib.Data.Examples.AlonsoOvalleRouillard2023
public import Linglib.Data.Examples.Readers

/-!
# Alonso-Ovalle and Rouillard (2023): Spanish bare interrogatives and number

Spanish *quién* admits singular and plural answers, *quiénes* only plural ones. Maldonado takes the
singular to be weak, ranging over atoms and pluralities, and the plural to be strong, ranging over
pluralities only. If the phrases range over conjunctions and disjunctions of these individuals, a
question where two groups form committees has a strongest answer, and under *must* a disjunction can
be the complete answer, which conveys free choice between its disjuncts.

Elliott, Nicolae, and Sauerland keep the singular strong and the plural weak. Where Ana and Blas
lift a piano together, or between them talk to ten professors, their *quién* has no strongest answer
over individuals, and over quantifiers the strongest is the tautology. Their *quiénes* has
disjunctions of atoms as complete answers under *must*, and competition with the other forms does
not remove them.

With a predicate that is defined of pluralities only, the two Spanish phrases have the same
presupposition by Dayal's condition. By Fox's, that pointwise exhaustification partition the
context, *quién* is defined in no context, since an answer that is never true identifies no cell.
*Quiénes* is defined over individuals where one group gathered. Over conjunctions and disjunctions
it is defined in no context either, since the disjunction of two answers overlaps the cells of both.

## Implementation notes

* A world of a distributive nucleus is the plurality it holds of. A world of a collective or mixed
  nucleus is the extension of the predicate before closure under sum, and a world of a two-place
  nucleus is the extension of the relation. The closure `∗∗R` is the sup-closure of `R` in the
  product of the two lattices, so a cumulative nucleus is a starred one on pairs.
* Under *must* a world is replaced by its modal base, as
  `Question.hasStrongestTrueAnswer_box_iff` allows at one world. Forms are compared over every set
  of pluralities, the empty one included; since (14) compares domains of worlds, this takes each
  base to be realized.
* The paper's Hamblin sets have undefined members, `#` in (41), (54), and (77). For the strong
  singular the set is over the atoms, as (50c) lists it, and for collective predicates an undefined
  member is the empty proposition. Since `#` is never true neither affects Dayal's presupposition.
* The paper restricts Elliott et al.'s range to conjunctions and disjunctions for illustration,
  (47). The forms here range over the generated sublattice, where *quién(et)t* is vacuous under
  *must*, as §5.3 says. On the printed fragment it is not: no member is strongest on the modal base
  of (68b), competition excludes (68a), and EXHp drops where the form is undefined, the paper's
  fallback argument.
* §5.3 treats *quién_e*, *quiénes_e*, and *quién(et)t* as competitors of *quiénes(et)t*, a wider set
  than Elliott et al.'s.
* The weak singular ranges over nonempty restrictors, (32), (35), so it presupposes existence, where
  Elliott et al.'s (57) and n. 19 have *quién* acceptable without it.
* (52) says no alternative is defined, where Elliott et al.'s (45) says none is defined with EXH.
  The latter is used, with every alternative counted as equivalent. The alternatives in the one
  theorem using it are undefined outright, so it holds on either statement.

## TODO

* The argument from *es grande* that *quién* does not range over groups, (56)–(58), is a row only.

## References

* [alonso-ovalle-rouillard-2023]
* [maldonado-2020]
* [elliott-nicolae-sauerland-2022]
* [dayal-1996]
* [spector-2008]
* [fox-2018]
-/

@[expose] public section

namespace AlonsoOvalleRouillard2023

open Examples (Phrase)

open ElliottNicolaeSauerland2022 Question Set Presupposition Mereology Exhaustification

variable {E F W : Type*}

/-! ### Weak singulars and strong plurals -/

section Phrases

variable [CompleteLattice E] [IsAtomistic E]

/-- The worlds where a question is defined, as in Dayal for complex phrases and *who*, and over the
weak singular (36a) and the strong plural (36b) for Spanish bare phrases. -/
def Examples.Phrase.felicitous : Phrase → Set E
  | .sci => whFelicitous (some .singular)
  | .pci => whFelicitous (some .plural)
  | .bi => whFelicitous none
  | .sbi => presupposition (hamblin Ici (whDomain none))
  | .pbi => presupposition (hamblin Ici whStrongPlural)

variable [Finite E] {a b : E}

theorem Examples.Phrase.atom_mem_felicitous_iff (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b)
    (p : Phrase) :
    a ∈ p.felicitous ↔ p ≠ .pci ∧ p ≠ .pbi := by
  cases p <;> simp [Phrase.felicitous, whFelicitous_singular, whFelicitous_plural ha hb hab,
    whFelicitous_none, presupposition_hamblin_whDomain,
    presupposition_hamblin_Ici (toFinite _) isUpperSet_whStrongPlural, mem_whStrongPlural, ha,
    ha.ne_bot]

theorem Examples.Phrase.sup_mem_felicitous_iff (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b)
    (p : Phrase) :
    a ⊔ b ∈ p.felicitous ↔ p ≠ .sci := by
  have hne : a ⊔ b ≠ ⊥ := fun h ↦ ha.ne_bot (sup_eq_bot_iff.1 h).1
  have hna : ¬ IsAtom (a ⊔ b) := fun h ↦ not_isAtom_sup_of_ne (ha)
    (hb) hab (h)
  cases p <;> simp [Phrase.felicitous, whFelicitous_singular, whFelicitous_plural ha hb hab,
    whFelicitous_none, presupposition_hamblin_whDomain,
    presupposition_hamblin_Ici (toFinite _) isUpperSet_whStrongPlural, mem_whStrongPlural, hne, hna]

end Phrases

/-! ### Collective predicates (§4, §5.2) -/

section Starred

variable [SemilatticeSup E] {D : Set E} {g₁ g₂ : E}

-- (31): the conjunction of two groups is the strongest answer where both form committees
theorem isStrongestTrueAnswer_hamblin_starred_pair (hg₁ : g₁ ∈ D) (hg₂ : g₂ ∈ D) :
    IsStrongestTrueAnswer (hamblin starred D) {g₁, g₂} (starred g₁ ∩ starred g₂) := by
  rw [isStrongestTrueAnswer_iff, weakAnswer_hamblin, weakAnswer_image_starred_pair hg₁ hg₂]
  exact ⟨.inl (inf_mem_infClosure (mem_image_of_mem _ hg₁) (mem_image_of_mem _ hg₂)), rfl⟩

end Starred

/-! ### Cumulative answers (§5.2) -/

section Cumulative

variable [SemilatticeSup E] [SemilatticeSup F] {a b x : E} {c d t t₁ t₂ : F}

-- `∗∗R(x, t)`, *x talked to those ten professors*, is `starred (x, t)` at the extension of `R`
theorem pair_mem_starred_iff (h₁₂ : ¬ t₁ ≤ t₂) (h₂₁ : ¬ t₂ ≤ t₁) :
    {(a, t₁), (b, t₂)} ∈ starred (x, t₁ ⊔ t₂) ↔ x = a ⊔ b := by
  change (x, t₁ ⊔ t₂) ∈ supClosure _ ↔ _
  simp [mem_supClosure_pair, Prod.ext_iff, h₁₂, h₂₁]

-- n. 27: where Ana spoke with Carl, and Blas with Carl and Dani, *which students did Ana and Blas
-- talk to?* has no strongest answer over individuals, and over conjunctions it is not (ib)
theorem cumulative_object (D : Set F) (hc : c ∈ D) (hcd : c ⊔ d ∈ D) (hd : ¬ d ≤ c) :
    ¬ HasStrongestTrueAnswer ((fun y ↦ starred (a ⊔ b, y)) '' D) {(a, c), (b, c), (b, d)} ∧
      ¬ IsStrongestTrueAnswer (hamblin (fun y ↦ starred (a ⊔ b, y)) D) {(a, c), (b, c), (b, d)}
        (starred (a ⊔ b, c ⊔ d)) := by
  set R : Set (E × F) := {(a, c), (b, c), (b, d)}
  have h₁ : R ∈ starred (a ⊔ b, c) := by
    simpa [starred] using supClosed_supClosure (s := R)
      (subset_supClosure (.inl rfl)) (subset_supClosure (.inr (.inl rfl)))
  have h₂ : R ∈ starred (a ⊔ b, c ⊔ d) := by
    simpa [starred] using supClosed_supClosure (s := R)
      (subset_supClosure (.inl rfl)) (subset_supClosure (.inr (.inr rfl)))
  have hsub {y z : F} (h : starred (a ⊔ b, y) ⊆ starred (a ⊔ b, z)) : z = y :=
    (Prod.ext_iff.1 (singleton_mem_starred_iff.1 (h (singleton_mem_starred_iff.2 rfl)))).2
  refine ⟨?_, fun h ↦ hd (sup_eq_left.1
    (hsub (h.2 ⟨image_subset_hamblin (mem_image_of_mem _ hc), h₁⟩)).symm)⟩
  rintro ⟨_, ⟨⟨y, -, rfl⟩, -⟩, hle⟩
  exact hd (sup_eq_left.1 ((hsub (hle ⟨mem_image_of_mem _ hcd, h₂⟩)).trans
    (hsub (hle ⟨mem_image_of_mem _ hc, h₁⟩)).symm))

end Cumulative

/-! ### Free choice -/

/-- A disjunction that is the strongest answer on a modal base conveys free choice: each disjunct
is permitted without the other. -/
theorem free_choice {H : Set (Set W)} {s p q : Set W}
    (h : IsLeast (supported H s) (p ∪ q)) (hp : p ∈ H) (hq : q ∈ H) (hpq : ¬ p ⊆ q)
    (hqp : ¬ q ⊆ p) : (s ∩ (p \ q)).Nonempty ∧ (s ∩ (q \ p)).Nonempty := by
  have key {p q : Set W} (hs : s ⊆ p ∪ q) (hsq : s ⊆ q → p ⊆ q) (hpq : ¬ p ⊆ q) :
      (s ∩ (p \ q)).Nonempty :=
    let ⟨v, hv, hvq⟩ := not_subset.1 (mt hsq hpq)
    ⟨v, hv, (hs hv).resolve_right hvq, hvq⟩
  exact ⟨key h.1.2 (fun hsq ↦ subset_union_left.trans (h.2 ⟨hq, hsq⟩)) hpq,
    key (union_comm p q ▸ h.1.2) (fun hsp ↦ subset_union_right.trans (h.2 ⟨hp, hsp⟩)) hqp⟩

-- (27b), (28b): on every modal base where naming `u` or `v` is the complete answer
theorem free_choice_hamblin [Preorder E] {D s : Set E} {u v : E} (hu : u ∈ D) (hv : v ∈ D)
    (huv : ¬ u ≤ v) (hvu : ¬ v ≤ u)
    (h : IsLeast (supported (hamblin Ici D) s) (Ici u ∪ Ici v)) :
    (∃ w ∈ s, u ≤ w ∧ ¬ v ≤ w) ∧ ∃ w ∈ s, v ≤ w ∧ ¬ u ≤ w :=
  free_choice h (image_subset_hamblin (mem_image_of_mem _ hu))
    (image_subset_hamblin (mem_image_of_mem _ hv)) (fun h ↦ hvu (h self_mem_Ici))
    fun h ↦ huv (h self_mem_Ici)

/-! ### Elliott et al.'s strong singular and weak plural (§5.2, §5.3) -/

section Forms

variable [CompleteLattice E]

/-- The presupposition of a form's question under *must*, (67), on the modal bases, over a range
`G` for the higher-order forms. -/
def contentMust (G : Set E → Set (Set E)) (f : Form) : Set (Set E) :=
  {s | HasStrongestAnswerOn (f.hamblinSet G) s}

/-- The competitors of *quiénes(et)t* that §5.3 considers. -/
def rivals (_ : Form) : Set Form := {.quienE, .quienesE, .quienGQ}

section StrongSingular

variable {g : E}

-- (54): over individuals the strong singular is undefined at a collective lifting
theorem not_hasStrongestTrueAnswer_starred_atoms (hg : ¬ IsAtom g) :
    ¬ HasStrongestTrueAnswer (starred '' whDomain (some Number.singular)) {g} := by
  rintro ⟨_, ⟨⟨z, hz, rfl⟩, hzw⟩, -⟩
  exact hg (singleton_mem_starred_iff.1 hzw ▸ mem_whDomain_singular.1 hz)

end StrongSingular

section WeakPlural

variable {a b c u v : E}

/-- On the weak plural a disjunction of disjoint individuals, atoms as in (68a) or an atom and a
plurality as in (68b), is the strongest answer on its modal base, and competition cannot remove it:
the forms over individuals are undefined there, and *quién_(et)t* has the same Hamblin set. -/
theorem mem_strengthen_disjunction [IsAtomistic E] [Finite E] (hu : u ≠ ⊥) (hv : v ≠ ⊥)
    (hdis : Disjoint u v) :
    IsLeast (supported (Form.hamblinSet (upwardGQ Ici) .quienesGQ) {u, v}) (Ici u ∪ Ici v) ∧
      ({u, v} : Set E) ∈ strengthen rivals (contentMust (upwardGQ Ici)) .quienesGQ := by
  have hleast : IsLeast (supported (Form.hamblinSet (upwardGQ Ici) .quienesGQ) {u, v})
      (Ici u ∪ Ici v) :=
    isLeast_supported_upwardGQ_pair (D := whDomain (some Number.plural))
      (fun a ha ↦ mem_whDomain_of_isAtom _ ha) hu hv
  refine ⟨hleast, mem_strengthen_iff.2 ⟨⟨_, hleast⟩, ?_⟩⟩
  rintro _ (rfl | rfl | rfl) hs hss
  · exact not_hasStrongestAnswerOn_image_Ici (D := whDomain (E := E) (some .singular))
      (fun h ↦ h.2 rfl) hdis (Or.inl rfl) (Or.inr rfl) hs
  · exact not_hasStrongestAnswerOn_image_Ici (D := whDomain (E := E) (some .plural))
      (fun h ↦ h.2 rfl) hdis (Or.inl rfl) (Or.inr rfl) hs
  · refine hss.ne ?_
    simp only [contentMust, Form.hamblinSet, upwardGQ_whDomain_singular]

-- (74), (75b): on the strong plural no member is true at an atom
theorem notMem_of_mem_hamblin_whStrongPlural {q : Set E} (hq : q ∈ hamblin Ici whStrongPlural)
    (ha : IsAtom a) : a ∉ q := fun h ↦ by
  obtain ⟨x, hx, hxa⟩ := mem_iUnion₂.1 (subset_biUnion_of_mem_hamblin hq h)
  exact (mem_whStrongPlural.1 (isUpperSet_whStrongPlural hxa hx)).2 ha

/-! The fragment (47), on which *quién_(et)t* is not vacuous under *must*. -/

-- the base of (68b) and (27b) has no strongest member over the atoms of (50c)
theorem notMem_contentMust_hamblinPlus (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (hbc : b ≠ c) (hdis : Disjoint a (b ⊔ c)) :
    ({a, b ⊔ c} : Set E) ∉ contentMust (hamblinPlus Ici) .quienGQ := by
  have hnle : ¬ a ≤ b ⊔ c := fun h ↦ ha.ne_bot (le_bot_iff.1 (hdis le_rfl h))
  have hsel {y : E} (hy : IsAtom y) (hyle : y ≤ b ⊔ c) :
      Ici a ∪ Ici y ∈ supported (Form.hamblinSet (hamblinPlus Ici) .quienGQ) {a, b ⊔ c} := by
    have hm {z : E} (hz : IsAtom z) : Ici z ∈ Ici '' whDomain (some Number.singular) :=
      mem_image_of_mem _ (mem_whDomain_singular.2 hz)
    refine ⟨.inr (.inr (.inr (sup_mem_supClosure (hm ha) (hm hy)))), ?_⟩
    rintro _ (rfl | rfl)
    · exact .inl self_mem_Ici
    · exact .inr hyle
  rintro ⟨q, ⟨hq, hsq⟩, hle⟩
  have h₁ := hle (hsel hb le_sup_left)
  have h₂ := hle (hsel hc le_sup_right)
  rcases hq with rfl | rfl | hq
  · rcases h₁ (mem_univ c) with h | h
    · exact hnle ((hc.le_iff_eq ha.ne_bot).1 h ▸ le_sup_right)
    · exact hbc ((hc.le_iff_eq hb.ne_bot).1 h)
  · exact hsq (.inl rfl)
  · obtain ⟨X, ⟨x, hx⟩, hXD, rfl | rfl⟩ := mem_hamblin.1 hq
    · exact (mem_whDomain_singular.1 (hXD hx)).ne_bot (le_bot_iff.1
        (hdis (mem_iInter₂.1 (hsq (.inl rfl)) x hx) (mem_iInter₂.1 (hsq (.inr rfl)) x hx)))
    · obtain ⟨y, hy, hyle⟩ := mem_iUnion₂.1 (hsq (.inr rfl))
      have hyA := mem_whDomain_singular.1 (hXD hy)
      have hyq : y ∈ ⋃ x ∈ X, Ici x := mem_biUnion hy self_mem_Ici
      rcases h₁ hyq with h | h
      · exact hnle ((hyA.le_iff_eq ha.ne_bot).1 h ▸ hyle)
      · rcases h₂ hyq with h' | h'
        · exact hnle ((hyA.le_iff_eq ha.ne_bot).1 h' ▸ hyle)
        · exact hbc (((hyA.le_iff_eq hb.ne_bot).1 h).trans ((hyA.le_iff_eq hc.ne_bot).1 h').symm)

theorem contentMust_hamblinPlus_quienesGQ [Finite E] :
    contentMust (E := E) (hamblinPlus Ici) .quienesGQ = univ := by
  refine eq_univ_of_forall fun s ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, ⟨.inr (.inl rfl), empty_subset _⟩, fun r _ ↦ empty_subset r⟩
  by_cases hbot : ⊥ ∈ s
  · refine ⟨univ, ⟨.inl rfl, subset_univ _⟩, ?_⟩
    rintro r ⟨rfl | rfl | hr, hsr⟩
    · exact le_rfl
    · exact (hsr hbot).elim
    · obtain ⟨x, hx, hxb⟩ := mem_iUnion₂.1 (subset_biUnion_of_mem_hamblin hr (hsr hbot))
      exact (hx.2 (le_bot_iff.1 hxb)).elim
  · exact ⟨_, isLeast_supported_hamblinPlus hs (isLeast_supported_hamblin (toFinite s) hs
      (fun x hx ↦ mem_whDomain_plural.2 fun h ↦ hbot (h ▸ hx)) subset_rfl
      fun x hx ↦ mem_biUnion hx self_mem_Ici)⟩

-- on the fragment *quién_(et)t* is strictly stronger than *quiénes_(et)t*, so competition with it
-- removes the disjunction of atoms (68a) where the modal base is known
theorem notMem_strengthen_atoms [Finite E] (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (hbc : b ≠ c) (hdis : Disjoint a (b ⊔ c)) :
    ({a, b} : Set E) ∉ strengthen rivals (contentMust (hamblinPlus Ici)) .quienesGQ := by
  intro h
  have hbase : ({a, b} : Set E) ∈ contentMust (hamblinPlus Ici) .quienGQ :=
    ⟨_, isLeast_supported_hamblinPlus ⟨a, .inl rfl⟩ (isLeast_supported_hamblin_pair
      (mem_whDomain_singular.2 ha) (mem_whDomain_singular.2 hb) (.inl rfl) (.inr rfl)
      (by simp [subset_def]))⟩
  have huniv {s : Set E} : s ∈ contentMust (hamblinPlus Ici) .quienesGQ := by
    rw [contentMust_hamblinPlus_quienesGQ]; trivial
  exact (mem_strengthen_iff.1 h).2 .quienGQ (.inr (.inr rfl)) hbase
    ⟨fun _ _ ↦ huniv, fun hsub ↦ notMem_contentMust_hamblinPlus ha hb hc hbc hdis (hsub huniv)⟩

-- p. 304: even so EXHp drops where *quién_(et)t* is undefined, and (68a) returns
theorem avoidsIneffability_hamblinPlus [Finite E] (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (hbc : b ≠ c) (hdis : Disjoint a (b ⊔ c)) :
    AvoidsIneffability rivals (fun _ _ ↦ True) (contentMust (hamblinPlus Ici))
      {{a, b}, {a, b ⊔ c}} .quienesGQ := by
  have hab : Disjoint a b := hdis.mono_right le_sup_left
  refine .inr ⟨fun _ _ ↦ by rw [contentMust_hamblinPlus_quienesGQ]; trivial, ?_⟩
  rintro _ (rfl | rfl | rfl) - hs
  · exact not_hasStrongestAnswerOn_image_Ici (D := whDomain (E := E) (some .singular))
      (fun h ↦ h.2 rfl) hab (Or.inl rfl) (Or.inr rfl) (exh_subset _ _ (hs (.inl rfl)))
  · exact not_hasStrongestAnswerOn_image_Ici (D := whDomain (E := E) (some .plural))
      (fun h ↦ h.2 rfl) hab (Or.inl rfl) (Or.inr rfl) (exh_subset _ _ (hs (.inl rfl)))
  · exact notMem_contentMust_hamblinPlus ha hb hc hbc hdis
      (exh_subset _ _ (hs (.inr rfl)))

end WeakPlural

end Forms

/-! ### The paper's judgments -/

/-- A row's phrase, where the paper judges its singular and plural answers. -/
def answers? (e : Datum) : Option Phrase :=
  (Examples.phrase e).filter fun _ ↦ (e.readings.lookup "singular answer").isSome

/-- The complete disjunctive answers the paper judges under *must*. -/
inductive Disjunction
  /-- *con Ana o con Blas*, (68a), (74a). -/
  | atoms
  /-- *con Ana o con Blas y Carlos*, (27b), (68b), (74b). -/
  | atomPlurality
  /-- *con Ana y Blas o con Carlos y David*, (28b), (66b). -/
  | pluralities
  deriving DecidableEq

/-- A reading naming a disjunctive answer. -/
def disjunction? (name : String) : Option Disjunction :=
  [("disjunction of atoms", Disjunction.atoms),
    ("disjunction of an atom and a plurality", .atomPlurality),
    ("disjunction of pluralities", .pluralities)].lookup name

section Rows

variable [CompleteLattice E] {a b c d : E}

/-- The disjunctions as propositions, over four atoms. -/
def Disjunction.answer (a b c d : E) : Disjunction → Set E
  | .atoms => Ici a ∪ Ici b
  | .atomPlurality => Ici a ∪ Ici (b ⊔ c)
  | .pluralities => Ici (a ⊔ b) ∪ Ici (c ⊔ d)

/-- Each row's singular answer is accepted exactly when its question is defined where one atom
holds, and its plural answer when it is defined where two do. -/
theorem rows_agree [IsAtomistic E] [Finite E] (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) :
    ∀ e ∈ Examples.all, ∀ p ∈ answers? e,
      (a ∈ p.felicitous ↔ e.readings.lookup "singular answer" = some .acceptable) ∧
        (a ⊔ b ∈ p.felicitous ↔ e.readings.lookup "plural answer" = some .acceptable) := by
  simp only [Phrase.atom_mem_felicitous_iff ha hb hab, Phrase.sup_mem_felicitous_iff ha hb hab]
  decide +kernel

private theorem sup_mem_whStrongPlural (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) :
    a ⊔ b ∈ (whStrongPlural : Set E) :=
  mem_whStrongPlural.2 ⟨fun h ↦ ha.ne_bot (sup_eq_bot_iff.1 h).1, fun h ↦
    not_isAtom_sup_of_ne (ha) (hb) hab (h)⟩

/-- A disjunction is a complete answer to a question under *must* over the domain `D` when it is the
strongest one on some modal base. -/
def Disjunction.Complete (D : Set E) (a b c d : E) (k : Disjunction) : Prop :=
  ∃ s, IsLeast (supported (hamblin Ici D) s) (k.answer a b c d)

-- (38b): the weak singular has every disjunction as a complete answer
theorem Disjunction.complete_whDomain (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (k : Disjunction) : k.Complete (whDomain none) a b c d := by
  have hm {x y : E} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
      ∃ s, IsLeast (supported (hamblin Ici (whDomain none)) s) (Ici x ∪ Ici y) := by
    rw [whDomain_of_ne_singular (by simp)]
    exact ⟨{x, y}, isLeast_supported_hamblin_pair hx hy (.inl rfl) (.inr rfl)
      (by simp [subset_def])⟩
  have hsup {x y : E} (hx : IsAtom x) : x ⊔ y ≠ ⊥ := fun h ↦ hx.ne_bot (sup_eq_bot_iff.1 h).1
  cases k with
  | atoms => exact hm ha.ne_bot hb.ne_bot
  | atomPlurality => exact hm ha.ne_bot (hsup hb)
  | pluralities => exact hm (hsup ha) (hsup hc)

-- (74), (75b): the strong plural has only the disjunction of pluralities
theorem Disjunction.complete_whStrongPlural_iff (ha : IsAtom a) (hb : IsAtom b)
    (hc : IsAtom c) (hd : IsAtom d) (hab : a ≠ b) (hcd : c ≠ d) (k : Disjunction) :
    k.Complete whStrongPlural a b c d ↔ k = .pluralities := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · cases k with
    | pluralities => rfl
    | atoms => exact (notMem_of_mem_hamblin_whStrongPlural h.1.1 ha (.inl self_mem_Ici)).elim
    | atomPlurality =>
      exact (notMem_of_mem_hamblin_whStrongPlural h.1.1 ha (.inl self_mem_Ici)).elim
  · rintro rfl
    exact ⟨{a ⊔ b, c ⊔ d}, isLeast_supported_hamblin_pair (sup_mem_whStrongPlural ha hb hab)
      (sup_mem_whStrongPlural hc hd hcd) (.inl rfl) (.inr rfl) (by simp [subset_def])⟩

/-- The disjunctive answers the paper accepts to *quién* and *quiénes* under *must* are the ones
complete on some modal base, over the weak singular and the strong plural. -/
theorem disjunction_rows_agree (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c) (hd : IsAtom d)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∀ e ∈ Examples.all, ∀ r ∈ e.readings, ∀ k ∈ disjunction? r.1,
      (Examples.phrase e = some .sbi →
        (k.Complete (whDomain none) a b c d ↔ r.2 = .acceptable)) ∧
      (Examples.phrase e = some .pbi →
        (k.Complete whStrongPlural a b c d ↔ r.2 = .acceptable)) := by
  simp only [Disjunction.complete_whStrongPlural_iff ha hb hc hd hab hcd,
    iff_true_intro (Disjunction.complete_whDomain ha hb hc _), true_iff]
  decide +kernel

-- the gap: a context not assuming existence does not support the weak singular
theorem not_subset_presupposition_weak_singular [Finite E] {c : Set E} (hbot : ⊥ ∈ c) :
    ¬ c ⊆ presupposition (hamblin Ici (whDomain (E := E) none)) := by
  rw [presupposition_hamblin_whDomain]
  exact fun h ↦ h hbot rfl

-- (22a), (23): two groups have an answer over quantifiers and, (26), none over individuals
theorem two_group_answer_iff {g₁ g₂ : E} (hg₁ : g₁ ∈ whStrongPlural) (hg₂ : g₂ ∈ whStrongPlural)
    (hne : g₁ ≠ g₂) :
    (HasStrongestTrueAnswer (hamblin starred whStrongPlural) {g₁, g₂} ↔
        Examples.ex_22a.readings.lookup "two-group answer" = some .acceptable) ∧
      ¬ HasStrongestTrueAnswer (starred '' whStrongPlural) {g₁, g₂} := by
  refine ⟨iff_of_true ⟨_, isStrongestTrueAnswer_hamblin_starred_pair hg₁ hg₂⟩ (by decide),
    fun h ↦ ?_⟩
  obtain ⟨z, -, huniq⟩ := hasStrongestTrueAnswer_starred_image_iff.1 h
  exact hne ((huniq g₁ ⟨hg₁, subset_supClosure (Set.mem_insert _ _)⟩).trans
    (huniq g₂ ⟨hg₂, subset_supClosure (Set.mem_insert_of_mem _ rfl)⟩).symm)

-- (53): one collective lifting is answered by naming the group on the weak singular, and on the
-- strong singular, whose answer is the tautology, it is not
theorem collective_answer_iff {g : E} (hg : g ∈ whDomain none) (hna : ¬ IsAtom g) :
    (IsStrongestTrueAnswer (hamblin starred (whDomain none)) {g} (starred g) ↔
        Examples.ex_53a.readings.lookup "collective answer" = some .acceptable) ∧
      ¬ IsStrongestTrueAnswer (upwardGQ starred (whDomain (some Number.singular))) {g}
        (starred g) :=
  ⟨iff_of_true (isStrongestTrueAnswer_image_starred_singleton hg).hamblin (by decide), fun h ↦
    starred_ne_univ (le_antisymm (subset_univ _)
      (h.unique (isStrongestTrueAnswer_upwardGQ_starred_atoms hna)).symm.le)⟩

/-- Where two people each talked to some of the professors and together to all, the weak singular is
answered by naming both. Over the strong singular there is no strongest answer among individuals,
and among quantifiers it is the tautology. -/
theorem cumulative_answer_iff [SemilatticeSup F] {t₁ t₂ : F} (ha : IsAtom a) (hb : IsAtom b)
    (hab : a ≠ b) (h₁₂ : ¬ t₁ ≤ t₂) (h₂₁ : ¬ t₂ ≤ t₁) :
    (IsStrongestTrueAnswer (hamblin (fun x ↦ starred (x, t₁ ⊔ t₂)) (whDomain none))
          {(a, t₁), (b, t₂)} (starred (a ⊔ b, t₁ ⊔ t₂)) ↔
        Examples.ex_59a.readings.lookup "cumulative answer" = some .acceptable) ∧
      ¬ HasStrongestTrueAnswer
        ((fun x ↦ starred (x, t₁ ⊔ t₂)) '' whDomain (some Number.singular)) {(a, t₁), (b, t₂)} ∧
      IsStrongestTrueAnswer
        (upwardGQ (fun x ↦ starred (x, t₁ ⊔ t₂)) (whDomain (some Number.singular)))
        {(a, t₁), (b, t₂)} univ := by
  have hiff {x : E} := pair_mem_starred_iff (a := a) (b := b) (x := x) h₁₂ h₂₁
  have hsg : ∀ x ∈ whDomain (some Number.singular),
      ({(a, t₁), (b, t₂)} : Set (E × F)) ∉ starred (x, t₁ ⊔ t₂) := fun x hx h ↦
    not_isAtom_sup_of_ne ha hb hab (hiff.1 h ▸ mem_whDomain_singular.1 hx)
  have hmem : a ⊔ b ∈ whDomain (E := E) none := by
    rw [whDomain_of_ne_singular (by simp)]
    exact (sup_mem_whStrongPlural ha hb hab).1
  refine ⟨iff_of_true (isStrongestTrueAnswer_image_of_forall_eq hmem (hiff.2 rfl)
    fun _ _ h ↦ hiff.1 h).hamblin (by decide), fun h ↦ ?_, isStrongestTrueAnswer_upwardGQ_univ hsg⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hw⟩ := h.exists_mem
  exact hsg x hx hw

/-- The nucleus of (62), where cumulation takes scope over the strong singular: `∗∗` applies to the
part of the relation with atomic agents. -/
def scopedCumulative [SemilatticeSup F] (t : F) (x : E) : Set (Set (E × F)) :=
  {R | R ∩ {p | IsAtom p.1} ∈ starred (x, t)}

-- (63): on that scope a singular *which*-question is answered by a plurality, with no uniqueness
theorem isStrongestTrueAnswer_scopedCumulative [SemilatticeSup F] {t₁ t₂ : F} {D : Set E}
    (ha : IsAtom a) (hb : IsAtom b) (hD : a ⊔ b ∈ D) (h₁₂ : ¬ t₁ ≤ t₂) (h₂₁ : ¬ t₂ ≤ t₁) :
    IsStrongestTrueAnswer (scopedCumulative (t₁ ⊔ t₂) '' D) {(a, t₁), (b, t₂)}
      (scopedCumulative (t₁ ⊔ t₂) (a ⊔ b)) := by
  have hR : ({(a, t₁), (b, t₂)} : Set (E × F)) ∩ {p | IsAtom p.1} = {(a, t₁), (b, t₂)} :=
    inter_eq_left.2 (by rintro _ (rfl | rfl); exacts [ha, hb])
  have hiff {x : E} : ({(a, t₁), (b, t₂)} : Set (E × F)) ∈ scopedCumulative (t₁ ⊔ t₂) x ↔
      x = a ⊔ b := by
    change _ ∩ _ ∈ starred _ ↔ _
    rw [hR, pair_mem_starred_iff h₁₂ h₂₁]
  exact isStrongestTrueAnswer_image_of_forall_eq hD (hiff.2 rfl) fun _ _ h ↦ hiff.1 h

end Rows

/-! ### Speaker variation with collective predicates (§6) -/

section Gather

variable [CompleteLattice E] {a : E}

/-- The nucleus of *gathered*, defined of pluralities only, (77): the member for an atom is
undefined, so true in no world. -/
def gather (x : E) : Set (Set E) := {v | ¬ IsAtom x ∧ v ∈ starred x}

theorem gather_of_isAtom (ha : IsAtom a) : gather a = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ h.1 ha

theorem image_gather_whStrongPlural :
    gather '' whStrongPlural = starred '' (whStrongPlural : Set E) :=
  image_congr fun _ hx ↦ Set.ext fun _ ↦ and_iff_right hx.2

-- on Dayal's condition the weak singular and the strong plural presuppose the same
theorem presupposition_gather [Finite E] :
    presupposition (hamblin gather (whDomain (E := E) none)) =
      presupposition (hamblin gather whStrongPlural) := by
  rw [presupposition_hamblin (toFinite _), presupposition_hamblin (toFinite _),
    whDomain_of_ne_singular (by simp)]
  ext v
  simp only [mem_iUnion₂]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, ⟨hx, h.1⟩, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx.1, h⟩⟩

/-- On Fox's condition (80) *quién* with a collective predicate is defined in no context, over
individuals or over their conjunctions and disjunctions: an undefined member identifies no cell. -/
theorem not_partitionsBy_gather (ha : IsAtom a) {H : Set (Set (Set E))}
    (hH : gather '' whDomain none ⊆ H) (C : Set (Set E)) :
    ¬ PartitionsBy (exhIE H) H C := fun h ↦
  let ⟨_, hw⟩ := h.1 ∅ (hH ⟨a, mem_whDomain_of_isAtom _ ha, gather_of_isAtom ha⟩)
  exhIE_subset H ∅ hw.1

-- (79a): the strong plural is defined where one group gathered
theorem partitionsBy_gather :
    PartitionsBy (exhIE (gather '' whStrongPlural)) (gather '' whStrongPlural)
      ((fun x : E ↦ {x}) '' whStrongPlural) := by
  rw [image_gather_whStrongPlural]
  have hmem {x y : E} (hy : y ∈ whStrongPlural) :
      {y} ∈ exhIE (starred '' whStrongPlural) (starred x) ↔ y = x := by
    refine ⟨fun h ↦ (singleton_mem_starred_iff.1 h.1).symm, ?_⟩
    rintro rfl
    exact exh_subset_exhIE _ _ ((mem_exh_iff_isStrongestTrueAnswer (mem_image_of_mem _ hy)).2
      (isStrongestTrueAnswer_image_starred_singleton hy))
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨{x}, (hmem hx).2 rfl, x, hx, rfl⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    by_cases hxy : x = y
    · exact .inl (by rw [hxy])
    · refine .inr (disjoint_left.2 ?_)
      rintro _ ⟨h₁, z, hz, rfl⟩ ⟨h₂, -⟩
      exact hxy (((hmem hz).1 h₁).symm.trans ((hmem hz).1 h₂))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, (hmem hx).2 rfl⟩

/-- On Fox's condition (80) *quiénes* with a collective predicate is likewise defined in no context
over conjunctions and disjunctions, (79b), once there are two groups: the disjunction of two
answers about distinct groups overlaps the cells of both. -/
theorem not_partitionsBy_hamblin_gather {g₁ g₂ : E} (hg₁ : g₁ ∈ whStrongPlural)
    (hg₂ : g₂ ∈ whStrongPlural) (hne : g₁ ≠ g₂) (C : Set (Set E)) :
    ¬ PartitionsBy (exhIE (hamblin gather whStrongPlural)) (hamblin gather whStrongPlural) C := by
  have hgather : hamblin gather whStrongPlural = hamblin starred (whStrongPlural : Set E) := by
    rw [hamblin, image_gather_whStrongPlural, hamblin]
  have hsub {x y : E} (h : starred x ⊆ starred y) : y = x :=
    singleton_mem_starred_iff.1 (h (singleton_mem_starred_iff.2 rfl))
  rw [hgather]
  exact not_partitionsBy_exhIE_of_isStrongestTrueAnswer
    (.inr (sup_mem_supClosure (mem_image_of_mem _ hg₁) (mem_image_of_mem _ hg₂)))
    (isStrongestTrueAnswer_image_starred_singleton hg₁).hamblin
    (isStrongestTrueAnswer_image_starred_singleton hg₂).hamblin
    (fun h ↦ hne (hsub h).symm) fun h ↦ hne (hsub h)

end Gather

end AlonsoOvalleRouillard2023
