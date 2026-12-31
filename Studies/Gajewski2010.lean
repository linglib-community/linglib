module

public import Linglib.Data.Examples.Gajewski2010
public import Linglib.Semantics.Reference.Definite.Description
public import Studies.Hackl2009

/-!
# Gajewski (2010): Superlatives, NPIs and *Most*

*Any* and *ever* occur in the noun phrase of *most*, though *most students are diligent* does not
entail that most semantics students are. On Hackl's analysis *most* is the superlative of *many*
under a covert existential, so the item stands in the scope of *-est*, and the superlative is
downward entailing modulo its presupposition. The inference in the noun is lost one step up, when
the presupposition projects through the existential: *most students* presupposes two pluralities of
students that do not overlap, and granting that of the semantics students does not make most of them
diligent.

A superlative with a comparison class needs its presupposition stated with care. If the gradable
predicate has to hold of every member of the class to some degree, as on Heim's entry, then the noun
is true of the whole class and replacing it by another noun true of the class changes nothing, so
the superlative is upward as well as downward entailing modulo presupposition. Singular definites
are so too, and do not license *ever*. If it has to hold only of the thing compared and one other
member, the superlative is downward entailing modulo presupposition and not upward entailing.

## Implementation notes

* The entry for *-est* is the one with a comparison class. The simpler entry without one is its
  value on the class of everything.
* The superlative of *many* reads difference as lack of overlap, as in Hackl's study, so its
  comparison class is the set of pluralities that do not overlap with the one described.
* *Most* is defined when the superlative of *many* is defined of some plurality, following Beaver's
  existential projection, and is true when the superlative is true of some plurality in the scope.
* The condition on licensers says nothing of command. Gajewski excludes *ever* from *Sue ever owns
  the most books* because *-est* commands it only after covert movement. Here the place of *ever* is
  shown not to be Strawson downward entailing once *-est* has moved, since Sue then has the property
  to fewer degrees when the owning relation shrinks. The same holds of the noun with *-est* moved,
  so the good *ever* in the noun depends on the place where *-est* starts.

## References

* [gajewski-2010]
* [hackl-2009]
* [heim-1999]
* [von-fintel-1999]
* [guerzoni-sharvit-2007]
-/

@[expose] public section

namespace Gajewski2010

open Set Quantifier Presupposition Trivalent Bilattice Classical Hackl2009

variable {α β D W : Type*}

/-! ### Two presuppositions for *-est* -/

section Entries

variable (C : Set α) (P : W → α → Set D) (x : α)

/-- (37): *-est* presupposes that `x` is in the comparison class and that `x` and something else in
the class have the property to some degree. -/
noncomputable def est : W → Trivalent :=
  condEvent (fun w ↦ x ∈ C ∧ (P w x).Nonempty ∧ ∃ y ∈ C, y ≠ x ∧ (P w y).Nonempty)
    fun w ↦ Superlative (P w) C x

/-- (29): on Heim's entry *-est* presupposes that everything in the comparison class has the
property to some degree. -/
noncomputable def heimEst : W → Trivalent :=
  condEvent (fun w ↦ x ∈ C ∧ (∃ y ∈ C, y ≠ x) ∧ ∀ z ∈ C, (P w z).Nonempty)
    fun w ↦ Superlative (P w) C x

variable {C P x} {w : W}

theorem est_ne_undefined_iff : est C P x w ≠ .undefined ↔
    x ∈ C ∧ (P w x).Nonempty ∧ ∃ y ∈ C, y ≠ x ∧ (P w y).Nonempty :=
  condEvent_eq_undefined_iff.not.trans not_not

theorem est_eq_true_iff :
    est C P x w = .true ↔ est C P x w ≠ .undefined ∧ Superlative (P w) C x :=
  condEvent_eq_true_iff.trans (and_congr_left' est_ne_undefined_iff.symm)

theorem est_eq_false_iff :
    est C P x w = .false ↔ est C P x w ≠ .undefined ∧ ¬ Superlative (P w) C x :=
  condEvent_eq_false_iff.trans (and_congr_left' est_ne_undefined_iff.symm)

theorem heimEst_ne_undefined_iff : heimEst C P x w ≠ .undefined ↔
    x ∈ C ∧ (∃ y ∈ C, y ≠ x) ∧ ∀ z ∈ C, (P w z).Nonempty :=
  condEvent_eq_undefined_iff.not.trans not_not

end Entries

/-- (4b): a gradable adjective with its noun has the degrees of the adjective, for the things the
noun is true of. -/
def attributive (P : α → Set D) (N : W → Set α) (w : W) (y : α) : Set D := {d ∈ P y | y ∈ N w}

variable {C : Set α} {P : α → Set D} {N : W → Set α} {x y : α} {w : W}

theorem attributive_nonempty : (attributive P N w y).Nonempty ↔ (P y).Nonempty ∧ y ∈ N w := by
  simp [attributive, Set.Nonempty]

theorem superlative_attributive :
    Superlative (attributive P N w) C x ↔ x ∈ N w ∧ Superlative P (C ∩ N w) x :=
  superlative_restrict

-- Whatever else it presupposes, *-est* is Strawson downward entailing in the noun if it presupposes
-- that the noun is true of the thing compared.
theorem strawsonAntitone_of_presupposes {f : (W → Set α) → W → Trivalent}
    (hf : ∀ N w, f N w ≤ₖ ofProp (Superlative (attributive P N w) C x))
    (hx : ∀ N w, f N w ≠ .undefined → x ∈ N w) : StrawsonAntitone f :=
  .of_antitone (a := fun N w ↦ Superlative P (C ∩ N w) x)
    (fun _ _ h w ↦ superlative_anti P x (inter_subset_inter_right C (h w))) fun N w ↦
      kLE_ofProp_iff.2 fun hd ↦ (kLE_ofProp_iff.1 (hf N w) hd).trans <|
        superlative_attributive.trans (and_iff_right (hx N w hd))

variable (C P x) in
/-- (38): *-est* is Strawson downward entailing in the noun. -/
theorem strawsonAntitone_est : StrawsonAntitone fun N : W → Set α ↦ est C (attributive P N) x :=
  strawsonAntitone_of_presupposes (fun _ _ ↦ condEvent_kLE) fun _ _ h ↦
    (attributive_nonempty.1 (est_ne_undefined_iff.1 h).2.1).2

variable (C P x) in
/-- (31), (32): on Heim's entry *-est* is Strawson upward as well as Strawson downward entailing in
the noun, which has to be true of the whole comparison class. -/
theorem strawsonMonotone_and_strawsonAntitone_heimEst :
    StrawsonMonotone (fun N : W → Set α ↦ heimEst C (attributive P N) x) ∧
      StrawsonAntitone fun N : W → Set α ↦ heimEst C (attributive P N) x := by
  have key (N : W → Set α) (w : W) (h : heimEst C (attributive P N) x w ≠ .undefined) :
      heimEst C (attributive P N) x w = .true ↔ Superlative P C x := by
    obtain ⟨hx, -, hC⟩ := heimEst_ne_undefined_iff.1 h
    have hN : C ⊆ N w := fun z hz ↦ (attributive_nonempty.1 (hC z hz)).2
    refine (kLE_ofProp_iff.1 condEvent_kLE h).trans ?_
    rw [superlative_attributive, inter_eq_left.2 hN, and_iff_right (hN hx)]
  exact ⟨strawsonMonotone_iff_strawsonEntails.2 fun N N' _ w h h' ↦
      (key N' w h').2 ((key N w (by simp [h])).1 h),
    strawsonAntitone_iff_strawsonEntails.2 fun N N' _ w h h' ↦
      (key N w h').2 ((key N' w (by simp [h])).1 h)⟩

/-- The condition on licensers of *any* and *ever* due to von Fintel and to Guerzoni and Sharvit: a
licenser is Strawson downward entailing and not Strawson upward entailing. -/
def CanLicense {A : Type*} [Preorder A] (f : A → W → Trivalent) : Prop :=
  StrawsonAntitone f ∧ ¬ StrawsonMonotone f

theorem not_canLicense_heimEst :
    ¬ CanLicense fun N : W → Set α ↦ heimEst C (attributive P N) x :=
  fun h ↦ h.2 (strawsonMonotone_and_strawsonAntitone_heimEst C P x).1

-- The singular definite, (33) and (34), is Strawson upward and downward entailing in its noun, and
-- does not license *ever* there, (35).
theorem not_canLicense_definite (scope : α → W → Prop) :
    (¬ CanLicense fun N : Unit → W → Set α ↦
        Definite.toTrivalent (Definite.unique N ()) scope) ∧
      Examples.ex35.judgment = .ungrammatical ∧
      Examples.inf33.label = .entailment ∧ Examples.inf34.label = .entailment :=
  ⟨fun h ↦ h.2 (Definite.strawsonMonotone_and_strawsonAntitone_unique_toTrivalent scope ()).1,
    rfl, rfl, rfl⟩

/-! ### The students of (39) -/

/-- The three members of the comparison class. -/
inductive Student where
  | bill | fred | mary
  deriving DecidableEq

namespace Student

/-- The heights in inches. -/
def height : Student → ℕ
  | bill => 72
  | fred => 69
  | mary => 74

/-- Bill and Fred are the semantics students. -/
def semantics : Set Student := {bill, fred}

end Student

open Student

theorem est_semantics :
    est univ (attributive (Iic ∘ height) fun _ : Unit ↦ semantics) bill () = .true := by
  refine est_eq_true_iff.2 ⟨est_ne_undefined_iff.2 ⟨trivial,
    attributive_nonempty.2 ⟨nonempty_Iic, .inl rfl⟩, fred, trivial, by decide,
    attributive_nonempty.2 ⟨nonempty_Iic, .inr rfl⟩⟩, ?_⟩
  rw [superlative_attributive, superlative_Iic]
  refine ⟨.inl rfl, ?_⟩
  rintro y ⟨-, rfl | rfl⟩ h
  exacts [absurd rfl h, by decide]

theorem est_univ :
    est univ (attributive (Iic ∘ height) fun _ : Unit ↦ univ) bill () = .false := by
  refine est_eq_false_iff.2 ⟨est_ne_undefined_iff.2 ⟨trivial,
    attributive_nonempty.2 ⟨nonempty_Iic, trivial⟩, fred, trivial, by decide,
    attributive_nonempty.2 ⟨nonempty_Iic, trivial⟩⟩, ?_⟩
  rw [superlative_attributive, superlative_Iic]
  exact fun h ↦ absurd (h.2 mary ⟨trivial, trivial⟩ (by decide)) (by decide)

/-- (39): Bill is the tallest semantics student and not the tallest student, so with the weaker
presupposition *-est* can license *any* in its noun, (11b). -/
theorem canLicense_est :
    (CanLicense fun N : Unit → Set Student ↦ est univ (attributive (Iic ∘ height) N) bill) ∧
      Examples.ex11b.judgment = .acceptable ∧ Examples.inf39.label = .nonEntailment :=
  ⟨⟨strawsonAntitone_est _ _ _, not_strawsonMonotone (p := fun _ ↦ semantics) (q := fun _ ↦ univ)
    (fun _ ↦ subset_univ _) est_semantics est_univ⟩, rfl, rfl⟩

-- (13), (14): that Erin is the quickest athlete entails that Erin is the quickest volleyball
-- player only with the presupposition of the conclusion granted.
theorem erin (hP : (P x).Nonempty) (hy : (P y).Nonempty) (hne : y ≠ x) (hxy : ¬ P x ⊆ P y) :
    (¬ Antitone fun N : Unit → Set α ↦ posExt (est {x, y} (attributive P N) x)) ∧
      (StrawsonAntitone fun N : Unit → Set α ↦ est {x, y} (attributive P N) x) ∧
      Examples.inf13.label = .nonEntailment ∧ Examples.inf14.label = .entailment := by
  refine ⟨not_antitone_posExt (p := ⊥) (q := fun _ ↦ univ) (w := ()) bot_le ?_ ?_,
    strawsonAntitone_est _ _ _, rfl, rfl⟩
  · refine est_eq_true_iff.2 ⟨est_ne_undefined_iff.2 ⟨.inl rfl,
      attributive_nonempty.2 ⟨hP, trivial⟩, y, .inr rfl, hne,
      attributive_nonempty.2 ⟨hy, trivial⟩⟩, ?_⟩
    rw [superlative_attributive]
    obtain ⟨d, hd, hd'⟩ := not_subset.1 hxy
    refine ⟨trivial, d, hd, ?_⟩
    rintro z ⟨rfl | rfl, -⟩ hz
    exacts [absurd rfl hz, hd']
  · exact not_not.1 fun h ↦ (attributive_nonempty.1 (est_ne_undefined_iff.1 h).2.1).2

-- (8): where the noun is true of nothing else, as *mother I have* is, the superlative is
-- undefined.
theorem est_eq_undefined_of_subset (h : N w ⊆ {x}) :
    est C (attributive P N) x w = .undefined ∧ Examples.ex8.judgment = .unacceptable :=
  ⟨not_not.1 fun hd ↦ let ⟨_, _, _, _, hne, hy⟩ := est_ne_undefined_iff.1 hd
    hne (h (attributive_nonempty.1 hy).2), rfl⟩

-- (36): where somebody in the class has no yacht, *-est* is undefined on Heim's entry. On the other
-- it is true if somebody else has one and the superlative holds.
theorem heimEst_eq_undefined_and_est_eq_true {P : W → α → Set D} {z : α} (hz : z ∈ C)
    (hPz : P w z = ∅) (hx : x ∈ C) (hy : y ∈ C) (hne : y ≠ x) (hPy : (P w y).Nonempty)
    (h : Superlative (P w) C x) :
    heimEst C P x w = .undefined ∧ est C P x w = .true ∧ Examples.ex36.judgment = .acceptable :=
  ⟨not_not.1 fun hd ↦ ((heimEst_ne_undefined_iff.1 hd).2.2 z hz).ne_empty hPz,
    est_eq_true_iff.2 ⟨est_ne_undefined_iff.2
      ⟨hx, let ⟨d, hd, _⟩ := h; ⟨d, hd⟩, y, hy, hne, hPy⟩, h⟩, rfl⟩

/-! ### *Most* -/

section Most

variable (A B : W → Set α) (X : Set α)

/-- (18): the superlative of *many*, on which pluralities are different when they do not overlap,
true of a plurality of members of `A` that outnumbers every other. -/
noncomputable def estMany : W → Trivalent :=
  condEvent (fun w ↦ X ∈ pluralities (A w) ∧ (rivals (A w) X).Nonempty)
    fun w ↦ Superlative (Iic ∘ ncard) (rivals (A w) X) X

/-- (19), (22): *most* closes the superlative of *many* existentially, and presupposes that the
superlative is defined of some plurality. -/
noncomputable def most : W → Trivalent :=
  condEvent (fun w ↦ ∃ X, estMany A X w ≠ .undefined) fun w ↦ ∃ X ⊆ B w, estMany A X w = .true

-- (24): inside *most*, the superlative of *many* is Strawson downward entailing in the noun.
theorem strawsonAntitone_estMany :
    StrawsonAntitone fun A : W → Set α ↦ estMany A X :=
  .condEvent (a := fun (A : W → Set α) w ↦ Superlative (Iic ∘ ncard) (rivals (A w) X) X)
    fun _ _ h w ↦ superlative_anti _ X fun _ hY ↦ ⟨⟨hY.1.1.trans (h w), hY.1.2⟩, hY.2⟩

variable {A B}

-- *Most* is true when the proportional determiner is and `A` has at least three members.
theorem most_eq_true_iff (hA : (A w).Finite) :
    most A B w = .true ↔ Det.most (A w) (B w) ∧ 3 ≤ (A w).ncard := by
  rw [← exists_superlative_rivals_nonempty_iff hA, most, condEvent_eq_true_iff]
  simp only [estMany, condEvent_eq_true_iff]
  exact ⟨fun ⟨_, X, hB, ⟨hX, hr⟩, h⟩ ↦ ⟨X, hX, hB, hr, h⟩, fun ⟨X, hX, hB, hr, h⟩ ↦
    ⟨⟨X, by simp [hX, hr]⟩, X, hB, ⟨hX, hr⟩, h⟩⟩

-- (22b): *most* is defined when `A` has at least two members.
theorem most_ne_undefined_iff : most A B w ≠ .undefined ↔ (A w).Nontrivial := by
  simp only [most, estMany, ne_eq, condEvent_eq_undefined_iff, not_not]
  constructor
  · rintro ⟨X, hX, Y, hY, hd⟩
    obtain ⟨a, ha⟩ := hX.2
    obtain ⟨b, hb⟩ := hY.2
    exact ⟨a, hX.1 ha, b, hY.1 hb, fun e ↦ disjoint_left.1 hd ha (e ▸ hb)⟩
  · rintro ⟨a, ha, b, hb, hne⟩
    exact ⟨{a}, ⟨singleton_subset_iff.2 ha, singleton_nonempty a⟩, {b},
      ⟨singleton_subset_iff.2 hb, singleton_nonempty b⟩, by simpa using hne⟩

end Most

theorem not_strawsonAntitone_most :
    ¬ StrawsonAntitone fun A : Unit → Set (Fin 7) ↦ most A fun _ ↦ {0, 1, 2, 3} := fun h ↦ by
  have := strawsonAntitone_iff_strawsonEntails.1 h (p := fun _ ↦ {4, 5}) (q := fun _ ↦ univ)
    (fun _ ↦ subset_univ _) ()
    ((most_eq_true_iff (toFinite _)).2 ?_)
    (most_ne_undefined_iff.2 ⟨4, .inl rfl, 5, .inr rfl, by decide⟩)
  · have h3 := ((most_eq_true_iff (toFinite _)).1 this).2
    rw [ncard_pair (by decide)] at h3
    omega
  · rw [Det.most_apply]; simp only [ncard_eq_toFinset_card']; decide

theorem not_strawsonMonotone_estMany :
    ¬ StrawsonMonotone fun A : Unit → Set (Fin 7) ↦ estMany A {0, 1} := by
  have hX {A : Set (Fin 7)} (hA : {0, 1, 2} ⊆ A) :
      {0, 1} ∈ pluralities A ∧ (rivals A {0, 1}).Nonempty :=
    ⟨⟨subset_trans (by simp [insert_subset_iff]) hA, 0, .inl rfl⟩, {2},
      ⟨singleton_subset_iff.2 (hA (by simp)), singleton_nonempty _⟩, by simp⟩
  refine not_strawsonMonotone (p := fun _ ↦ {0, 1, 2}) (q := fun _ ↦ univ) (w := ())
    (fun _ ↦ subset_univ _) (condEvent_eq_true_iff.2 ⟨hX subset_rfl, ?_⟩)
    (condEvent_eq_false_iff.2 ⟨hX (subset_univ _), ?_⟩)
  · rw [superlative_rivals_iff (toFinite _) (hX subset_rfl).1]
    simp only [ncard_eq_toFinset_card']; decide
  · rw [superlative_rivals_iff (toFinite _) (hX (subset_univ _)).1]
    simp only [ncard_eq_toFinset_card']; decide

/-- (2), (22)–(24): *most* does not license in its noun, where it is not Strawson downward
entailing, and the superlative inside it, which stands over *any* in (1), does. -/
theorem not_canLicense_most_and_canLicense_estMany :
    (¬ CanLicense fun A : Unit → Set (Fin 7) ↦ most A fun _ ↦ {0, 1, 2, 3}) ∧
      (CanLicense fun A : Unit → Set (Fin 7) ↦ estMany A {0, 1}) ∧
      Examples.inf2.label = .nonEntailment ∧ Examples.ex1.judgment = .acceptable :=
  ⟨fun h ↦ not_strawsonAntitone_most h.1,
    ⟨strawsonAntitone_estMany _, not_strawsonMonotone_estMany⟩, rfl, rfl⟩

/-! ### The relative reading -/

/-- (26): `j` has the most of something in the class `C`, with *-est* moved to the owners, `y`
having the degree `d` when `y` owns a plurality of `d` things. -/
noncomputable def moved (owned : W → β → Set α) (C : Set β) (j : β) : W → Trivalent :=
  est C (fun w ↦ Heim1999.climbedHigh (fun y ↦ pluralities (owned w y)) ncard) j

variable {owned : W → β → Set α} {K : Set β} {j : β}

theorem climbedHigh_nonempty {owned : β → Set α} {y : β} :
    (Heim1999.climbedHigh (fun y ↦ pluralities (owned y)) ncard y).Nonempty ↔ (owned y).Nonempty :=
  ⟨fun ⟨_, _, hX, _⟩ ↦ hX.2.mono hX.1, fun h ↦ ⟨0, _, ⟨subset_rfl, h⟩, Nat.zero_le _⟩⟩

theorem moved_ne_undefined_iff : moved owned K j w ≠ .undefined ↔
    j ∈ K ∧ (owned w j).Nonempty ∧ ∃ y ∈ K, y ≠ j ∧ (owned w y).Nonempty := by
  simp only [moved, est_ne_undefined_iff, climbedHigh_nonempty]

-- (25): *Sue owns the most* is true when Sue owns more than anyone else.
theorem moved_eq_true_iff (hf : ∀ y, (owned w y).Finite) :
    moved owned K j w = .true ↔ moved owned K j w ≠ .undefined ∧
      ∀ y ∈ K, y ≠ j → (owned w y).ncard < (owned w j).ncard :=
  est_eq_true_iff.trans <| and_congr_right fun h ↦
    moved_ncard_iff hf (moved_ne_undefined_iff.1 h).2.1

/-- Sue owns all three books and somebody else the last two. -/
def books : Bool → Set (Fin 3)
  | .true => univ
  | .false => {1, 2}

-- Moved to the owners, *-est* is not Strawson downward entailing in the noun: Sue owns the most
-- books, and not the most of the two books that the other owns as well.
theorem not_strawsonAntitone_moved_noun :
    ¬ StrawsonAntitone fun N : Unit → Set (Fin 3) ↦ moved (fun w y ↦ books y ∩ N w) univ true := by
  intro h
  have := strawsonAntitone_iff_strawsonEntails.1 h (p := fun _ ↦ {1, 2}) (q := fun _ ↦ univ)
    (fun _ ↦ subset_univ _) ()
    ((moved_eq_true_iff fun _ ↦ toFinite _).2 ⟨moved_ne_undefined_iff.2 ⟨trivial,
      ⟨0, trivial, trivial⟩, false, trivial, by decide, 1, .inl rfl, trivial⟩, ?_⟩)
    (moved_ne_undefined_iff.2 ⟨trivial, ⟨1, trivial, .inl rfl⟩, false, trivial, by decide, 1,
      .inl rfl, .inl rfl⟩)
  · have := ((moved_eq_true_iff fun _ ↦ toFinite _).1 this).2 false trivial (by decide)
    simp [books] at this
  · rintro (_ | _) - hne
    · simp only [books, inter_univ, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [ncard_pair (by decide)]
      decide
    · exact absurd rfl hne

-- Moved, *-est* is not Strawson downward entailing in the relation of owning either, where *ever*
-- is in (27a).
theorem not_strawsonAntitone_moved_verb :
    ¬ StrawsonAntitone fun R : Unit → Bool → Set (Fin 3) ↦ moved R univ true := fun h ↦ by
  have hg : Monotone fun (N : Unit → Set (Fin 3)) w y ↦ books y ∩ N w :=
    fun _ _ hN w _ ↦ inter_subset_inter_right _ (hN w)
  exact not_strawsonAntitone_moved_noun (h.comp_monotone hg)

/-- (27): with *-est* moved, the place of *ever* in *Sue ever owns* is not Strawson downward
entailing. In the noun phrase, where *-est* starts, the noun is. -/
theorem relative :
    (¬ StrawsonAntitone fun R : Unit → Bool → Set (Fin 3) ↦ moved R univ true) ∧
      (∀ X, StrawsonAntitone fun N : Unit → Set (Fin 3) ↦ estMany N X) ∧
      Examples.ex27a.judgment = .ungrammatical ∧ Examples.ex27b.judgment = .acceptable :=
  ⟨not_strawsonAntitone_moved_verb, strawsonAntitone_estMany, rfl, rfl⟩

end Gajewski2010
