module

public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Copy
public import Linglib.Syntax.Minimalist.LexicalItem
public import Linglib.Syntax.Command.DominanceImage
public import Linglib.Syntax.Projection.GornAddress
public import Linglib.Languages.English.Determiners
public import Linglib.Languages.English.Nouns
public import Linglib.Languages.English.Pronouns
public import Linglib.Languages.English.Verbs.Basic

/-!
# Chomsky (1995): Bare phrase structure and the linear correspondence axiom

In bare phrase structure, minimal and maximal projections are relations of a category to the
structure around it, and any other category, an X′, is invisible. Order is assigned in the
phonological component by Kayne's Linear Correspondence Axiom (LCA): a terminal precedes another
when a category dominating the first asymmetrically c-commands one dominating the second, and the
LCA requires this precedence to order the terminals linearly.

In the bare theory sister terminals are never ordered, so the LCA fails on every syntactic object
unless traces are exempt, and then one of any two sister terminals is a trace. A specifier precedes
its head and the head the inside of a branching complement, and a branching specifier is ordered
consistently only because the X′ does not c-command. The book's (11), *the man saw it*, violates the
LCA.

Under the copy theory of movement a raised term occurs twice in the object, its two occurrences told
apart by their sisters, and the trace the LCA exempts is the lower one. The verb and object of (11)
form the book's (14), a head and its complement, which violates the LCA, and (15), the complement
merged again with that phrase, which satisfies it.

A category formed by Merge is $\{γ, \{α, β\}\}$, where the label $γ$ is the head of $α$ or of $β$,
the one that projects. Merge leaves the choice open, and under raising the target projects. The
subject of (11), merged again with the phrase of the inflectional head, is the specifier of that
head. Were the raised category to project it would not be maximal where its trace is, and the chain
would not be uniform.

## Main definitions

* `PhraseStructure.Precedes`, `PhraseStructure.Linearizes`: Kayne's precedence, and the LCA.
* `PhraseStructure.IsVisible`, `PhraseStructure.bareCCommand`: the minimal and maximal projections,
  and c-command by them, the book's (157).
* `Chomsky1995.Category`: the categories of the bare theory, with the daughter that projects.
* `Chomsky1995.Category.raise`: raising, in which the target projects.
* `Chomsky1995.HeadDaughterAt`: the head relation on the positions of a category.

## Implementation notes

* Positions individuate occurrences, so the LCA is read on the positions of a planar object, whose
  order it ignores by `linearizes_bareCCommand_image_iff`.
* The trace of a raised term is its lower copy under c-command, `PlanarSyntacticObject.IsLowerCopy`,
  and the terminals the LCA orders are `PlanarSyntacticObject.pronounced`, the leaves outside every
  lower copy.
* A category records which of its two constituents projects, and its label is computed from that.
  Its order of constituents is the order of the book's diagrams. That the raised category is a term
  of the target is read off the objects without their labels.
* Raising is the Merge of (15). A clitic attaching to a higher head and a noun incorporating, the
  raisings the book gives for a single-terminal complement, adjoin to a head.
* The inflectional head I is a silent `T`.
* Dominance in Kayne's image is reflexive, so that a terminal specifier, the `j` of (154), precedes
  the head.
* Example and note numbers are those of the book's chapter 4.
* Adjunction, the two-segment categories of (156) and (158), is not modelled.

## References

* [chomsky-1995]
* [kayne-1994]
-/

@[expose] public section

open Set
open scoped SetRel

namespace PhraseStructure

/-! ### The linear correspondence axiom -/

section LCA

variable {α : Type*} [PartialOrder α] {R : SetRel α α} {T : Set α} {a b : α}

/-- `a` precedes `b` for `R` when a node dominating `a` asymmetrically `R`-commands a node
dominating `b`. -/
def Precedes (R : SetRel α α) (a b : α) : Prop := (a, b) ∈ upperClosure (R \ R.inv)

theorem precedes_iff : Precedes R a b ↔ ∃ x ≤ a, ∃ y ≤ b, x ~[R] y ∧ ¬ y ~[R] x := by
  rw [Precedes, mk_mem_upperClosure]
  grind

/-- The LCA for `R` holds of the terminals `T` when precedence orders them strictly and
totally. -/
def Linearizes (R : SetRel α α) (T : Set α) : Prop :=
  IsStrictTotalOrder T fun a b ↦ Precedes R a b

theorem linearizes_iff : Linearizes R T ↔
    (∀ a ∈ T, ∀ b ∈ T, a = b ∨ Precedes R a b ∨ Precedes R b a) ∧ (∀ a ∈ T, ¬ Precedes R a a) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, Precedes R a b → Precedes R b c → Precedes R a c := by
  refine ⟨fun h ↦ ⟨fun a ha b hb ↦ ?_, fun a ha ↦ h.irrefl ⟨a, ha⟩,
    fun a ha b hb c hc ↦ h.trans ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · rcases @trichotomous _ _ h.toTrichotomous ⟨a, ha⟩ ⟨b, hb⟩ with h | h | h
    · exact .inr (.inl h)
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (.inr h)
  · exact { trichotomous := fun a b hab hba ↦ Subtype.ext ((h₁ a a.2 b b.2).resolve_right
                (by tauto))
            irrefl := fun a ↦ h₂ a a.2
            trans := fun a b c ↦ h₃ a a.2 b b.2 c c.2 }

instance [Fintype α] [DecidableLE α] [DecidablePred (· ∈ R)] : DecidableRel (Precedes R) :=
  fun a b ↦ decidable_of_iff' _ (precedes_iff (R := R) (a := a) (b := b))

instance [Fintype α] [DecidableEq α] [DecidableLE α] [DecidablePred (· ∈ R)]
    [DecidablePred (· ∈ T)] : Decidable (Linearizes R T) :=
  haveI : Decidable (∀ a ∈ T, ∀ b ∈ T, a = b ∨ Precedes R a b ∨ Precedes R b a) := inferInstance
  haveI : Decidable (∀ a ∈ T, ¬ Precedes R a a) := inferInstance
  haveI : Decidable (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, Precedes R a b → Precedes R b c →
    Precedes R a c) := inferInstance
  decidable_of_iff' _ linearizes_iff

theorem linearizes_image_iff {β : Type*} [PartialOrder β] (e : α ≃o β) :
    Linearizes (Prod.map e e '' R) (e '' T) ↔ Linearizes R T := by
  have hR : ∀ x y, (e x, e y) ∈ Prod.map e e '' R ↔ (x, y) ∈ R := fun x y ↦
    (e.injective.prodMap e.injective).mem_set_image (a := (x, y))
  have he : ∀ a b, Precedes (Prod.map e e '' R) (e a) (e b) ↔ Precedes R a b := fun a b ↦ by
    simp only [precedes_iff, e.surjective.exists, e.le_iff_le, hR]
  simp only [linearizes_iff, forall_mem_image, he, e.injective.eq_iff]

end LCA

/-! ### Bare c-command -/

section Bare

variable {α : Type*} [PartialOrder α] (H : α → α → Prop)

/-- A node is visible when it is a minimal or a maximal projection; any other node is an X′. -/
def IsVisible (x : α) : Prop := IsMinimalProjection H x ∨ IsMaximalProjection H x

/-- In bare c-command, the book's (157), a visible node c-commands each node disconnected from it
that every node properly dominating it dominates. -/
def bareCCommand : SetRel α α :=
  {(a, b) | IsVisible H a ∧ Commands univ a b}

variable {H} {R : SetRel α α} {T : Set α} {a b h j m p x J K L P : α}

theorem mem_bareCCommand : a ~[bareCCommand H] b ↔
    IsVisible H a ∧ IncompRel (· ≤ ·) a b ∧ ∀ x < a, x ≤ b := by
  simp [bareCCommand, commands_iff, mem_commandRelation, and_comm]

theorem image_bareCCommand {β : Type*} [PartialOrder β] {H' : β → β → Prop} (e : α ≃o β)
    (hH : ∀ a b, H' (e a) (e b) ↔ H a b) : Prod.map e e '' bareCCommand H = bareCCommand H' := by
  have hv : ∀ a, IsVisible H' (e a) ↔ IsVisible H a := fun a ↦ by
    simp only [IsVisible, IsMinimalProjection, IsMaximalProjection, e.surjective.forall, hH]
  ext ⟨x, y⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [show (e a, e b) = Prod.map e e (a, b) from rfl,
    (e.injective.prodMap e.injective).mem_set_image]
  refine mem_bareCCommand.trans (Iff.trans ?_ mem_bareCCommand.symm)
  rw [hv, e.surjective.forall]
  simp only [IncompRel, e.lt_iff_lt, e.le_iff_le]

/-- Bare c-command commutes with order isomorphisms, so the LCA in the bare theory ignores the
order of sisters (note 108). -/
theorem linearizes_bareCCommand_image_iff {β : Type*} [PartialOrder β] {H' : β → β → Prop}
    (e : α ≃o β) (hH : ∀ a b, H' (e a) (e b) ↔ H a b) :
    Linearizes (bareCCommand H') (e '' T) ↔ Linearizes (bareCCommand H) T := by
  rw [← image_bareCCommand e hH, linearizes_image_iff]

theorem isVisible_of_isMax (hH : ∀ m d, H m d → m ⋖ d) (hx : IsMax x) : IsVisible H x :=
  .inl fun d hd ↦ (hH x d hd).lt.not_ge (hx (hH x d hd).le)

variable [IsForestOrder α]

theorem mem_bareCCommand_of_covBy (ha : m ⋖ a) (hb : m ⋖ b) (hab : a ≠ b)
    (hv : IsVisible H a) : a ~[bareCCommand H] b :=
  ⟨hv, commands_of_covBy ha hb hab⟩

/-- A node does not precede a visible sister, so two visible sisters are unordered, as the
terminals `m` and `p` of (154). -/
theorem not_precedes_of_covBy (ha : m ⋖ a) (hb : m ⋖ b) (hvb : IsVisible H b) :
    ¬ Precedes (bareCCommand H) a b := by
  refine mk_notMem_upperClosure_sdiff_inv_of_covBy (fun _ _ h ↦ h.2.incompRel)
    (fun h ↦ ?_) ha hb
  rcases eq_or_ne a b with rfl | hab
  · exact h
  · exact mem_bareCCommand_of_covBy hb ha hab.symm hvb

/-- Under the LCA one of two sister terminals lies outside `T`, so with traces exempt every
right-branching structure ends in a trace. -/
theorem Linearizes.not_mem_or_not_mem_of_covBy (hl : Linearizes (bareCCommand H) T)
    (hH : ∀ m d, H m d → m ⋖ d) (ha : m ⋖ a) (hb : m ⋖ b) (hab : a ≠ b) (hma : IsMax a)
    (hmb : IsMax b) : a ∉ T ∨ b ∉ T := by
  by_contra! hT
  rcases (linearizes_iff.1 hl).1 a hT.1 b hT.2 with h | h | h
  · exact hab h
  · exact not_precedes_of_covBy ha hb (isVisible_of_isMax hH hmb) h
  · exact not_precedes_of_covBy hb ha (isVisible_of_isMax hH hma) h

/-- On a finite tree in which every node with a daughter branches, the LCA fails as soon as
there is a node with a daughter, unless some terminal is exempt. This is why the bare theory
must weaken the LCA. -/
theorem not_linearizes_of_not_isMax [Finite α] (hH : ∀ m d, H m d → m ⋖ d)
    (hb : ∀ x : α, ¬ IsMax x → IsBranching x) (hx : ¬ IsMax x) :
    ¬ Linearizes (bareCCommand H) {a | IsMax a} := fun hl ↦ by
  obtain ⟨m, hm, hmax⟩ := exists_maximal_of_wellFoundedGT (¬ IsMax ·) ⟨x, hx⟩
  obtain ⟨a, ha, b, hb', hab⟩ := hb m hm
  have hma : IsMax a := of_not_not fun hn ↦ ha.lt.not_ge (hmax hn ha.le)
  have hmb : IsMax b := of_not_not fun hn ↦ hb'.lt.not_ge (hmax hn hb'.le)
  exact (hl.not_mem_or_not_mem_of_covBy hH ha hb' hab hma hmb).elim (· hma) (· hmb)

/-! #### The configuration (154)

`K` has daughters `J` and `L`, and `L` has daughters `h` and `P`, so that `J` is a specifier,
`h` a head, and `P` its complement. -/

/-- Every node a visible specifier dominates precedes the head. -/
theorem precedes_of_spec (hJ : K ⋖ J) (hL : K ⋖ L) (hJL : J ≠ L) (hh : L ⋖ h)
    (hvJ : IsVisible H J) (hj : J ≤ j) : Precedes (bareCCommand H) j h := by
  refine precedes_iff.2 ⟨J, hj, h, le_rfl, mem_bareCCommand.2 ⟨hvJ, ⟨fun hJh ↦ ?_, fun hhJ ↦ ?_⟩,
    fun x hx ↦ (IsForestOrder.le_of_lt_of_covBy hJ hx).trans (hL.le.trans hh.le)⟩, fun hc ↦ ?_⟩
  · exact (IsForestOrder.le_total_of_le_of_le hJh hh.le).elim (CovBy.not_le_of_ne hJ hL hJL)
      (CovBy.not_le_of_ne hL hJ hJL.symm)
  · exact CovBy.not_le_of_ne hL hJ hJL.symm (hh.le.trans hhJ)
  · exact CovBy.not_le_of_ne hL hJ hJL.symm ((mem_bareCCommand.1 hc).2.2 L hh.lt)

/-- A visible head precedes the nodes properly inside its complement but not the complement
itself, so the order specifier-head-complement needs a branching complement. -/
theorem precedes_of_complement (hh : L ⋖ h) (hP : L ⋖ P) (hhP : h ≠ P) (hvh : IsVisible H h)
    (hp : P < p) : Precedes (bareCCommand H) h p := by
  refine precedes_iff.2 ⟨h, le_rfl, p, le_rfl, mem_bareCCommand.2
    ⟨hvh, ⟨fun hhp ↦ ?_, fun hph ↦ ?_⟩, fun x hx ↦
      (IsForestOrder.le_of_lt_of_covBy hh hx).trans (hP.le.trans hp.le)⟩, fun hc ↦ ?_⟩
  · exact (IsForestOrder.le_total_of_le_of_le hhp hp.le).elim (CovBy.not_le_of_ne hh hP hhP)
      (CovBy.not_le_of_ne hP hh hhP.symm)
  · exact CovBy.not_le_of_ne hP hh hhP.symm (hp.le.trans hph)
  · exact CovBy.not_le_of_ne hP hh hhP.symm ((mem_bareCCommand.1 hc).2.2 P hp)

/-- When the X′ is invisible the head precedes nothing in the specifier. -/
theorem not_precedes_of_spec (hJ : K ⋖ J) (hL : K ⋖ L) (hJL : J ≠ L) (hh : L ⋖ h)
    (hvL : ¬ IsVisible H L) (hj : J ≤ j) : ¬ Precedes (bareCCommand H) h j := by
  rintro ⟨⟨x, y⟩, ⟨hxy, -⟩, hxh, hyj⟩
  obtain ⟨hvx, ⟨hn₁, hn₂⟩, hc⟩ := mem_bareCCommand.1 hxy
  rcases hxh.eq_or_lt with rfl | hxh
  · exact (IsForestOrder.le_total_of_le_of_le (hc L hh.lt |>.trans hyj) hj).elim
      (CovBy.not_le_of_ne hL hJ hJL.symm) (CovBy.not_le_of_ne hJ hL hJL)
  · rcases (IsForestOrder.le_of_lt_of_covBy hh hxh).eq_or_lt with rfl | hxL
    · exact hvL hvx
    · exact (IsForestOrder.le_total_of_le_of_le
        ((IsForestOrder.le_of_lt_of_covBy hL hxL).trans (hJ.le.trans hj)) hyj).elim hn₁ hn₂

/-- Under the LCA a specifier with a terminal properly inside it forces the X′ to be invisible,
since a visible X′ would put the head before that terminal as well as after it. -/
theorem Linearizes.not_isVisible (hl : Linearizes (bareCCommand H) T) (hJ : K ⋖ J)
    (hL : K ⋖ L) (hJL : J ≠ L) (hh : L ⋖ h) (hvJ : IsVisible H J) (hα : J < a) (haT : a ∈ T)
    (hhT : h ∈ T) : ¬ IsVisible H L := fun hvL ↦ by
  have hah : Precedes (bareCCommand H) a h := precedes_of_spec hJ hL hJL hh hvJ hα.le
  have hha : Precedes (bareCCommand H) h a := precedes_iff.2 ⟨L, hh.le, a, le_rfl,
    mem_bareCCommand.2 ⟨hvL, ⟨fun hLa ↦ ?_, fun haL ↦ ?_⟩,
      fun x hx ↦ (IsForestOrder.le_of_lt_of_covBy hL hx).trans (hJ.le.trans hα.le)⟩, fun hc ↦ ?_⟩
  · exact (linearizes_iff.1 hl).2.1 a haT ((linearizes_iff.1 hl).2.2 a haT h hhT a haT hah hha)
  · exact (IsForestOrder.le_total_of_le_of_le hLa hα.le).elim (CovBy.not_le_of_ne hL hJ hJL.symm)
      (CovBy.not_le_of_ne hJ hL hJL)
  · exact CovBy.not_le_of_ne hJ hL hJL (hα.le.trans haL)
  · exact CovBy.not_le_of_ne hJ hL hJL ((mem_bareCCommand.1 hc).2.2 J hα)

end Bare

end PhraseStructure

namespace Chomsky1995

open RoseTree PhraseStructure Minimalist

/-! ### Categories -/

/-- A category of the bare theory: a terminal element, or the Merge of two categories one of which
projects, the book's $\{γ, \{α, β\}\}$ with $γ$ the head of the one that projects. -/
inductive Category
  /-- A terminal element. -/
  | item (a : LexicalItem.Token)
  /-- The Merge of `α` and `β` in which `α` projects. -/
  | projLeft (α β : Category)
  /-- The Merge of `α` and `β` in which `β` projects. -/
  | projRight (α β : Category)

namespace Category

/-- The syntactic object of a category, without its labels. -/
def toPlanar : Category → PlanarSyntacticObject LexicalItem.Token
  | item a => .of a
  | projLeft α β | projRight α β => α.toPlanar * β.toPlanar

/-- The label of a category, its head `H(K)`. -/
def label : Category → LexicalItem.Token
  | item a => a
  | projLeft α _ => α.label
  | projRight _ β => β.label

/-- The index of the daughter that projects, at each address. -/
def headIndex (K : Category) (q : GornAddress) : Option ℕ := go K q.toList
where
  /-- The index of the daughter that projects, after following a list of daughter indices. -/
  go : Category → List ℕ → Option ℕ
    | projLeft _ _, [] => some 0
    | projRight _ _, [] => some 1
    | projLeft α _, 0 :: q | projRight α _, 0 :: q => go α q
    | projLeft _ β, 1 :: q | projRight _ β, 1 :: q => go β q
    | _, _ => none

/-- Raising `α`, a term of `K`, to target `K`: the two are merged and the target projects. -/
def raise (α K : Category)
    (_ : α.toPlanar.toSyntacticObject < K.toPlanar.toSyntacticObject := by decide) : Category :=
  projRight α K

/-- The positions of a category. -/
abbrev Positions (K : Category) : Type := K.toPlanar.toTree.Positions

end Category

variable (t : Category)

/-- The head relation on the positions of `t`, from the head daughter of each subtree. -/
def HeadDaughterAt (m d : t.Positions) : Prop := headDaughterRel t.headIndex m d

instance : DecidableRel (HeadDaughterAt t) := fun m d ↦
  inferInstanceAs (Decidable (headDaughterRel t.headIndex m d))

theorem headDaughterAt_covBy {m d : t.Positions} (h : HeadDaughterAt t m d) : m ⋖ d :=
  Positions.covBy_iff.2 (headDaughterRel_covBy _ h)

instance (x : t.Positions) : Decidable (IsMinimalProjection (HeadDaughterAt t) x) :=
  inferInstanceAs (Decidable (∀ _, _))

instance (x : t.Positions) : Decidable (IsMaximalProjection (HeadDaughterAt t) x) :=
  inferInstanceAs (Decidable (∀ _, _))

instance (x : t.Positions) : Decidable (IsVisible (HeadDaughterAt t) x) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance : DecidablePred (· ∈ bareCCommand (HeadDaughterAt t)) := fun _ ↦
  decidable_of_iff' _ mem_bareCCommand

theorem not_linearizes (ht : ¬ IsMax (⊥ : t.Positions)) :
    ¬ Linearizes (bareCCommand (HeadDaughterAt t)) {p | IsMax p} :=
  not_linearizes_of_not_isMax (fun _ _ ↦ headDaughterAt_covBy t)
    (fun _ ↦ PlanarSyntacticObject.isBranching_of_not_isMax) ht

/-- The position at an address. -/
def position (l : List ℕ) (h : (⟨l⟩ : GornAddress) ∈ t.toPlanar.toTree.validPaths := by
    exact rfl) : t.Positions :=
  ⟨⟨l⟩, h⟩

variable {t} {α K : Category}

/-- A category merged with one that projects is a maximal projection. -/
theorem isMaximalProjection_projRight {p : (Category.projRight α K).Positions}
    (hp : p.val = .of 0) : IsMaximalProjection (HeadDaughterAt (.projRight α K)) p := by
  rintro m ⟨i, hi, h⟩
  have hm := congrArg GornAddress.parent (hp.symm.trans h)
  rw [GornAddress.parent_mul_of, show (GornAddress.of 0).parent = 1 from rfl] at hm
  rw [← hm] at hi h
  obtain rfl : 1 = i := Option.some.inj hi
  exact absurd (hp.symm.trans h) (by decide)

/-- A category that projects is not a maximal projection. -/
theorem not_isMaximalProjection_projLeft {p : (Category.projLeft α K).Positions}
    (hp : p.val = .of 0) : ¬ IsMaximalProjection (HeadDaughterAt (.projLeft α K)) p :=
  fun h ↦ h ⊥ ⟨0, rfl, hp⟩

/-! ### *The man saw it*, (11) -/

/-- *The*. -/
def the : LexicalItem.Token := ⟨⟨.D, English.Determiners.the.form⟩, 0⟩

/-- *Man*. -/
def man : LexicalItem.Token := ⟨⟨.N, English.Nouns.man.form⟩, 0⟩

/-- *Saw*, the past of *see*. -/
def saw : LexicalItem.Token := ⟨⟨.V, English.Verbs.see.realize .past⟩, 0⟩

/-- *It*, a determiner without a complement. -/
def it : LexicalItem.Token := ⟨⟨.D, English.Pronouns.it.form⟩, 0⟩

open Category

/-- *The man*, labelled *the*. -/
def theMan : Category := projLeft (item the) (item man)

/-- (14), a head and its complement, with the verb and object of (11): *saw it*. -/
def sawIt : Category := projLeft (item saw) (item it)

/-- *The man saw it*, (11). -/
def theManSawIt : Category := projRight theMan sawIt

/-- (15), the complement of (14) raised: *it* merged again with *saw it*. -/
def sawItRaised : Category := raise (item it) sawIt

-- (11): the verb phrase is labelled *saw* and its specifier *the*
theorem label_theManSawIt : theManSawIt.label = saw ∧ theMan.label = the := ⟨rfl, rfl⟩

-- (11)
theorem maximalProjectionAt_theManSawIt :
    maximalProjectionAt theManSawIt.headIndex ⟨[1, 0]⟩ = ⊥ ∧
      maximalProjectionAt theManSawIt.headIndex ⟨[0, 0]⟩ = ⟨[0]⟩ := by
  decide

-- (11), (10)
theorem card_positions_theManSawIt : Fintype.card theManSawIt.Positions = 7 := by decide

-- (9)
theorem levels_theManSawIt :
    (IsMinimalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [1, 1]) ∧
        IsMaximalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [1, 1])) ∧
      (IsMinimalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [0, 1]) ∧
        IsMaximalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [0, 1])) ∧
      (IsMinimalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [1, 0]) ∧
        ¬ IsMaximalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [1, 0])) ∧
      (IsMinimalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [0, 0]) ∧
        ¬ IsMaximalProjection (HeadDaughterAt theManSawIt) (position theManSawIt [0, 0])) ∧
      ¬ IsVisible (HeadDaughterAt theManSawIt) (position theManSawIt [1]) := by
  decide

/-- (11) violates the LCA, since *the* and *man* are unordered, and so are *saw* and *it*. -/
theorem not_linearizes_theManSawIt :
    ¬ Linearizes (bareCCommand (HeadDaughterAt theManSawIt))
      (theManSawIt.toPlanar.pronounced CCommands) := by
  decide

/-! ### The copy theory of movement, (14) and (15) -/

/-- (14) violates the LCA: its two terminals are sisters. -/
theorem not_linearizes_sawIt :
    ¬ Linearizes (bareCCommand (HeadDaughterAt sawIt)) (sawIt.toPlanar.pronounced CCommands) := by
  decide

/-- In (15) the raised term occurs twice, and the two occurrences have different sisters. -/
theorem chain_sawItRaised :
    sawItRaised.toPlanar.chain (position sawItRaised [0]) (position sawItRaised [1, 1]) ∧
      sawItRaised.toPlanar.termAt (position sawItRaised [1]) ≠
        sawItRaised.toPlanar.termAt (position sawItRaised [1, 0]) := by
  decide

-- (15): the phrase projects, and the occurrence in the complement position is the lower copy
theorem isLowerCopy_sawItRaised :
    sawItRaised.label = saw ∧
      sawItRaised.toPlanar.IsLowerCopy CCommands (position sawItRaised [1, 1]) ∧
      ¬ sawItRaised.toPlanar.IsLowerCopy CCommands (position sawItRaised [0]) := by
  decide

/-- With its complement raised the phrase satisfies the LCA: the lower copy is silent, and the
raised term precedes the head. -/
theorem linearizes_sawItRaised :
    Linearizes (bareCCommand (HeadDaughterAt sawItRaised))
        (sawItRaised.toPlanar.pronounced CCommands) ∧
      (∀ p, p ∈ sawItRaised.toPlanar.pronounced CCommands ↔
        p = position sawItRaised [0] ∨ p = position sawItRaised [1, 0]) ∧
      Precedes (bareCCommand (HeadDaughterAt sawItRaised))
        (position sawItRaised [0]) (position sawItRaised [1, 0]) := by
  decide

/-! ### Raising the subject of (11) -/

/-- The inflectional head, the book's I. -/
def infl : LexicalItem.Token := ⟨⟨.T, ""⟩, 0⟩

/-- I merged with (11). -/
def inflP : Category := projLeft (item infl) theManSawIt

/-- The inflectional phrase derived from (11): the subject raised, targeting the phrase of I. -/
def subjectRaised : Category := raise theMan inflP

/-- The phrase is labelled I, and the raised subject is its specifier, a maximal projection beside
the projection of I. -/
theorem isMaximalProjection_subjectRaised :
    subjectRaised.label = infl ∧
      IsMaximalProjection (HeadDaughterAt subjectRaised) (position subjectRaised [0]) :=
  ⟨rfl, isMaximalProjection_projRight rfl⟩

/-- The subject and its trace are both maximal when the target of the raising projects. Were the
subject to project, the trace would be maximal and the subject not, and the chain would not be
uniform. -/
theorem uniform_subjectRaised :
    (IsMaximalProjection (HeadDaughterAt subjectRaised) (position subjectRaised [0]) ∧
        IsMaximalProjection (HeadDaughterAt subjectRaised) (position subjectRaised [1, 1, 0])) ∧
      ¬ IsMaximalProjection (HeadDaughterAt (projLeft theMan inflP))
        (position (projLeft theMan inflP) [0]) ∧
      IsMaximalProjection (HeadDaughterAt (projLeft theMan inflP))
        (position (projLeft theMan inflP) [1, 1, 0]) := by
  refine ⟨⟨isMaximalProjection_projRight rfl, ?_⟩, not_isMaximalProjection_projLeft rfl, ?_⟩ <;>
    decide

-- the subject occurs twice, and its occurrence inside the verb phrase is the lower copy
theorem isLowerCopy_subjectRaised :
    subjectRaised.toPlanar.chain (position subjectRaised [0]) (position subjectRaised [1, 1, 0]) ∧
      subjectRaised.toPlanar.IsLowerCopy CCommands (position subjectRaised [1, 1, 0]) ∧
      ¬ subjectRaised.toPlanar.IsLowerCopy CCommands (position subjectRaised [0]) := by
  decide

/-- The raised subject is pronounced and its lower copy is silent: the pronounced terminals are
*the*, *man*, I, *saw*, and *it*. -/
theorem pronounced_subjectRaised (p : subjectRaised.Positions) :
    p ∈ subjectRaised.toPlanar.pronounced CCommands ↔
      p = position subjectRaised [0, 0] ∨ p = position subjectRaised [0, 1] ∨
        p = position subjectRaised [1, 0] ∨ p = position subjectRaised [1, 1, 1, 0] ∨
        p = position subjectRaised [1, 1, 1, 1] := by
  revert p
  decide

end Chomsky1995
