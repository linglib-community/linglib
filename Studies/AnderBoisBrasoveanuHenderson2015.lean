module

public import Linglib.Discourse.Table
public import Linglib.Semantics.Dynamic.RegisterStructure.Basic

/-!
# AnderBois, Brasoveanu, and Henderson (2015): at-issue proposals and appositive impositions

An assertion proposes to update the context set, and its addressee may accept or reject the
proposal. AnderBois, Brasoveanu, and Henderson hold that an appositive instead imposes its content
on the context set directly. Both happen in a single dynamic representation, so that anaphora
crosses freely between the two: in *John, who nearly killed a woman with his car, visited her in
the hospital*, the pronoun of the main clause has its antecedent in the appositive.

An assignment gives values to variables for individuals and to variables for propositions, one of
which holds the context set. An assertion introduces a variable for its proposal, a subset of the
context set. At-issue content is a condition on the proposal, appositive content is a condition on
the context set, and accepting the proposal resets the context set to it. The context set in
Stalnaker's sense is the union of the values that the assignments of an information state give to
the variable.

We show that the content of the appositive enters the context set whether or not the proposal is
accepted. A conjunction of the two clauses leads to the same context set when it is accepted, but
adds nothing before that. In the model of Farkas and Bruce, this is to restrict the common ground
with the appositive and to place only the at-issue content on the Table.

Negation and *might* introduce a variable for the greatest set of worlds that satisfies their scope.
An appositive in their scope is a condition on the context set, which the scope does not change, so
it may equally be interpreted outside. With the negation of dynamic predicate logic, a false
appositive in the scope would instead make the negated sentence true.

## Implementation notes

Individual variables take individuals as values, as in the body of the account. The refinement on
which they take partial individual concepts, for anaphora to indefinites under negation and modals,
is not formalized.

A proposal may be the empty set of worlds. These assignments are left out of the diagrams in the paper,
and they add nothing to a union.

## References

* [anderbois-brasoveanu-henderson-2015]
* [farkas-bruce-2010]
* [groenendijk-stokhof-1991]
-/

@[expose] public section

open DynamicSemantics Update SetRel

namespace AnderBoisBrasoveanuHenderson2015

/-- The variables for propositions are the one that holds the context set and countably many
others. -/
inductive PropVar
  /-- The variable that holds the context set. -/
  | cs
  /-- A variable for a proposal or for the scope of an operator. -/
  | prop (n : ℕ)
  deriving DecidableEq

/-- The variable for the proposal of an assertion. -/
abbrev PropVar.issue : PropVar := .prop 0

/-- The variable for the scope of an operator. -/
abbrev PropVar.scope : PropVar := .prop 1

open PropVar

/-- An assignment gives an individual to each individual variable and a set of worlds to each
propositional variable. -/
@[ext]
structure Assignment (E W : Type*) where
  /-- The values of the individual variables. -/
  ind : ℕ → E
  /-- The values of the propositional variables. -/
  prop : PropVar → Set W

variable {E W : Type*}

instance : RegisterStructure ℕ (Assignment E W) E where
  val x g := g.ind x
  extend g x e := { g with ind := Function.update g.ind x e }
  val_extend_self _ _ _ := Function.update_self ..
  val_extend_of_ne _ _ _ _ h := Function.update_of_ne h ..
  extend_eq_self _ _ := by simp
  extend_idem _ _ _ _ := by simp
  extend_comm _ _ _ h _ _ := by simp [Function.update_comm h]

instance : RegisterStructure PropVar (Assignment E W) (Set W) where
  val p g := g.prop p
  extend g p s := { g with prop := Function.update g.prop p s }
  val_extend_self _ _ _ := Function.update_self ..
  val_extend_of_ne _ _ _ _ h := Function.update_of_ne h ..
  extend_eq_self _ _ := by simp
  extend_idem _ _ _ _ := by simp
  extend_comm _ _ _ h _ _ := by simp [Function.update_comm h]

variable {g h : Assignment E W}

theorem mem_randomAssign_ind {x : ℕ} :
    g ~[randomAssign x] h ↔ (∀ y ≠ x, h.ind y = g.ind y) ∧ h.prop = g.prop := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨fun y hy ↦ RegisterStructure.val_extend_of_ne g x y e hy, rfl⟩
  · rintro ⟨hi, hp⟩
    refine ⟨h.ind x, Assignment.ext (funext fun y ↦ ?_) hp⟩
    obtain rfl | hy := eq_or_ne y x
    · exact (Function.update_self y (h.ind y) g.ind).symm
    · exact (hi y hy).trans (Function.update_of_ne hy ..).symm

theorem mem_randomAssign_prop {p : PropVar} :
    g ~[randomAssign p] h ↔ h.ind = g.ind ∧ ∀ q ≠ p, h.prop q = g.prop q := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨rfl, fun q hq ↦ RegisterStructure.val_extend_of_ne g p q e hq⟩
  · rintro ⟨hi, hp⟩
    refine ⟨h.prop p, Assignment.ext hi (funext fun y ↦ ?_)⟩
    obtain rfl | hy := eq_or_ne y p
    · exact (Function.update_self y (h.prop y) g.prop).symm
    · exact (hp y hy).trans (Function.update_of_ne hy ..).symm

/-! ### Updates -/

/-- (37): the content `A` holds relative to the propositional variable `p` when it holds in every
world of the value of `p`. -/
def holds (p : PropVar) (A : (ℕ → E) → Set W) : Update (Assignment E W) :=
  test {g | g.prop p ⊆ A g.ind}

/-- (39a): a new proposal is a subset of the context set. -/
def propose : Update (Assignment E W) :=
  randomAssign issue ○ test {g | g.prop issue ⊆ g.prop cs}

/-- (39e): accepting the proposal resets the context set to it. -/
def accept : Update (Assignment E W) :=
  randomAssign cs ○ test {g | g.prop cs = g.prop issue}

/-- (64): the variable `p` receives a greatest set of worlds that satisfies `D`. -/
def max (p : PropVar) (D : Update (Assignment E W)) : Update (Assignment E W) :=
  maxBy (·.prop p) (randomAssign p ○ D)

/-- (63): negation requires the proposal to be disjoint from its scope. -/
def not (D : Update (Assignment E W)) : Update (Assignment E W) :=
  max scope D ○ test {g | Disjoint (g.prop issue) (g.prop scope)}

/-- (68): *might* requires its scope to be compatible with the modal base `MB` at every world of the
proposal. -/
def might (MB : W → Set W) (D : Update (Assignment E W)) : Update (Assignment E W) :=
  max scope D ○ test {g | ∀ w ∈ g.prop issue, (MB w ∩ g.prop scope).Nonempty}

/-! ### Projection -/

/-- An update leaves the individual variables and the context set as they are. -/
abbrev FixesContext (D : Update (Assignment E W)) : Prop :=
  Fixes (fun g ↦ (g.ind, g.prop cs)) D

theorem fixesContext_holds (p : PropVar) (A : (ℕ → E) → Set W) : FixesContext (holds p A) :=
  fixes_test _ _

theorem max_comp_holds {D : Update (Assignment E W)} (hD : FixesContext D)
    (A : (ℕ → E) → Set W) : max scope (D ○ holds cs A) = max scope D ○ holds cs A := by
  have h : FixesContext (randomAssign scope ○ D) := by
    refine Fixes.comp (fun i j hij ↦ ?_) hD
    obtain ⟨hi, hp⟩ := mem_randomAssign_prop.1 hij
    simp only [hi, hp cs (by simp)]
  rw [max, ← comp_assoc]
  exact maxBy_comp_test_preimage h {q | q.2 ⊆ A q.1}

theorem test_comp_holds (C : Condition (Assignment E W)) (p : PropVar) (A : (ℕ → E) → Set W) :
    test C ○ holds p A = holds p A ○ test C := by
  rw [holds, test_comp_test, test_comp_test, Set.inter_comm]

/-- (65): an appositive in the scope of negation is equivalent to one outside its scope, when the
rest of the scope introduces no individuals. -/
theorem not_comp_holds {D : Update (Assignment E W)} (hD : FixesContext D)
    (A : (ℕ → E) → Set W) : not (D ○ holds cs A) = not D ○ holds cs A := by
  rw [not, max_comp_holds hD, comp_assoc, ← test_comp_holds, ← comp_assoc, not]

-- (69), (70): an appositive in the scope of *might* is equivalent to one outside its scope, when
-- the rest of the scope introduces no individuals.
theorem might_comp_holds {MB : W → Set W} {D : Update (Assignment E W)} (hD : FixesContext D)
    (A : (ℕ → E) → Set W) : might MB (D ○ holds cs A) = might MB D ○ holds cs A := by
  rw [might, max_comp_holds hD, comp_assoc, ← test_comp_holds, ← comp_assoc, might]

-- (61), (62): with the negation of dynamic predicate logic, which tests that its scope has no
-- output, a negated sentence is true whenever an appositive in its scope is false throughout a
-- nonempty context set.
theorem mem_dom_test_compl_dom {D : Update (Assignment E W)} (hD : FixesContext D)
    {A : (ℕ → E) → Set W} (hne : (g.prop cs).Nonempty) (hA : Disjoint (g.prop cs) (A g.ind)) :
    g ∈ (test (D ○ holds cs A).domᶜ).dom := by
  rw [dom_test]
  rintro ⟨h, hh⟩
  obtain ⟨hgh, hA'⟩ := mem_comp_test.1 hh
  obtain ⟨hi, hc⟩ : g.ind = h.ind ∧ g.prop cs = h.prop cs := Prod.ext_iff.1 (hD hgh)
  obtain ⟨w, hw⟩ := hne
  rw [hi, hc] at hA
  exact Set.disjoint_left.1 hA (hc ▸ hw) (hA' (hc ▸ hw))

/-! ### Context sets -/

/-- The context set of an information state is the union of the values its assignments give to the
variable for the context set. -/
def contextSet (σ : Set (Assignment E W)) : Set W := ⋃ g ∈ σ, g.prop cs

theorem mem_contextSet {σ : Set (Assignment E W)} {w : W} :
    w ∈ contextSet σ ↔ ∃ g ∈ σ, w ∈ g.prop cs := by
  simp [contextSet]

/-- The information state with the context set `c` contains every assignment whose value for the
context set is a subset of `c`. -/
def ofContextSet (E : Type*) (c : Set W) : Set (Assignment E W) := {g | g.prop cs ⊆ c}

/-- (39): *John, who nearly killed a woman with his car, visited her in the hospital*, before the
proposal is accepted. The woman is introduced in the appositive `A` and picked up in the main clause
`R`. -/
def appositive (A R : E → Set W) : Update (Assignment E W) :=
  propose ○ randomAssign (0 : ℕ) ○ holds cs (fun i ↦ A (i 0)) ○ holds issue (fun i ↦ R (i 0))

/-- (26): *John nearly killed a woman with his car and visited her in the hospital*, before the
proposal is accepted. -/
def conjunction (A R : E → Set W) : Update (Assignment E W) :=
  propose ○ randomAssign (0 : ℕ) ○ holds issue (fun i ↦ A (i 0)) ○
    holds issue (fun i ↦ R (i 0))

variable (c : Set W) (A R : E → Set W)

theorem mem_appositive {A R : E → Set W} : g ~[appositive A R] h ↔
    (∀ y ≠ 0, h.ind y = g.ind y) ∧ (∀ q ≠ issue, h.prop q = g.prop q) ∧
      h.prop issue ⊆ h.prop cs ∧ h.prop cs ⊆ A (h.ind 0) ∧ h.prop issue ⊆ R (h.ind 0) := by
  simp only [appositive, propose, holds, mem_comp_test]
  constructor
  · rintro ⟨⟨⟨k, ⟨m, hm, rfl, hs⟩, hk⟩, hA⟩, hR⟩
    obtain ⟨hi, hp⟩ := mem_randomAssign_prop.1 hm
    obtain ⟨hi', hp'⟩ := mem_randomAssign_ind.1 hk
    exact ⟨fun y hy ↦ (hi' y hy).trans (congrFun hi y), fun q hq ↦ hp' ▸ hp q hq, hp' ▸ hs, hA, hR⟩
  · rintro ⟨hi, hp, hs, hA, hR⟩
    exact ⟨⟨⟨⟨g.ind, h.prop⟩, mem_comp_test.2 ⟨mem_randomAssign_prop.2 ⟨rfl, hp⟩, hs⟩,
      mem_randomAssign_ind.2 ⟨hi, rfl⟩⟩, hA⟩, hR⟩

theorem mem_conjunction {A R : E → Set W} : g ~[conjunction A R] h ↔
    (∀ y ≠ 0, h.ind y = g.ind y) ∧ (∀ q ≠ issue, h.prop q = g.prop q) ∧
      h.prop issue ⊆ h.prop cs ∧ h.prop issue ⊆ A (h.ind 0) ∧ h.prop issue ⊆ R (h.ind 0) := by
  simp only [conjunction, propose, holds, mem_comp_test]
  constructor
  · rintro ⟨⟨⟨k, ⟨m, hm, rfl, hs⟩, hk⟩, hA⟩, hR⟩
    obtain ⟨hi, hp⟩ := mem_randomAssign_prop.1 hm
    obtain ⟨hi', hp'⟩ := mem_randomAssign_ind.1 hk
    exact ⟨fun y hy ↦ (hi' y hy).trans (congrFun hi y), fun q hq ↦ hp' ▸ hp q hq, hp' ▸ hs, hA, hR⟩
  · rintro ⟨hi, hp, hs, hA, hR⟩
    exact ⟨⟨⟨⟨g.ind, h.prop⟩, mem_comp_test.2 ⟨mem_randomAssign_prop.2 ⟨rfl, hp⟩, hs⟩,
      mem_randomAssign_ind.2 ⟨hi, rfl⟩⟩, hA⟩, hR⟩

theorem mem_comp_accept {D : Update (Assignment E W)} : g ~[D ○ accept] h ↔
    ∃ k, g ~[D] k ∧ h.ind = k.ind ∧ (∀ q ≠ cs, h.prop q = k.prop q) ∧
      h.prop cs = h.prop issue := by
  rw [accept, ← comp_assoc, mem_comp_test]
  simp only [mem_comp, mem_randomAssign_prop]
  exact ⟨fun ⟨⟨k, hk, hi, hp⟩, hc⟩ ↦ ⟨k, hk, hi, hp, hc⟩,
    fun ⟨k, hk, hi, hp, hc⟩ ↦ ⟨⟨k, hk, hi, hp⟩, hc⟩⟩

-- The context set after `D` is accepted consists of the worlds in some proposal of `D`.
theorem mem_contextSet_accept {D : Update (Assignment E W)} {σ : Set (Assignment E W)} {w : W} :
    w ∈ contextSet ((D ○ accept).image σ) ↔ ∃ g ∈ σ, ∃ h, g ~[D] h ∧ w ∈ h.prop issue := by
  simp only [mem_contextSet, mem_image, mem_comp_accept]
  constructor
  · rintro ⟨h, ⟨g, hg, k, hk, -, hp, hc⟩, hw⟩
    exact ⟨g, hg, k, hk, hp issue (by simp) ▸ hc ▸ hw⟩
  · rintro ⟨g, hg, k, hk, hw⟩
    exact ⟨⟨k.ind, Function.update k.prop cs (k.prop issue)⟩,
      ⟨g, hg, k, hk, rfl, fun q hq ↦ Function.update_of_ne hq .., by simp⟩, by simpa⟩

/-- Before the proposal is accepted, the context set already entails the content of the
appositive. -/
theorem contextSet_appositive :
    contextSet ((appositive A R).image (ofContextSet E c)) = c ∩ ⋃ y, A y := by
  ext w
  simp only [mem_contextSet, mem_image, mem_appositive, Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨h, ⟨g, hg, -, hp, -, hA, -⟩, hw⟩
    exact ⟨hg (hp cs (by simp) ▸ hw), _, hA hw⟩
  · rintro ⟨hc, y, hy⟩
    let g : Assignment E W := ⟨fun _ ↦ y, fun | cs => {w} | prop _ => ∅⟩
    exact ⟨g, ⟨g, by simpa [ofContextSet, g] using hc, by simp [g, hy]⟩, by simp [g]⟩

/-- Once the proposal is accepted, the context set entails that some individual satisfies both the
appositive and the main clause. -/
theorem contextSet_appositive_accept :
    contextSet ((appositive A R ○ accept).image (ofContextSet E c)) = c ∩ ⋃ y, A y ∩ R y := by
  ext w
  simp only [mem_contextSet_accept, mem_appositive, Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨g, hg, h, ⟨-, hp, hs, hA, hR⟩, hw⟩
    exact ⟨hg (hp cs (by simp) ▸ hs hw), _, hA (hs hw), hR hw⟩
  · rintro ⟨hc, y, hy, hy'⟩
    let g : Assignment E W := ⟨fun _ ↦ y, fun _ ↦ {w}⟩
    exact ⟨g, by simpa [ofContextSet, g] using hc, g, by simp [g, hy, hy'], by simp [g]⟩

-- A conjunction leads to the same context set as the appositive when it is accepted, and leaves
-- the context set as it was before that.
theorem contextSet_conjunction [Nonempty E] :
    contextSet ((conjunction A R).image (ofContextSet E c)) = c ∧
      contextSet ((conjunction A R ○ accept).image (ofContextSet E c)) =
        contextSet ((appositive A R ○ accept).image (ofContextSet E c)) := by
  constructor
  · ext w
    simp only [mem_contextSet, mem_image, mem_conjunction]
    constructor
    · rintro ⟨h, ⟨g, hg, -, hp, -⟩, hw⟩
      exact hg (hp cs (by simp) ▸ hw)
    · intro hc
      let g : Assignment E W := ⟨fun _ ↦ Classical.arbitrary E, fun | cs => {w} | prop _ => ∅⟩
      exact ⟨g, ⟨g, by simpa [ofContextSet, g] using hc, by simp [g]⟩, by simp [g]⟩
  · rw [contextSet_appositive_accept]
    ext w
    simp only [mem_contextSet_accept, mem_conjunction, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, h, ⟨-, hp, hs, hA, hR⟩, hw⟩
      exact ⟨hg (hp cs (by simp) ▸ hs hw), _, hA hw, hR hw⟩
    · rintro ⟨hc, y, hy, hy'⟩
      let g : Assignment E W := ⟨fun _ ↦ y, fun _ ↦ {w}⟩
      exact ⟨g, by simpa [ofContextSet, g] using hc, g, by simp [g, hy, hy'], by simp [g]⟩

/-- (57), (66): when *John didn't see Bill, who was hiding* is accepted, the context set entails the
negation of the at-issue content and the content of the appositive itself. -/
theorem contextSet_not_accept [Nonempty E] (q r : Set W) :
    contextSet ((propose ○ not (holds scope (fun _ : ℕ → E ↦ r) ○ holds cs fun _ ↦ q) ○
      accept).image (ofContextSet E c)) = c ∩ q ∩ rᶜ := by
  have key {g h : Assignment E W} : g ~[max scope (holds scope fun _ ↦ r)] h ↔
      h.ind = g.ind ∧ (∀ p ≠ scope, h.prop p = g.prop p) ∧ h.prop scope = r := by
    simp only [max, mem_maxBy, MaximalFor, holds, mem_comp_test, mem_randomAssign_prop]
    constructor
    · rintro ⟨⟨⟨hi, hp⟩, hr⟩, hmax⟩
      refine ⟨hi, hp, hr.antisymm ?_⟩
      have := @hmax ⟨g.ind, Function.update g.prop scope r⟩
        ⟨⟨rfl, fun p hp ↦ Function.update_of_ne hp ..⟩, by simp⟩ (by simpa using hr)
      simpa using this
    · rintro ⟨hi, hp, hr⟩
      exact ⟨⟨⟨hi, hp⟩, hr.le⟩, fun k hk _ ↦ hr ▸ hk.2⟩
  ext w
  rw [not_comp_holds (fixesContext_holds _ _), mem_contextSet_accept]
  constructor
  · rintro ⟨g, hg, h, ⟨k, hk, hn⟩, hw⟩
    obtain ⟨hn, hq⟩ := mem_comp_test.1 hn
    obtain ⟨hn, hd⟩ := mem_comp_test.1 hn
    obtain ⟨-, hp', hr⟩ := key.1 hn
    obtain ⟨hk, hs⟩ := mem_comp_test.1 hk
    obtain ⟨-, hp⟩ := mem_randomAssign_prop.1 hk
    have hw' : w ∈ h.prop cs := by
      rw [hp' cs (by simp)]
      exact hs (hp' issue (by simp) ▸ hw)
    refine ⟨⟨hg ?_, hq hw'⟩, fun h' ↦ Set.disjoint_left.1 hd hw (hr ▸ h')⟩
    rwa [← hp cs (by simp), ← hp' cs (by simp)]
  · rintro ⟨⟨hc, hq⟩, hr⟩
    let g : Assignment E W :=
      ⟨fun _ ↦ Classical.arbitrary E, fun | cs => {w} | prop n => if n = 1 then r else {w}⟩
    refine ⟨g, by simpa [ofContextSet, g] using hc, g, ⟨g, ?_, ?_⟩, by simp [g]⟩
    · exact mem_comp_test.2 ⟨mem_randomAssign_prop.2 ⟨rfl, fun _ _ ↦ rfl⟩, by simp [g]⟩
    · exact mem_comp_test.2 ⟨mem_comp_test.2 ⟨key.2 ⟨rfl, fun _ _ ↦ rfl, by simp [g]⟩,
        by simpa [g] using hr⟩, by simpa [g] using hq⟩

/-! ### The Table -/

open Commitment Filter

/-- Imposing `q` on a Table adds it to the common ground and places nothing on the stack. -/
def impose {P I : Type*} (K : Table P W I) (q : Set W) : Table P W I :=
  { K with commonGround := K.commonGround ⊓ 𝓟 q }

/-- The context set of a sentence with the appositive `q` and the at-issue content `r` is that of
the Table on which `q` is imposed and `r` is asserted, and once the proposal is accepted it is that
of the Table where `r` is settled. -/
theorem contextSet_eq_ker_commonGround [Nonempty E] {P : Type*}
    (K : Table P W (Set (Set W))) (ans : Set (Set W) → Set (Set W)) (a : P)
    (hK : K.commonGround = 𝓟 c) (q r : Set W) :
    contextSet ((appositive (fun _ : E ↦ q) fun _ ↦ r).image (ofContextSet E c)) =
        ((impose K q).assert a r).commonGround.ker ∧
      contextSet ((appositive (fun _ : E ↦ q) (fun _ ↦ r) ○ accept).image (ofContextSet E c)) =
        (((impose K q).assert a r).settle ans r).commonGround.ker := by
  simp [contextSet_appositive, contextSet_appositive_accept, impose, hK, Set.iUnion_const,
    Set.inter_assoc]

end AnderBoisBrasoveanuHenderson2015
