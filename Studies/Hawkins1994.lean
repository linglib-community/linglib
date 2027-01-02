module

public import Linglib.Syntax.Tree.Cat
public import Linglib.Syntax.Tree.Basic
public import Linglib.Syntax.WordOrder.Harmony
public import Linglib.Core.Data.List.Forall2
public import Linglib.Core.Order.OrdConnected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hawkins (1994): A Performance Theory of Order and Constituency

The parser builds a phrasal mother as soon as it meets a word whose category determines it. The
*constituent recognition domain* of a mother is the stretch of words from the one constructing its
first immediate constituent to the one constructing its last. *Early Immediate Constituents* prefers
the orders whose domains recognize the constituents in the fewest words.

A constituent enters its mother's domain as the numbers of its words before and after its
constructing word. For constituents $c_1, \dots, c_n$ the domain holds every word of the mother but
those of $c_1$ before its constructing word and those of $c_n$ after it. The ratio of constituents
to words is $n$ over the words of the domain. The left-to-right ratio scores the $i$-th constituent
as $i$ over the words of the domain up to the last word of that constituent, and takes the mean of
the scores.

Among the orders of given constituents, the ratio of constituents to words is highest where the
first has the most words before its constructing word and the last the most after it. Among orders
that tie on this ratio and begin with equally many words before the first constructing word, the
left-to-right ratio is highest in the order of increasing length. For constituents constructed by
their first word both ratios favor end weight, and the left-to-right ratio is highest in the orders
of increasing length and in no other.

The ratio of constituents to words is the same for an order and its mirror image. The left-to-right
ratio is not. For a constituent with $a$ words after its constructing word followed by one with $b$
words before its own, it exceeds that of the mirror image by $(1 / (a + 1) - 1 / (b + 1)) / 2$. Of a
head over a phrase whose head has a complement, the consistent orders score best on both ratios, and
left to right the head kept leftmost beats the phrase kept leftmost.

## Implementation notes

* A constituent enters a domain as the words before and after its constructing word.
  Phrase-structure trees over `PhraseStructure.Cat` give these numbers through Mother Node
  Construction, with the constructing categories the book lists; its schematic orders, printed as
  category strings, enter as constituents directly. The mother a category constructs is a partial
  function of the category, so that no category constructs two mothers; a category the book does not
  list constructs none.
* Ratios are exact rationals; the book prints them as rounded percentages.
* The ratio of constituents to non-terminal nodes is not formalized: the book uses the ratio to
  words as its shorthand.

## References

* [hawkins-1994]
-/

@[expose] public section

namespace Hawkins1994

open PhraseStructure

/-! ### Constituent recognition domains -/

/-- An immediate constituent of a mother, given by the numbers of its words before and after the
word that constructs it. -/
@[ext]
structure IC where
  /-- The number of words before the constructing word. -/
  pre : ℕ
  /-- The number of words after the constructing word. -/
  post : ℕ
  deriving DecidableEq, Repr

namespace IC

/-- The number of words of a constituent. -/
def words (c : IC) : ℕ := c.pre + 1 + c.post

/-- A constituent read right to left. -/
def mirror (c : IC) : IC := ⟨c.post, c.pre⟩

@[simp] theorem mirror_mirror (c : IC) : c.mirror.mirror = c := rfl

theorem mirror_involutive : Function.Involutive mirror := mirror_mirror

@[simp] theorem pre_mirror (c : IC) : c.mirror.pre = c.post := rfl

@[simp] theorem post_mirror (c : IC) : c.mirror.post = c.pre := rfl

@[simp] theorem words_mirror (c : IC) : c.mirror.words = c.words := by
  simp only [words, pre_mirror, post_mirror]; omega

end IC

/-- The constituents of a mother read right to left. -/
def mirror (l : List IC) : List IC := (l.map IC.mirror).reverse

@[simp] theorem length_mirror (l : List IC) : (mirror l).length = l.length := by simp [mirror]

@[simp] theorem mirror_mirror (l : List IC) : mirror (mirror l) = l := by
  simp [mirror, Function.comp_def]

theorem mirror_involutive : Function.Involutive mirror := mirror_mirror

theorem mirror_append (l l' : List IC) : mirror (l ++ l') = mirror l' ++ mirror l := by
  simp [mirror]

/-- The positions of the constructing words of the constituents `l`, the first of which starts
at position `k`. -/
def constructors (k : ℕ) : List IC → List ℕ
  | [] => []
  | c :: l => (k + c.pre) :: constructors (k + c.words) l

theorem constructors_concat (k : ℕ) (l : List IC) (d : IC) :
    constructors k (l ++ [d]) = constructors k l ++ [k + (l.map IC.words).sum + d.pre] := by
  induction l generalizing k with
  | nil => simp [constructors]
  | cons c l ih => simp [constructors, ih, add_assoc]

theorem le_of_mem_constructors {k p : ℕ} {l : List IC} (h : p ∈ constructors k l) :
    k ≤ p ∧ p < k + (l.map IC.words).sum := by
  induction l generalizing k with
  | nil => simp [constructors] at h
  | cons c l ih =>
    rw [constructors, List.mem_cons] at h
    rw [List.map_cons, List.sum_cons, IC.words]
    rcases h with rfl | h
    · omega
    · have := ih h
      rw [IC.words] at this
      omega

/-- (3.2) The constituent recognition domain: the positions from the word constructing the first
constituent to the word constructing the last. -/
def recognitionDomain (l : List IC) : Set ℕ := Set.ordConnectedHull {p | p ∈ constructors 0 l}

section

variable {l l' : List IC}

theorem recognitionDomain_eq_Icc (hl : l ≠ []) :
    recognitionDomain l =
      Set.Icc (l.head hl).pre ((l.dropLast.map IC.words).sum + (l.getLast hl).pre) := by
  rcases l with _ | ⟨c, l⟩
  · exact absurd rfl hl
  rcases l.eq_nil_or_concat' with rfl | ⟨l, d, rfl⟩
  · simp [recognitionDomain, constructors]
  have e : (c :: (l ++ [d])).dropLast = c :: l := by rw [← List.cons_append, List.dropLast_concat]
  have hd : (c :: (l ++ [d])).getLast hl = d := by simp
  rw [List.head_cons, e, hd, List.map_cons, List.sum_cons, recognitionDomain, constructors,
    constructors_concat]
  have h (p : ℕ) (hp : p ∈ (0 + c.pre) :: (constructors (0 + c.words) l ++
      [0 + c.words + (l.map IC.words).sum + d.pre])) :
      c.pre ≤ p ∧ p ≤ c.words + (l.map IC.words).sum + d.pre := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · simp only [IC.words]; omega
    · have := le_of_mem_constructors hp
      simp only [IC.words] at this ⊢
      omega
    · simp only [IC.words]; omega
  exact Set.ordConnectedHull_eq_Icc ⟨by simp, fun p hp ↦ (h p hp).1⟩
    ⟨by simp, fun p hp ↦ (h p hp).2⟩

theorem recognitionDomain_nonempty (hl : l ≠ []) : (recognitionDomain l).Nonempty := by
  rcases l with _ | ⟨c, l⟩
  · exact absurd rfl hl
  · exact ⟨0 + c.pre, Set.subset_ordConnectedHull _ (by simp [constructors])⟩

-- the domain leaves out the words before the first constructing word and after the last
theorem card_recognitionDomain_add (hl : l ≠ []) :
    (recognitionDomain l).ncard + ((l.head hl).pre + (l.getLast hl).post) =
      (l.map IC.words).sum := by
  have h₁ : (l.map IC.words).sum = (l.dropLast.map IC.words).sum + (l.getLast hl).words := by
    conv_lhs => rw [← List.dropLast_append_getLast hl]
    simp
  have h₂ := recognitionDomain_nonempty hl
  rw [recognitionDomain_eq_Icc hl, Set.nonempty_Icc] at h₂
  rw [recognitionDomain_eq_Icc hl, Set.ncard_Icc_nat, h₁, IC.words]
  omega

theorem card_recognitionDomain_pos (hl : l ≠ []) : 0 < (recognitionDomain l).ncard :=
  (Set.ncard_pos (by rw [recognitionDomain_eq_Icc hl]; exact Set.finite_Icc _ _)).2
    (recognitionDomain_nonempty hl)

-- (3.13) is blind to the direction of reading
theorem card_recognitionDomain_mirror (l : List IC) :
    (recognitionDomain (mirror l)).ncard = (recognitionDomain l).ncard := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  have hm : mirror l ≠ [] := by simpa [mirror] using hl
  have h₁ := card_recognitionDomain_add hl
  have h₂ := card_recognitionDomain_add hm
  have hw : ((mirror l).map IC.words).sum = (l.map IC.words).sum := by
    simp [mirror, List.sum_reverse, Function.comp_def]
  have hh : ((mirror l).head hm).pre = (l.getLast hl).post := by
    simp [mirror, List.head_reverse]
  have hg : ((mirror l).getLast hm).post = (l.head hl).pre := by
    simp [mirror, List.getLast_reverse]
  omega

/-- (3.13) The ratio of immediate constituents to the words of the recognition domain. -/
noncomputable def icToWord (l : List IC) : ℚ := l.length / (recognitionDomain l).ncard

theorem icToWord_mirror (l : List IC) : icToWord (mirror l) = icToWord l := by
  rw [icToWord, icToWord, length_mirror, card_recognitionDomain_mirror]

/-- The number of words of the recognition domain up to the last word of the `i`-th
constituent. -/
noncomputable def wordsUpTo (l : List IC) (i : ℕ) : ℕ :=
  (recognitionDomain l ∩ Set.Iio ((l.take i).map IC.words).sum).ncard

theorem wordsUpTo_eq (hl : l ≠ []) (i : ℕ) :
    wordsUpTo l i = min ((l.take i).map IC.words).sum
      ((l.dropLast.map IC.words).sum + (l.getLast hl).pre + 1) - (l.head hl).pre := by
  rw [wordsUpTo, recognitionDomain_eq_Icc hl, ← Set.ncard_Ico_nat]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
  omega

theorem wordsUpTo_eq_min (hl : l ≠ []) (i : ℕ) : wordsUpTo l i =
    min (((l.take i).map IC.words).sum - (l.head hl).pre) (recognitionDomain l).ncard := by
  rw [wordsUpTo_eq hl, recognitionDomain_eq_Icc hl, Set.ncard_Icc_nat]
  omega

theorem wordsUpTo_succ_pos (hl : l ≠ []) (i : ℕ) : 0 < wordsUpTo l (i + 1) := by
  have h₂ := recognitionDomain_nonempty hl
  rw [recognitionDomain_eq_Icc hl, Set.nonempty_Icc] at h₂
  rw [wordsUpTo_eq hl]
  rcases l with _ | ⟨c, l⟩
  · exact absurd rfl hl
  simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.head_cons, IC.words] at h₂ ⊢
  omega

/-- (3.15) The left-to-right ratio: the `i`-th constituent scores `i` over the words of the domain
up to its last word, and the ratio is the mean of the scores. -/
noncomputable def leftToRight (l : List IC) : ℚ :=
  (∑ i ∈ Finset.range l.length, ((i : ℚ) + 1) / wordsUpTo l (i + 1)) / l.length

/-! ### The best orders of given constituents -/

/-- (3.14): of two orders of the same constituents, the ratio of constituents to words prefers the
one whose first constituent has more words before its constructing word and whose last has more
after it, taken together. -/
theorem icToWord_le_icToWord_iff (h : l.Perm l') (hl : l ≠ []) (hl' : l' ≠ []) :
    icToWord l' ≤ icToWord l ↔
      (l'.head hl').pre + (l'.getLast hl').post ≤ (l.head hl).pre + (l.getLast hl).post := by
  have h₁ := card_recognitionDomain_add hl
  have h₂ := card_recognitionDomain_add hl'
  rw [(h.map IC.words).sum_eq] at h₁
  rw [icToWord, icToWord, h.length_eq, div_le_div_iff_of_pos_left
    (by exact_mod_cast List.length_pos_iff.2 hl')
    (by exact_mod_cast card_recognitionDomain_pos hl')
    (by exact_mod_cast card_recognitionDomain_pos hl), Nat.cast_le]
  omega

-- the first constituents are shortest, taken together, in the order of increasing length
theorem sum_take_words_le (h : l.Perm l') (hs : l.Pairwise (·.words ≤ ·.words)) (i : ℕ) :
    ((l.take i).map IC.words).sum ≤ ((l'.take i).map IC.words).sum := by
  obtain ⟨u, hu, hul⟩ := (List.take_sublist i l').subperm.trans h.symm.subperm
  have : Std.Refl fun c d : IC ↦ c.words ≤ d.words := ⟨fun _ ↦ le_rfl⟩
  have := (List.forall₂_map_right_iff.2
    (List.forall₂_map_left_iff.2 (hs.forall₂_take_of_sublist hul))).sum_le_sum
  rwa [(hu.map _).sum_eq, hu.length_eq, List.length_take, ← h.length_eq, ← List.take_take,
    List.take_length] at this

theorem wordsUpTo_le_of_icToWord_le (h : l.Perm l') (hl : l ≠ []) (hl' : l' ≠ [])
    (hs : l.Pairwise (·.words ≤ ·.words)) (hpre : (l'.head hl').pre ≤ (l.head hl).pre)
    (hr : icToWord l' ≤ icToWord l) (i : ℕ) : wordsUpTo l i ≤ wordsUpTo l' i := by
  have h₁ := card_recognitionDomain_add hl
  have h₂ := card_recognitionDomain_add hl'
  have h₃ := (icToWord_le_icToWord_iff h hl hl').1 hr
  have h₄ := sum_take_words_le h hs i
  rw [(h.map IC.words).sum_eq] at h₁
  rw [wordsUpTo_eq_min hl, wordsUpTo_eq_min hl']
  omega

/-- (3.15): of two orders of the same constituents, the one of increasing length scores at least as
high left to right, when its first constituent has as many words before its constructing word and
its ratio of constituents to words is as high. -/
theorem leftToRight_le_of_icToWord_le (h : l.Perm l') (hl : l ≠ []) (hl' : l' ≠ [])
    (hs : l.Pairwise (·.words ≤ ·.words)) (hpre : (l'.head hl').pre ≤ (l.head hl).pre)
    (hr : icToWord l' ≤ icToWord l) : leftToRight l' ≤ leftToRight l := by
  rw [leftToRight, leftToRight, h.length_eq]
  gcongr with i
  · exact_mod_cast wordsUpTo_succ_pos hl i
  · exact wordsUpTo_le_of_icToWord_le h hl hl' hs hpre hr (i + 1)

-- for constituents constructed by their first word, end weight makes the domain shortest
theorem icToWord_le_of_pairwise (h : l.Perm l') (hpre : ∀ c ∈ l, c.pre = 0)
    (hs : l.Pairwise (·.words ≤ ·.words)) : icToWord l' ≤ icToWord l := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [h.nil_eq]
  have hl' : l' ≠ [] := fun e ↦ hl (List.perm_nil.1 (e ▸ h))
  refine (icToWord_le_icToWord_iff h hl hl').2 ?_
  have hm := h.mem_iff.2 (List.getLast_mem hl')
  have h₁ := hpre _ (h.mem_iff.2 (List.head_mem hl'))
  have h₂ := hpre _ hm
  have h₃ := hpre _ (List.getLast_mem hl)
  have hw : (l'.getLast hl').words ≤ (l.getLast hl).words := by
    rw [← List.dropLast_append_getLast hl, List.pairwise_append] at hs
    rw [← List.dropLast_append_getLast hl, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    exacts [hs.2.2 _ hm _ (List.mem_singleton_self _), hm ▸ le_rfl]
  rw [IC.words, IC.words] at hw
  omega

/-- (3.15): constituents constructed by their first word score highest left to right in the order
of increasing length. -/
theorem leftToRight_le_of_pairwise (h : l.Perm l') (hpre : ∀ c ∈ l, c.pre = 0)
    (hs : l.Pairwise (·.words ≤ ·.words)) : leftToRight l' ≤ leftToRight l := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [h.nil_eq]
  have hl' : l' ≠ [] := fun e ↦ hl (List.perm_nil.1 (e ▸ h))
  exact leftToRight_le_of_icToWord_le h hl hl' hs
    ((hpre _ (h.mem_iff.2 (List.head_mem hl'))).trans_le (Nat.zero_le _))
    (icToWord_le_of_pairwise h hpre hs)

theorem wordsUpTo_of_lt (hpre : ∀ c ∈ l, c.pre = 0) {i : ℕ} (hi : i < l.length) :
    wordsUpTo l i = ((l.take i).map IC.words).sum := by
  have hl : l ≠ [] := by rintro rfl; simp at hi
  have := List.monotone_sum_take (l.map IC.words) (Nat.le_sub_one_of_lt hi)
  simp only [← List.map_take, ← List.dropLast_eq_take] at this
  rw [wordsUpTo_eq hl, hpre _ (List.head_mem hl), hpre _ (List.getLast_mem hl)]
  omega

/-- Constituents constructed by their first word score as high left to right as in the order of
increasing length only in an order of increasing length. -/
theorem leftToRight_eq_iff_of_pairwise (h : l.Perm l') (hpre : ∀ c ∈ l, c.pre = 0)
    (hs : l.Pairwise (·.words ≤ ·.words)) :
    leftToRight l' = leftToRight l ↔ l'.Pairwise (·.words ≤ ·.words) := by
  have hpre' : ∀ c ∈ l', c.pre = 0 := fun c hc ↦ hpre c (h.mem_iff.2 hc)
  refine ⟨fun e ↦ ?_, fun hs' ↦ (leftToRight_le_of_pairwise h hpre hs).antisymm
    (leftToRight_le_of_pairwise h.symm hpre' hs')⟩
  rcases eq_or_ne l [] with rfl | hl
  · simp [← h.nil_eq]
  have hl' : l' ≠ [] := fun e ↦ hl (List.perm_nil.1 (e ▸ h))
  have hn : (l.length : ℚ) ≠ 0 := by simpa using hl
  have hw := wordsUpTo_le_of_icToWord_le h hl hl' hs
    ((hpre' _ (List.head_mem hl')).trans_le (Nat.zero_le _)) (icToWord_le_of_pairwise h hpre hs)
  have hle : ∀ i ∈ Finset.range l.length,
      ((i : ℚ) + 1) / wordsUpTo l' (i + 1) ≤ ((i : ℚ) + 1) / wordsUpTo l (i + 1) := fun i _ ↦ by
    gcongr
    exacts [by exact_mod_cast wordsUpTo_succ_pos hl i, hw (i + 1)]
  rw [leftToRight, leftToRight, ← h.length_eq, div_left_inj₀ hn,
    Finset.sum_eq_sum_iff_of_le hle] at e
  have hm : l'.map IC.words = l.map IC.words := by
    refine List.eq_of_sum_take_eq (by simp [h.length_eq]) fun i hi ↦ ?_
    rw [List.length_map, ← h.length_eq] at hi
    rw [← List.map_take, ← List.map_take]
    rcases hi.eq_or_lt with rfl | hi
    · rw [List.take_length, h.length_eq, List.take_length, (h.map _).sum_eq]
    rcases i with _ | i
    · simp
    have := e i (Finset.mem_range.2 (by omega))
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' (by positivity), inv_inj,
      Nat.cast_inj] at this
    rw [← wordsUpTo_of_lt hpre' (h.length_eq ▸ hi), ← wordsUpTo_of_lt hpre hi, this]
  exact List.pairwise_map.1 (hm ▸ List.pairwise_map.2 hs)

end

/-! ### Mother Node Construction -/

/-- (3.6) The category of the mother that a word of a given category constructs, one at most:
determiners and nouns construct noun phrases, verbs verb phrases, adpositions adpositional
phrases, adjectives adjective phrases, complementizers the clause they introduce, and auxiliaries
the clause. -/
def mother : Cat → Option Cat
  | .Det | .N => some .N
  | .V => some .V
  | .P => some .P
  | .Adj => some .Adj
  | .C => some .C
  | .Aux => some .S
  | _ => none

variable {W : Type*}

/-- The tree `t` is a word whose category constructs a mother of category `c`. -/
def Constructs (c : Cat) (t : PhraseStructure.Tree Cat W) : Prop :=
  ∃ x ∈ t.value.terminal?, mother x.1 = some c

instance (c : Cat) (t : PhraseStructure.Tree Cat W) : Decidable (Constructs c t) :=
  inferInstanceAs (Decidable (∃ x ∈ _, _))

/-- (3.3) Mother Node Construction: a constituent enters its mother's domain at the first of its
daughter words whose category constructs it, a word at itself. -/
def toIC : PhraseStructure.Tree Cat W → Option IC
  | RoseTree.node (.terminal _ _) [] => some ⟨0, 0⟩
  | RoseTree.node (.phrase c _) ds =>
    (ds.findIdx? (decide <| Constructs c ·)).map fun j ↦
      ⟨((ds.take j).map fun d ↦ (Tree.yield d).length).sum,
        ((ds.drop (j + 1)).map fun d ↦ (Tree.yield d).length).sum⟩
  | _ => none

/-- The immediate constituents of the mother `t`, when Mother Node Construction places each. -/
def ics (t : PhraseStructure.Tree Cat W) : Option (List IC) := t.children.mapM toIC

/-! ### Two constituents -/

theorem icToWord_pair (x y : IC) : icToWord [x, y] = 2 / (x.post + y.pre + 2) := by
  have h := card_recognitionDomain_add (l := [x, y]) (by simp)
  simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, IC.words] at h
  rw [icToWord, show (recognitionDomain [x, y]).ncard = x.post + y.pre + 2 by omega]
  push_cast
  rfl


theorem leftToRight_pair (x y : IC) :
    leftToRight [x, y] = (1 / (x.post + 1) + 2 / (x.post + 1 + (y.pre + 1))) / 2 := by
  have h₁ : wordsUpTo [x, y] 1 = x.post + 1 := by
    rw [wordsUpTo_eq (by simp)]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.dropLast_cons_cons, List.dropLast_singleton, List.getLast_cons_cons,
      List.getLast_singleton, List.head_cons, IC.words]
    omega
  have h₂ : wordsUpTo [x, y] 2 = x.post + 1 + (y.pre + 1) := by
    rw [wordsUpTo_eq (by simp)]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.dropLast_cons_cons, List.dropLast_singleton, List.getLast_cons_cons,
      List.getLast_singleton, List.head_cons, IC.words]
    omega
  norm_num [leftToRight, Finset.sum_range_succ, h₁, h₂]

-- the left-to-right ratio of two constituents against that of their mirror image
theorem leftToRight_pair_sub_mirror (x y : IC) :
    leftToRight [x, y] - leftToRight (mirror [x, y]) =
      (1 / (x.post + 1) - 1 / (y.pre + 1)) / 2 := by
  rw [show mirror [x, y] = [y.mirror, x.mirror] from rfl, leftToRight_pair, leftToRight_pair,
    IC.post_mirror, IC.pre_mirror]
  ring

-- (3.16′): three orders of two single words and a four-word clause score 83.3%, 63.3%, and 38.3%
theorem leftToRight_3_16 :
    leftToRight [⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩] = 5 / 6 ∧ leftToRight [⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩] = 19 / 30 ∧
      leftToRight [⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩] = 23 / 60 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [leftToRight, wordsUpTo_eq, IC.words, Finset.sum_range_succ]

-- (3.16a) over (3.16b), where the clause is constructed by its last word
theorem leftToRight_3_16_le :
    leftToRight [⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩] ≤ leftToRight [⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩] :=
  leftToRight_le_of_icToWord_le (.cons _ (.swap _ _ _)) (by simp) (by simp) (by simp [IC.words])
    (by simp) ((icToWord_le_icToWord_iff (.cons _ (.swap _ _ _)) (by simp) (by simp)).2 (by simp))

/-! ### A head over a phrase, (3.22) -/

/-- A phrase whose head has a complement of `m` words, the head in direction `d`. -/
def phrase : HeadDirection → ℕ → IC
  | .headInitial, m => ⟨0, m⟩
  | .headFinal, m => ⟨m, 0⟩

/-- (3.22) The constituents of a head over a phrase whose head has a complement of `m` words, the
two heads in directions `top` and `bottom`: `[V [P NP]]` for two head-initial heads. -/
def binary (top bottom : HeadDirection) (m : ℕ) : List IC :=
  match top with
  | .headInitial => [⟨0, 0⟩, phrase bottom m]
  | .headFinal => [phrase bottom m, ⟨0, 0⟩]

-- (3.21): the four orders of a head over a phrase come in mirror pairs
theorem binary_swap (top bottom : HeadDirection) (m : ℕ) :
    binary top.swap bottom.swap m = mirror (binary top bottom m) := by
  cases top <;> cases bottom <;> rfl

theorem binary_zero (top bottom : HeadDirection) : binary top bottom 0 = [⟨0, 0⟩, ⟨0, 0⟩] := by
  cases top <;> cases bottom <;> rfl

theorem leftToRight_binary_consistent (d : HeadDirection) (m : ℕ) :
    leftToRight (binary d d m) = 1 := by
  cases d <;> rw [binary, phrase, leftToRight_pair] <;> norm_num

theorem leftToRight_initial_final (m : ℕ) :
    leftToRight (binary .headInitial .headFinal m) = (1 + 2 / (m + 2)) / 2 := by
  rw [binary, phrase, leftToRight_pair]; push_cast; ring

theorem leftToRight_final_initial (m : ℕ) :
    leftToRight (binary .headFinal .headInitial m) = (1 / (m + 1) + 2 / (m + 2)) / 2 := by
  rw [binary, phrase, leftToRight_pair]; push_cast; ring

theorem icToWord_binary_consistent (d : HeadDirection) (m : ℕ) : icToWord (binary d d m) = 1 := by
  cases d <;> norm_num [binary, phrase, icToWord_pair]

theorem icToWord_binary_swap (d : HeadDirection) (m : ℕ) :
    icToWord (binary d d.swap m) = 2 / (m + 2) := by
  cases d <;> norm_num [binary, phrase, icToWord_pair]

/-- (3.22), pp. 96–97 and 254: when the lower head has a complement, the two consistent orders of
a head over a phrase score 100%, the head kept leftmost `[C IC]` scores less, and the phrase kept
leftmost `[IC C]` less still. -/
theorem leftToRight_binary_lt {m : ℕ} (hm : 0 < m) (d : HeadDirection) :
    leftToRight (binary .headFinal .headInitial m) <
        leftToRight (binary .headInitial .headFinal m) ∧
      leftToRight (binary .headInitial .headFinal m) < leftToRight (binary d d m) ∧
      leftToRight (binary d d m) = 1 := by
  rw [leftToRight_initial_final, leftToRight_final_initial, leftToRight_binary_consistent]
  have hm : (0 : ℚ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, rfl⟩
  · rw [div_lt_div_iff_of_pos_right two_pos, add_lt_add_iff_right,
      div_lt_one (by positivity)]
    linarith
  · rw [div_lt_one two_pos, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    linarith

-- pp. 96–97: left to right the consistent orders are preferred when the lower head has a complement
theorem prefersHarmony_leftToRight_iff {m : ℕ} :
    WordOrder.PrefersHarmony (fun top bottom ↦ leftToRight (binary top bottom m)) ↔ 0 < m := by
  refine ⟨fun h ↦ Nat.pos_of_ne_zero ?_, fun hm top bottom d hne ↦ ?_⟩
  · rintro rfl
    have := h .headInitial .headFinal .headInitial (by decide)
    simp only [binary_zero, lt_self_iff_false] at this
  · have h := leftToRight_binary_lt hm d
    cases top <;> cases bottom
    exacts [absurd rfl hne, h.2.1, h.1.trans h.2.1, absurd rfl hne]

-- the ratio of constituents to words has the same preference
theorem prefersHarmony_icToWord_iff {m : ℕ} :
    WordOrder.PrefersHarmony (fun top bottom ↦ icToWord (binary top bottom m)) ↔ 0 < m := by
  have h : ∀ top bottom, icToWord (binary top.swap bottom.swap m) =
      icToWord (binary top bottom m) := fun top bottom ↦ by rw [binary_swap, icToWord_mirror]
  refine (WordOrder.prefersHarmony_iff_of_swap h).trans ?_
  rw [show HeadDirection.headFinal = HeadDirection.headInitial.swap from rfl,
    icToWord_binary_swap, icToWord_binary_consistent, div_lt_one (by positivity)]
  rw [← Nat.cast_pos (α := ℚ)]
  constructor <;> intro <;> linarith

/-! ### (5.3) and (5.4) -/

section Examples

open PhraseStructure.Tree (node terminal)

/-- (5.3): *played the friends with*, the verb before a postpositional phrase. -/
def ex5_3 : PhraseStructure.Tree Cat String :=
  node .V [terminal .V "played",
    node .P [node .N [terminal .Det "the", terminal .N "friends"], terminal .P "with"]]

/-- (5.4): *with the friends played*, a prepositional phrase before the verb. -/
def ex5_4 : PhraseStructure.Tree Cat String :=
  node .V [node .P [terminal .P "with", node .N [terminal .Det "the", terminal .N "friends"]],
    terminal .V "played"]

/-- (5.3'), (5.4'), p. 255: the domains of (5.3) and (5.4) are mirror images of each other; both
recognize two constituents in four words, 50%, but read left to right (5.3) scores 75% and
(5.4) 42%. -/
theorem ratios_5_3 :
    ics ex5_3 = some (binary .headInitial .headFinal 2) ∧
      ics ex5_4 = some (mirror (binary .headInitial .headFinal 2)) ∧
      icToWord (binary .headInitial .headFinal 2) = 1 / 2 ∧
      icToWord (mirror (binary .headInitial .headFinal 2)) = 1 / 2 ∧
      leftToRight (binary .headInitial .headFinal 2) = 3 / 4 ∧
      leftToRight (mirror (binary .headInitial .headFinal 2)) = 5 / 12 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · norm_num [icToWord, recognitionDomain_eq_Icc, binary, phrase, IC.words]
  · rw [icToWord_mirror]; norm_num [icToWord, recognitionDomain_eq_Icc, binary, phrase, IC.words]
  · rw [leftToRight_initial_final]; norm_num
  · rw [← binary_swap, HeadDirection.swap_headInitial, HeadDirection.swap_headFinal,
      leftToRight_final_initial]
    norm_num

end Examples

end Hawkins1994
