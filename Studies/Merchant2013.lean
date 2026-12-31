module

public import Linglib.Syntax.Minimalist.Ellipsis
public import Linglib.Syntax.Minimalist.Verbal.Voice.Basic
public import Linglib.Syntax.Projection.Extended
public import Linglib.Data.Examples.Merchant2013
public import Linglib.Data.Examples.Readers

/-!
# Merchant (2013): Voice and ellipsis

An elided phrase may differ from its antecedent in voice under English VP-ellipsis and under no
other ellipsis. Sluicing, fragment answers, gapping, stripping, and pseudogapping reject the
mismatch, though their nonelliptical counterparts accept the voice switch. Merchant derives the
uneven distribution from a syntactic identity condition and the size of the elided phrase. Voice is
the value of a head, Voice, above the v heads that regulate argument structure. VP-ellipsis elides
its complement vP, so Voice escapes the identity condition, while every other ellipsis elides a
phrase containing VoiceP. An alternation in argument structure survives no ellipsis, since every
elided phrase contains the v heads.

## Main results

* `Merchant2013.rows_predicted_iff`: the judgments follow from the size of the elided phrase.
* `Merchant2013.deletes_v`: every ellipsis elides the v heads.
* `Merchant2013.spine_nobodyDid`: the heads of the tree of a clause with VP-ellipsis are those of
  the clausal spine up to T, and the elided vP has the heads below Voice.

## Implementation notes

* An example records the voice of its antecedent and of its elided clause, as the paper's headings
  state them, or the v heads of the two when they alternate in argument structure; the example is
  licit when the two clauses meet the substrate's identity condition,
  `Minimalist.Ellipsis.Identical`, so an ellipsis tolerates a difference when it spares the head.
* An analysis gives each kind of ellipsis the head bearing [E] on the clausal spine of
  `Minimalist.Ellipsis`. In `analysis`, Merchant's own, VP-ellipsis puts [E] on Voice (21), sluicing
  and fragment answers on C (17), and pseudogapping on T, eliding a node that is or includes VoiceP
  (§3.2); gapping and stripping are put on C, the paper committing only to a site that contains
  VoiceP.
* The paper's distinct v heads, v_trans, v_obj, and the applicative v's of (47), share the
  substrate's single v.
* A row without ellipsis is a nonelliptical control. An example marked ? counts as accepted: the
  controls tolerate an awkward switch (26a), and pseudogapping without a mismatch is ? (45b), (46b)
  against * with one (45a), (46a).
* The claim that no language is the inverse of English (p. 94) is Sailor's generalization,
  `Minimalist.Ellipsis.domain_mono`.
* Not rows: (4), Sag's footnote; (27), Danish VP-anaphora with *det*; (38d), printed with variant
  notation; (39b), the string of (39a) with its intended parse; and the repetitions (19), (23a), and
  (47a).

## References

* [merchant-2013]
* [merchant-2004]
* [sag-1976]
* [johnson-2004]
* [kehler-2002]
-/

@[expose] public section

namespace Merchant2013

open Minimalist Minimalist.Ellipsis Spine

/-- The kinds of ellipsis the paper compares. -/
inductive Kind
  | vpEllipsis
  | sluicing
  | fragmentAnswer
  | gapping
  | stripping
  | pseudogapping
  deriving DecidableEq, Fintype, Repr

/-- Merchant's analysis. -/
def analysis : Kind → Ellipsis clausalSpine
  | .vpEllipsis => vpEllipsis
  | .sluicing | .fragmentAnswer | .gapping | .stripping => sluicing
  | .pseudogapping => ⟨.T, by decide⟩

open PhraseStructure in
/-- (21c): *nobody did*, eliding *look into this problem*, with the trace of the subject in the
specifier of vP. -/
def nobodyDid : Tree Cat String :=
  ltree% [T [D "nobody"] [T [T "did"] [Voice [Voice "[E]"]
    [v (Tree.trace 2 .D) [v [v "v_trans"] [V [V "look_into"] [D "this problem"]]]]]]]

/-- The clause projects the heads of the clausal spine below C, and its elided vP the complement of
the head that bears [E] in VP-ellipsis. -/
theorem spine_nobodyDid :
    nobodyDid.spine Cat.lexical = clausalSpine.below .C ∧
      nobodyDid[(⟨[1, 1, 1]⟩ : GornAddress)]?.map (PhraseStructure.Tree.spine Cat.lexical) =
        some (clausalSpine.below vpEllipsis.ePosition) := by
  decide

/-- The v heads whose alternation the paper examines (§3.3): v_trans and its unaccusative and
middle counterparts, the double-object v_obj, the applicative v's selecting *with*, *on*, and *to*,
and a v with no prepositional argument. -/
inductive Alternant
  | transitive
  | unaccusative
  | middle
  | doubleObject
  | applicativeWith
  | applicativeOn
  | applicativeTo
  | plain
  deriving DecidableEq, Repr

/-- An example consists of its ellipsis, if any, the voice of its antecedent and elided clause,
their v heads where they alternate, and the reading of a pronounced *again*. -/
structure Clause where
  ellipsis : Option Kind
  voice : Option (Voice.Head × Voice.Head)
  v : Option (Alternant × Alternant)
  again : Option AgainReading

/-- The head of the antecedent at a site, a Voice head or a v head, where the example records
one. -/
def Clause.antecedent (c : Clause) : Site → Option (Voice.Head ⊕ Alternant)
  | .head .Voice => c.voice.map fun p ↦ .inl p.1
  | .head .v => c.v.map fun p ↦ .inr p.1
  | _ => none

/-- The head of the elided clause at a site. -/
def Clause.target (c : Clause) : Site → Option (Voice.Head ⊕ Alternant)
  | .head .Voice => c.voice.map fun p ↦ .inl p.2
  | .head .v => c.v.map fun p ↦ .inr p.2
  | _ => none

/-- The example is licit under the analysis `f` when its elided clause is identical to its
antecedent and its ellipsis spares a pronounced *again*. -/
def Licit (f : Kind → Ellipsis clausalSpine) (c : Clause) : Prop :=
  ∀ k ∈ c.ellipsis, (f k).Identical c.antecedent c.target ∧ ∀ r ∈ c.again, (f k).Spares r.site

instance (f : Kind → Ellipsis clausalSpine) : DecidablePred (Licit f) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ k ∈ _, _))

/-- The sites the elided clause must spare: the heads at which it differs from its antecedent,
and the adjunction site of a pronounced *again*. -/
def Clause.sites (c : Clause) : List Site :=
  [.head .Voice, .head .v].filter (fun x ↦ c.antecedent x ≠ c.target x) ++
    c.again.toList.map AgainReading.site

theorem Clause.antecedent_eq_target (c : Clause) {x : Site}
    (hx : x ∉ [Site.head .Voice, .head .v]) : c.antecedent x = c.target x := by
  fun_cases Clause.antecedent c x <;> simp_all [Clause.target]

theorem licit_iff_forall_sites {f : Kind → Ellipsis clausalSpine} {c : Clause} :
    Licit f c ↔ ∀ k ∈ c.ellipsis, ∀ x ∈ c.sites, (f k).Spares x := by
  refine forall₂_congr fun k _ ↦ ?_
  simp only [Clause.sites, List.mem_append, List.mem_filter, decide_eq_true_eq, or_imp, forall_and]
  refine and_congr ⟨fun h x hx hd ↦ hx.2 (h hd), fun h x hx ↦ by_contra fun hne ↦ ?_⟩
    (by cases c.again <;> simp)
  exact h x ⟨not_imp_comm.1 c.antecedent_eq_target hne, hne⟩ hx

/-- An example of the paper with its judgment. -/
structure Row where
  clause : Clause
  judgment : Judgment

def voiceTable : List (String × Voice.Head) :=
  [("active", Voice.agentive), ("passive", Voice.passive)]

def alternantTable : List (String × Alternant) :=
  [("transitive", .transitive), ("unaccusative", .unaccusative), ("middle", .middle),
    ("doubleObject", .doubleObject), ("applicativeWith", .applicativeWith),
    ("applicativeOn", .applicativeOn), ("applicativeTo", .applicativeTo), ("plain", .plain)]

def Row.ofDatum (ex : Datum) : Option Row := do
  let k ← ex.parse? "ellipsis"
    [("vpEllipsis", some Kind.vpEllipsis), ("sluicing", some .sluicing),
      ("fragmentAnswer", some .fragmentAnswer), ("gapping", some .gapping),
      ("stripping", some .stripping), ("pseudogapping", some .pseudogapping), ("none", none)]
  let voice := do
    pure (← ex.parse? "antecedentVoice" voiceTable, ← ex.parse? "targetVoice" voiceTable)
  let v := do pure (← ex.parse? "antecedentV" alternantTable, ← ex.parse? "targetV" alternantTable)
  let again := ex.readings.findSome? fun (n, _) ↦
    [("repetitive", AgainReading.repetitive), ("restitutive", .restitutive)].lookup n
  pure ⟨⟨k, voice, v, again⟩, ex.judgment⟩

def rows : List Row := Examples.all.filterMap Row.ofDatum

/-- The paper accepts an example it leaves unmarked or marks `?`. -/
def Accepted (j : Judgment) : Prop := j = .acceptable ∨ j = .marginal

instance (j : Judgment) : Decidable (Accepted j) := inferInstanceAs (Decidable (_ ∨ _))

theorem length_rows : rows.length = Examples.all.length := by decide

theorem rows_predicted : ∀ r ∈ rows, (Accepted r.judgment ↔ Licit analysis r.clause) := by
  decide

/-! ### The analyses the judgments admit -/

/-- An analysis on which VP-ellipsis puts [E] on Voice and every other ellipsis deletes Voice. -/
def VoiceSplit (f : Kind → Ellipsis clausalSpine) : Prop :=
  f .vpEllipsis = vpEllipsis ∧ ∀ k ≠ .vpEllipsis, (f k).Deletes (.head .Voice)

theorem analysis_voiceSplit : VoiceSplit analysis := ⟨rfl, by decide⟩

theorem rank_le_of_mem_sites {c : Clause} {x : Site} (hx : x ∈ c.sites) :
    clausalSpine.rank x ≤ clausalSpine.rank (.head .Voice) := by
  simp only [Clause.sites, List.mem_append, List.mem_filter, List.mem_map, Option.mem_toList] at hx
  rcases hx with ⟨hx, -⟩ | ⟨r, -, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · cases r <;> decide

theorem licit_iff_of_voiceSplit {f g : Kind → Ellipsis clausalSpine} (hf : VoiceSplit f)
    (hg : VoiceSplit g) (c : Clause) : Licit f c ↔ Licit g c := by
  rw [licit_iff_forall_sites, licit_iff_forall_sites]
  refine forall₂_congr fun k _ ↦ forall₂_congr fun x hx ↦ ?_
  by_cases hk : k = .vpEllipsis
  · rw [hk, hf.1, hg.1]
  · exact iff_of_false (fun h ↦ h ((hf.2 k hk).of_rank_le (rank_le_of_mem_sites hx)))
      fun h ↦ h ((hg.2 k hk).of_rank_le (rank_le_of_mem_sites hx))

theorem licit_iff_spares {f : Kind → Ellipsis clausalSpine} {c : Clause} {k : Kind} {x : Site}
    (hk : c.ellipsis = some k) (hx : c.sites = [x]) : Licit f c ↔ (f k).Spares x := by
  simp [licit_iff_forall_sites, hk, hx]

/-- The judgments admit exactly the analyses on which VP-ellipsis puts [E] on Voice and every
other ellipsis deletes Voice: VP-ellipsis tolerates a voice mismatch (1), (2) but not a mismatch
in v (30), and every other ellipsis rejects a voice mismatch ((3), (5)–(11), (25)). -/
theorem rows_predicted_iff (f : Kind → Ellipsis clausalSpine) :
    (∀ r ∈ rows, (Accepted r.judgment ↔ Licit f r.clause)) ↔ VoiceSplit f := by
  refine ⟨fun h ↦ ⟨eq_vpEllipsis_iff_spares_voice.2 ⟨?_, ?_⟩, fun k hk ↦ ?_⟩, fun hf r hr ↦
    (rows_predicted r hr).trans (licit_iff_of_voiceSplit analysis_voiceSplit hf r.clause)⟩
  · obtain ⟨r, hr, hk, hx, hj⟩ : ∃ r ∈ rows, r.clause.ellipsis = some .vpEllipsis ∧
        r.clause.sites = [.head .Voice] ∧ Accepted r.judgment := by
      decide
    exact (licit_iff_spares hk hx).1 ((h r hr).1 hj)
  · obtain ⟨r, hr, hk, hx, hj⟩ : ∃ r ∈ rows, r.clause.ellipsis = some .vpEllipsis ∧
        r.clause.sites = [.head .v] ∧ ¬ Accepted r.judgment := by
      decide
    exact not_not.1 fun hs ↦ hj ((h r hr).2 ((licit_iff_spares hk hx).2 hs))
  · obtain ⟨r, hr, hk, hx, hj⟩ : ∃ r ∈ rows, r.clause.ellipsis = some k ∧
        r.clause.sites = [.head .Voice] ∧ ¬ Accepted r.judgment := by
      revert k; decide
    exact not_not.1 fun hs ↦ hj ((h r hr).2 ((licit_iff_spares hk hx).2 hs))

/-- On every analysis the judgments admit, every ellipsis deletes v, so no alternation in argument
structure survives any ellipsis: there is no position for [E] low enough to exclude the v heads
(p. 101). -/
theorem deletes_v {f : Kind → Ellipsis clausalSpine} (hf : VoiceSplit f) (k : Kind) :
    (f k).Deletes (.head .v) := by
  by_cases hk : k = .vpEllipsis
  · rw [hk, hf.1]
    decide
  · exact (hf.2 k hk).of_rank_le (by decide)

end Merchant2013
