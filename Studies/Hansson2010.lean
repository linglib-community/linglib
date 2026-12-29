module

public import Linglib.Phonology.Subregular.Stringset.Multitier
public import Linglib.Phonology.Harmony.Feature
public import Linglib.Phonology.Harmony.Language
public import Linglib.Languages.Navajo.Phonology
public import Linglib.Data.Examples.Hansson2010
public import Linglib.Data.Examples.Readers

/-!
# Hansson (2010): Consonant Harmony: Long-Distance Interaction in Phonology

Hansson opens a survey of consonant harmony with the sibilant harmony of Navajo. The alveolar and
postalveolar sibilants cannot co-occur in a word, and when morphemes that contain them are joined,
the rightmost sibilant determines the anteriority of every sibilant before it, across any vowels
and other consonants in between.

The harmony is a system on the feature [anterior] whose tier holds the sibilants, all of them
triggers and targets, and which spreads leftward. Its harmonic words, those whose sibilants all
agree, form a tier-based strictly 2-local language. The map gives every sibilant the value of the
rightmost one, so its outputs are harmonic, it fixes exactly the harmonic words, and it neutralizes
the contrast in every sibilant but the last.

The first-person subject prefix is an exception: after the s-perfective and s-destruct prefixes it
assimilates to the sibilant before it, which the map mispredicts, though harmony from the root still
overrides this assimilation.

## Implementation notes

The book's claims about the examples concern the classes of the sibilants, so the rows are read for
their sibilants and compared by [anterior] value. Voicing, which the s-perfective changes in two
forms under a condition the book sets aside, and the glottalization of affricates are not compared.
The book's correspondence-theoretic analysis, its typological survey, and its speech-error account
are not formalized.

## References

* [hansson-2010]
* [rose-walker-2011]
* [rose-walker-2004]
* [mcdonough-1991]
* [sapir-hoijer-1967]
-/

@[expose] public section

namespace Hansson2010

open Subregular Phonology Phonology.Harmony Navajo.Phonology
open TierStrictlyLocalGrammar (mem_ofForbiddenPairs_language_iff ofForbiddenPairs_language_congr)

/-! ### The harmony tier -/

/-- The class of a sibilant is its [anterior] value, `true` for the alveolar series and `false`
for the postalveolar, and a segment that is not a sibilant has none. -/
def sibilantClass (x : Segment) : Option Bool := if x.IsSibilant then x .anterior else none

/-- A segment is on the harmony tier when it has a class. -/
def OnTier (x : Segment) : Prop := (sibilantClass x).isSome

instance : DecidablePred OnTier := fun _ ↦ inferInstanceAs (Decidable (_ = true))

theorem isSibilant_of_onTier {x : Segment} (h : OnTier x) : x.IsSibilant := by
  by_contra hs
  simp [OnTier, sibilantClass, hs] at h

theorem sibilantClass_of_onTier {x : Segment} (h : OnTier x) : sibilantClass x = x .anterior :=
  ite_eq_left (isSibilant_of_onTier h)

theorem setFeature_anterior_isSibilant (x : Segment) (v : Bool) :
    (x.setFeature .anterior v).IsSibilant ↔ x.IsSibilant := by
  simp [Segment.IsSibilant]

theorem sibilantClass_setFeature {x : Segment} (h : OnTier x) (v : Bool) :
    sibilantClass (x.setFeature .anterior v) = some v := by
  rw [sibilantClass, ite_eq_left ((setFeature_anterior_isSibilant x v).2 (isSibilant_of_onTier h))]
  exact Segment.setFeature_apply_self x .anterior v

theorem onTier_setFeature {x : Segment} (h : OnTier x) (v : Bool) :
    OnTier (x.setFeature .anterior v) := by
  simp [OnTier, sibilantClass_setFeature h v]

/-- The sibilants of a word, in order. -/
abbrev tier (w : List Segment) : List Segment := w.filter (OnTier ·)

theorem onTier_of_mem_tier {w : List Segment} {x : Segment} (h : x ∈ tier w) : OnTier x :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-! ### The harmony system -/

/-- Navajo sibilant harmony is the harmony system on [anterior] whose targets are the sibilants and
whose other segments are transparent, spreading leftward from the right edge. -/
def navajo : System Segment := System.mk' .anterior OnTier (¬ OnTier ·) .right

@[simp] theorem pattern_onTier_iff (x : Segment) : navajo.pattern.OnTier x ↔ OnTier x := by
  by_cases h : OnTier x <;> simp [navajo, System.mk', System.ofFeature, h]

theorem pattern_tier (w : List Segment) : navajo.pattern.tier w = tier w :=
  List.filter_congr fun x _ ↦ by simp

theorem saturated : navajo.Saturated := fun x hx ↦ by
  rw [pattern_onTier_iff] at hx
  refine ⟨hx, by simp [navajo, System.mk', System.ofFeature, Pattern.Participates], ?_⟩
  change (x .anterior).isSome
  rwa [← sibilantClass_of_onTier hx]

theorem preservesTier : navajo.searchCopy.PreservesTier := fun v x hx ↦ by
  rw [System.searchCopy_tier, pattern_onTier_iff, pattern_onTier_iff]
  exact iff_of_true (onTier_setFeature ((pattern_onTier_iff x).1 hx.2) v)
    ((pattern_onTier_iff x).1 hx.2)

/-! ### The surface language -/

/-- The grammar of the harmonic words. -/
abbrev navajoSibilantHarmony : TierStrictlyLocalGrammar Segment :=
  navajo.pattern.toTierStrictlyLocalGrammar

theorem isTierStrictlyLocal : (navajoSibilantHarmony.language 2).IsTierStrictlyLocal 2 :=
  navajo.pattern.isTierStrictlyLocal

theorem mem_multitierLocallyTestable :
    navajoSibilantHarmony.language 2 ∈ Language.multitierLocallyTestable 2 :=
  isTierStrictlyLocal.mem_multitierLocallyTestable

-- Section 2.4.1.1: adjacent sibilants on the tier agree in [anterior]
theorem language_eq_ofForbiddenPairs : navajoSibilantHarmony.language 2 =
    (TierStrictlyLocalGrammar.ofForbiddenPairs
      (fun x y : Segment ↦ x .anterior ≠ y .anterior) OnTier).language 2 :=
  ofForbiddenPairs_language_congr pattern_onTier_iff fun _ _ hx hy ↦
    not_congr (navajo.pattern.licit_iff_of_participates (saturated _ hx).2.1 (saturated _ hy).2.1)

theorem mem_language_iff (w : List Segment) : w ∈ navajoSibilantHarmony.language 2 ↔
    ∀ x ∈ tier w, ∀ y ∈ tier w, x .anterior = y .anterior := by
  have : IsTrans Segment (fun x y ↦ x .anterior = y .anterior) := ⟨fun _ _ _ ↦ Eq.trans⟩
  have : Std.Symm (fun x y : Segment ↦ x .anterior = y .anterior) := ⟨fun _ _ ↦ Eq.symm⟩
  rw [language_eq_ofForbiddenPairs, mem_ofForbiddenPairs_language_iff]
  simp only [ne_eq, not_not]
  exact ⟨fun h ↦ h.pairwise.forall_of_forall fun _ _ ↦ rfl,
    fun h ↦ (List.pairwise_of_forall_mem_list h).isChain⟩

/-! ### Anticipatory harmony, section 1.1 -/

/-- Anticipatory sibilant harmony is the search-and-copy rule of the system. -/
abbrev anticipatory : List Segment → List Segment := navajo.searchCopy.apply

/-- Every sibilant takes the [anterior] value of the rightmost one, and the other segments are
unchanged. -/
theorem anticipatory_eq_map (w : List Segment) : anticipatory w = w.map fun s ↦
    if OnTier s then ((tier w).getLast?.bind (· .anterior)).elim s (s.setFeature .anterior ·)
    else s := by
  rw [anticipatory, navajo.apply_eq_map saturated preservesTier rfl,
    show navajo.pattern.direction = .right from rfl, Edge.orient_right,
    navajo.pattern.tier_reverse, List.head?_reverse, pattern_tier]
  simp only [pattern_onTier_iff]
  rfl

theorem anticipatory_mem_language (w : List Segment) :
    anticipatory w ∈ navajoSibilantHarmony.language 2 := by
  rw [Pattern.mem_toTierStrictlyLocalGrammar_language]
  refine System.harmonic_apply w (fun s _ ho ht v ↦ (preservesTier v s ⟨ht, ho⟩).2 ho)
    (fun s _ ho _ hn ↦ absurd (saturated s ho).2.2 (by simp [hn])) ?_
  refine List.IsChain.imp_of_mem_imp (R := fun _ _ ↦ True) (fun _ b _ hb _ _ ↦
    .inl (saturated b (of_decide_eq_true (List.mem_filter.1 hb).2)).1)
    (List.pairwise_of_forall fun _ _ ↦ trivial).isChain

/-- The words that the map leaves unchanged are exactly the harmonic ones. -/
theorem mem_language_iff_anticipatory_eq (w : List Segment) :
    w ∈ navajoSibilantHarmony.language 2 ↔ anticipatory w = w := by
  rw [Pattern.mem_toTierStrictlyLocalGrammar_language]
  exact navajo.harmonic_iff_apply_eq_self rfl
    (fun s hs ↦ iff_of_true (saturated s hs).1 (saturated s hs).2.1.2)
    (fun s hs _ ↦ (saturated s hs).2.2) w

/-- Sibilants that differ in [anterior] alone neutralize before a sibilant (4). -/
theorem anticipatory_cons_eq {a b : Segment} {w : List Segment} (ha : OnTier a) (hb : OnTier b)
    (hab : ∀ f ≠ .anterior, a f = b f) (hw : tier w ≠ []) :
    anticipatory (a :: w) = anticipatory (b :: w) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hw)
  have hyt := onTier_of_mem_tier (List.mem_of_getLast? hy)
  obtain ⟨v, hv⟩ : ∃ v, y .anterior = some v :=
    Option.isSome_iff_exists.mp (saturated y ((pattern_onTier_iff y).2 hyt)).2.2
  have hlast : ∀ c, OnTier c → (tier (c :: w)).getLast? = some y := fun c hc ↦ by
    rw [tier, List.filter_cons_of_pos (by simpa using hc), List.getLast?_cons, hy]
    rfl
  rw [anticipatory_eq_map, anticipatory_eq_map, hlast a ha, hlast b hb]
  simp only [List.map_cons, ha, hb, ite_true, Option.bind_some, hv, Option.elim_some]
  refine congrArg₂ _ (Segment.ext' fun f ↦ ?_) rfl
  obtain rfl | hf := eq_or_ne f .anterior
  · simp [Segment.setFeature]
  · simp [Segment.setFeature, Function.update_of_ne hf, hab f hf]

example (w : List Segment) (hw : tier w ≠ []) : anticipatory (s :: w) = anticipatory (esh :: w) :=
  anticipatory_cons_eq (by decide) (by decide) (eqOn_anterior_compl (s, esh) (by simp)) hw

/-! ### The examples -/

/-- The sibilants of a transcription, in order. -/
def sibilantsOf : List Char → List Segment
  | 't' :: 's' :: 'ʼ' :: cs => ts' :: sibilantsOf cs
  | 't' :: 's' :: cs => ts :: sibilantsOf cs
  | 't' :: 'ʃ' :: 'ʼ' :: cs => tesh' :: sibilantsOf cs
  | 't' :: 'ʃ' :: cs => tesh :: sibilantsOf cs
  | 'd' :: 'z' :: cs => dz :: sibilantsOf cs
  | 'd' :: 'ʒ' :: cs => dezh :: sibilantsOf cs
  | 's' :: cs => s :: sibilantsOf cs
  | 'z' :: cs => z :: sibilantsOf cs
  | 'ʃ' :: cs => esh :: sibilantsOf cs
  | 'ʒ' :: cs => ezh :: sibilantsOf cs
  | _ :: cs => sibilantsOf cs
  | [] => []

/-- The underlying sibilants of a row, from its `underlying` feature. -/
def ur (e : Datum) : List Segment := sibilantsOf ((e.feature? "underlying").getD "").toList

/-- The surface sibilants of a row. -/
def sr (e : Datum) : List Segment := sibilantsOf e.primaryText.toList

-- (3), (4), (6), (11), (13), (15) against (12), (14), section 3.1.2
/-- The map gives the sibilants of a form their surface classes exactly when the form's
assimilation is anticipatory, and so mispredicts the prefix that assimilates perseveratively. -/
theorem anticipatory_iff : ∀ x : Examples.Example,
    (anticipatory (ur x.datum)).map sibilantClass = (sr x.datum).map sibilantClass ↔
      x.directionality = some .anticipatory := by
  decide

-- (6a)
theorem ur_ex6a_ii_notMem : ur Examples.ex6a_ii ∉ navajoSibilantHarmony.language 2 := by
  rw [mem_language_iff_anticipatory_eq]
  decide

theorem sr_ex6a_ii_mem : sr Examples.ex6a_ii ∈ navajoSibilantHarmony.language 2 := by
  rw [mem_language_iff_anticipatory_eq]
  decide

end Hansson2010
