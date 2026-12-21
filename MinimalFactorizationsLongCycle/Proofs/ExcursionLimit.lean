/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees
import MinimalFactorizationsLongCycle.Proofs.ExcursionLimitAux
import MinimalFactorizationsLongCycle.Proofs.BridgeLimit
import MinimalFactorizationsLongCycle.Proofs.Regularity
import MinimalFactorizationsLongCycle.Proofs.RegularityAuxBridge
import MinimalFactorizationsLongCycle.Proofs.RegularityAuxMinima
import BGW.Probability.SkorokhodRepresentation
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Convergence to the excursion (Theorem 3.6)
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open BGW.Skorokhod BGW.Multitype.TwoType BGW.Probability.BridgeConvergence
open scoped NNReal

namespace MinimalFactorizationsLongCycle.Proofs

noncomputable section

open N4

private theorem windowMinimum_restriction (f : D 1 ℝ) {a b T : ℝ} (hT : T ≤ 1) (hb : b ≤ T) :
    windowMinimum a b (restrict hT f) = windowMinimum a b f := by
  let e : timeWindow T a b ≃ timeWindow 1 a b :=
    { toFun := fun t => ⟨⟨t.1, t.1.2.1, t.1.2.2.trans hT⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1, t.1.2.1, t.2.2.trans hb⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (⨅ t : timeWindow T a b, f (e t).1) = ⨅ t : timeWindow 1 a b, f t.1
  rw [← sInf_range, ← sInf_range]
  exact congrArg sInf (e.surjective.range_comp (fun t => f t.1))

private theorem ae_bridge_separated_minima {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ f ∂ν.toMeasure, ∀ a b d e : ℚ, 0 ≤ a → a ≤ b → b < d → d ≤ e → e < 1 →
      windowMinimum a b f ≠ windowMinimum d e f := by
  simp only [ae_all_iff]
  intro a b d e ha hab hbd hde he
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbd' : (b : ℝ) < d := by exact_mod_cast hbd
  have hde' : (d : ℝ) ≤ e := by exact_mod_cast hde
  have he' : (e : ℝ) < 1 := by exact_mod_cast he
  have he0 := ha'.trans_lt (hab'.trans_lt (hbd'.trans_le hde'))
  let T : ℝ≥0 := ⟨e, he0.le⟩
  have hs : MeasurableSet {f : D (T : ℝ) ℝ | windowMinimum (a : ℝ) b f ≠ windowMinimum (d : ℝ) e f} :=
    (measurableSet_eq_fun (measurable_windowMinimum a b) (measurable_windowMinimum d e)).compl
  have hL := ae_levy_windowMinima_ne (T := T) (LevyLaw.isLaw hν.1) ha' hab' hbd' hde' le_rfl
  have hP := (ae_map_iff (DLoc.measurable_restrict T).aemeasurable hs).2 hL
  have hQ := (prefix_absolutelyContinuous hν (a := T) he0 he').ae_le hP
  filter_upwards [(ae_map_iff (BGW.Skorokhod.measurable_restrict he'.le).aemeasurable hs).1 hQ]
    with f hf
  change windowMinimum (a : ℝ) b (restrict he'.le f) ≠ windowMinimum (d : ℝ) e (restrict he'.le f) at hf
  rwa [windowMinimum_restriction _ _ (hbd'.le.trans hde'), windowMinimum_restriction _ _ le_rfl] at hf

private theorem windowMinimum_eq_of_completed (f : D 1 ℝ) {a b : ℝ} {q : unitInterval}
    (ha : a < (q : ℝ)) (hb : (q : ℝ) < b)
    (hq : min (Function.leftLim f q) (f q) = ⨅ t, f t) :
    windowMinimum a b f = ⨅ t, f t := by
  let : Nonempty (timeWindow 1 a b) := ⟨⟨q, ha.le, hb.le⟩⟩
  have hl (t : timeWindow 1 a b) : windowMinimum a b f ≤ f t.1 :=
    ciInf_le ((isBounded_range f).bddBelow.mono (range_comp_subset_range _ _)) t
  refine le_antisymm ?_ (le_ciInf fun t => ciInf_le (isBounded_range f).bddBelow t.1)
  rw [← hq]
  refine le_min ?_ (hl ⟨q, ha.le, hb.le⟩)
  apply isClosed_Ici.mem_of_mapClusterPt ((mapClusterPt_leftLim f q).mono nhdsWithin_le_nhds)
  have he := continuous_subtype_val.continuousAt.eventually (Icc_mem_nhds ha hb)
  exact he.mono fun t ht => hl ⟨t, ht⟩

private theorem bridge_minimum_bounds (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hn : (⨅ t, f t) < 0) {q : unitInterval}
    (hq : min (Function.leftLim f q) (f q) = ⨅ t, f t) :
    0 < (q : ℝ) ∧ (q : ℝ) < 1 := by
  refine ⟨lt_of_le_of_ne q.2.1 ?_, lt_of_le_of_ne q.2.2 ?_⟩
  · intro he
    have hq0 : q = 0 := Subtype.ext he.symm
    rw [hq0, leftLim_eq_of_isBot (fun u : unitInterval => u.2.1), min_self, hf.1] at hq
    exact hn.ne hq.symm
  · intro he
    have hq1 : q = 1 := Subtype.ext he
    rw [hq1, hf.2.1, hf.2.2, min_self] at hq
    exact hn.ne hq.symm

private theorem bridge_minimum_unique (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) (hn : (⨅ t, f t) < 0)
    (hw : ∀ a b d e : ℚ, 0 ≤ a → a ≤ b → b < d → d ≤ e → e < 1 →
      windowMinimum a b f ≠ windowMinimum d e f) :
    ∀ q : unitInterval, min (Function.leftLim f q) (f q) = ⨅ t, f t → q = vervaatTime f := by
  have ordered {r p : unitInterval} (hr : min (Function.leftLim f r) (f r) = ⨅ t, f t)
      (hp : min (Function.leftLim f p) (f p) = ⨅ t, f t) (hrp : r < p) : False := by
    obtain ⟨a, ha0, har⟩ := exists_rat_btwn (bridge_minimum_bounds f hf hn hr).1
    obtain ⟨b, hrb, hbp⟩ := exists_rat_btwn (show (r : ℝ) < p from hrp)
    obtain ⟨d, hbd, hdp⟩ := exists_rat_btwn hbp
    obtain ⟨e, hpe, he1⟩ := exists_rat_btwn (bridge_minimum_bounds f hf hn hp).2
    exact hw a b d e (by exact_mod_cast ha0.le) (by exact_mod_cast har.le.trans hrb.le)
      (by exact_mod_cast hbd) (by exact_mod_cast hdp.le.trans hpe.le)
      (by exact_mod_cast he1) ((windowMinimum_eq_of_completed f har hrb hr).trans
        (windowMinimum_eq_of_completed f hdp hpe hp).symm)
  intro q hq
  rcases lt_trichotomy q (vervaatTime f) with h | h | h
  · exact (ordered hq (min_leftLim_vervaatTime f) h).elim
  · exact h
  · exact (ordered (min_leftLim_vervaatTime f) hq h).elim

private theorem paperVervaatTime_eq (f : D 1 ℝ) (huniq : ∀ q : unitInterval,
    min (Function.leftLim f q) (f q) = ⨅ t, f t → q = vervaatTime f) :
    paperVervaatTime f = vervaatTime f := by
  have h : {x : ℝ | ∃ hx : x ∈ Icc (0 : ℝ) 1,
      min (Function.leftLim f ⟨x, hx⟩) (f ⟨x, hx⟩) = ⨅ t, f t} =
      {(vervaatTime f : ℝ)} := by
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      exact congrArg Subtype.val (huniq ⟨x, hx⟩ hm)
    · intro hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨(vervaatTime f).2, min_leftLim_vervaatTime f⟩
  rw [paperVervaatTime, h, csSup_singleton, projIcc_val]

private def cellIncrements {N A : ℕ} (p : TwoCoordinateBridge N A (N - 1)) (i : ℕ) :
    ℕ × ℕ := (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)

private theorem cell_word_negative {N A : ℕ} (hN : 0 < N)
    (p : TwoCoordinateBridge N A (N - 1)) : (ordinaryResidualIncrements N (cellIncrements p)).sum = -1 := by
  have hsum : ∑ i ∈ Finset.range N, (cellIncrements p i).2 = N - 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [cellIncrements, extendIncrements] using p.2.2
  have hz : (∑ i ∈ Finset.range N, ((cellIncrements p i).2 : ℤ)) = (N - 1 : ℕ) := by
    exact_mod_cast hsum
  rw [ordinaryResidualIncrements]
  have hlist (M : ℕ) :
      ((List.range M).map fun i => ((cellIncrements p i).2 : ℤ) - 1).sum =
        ∑ i ∈ Finset.range M, (((cellIncrements p i).2 : ℤ) - 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hlist, Finset.sum_sub_distrib, hz]
  simp [Nat.cast_sub (by omega : 1 ≤ N)]

private theorem cell_has_negative_prefix {N A : ℕ} (hN : 0 < N)
    (p : TwoCoordinateBridge N A (N - 1)) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ ((ordinaryResidualIncrements N (cellIncrements p)).take j).sum < 0 := by
  refine ⟨N, hN, le_rfl, ?_⟩
  rw [List.take_of_length_le (by simp [ordinaryResidualIncrements]), cell_word_negative hN]
  norm_num

private theorem vervaatD_zero_apply (f : D 1 ℝ) :
    vervaatD f 0 = f (vervaatTime f) - (⨅ t, f t) := by
  change (if (vervaatTime f : ℝ) + 0 ≤ 1 then _ else _) = _
  rw [ite_eq_left (by simpa only [add_zero] using (vervaatTime f).2.2)]
  change f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + 0)) - _ = _
  rw [add_zero, projIcc_val]

private theorem paperBridgePathLaw_eq {n k : ℕ} (hk : k < n) (scale : ℝ) :
    paperBridgePathLaw n k scale =
      ordinaryResidualLaw (fun _ => paperOffspringWeights n k) (fun _ => n - k)
        (fun _ => k + 1) (fun _ => scale) n (Nat.sub_pos_of_lt hk)
        (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
          (LongCycleFactorization.borelCountNormalizer_pos hk)) := by
  unfold paperBridgePathLaw
  exact dite_eq_left hk

private theorem ae_bridge_attained_cut {n k : ℕ} (hk : k < n) {scale : ℝ} (hs : 0 < scale) :
    ∀ᵐ f ∂(paperBridgePathLaw n k scale).toMeasure, vervaatD f 0 = 0 := by
  rw [paperBridgePathLaw_eq hk]
  let : MeasurableSpace (TwoCoordinateBridge (n - k) (k + 1) (n - k - 1)) := ⊤
  rw [ordinaryResidualLaw_eq_map]
  apply (ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_eq_fun ((measurable_eval 0).comp measurable_vervaatD) measurable_const)).2
  apply Eventually.of_forall
  intro p
  let N := n - k
  change vervaatD (ordinaryResidualPath N scale (cellIncrements p)) 0 = 0
  rw [vervaatD_ordinaryResidualPath_eq_stepPath _ _ _ (cell_has_negative_prefix (Nat.sub_pos_of_lt hk) p) hs]
  simp [stepPath]

private theorem ordinary_paddedLaw_eq {n k : ℕ} (hk : k < n) {c : ℝ} (hs : 0 < (n : ℝ) / c) :
    paperPaddedTreePathLaw (paperTreeLaw n k) n c = (paperBridgePathLaw n k (n / c)).map paddedVervaat := by
  let N := n - k
  let A := k + 1
  let w := paperOffspringWeights n k
  let scale := (n : ℝ) / c
  have hCount : 0 < countNormalizer w .even N A := LongCycleFactorization.borelCountNormalizer_pos hk
  let : MeasurableSpace (CountCell .even N A) := ⊤
  let : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  have hfst : Measurable (pairFst : D 1 (ℝ × ℝ) → D 1 ℝ) :=
    (D.continuous_postcomp (g := ⟨Prod.fst, continuous_fst⟩)).measurable
  have hpair := congrArg (Measure.map pairFst) (jointBridgeLaw_vervaat w N A hCount scale)
  rw [Measure.map_map hfst Measurable.of_discrete, Measure.map_map hfst Measurable.of_discrete] at hpair
  have hpath :
      (paperTreePathLaw (paperTreeLaw n k) scale).toMeasure =
      ((paperBridgePathLaw n k scale).map vervaatD).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, paperBridgePathLaw_eq hk, ordinaryResidualLaw_eq_map]
    simp only [paperTreeLaw, dite_eq_left hk]
    change ((countPMF w .even N A hCount).map (fun t => t.1.tree) |>.map
      (fun t => blackResidualPath t scale)).toMeasure = _
    rw [PMF.map_comp, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.map_map measurable_vervaatD Measurable.of_discrete]
    refine hpair.trans ?_
    let μ := (twoCoordinateLaw w N A (N - 1)
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos w hCount)).toMeasure
    change Measure.map (fun p => pairFst (jointVervaatStep N scale A (cellIncrements p))) μ =
      Measure.map (fun p => vervaatD (ordinaryResidualPath N scale (cellIncrements p))) μ
    congr 1
    funext p
    have hstep := vervaatD_ordinaryResidualPath_eq_stepPath N scale (cellIncrements p)
      (cell_has_negative_prefix (Nat.sub_pos_of_lt hk) p) hs
    rw [hstep]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [paperPaddedTreePathLaw, ProbabilityMeasure.toMeasure_map, hpath, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  change Measure.map zeroPad (Measure.map vervaatD _) = _
  rw [Measure.map_map measurable_zeroPad measurable_vervaatD]
  rfl

private theorem padded_tree_apply (P : PMF BGW.PlaneTree) (n : ℕ) (c : ℝ)
    {s : Set (D 2 ℝ)} (hs : MeasurableSet s) :
    (paperPaddedTreePathLaw P n c).toMeasure.real s =
      paperTreeProbability P ((fun t => paperZeroPad (blackResidualPath t (n / c))) ⁻¹' s) := by
  rw [paperPaddedTreePathLaw, ProbabilityMeasure.toMeasure_map]
  let : MeasurableSpace BGW.PlaneTree := ⊤
  change (Measure.map zeroPad ((P.map (fun t => blackResidualPath t (n / c))).toMeasure) s).toReal = _
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.map_map measurable_zeroPad Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete hs, PMF.toMeasure_apply_eq_toOuterMeasure]
  rfl

private theorem padded_tree_tv (P Q : PMF BGW.PlaneTree) (n : ℕ) (c : ℝ) :
    tvDist (paperPaddedTreePathLaw P n c).toMeasure (paperPaddedTreePathLaw Q n c).toMeasure ≤
      2 * ⨆ s : Set BGW.PlaneTree, |paperTreeProbability P s - paperTreeProbability Q s| := by
  apply BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob
  intro s hs
  rw [padded_tree_apply _ _ _ hs, padded_tree_apply _ _ _ hs]
  let F (t : Set BGW.PlaneTree) := |paperTreeProbability P t - paperTreeProbability Q t|
  refine le_ciSup (f := F) ?_ _
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hprob (R : PMF BGW.PlaneTree) : paperTreeProbability R t ≤ 1 := by
    let : MeasurableSpace BGW.PlaneTree := ⊤
    rw [paperTreeProbability, ← PMF.toMeasure_apply_eq_toOuterMeasure]
    exact measureReal_le_one (μ := R.toMeasure) (s := t)
  have hnonneg (R : PMF BGW.PlaneTree) : 0 ≤ paperTreeProbability R t :=
    ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith [hprob Q, hnonneg P], by linarith [hprob P, hnonneg Q]⟩

public section

/-- Theorem 3.6 (`thm:cvXexc`). The ordinary and shifted-root residual paths
converge to the padded inverse-Gaussian excursion. -/
theorem theorem3_6 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    let limit : ProbabilityMeasure (D 2 ℝ) :=
      ⟨igPaddedExcursionLaw c ν, by unfold igPaddedExcursionLaw igExcursionLaw; infer_instance⟩
    Tendsto (fun n => paperPaddedTreePathLaw (paperTreeLaw n (K n)) n c) atTop (𝓝 limit) ∧
    Tendsto (fun n => paperPaddedTreePathLaw (paperShiftedTreeLaw n (K n)) n c) atTop (𝓝 limit) := by
  let limit : ProbabilityMeasure (D 2 ℝ) :=
    ⟨igPaddedExcursionLaw c ν, by unfold igPaddedExcursionLaw igExcursionLaw; infer_instance⟩
  let P n := paperBridgePathLaw n (K n) (n / c)
  let Ymap := paperZeroPad ∘ paperVervaat
  have hYmap : Measurable Ymap := measurable_zeroPad.comp measurable_paperVervaat
  let : PolishSpace (D 1 ℝ) := polishSpace_D
  have hP : Tendsto P atTop (𝓝 ν) := proposition3_7 K hK hc hscale ν hν
  obtain ⟨X, Y, hX, hY, hXP, hYν, hconv⟩ := BGW.Probability.exists_tendsto_ae_of_tendsto hP
  have hcut : ∀ᵐ ω ∂(volume : Measure unitInterval),
      ∀ᶠ n in atTop, X n ω (vervaatTime (X n ω)) = ⨅ t, X n ω t := by
    have hzero (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval), 2 ≤ n → vervaatD (X n ω) 0 = 0 := by
      by_cases hn : 2 ≤ n
      · have hk : K n < n := by have := (hK n hn).2; omega
        have hpos : 0 < (n : ℝ) / c := div_pos (by exact_mod_cast (show 0 < n by omega)) hc
        have hae := ae_bridge_attained_cut hk hpos
        change ∀ᵐ f ∂(P n).toMeasure, vervaatD f 0 = 0 at hae
        rw [← hXP n] at hae
        exact ((ae_map_iff (hX n).aemeasurable
          (measurableSet_eq_fun ((measurable_eval 0).comp measurable_vervaatD) measurable_const)).1
          hae).mono fun _ hz _ => hz
      · exact Eventually.of_forall fun _ h => (hn h).elim
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hh := hω n hn
    rw [vervaatD_zero_apply, sub_eq_zero] at hh
    exact hh
  have hlimit : ∀ᵐ f ∂ν.toMeasure, ∀ u : ℕ → D 1 ℝ,
      Tendsto u atTop (𝓝 f) →
      (∀ᶠ n in atTop, u n (vervaatTime (u n)) = ⨅ s, u n s) →
      Tendsto (fun n => paddedVervaat (u n)) atTop (𝓝 (Ymap f)) := by
    have hend : ∀ᵐ f ∂ν.toMeasure, paperVervaat f 1 = 0 := by
      have hh := (ae_cadlagStandingConditions_igExcursionLaw hν).mono
        fun (_ : D 1 ℝ) h => h.1
      exact (ae_map_iff measurable_paperVervaat.aemeasurable
        (measurableSet_eq_fun (measurable_eval 1) measurable_const)).1 hh
    filter_upwards [hν.2.1, ae_bridge_inf_neg hν, ae_bridge_no_negativeJump hν,
      ae_bridge_separated_minima hν, hend] with f hf hn hj hw hz
    intro u hu hcut'
    have huniq := bridge_minimum_unique f hf hn hw
    have hmin := min_leftLim_vervaatTime f
    have hleft := (min_eq_left (hj (vervaatTime f))).symm.trans hmin
    exact N8.tendsto_paddedRotation hu hcut' hf (paperVervaatTime_eq f huniq)
      (bridge_minimum_bounds f hf hn hmin) huniq hleft hz
  have hlimY : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ u : ℕ → D 1 ℝ,
      Tendsto u atTop (𝓝 (Y ω)) →
      (∀ᶠ n in atTop, u n (vervaatTime (u n)) = ⨅ s, u n s) →
      Tendsto (fun n => paddedVervaat (u n)) atTop (𝓝 (Ymap (Y ω))) := by
    rw [← hYν] at hlimit
    exact ae_of_ae_map hY.aemeasurable hlimit
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have ht := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
    (fun n => measurable_paddedVervaat.comp (hX n)) (hYmap.comp hY) (by
      filter_upwards [hlimY, hconv, hcut] with ω hω hω' hω''
      exact hω (fun n => X n ω) hω' hω'')
  have ht' : Tendsto (fun n => (P n).map paddedVervaat) atTop (𝓝 limit) := by
    have hL : V.map (Ymap ∘ Y) = limit := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map hYmap hY]
      change Measure.map Ymap (Measure.map Y (volume : Measure unitInterval)) = _
      rw [hYν]
      change ν.toMeasure.map (zeroPad ∘ paperVervaat) = igPaddedExcursionLaw c ν
      rw [← Measure.map_map measurable_zeroPad measurable_paperVervaat]
      rfl
    rw [hL] at ht
    apply ht.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ← Measure.map_map measurable_paddedVervaat (hX n)]
    change Measure.map paddedVervaat (Measure.map (X n) (volume : Measure unitInterval)) = _
    rw [hXP n]
  have hord : Tendsto (fun n => paperPaddedTreePathLaw (paperTreeLaw n (K n)) n c) atTop (𝓝 limit) := by
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hk : K n < n := by have := (hK n hn).2; omega
    exact (ordinary_paddedLaw_eq hk (div_pos (by exact_mod_cast (show 0 < n by omega)) hc)).symm
  refine ⟨hord, tendsto_shiftedRootExcursionLaw_of_tv _ _ limit hord ?_⟩
  have htv := (lemma3_12_iii K hK hc hscale).const_mul 2
  rw [mul_zero] at htv
  exact squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg)
    (Eventually.of_forall fun n => padded_tree_tv (paperTreeLaw n (K n))
      (paperShiftedTreeLaw n (K n)) n c) htv

end

end

end MinimalFactorizationsLongCycle.Proofs
