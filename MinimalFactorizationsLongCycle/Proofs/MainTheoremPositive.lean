/-
Copyright (c) Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.MainTheoremCore
import MinimalFactorizationsLongCycle.Proofs.MainTheoremPositiveAuxPartition
import MinimalFactorizationsLongCycle.Proofs.BridgeLimit
import MinimalFactorizationsLongCycle.Proofs.DeterministicConvergence
import MinimalFactorizationsLongCycle.Proofs.LaminationCoding
import MinimalFactorizationsLongCycle.Proofs.Regularity
import BGW.Probability.SkorokhodLift
import BGW.Laminations.FactorizationBrownianRegimeComparison

/-!
# Theorem 1.3 from Theorem 3.6

The finite positive limit and the complementary partition marginal.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Classical
open BGW BGW.Skorokhod BGW.Multitype.TwoType BGW.Probability
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs

noncomputable section

private abbrev Factorization (n : ℕ) := MinimalFactorization (finRotate n)

local instance mainPosFactorizationMeasurableSpace (n : ℕ) : MeasurableSpace (MinimalFactorization (finRotate n)) := ⊤
local instance mainPosFactorizationMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (MinimalFactorization (finRotate n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance mainPosPlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤
local instance mainPosPlaneTreeMeasurableSingleton : MeasurableSingletonClass PlaneTree :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def pmfProbability {A : Type*} [MeasurableSpace A] (p : PMF A) :
    ProbabilityMeasure A := ⟨p.toMeasure, inferInstance⟩

private theorem prefixTreePMF_eq_shifted {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (uniformFactorizationPMF n).map (paperPrefixTree k) = paperShiftedTreeLaw n k := by
  let hF : Nonempty (Factorization n) := ⟨(uniformFactorizationPMF n).support_nonempty.some⟩
  have h := prefixPartitionLaw_map_dualTree_eq_shiftedRootCountLaw hk hkn hF
  rw [prefixPartitionLaw_eq_map, PMF.map_comp] at h
  have hh := congrArg (fun p : PMF TwoTypeTree => p.map TwoTypeTree.tree) h
  rw [PMF.map_comp, PMF.map_comp] at hh
  rw [paperShiftedTreeLaw, dite_eq_left hkn]
  exact hh

private theorem paperProbability_eq_real (p : PMF PlaneTree) (S : Set PlaneTree) :
    paperTreeProbability p S = p.toMeasure.real S := by
  rw [paperTreeProbability, measureReal_def, p.toMeasure_apply_eq_toOuterMeasure_apply
    MeasurableSpace.measurableSet_top]

private theorem tendsto_shifted_good (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (G : ℕ → Set PlaneTree)
    (hG : Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n)) (G n)) atTop
      (𝓝 1)) :
    Tendsto (fun n => (paperShiftedTreeLaw n (K n)).toMeasure.real (G n)) atTop (𝓝 1) := by
  have hdist := lemma3_12_iii K hK hc hscale
  have hzero : Tendsto (fun n =>
      |paperTreeProbability (paperTreeLaw n (K n)) (G n) -
        paperTreeProbability (paperShiftedTreeLaw n (K n)) (G n)|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hdist
    exact Eventually.of_forall fun n => le_ciSup (f := fun S : Set PlaneTree =>
      |paperTreeProbability (paperTreeLaw n (K n)) S -
        paperTreeProbability (paperShiftedTreeLaw n (K n)) S|) (by
      refine ⟨1, ?_⟩
      rintro _ ⟨S, rfl⟩
      simp only [paperProbability_eq_real, abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := (paperTreeLaw n (K n)).toMeasure) (s := S),
        measureReal_nonneg (μ := (paperShiftedTreeLaw n (K n)).toMeasure) (s := S),
        measureReal_le_one (μ := (paperTreeLaw n (K n)).toMeasure) (s := S),
        measureReal_le_one (μ := (paperShiftedTreeLaw n (K n)).toMeasure) (s := S)]) (G n)
  simp only [← paperProbability_eq_real]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hG (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hzero (ε / 2) (half_pos hε)] with n hn hm
  calc
    _ ≤ dist (paperTreeProbability (paperShiftedTreeLaw n (K n)) (G n))
          (paperTreeProbability (paperTreeLaw n (K n)) (G n)) +
        dist (paperTreeProbability (paperTreeLaw n (K n)) (G n)) 1 := dist_triangle _ _ _
    _ < ε := by
      rw [dist_comm (paperTreeProbability (paperShiftedTreeLaw n (K n)) (G n)), Real.dist_eq]
      rw [Real.dist_eq, sub_zero, abs_abs] at hm
      linarith

private theorem tendsto_prefix_good (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (G : ℕ → Set PlaneTree)
    (hG : Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n)) (G n)) atTop
      (𝓝 1)) :
    Tendsto (fun n => (uniformFactorizationPMF n).toMeasure.real
      ((paperPrefixTree (K n)) ⁻¹' G n)) atTop (𝓝 1) := by
  refine (tendsto_shifted_good K hK hc hscale G hG).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hk := hK n hn
  have hkn : K n < n := by omega
  rw [← prefixTreePMF_eq_shifted hk.1 hkn, ← PMF.toMeasure_map _ _ measurable_from_top,
    measureReal_def, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

private theorem tendsto_prefix_bad (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (G : ℕ → Set PlaneTree)
    (hG : Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n)) (G n)) atTop
      (𝓝 1)) :
    Tendsto (fun n => (uniformFactorizationPMF n).toMeasure.real
      ((paperPrefixTree (K n)) ⁻¹' (G n)ᶜ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub (tendsto_prefix_good K hK hc hscale G hG)
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [preimage_compl, measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]

private def fringeError (n : ℕ) (t : PlaneTree) : ℝ :=
  sSup (insert 0 {x : ℝ | x ∈ Icc 0 1 ∧ paperTwoLargeChildren (x * n) t})

private theorem fringeError_bounds (n : ℕ) (t : PlaneTree) :
    0 ≤ fringeError n t ∧ fringeError n t ≤ 1 := by
  unfold fringeError
  have hb : ∀ x ∈ insert (0 : ℝ) {x : ℝ | x ∈ Icc 0 1 ∧ paperTwoLargeChildren (x * n) t},
      x ≤ 1 := by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.2
  exact ⟨le_csSup ⟨1, hb⟩ (mem_insert _ _), csSup_le (insert_nonempty _ _) hb⟩

private theorem twoLarge_mono {a b : ℝ} {t : PlaneTree} (hab : a ≤ b) :
    paperTwoLargeChildren b t → paperTwoLargeChildren a t := by
  rintro ⟨u, hu, s, hs, i, j, hij, hi, hj⟩
  exact ⟨u, hu, s, hs, i, j, hij, hab.trans hi, hab.trans hj⟩

private theorem fringeError_le {n : ℕ} {t : PlaneTree} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ¬ paperTwoLargeChildren (ε * n) t) : fringeError n t ≤ ε := by
  apply csSup_le (insert_nonempty _ _)
  rintro x (rfl | hx)
  · exact hε
  · exact le_of_not_gt fun hlt =>
      h (twoLarge_mono (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)) hx.2)

private theorem le_fringeError {n : ℕ} {t : PlaneTree} {ε : ℝ} (hε : ε ∈ Icc 0 1)
    (h : paperTwoLargeChildren (ε * n) t) : ε ≤ fringeError n t := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.2
  · exact mem_insert_of_mem _ ⟨hε, h⟩

private def treeError (n : ℕ) (t : PlaneTree) : ℝ :=
  if paperBlackDegreesAtMostTwo t then fringeError n t else 1

private theorem treeError_nonneg (n : ℕ) (t : PlaneTree) : 0 ≤ treeError n t := by
  unfold treeError
  split_ifs
  · exact (fringeError_bounds n t).1
  · exact zero_le_one

private theorem treeError_controls {n : ℕ} {t : PlaneTree} {δ : ℝ} (hδ : δ ∈ Ioc 0 1)
    (ht : treeError n t < δ) :
    paperBlackDegreesAtMostTwo t ∧ ¬ paperTwoLargeChildren (δ * n) t := by
  have hd : paperBlackDegreesAtMostTwo t := by
    by_contra hb
    rw [treeError, ite_eq_right hb] at ht
    exact ht.not_ge hδ.2
  rw [treeError, ite_eq_left hd] at ht
  exact ⟨hd, fun h => ht.not_ge (le_fringeError ⟨hδ.1.le, hδ.2⟩ h)⟩

private theorem tendsto_treeError_tail (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => (uniformFactorizationPMF n).toMeasure.real
      {f | ε < dist (treeError n (paperPrefixTree (K n) f)) 0}) atTop (𝓝 0) := by
  intro ε hε
  let A (n : ℕ) : Set (Factorization n) :=
    paperPrefixTree (K n) ⁻¹' {t | paperBlackDegreesAtMostTwo t}ᶜ
  let B (n : ℕ) : Set (Factorization n) :=
    paperPrefixTree (K n) ⁻¹' {t | ¬ paperTwoLargeChildren (ε * n) t}ᶜ
  have hA := tendsto_prefix_bad K hK hc hscale
    (fun _ => {t | paperBlackDegreesAtMostTwo t}) (lemma3_13 K hK hc hscale)
  have hB := tendsto_prefix_bad K hK hc hscale
    (fun n => {t | ¬ paperTwoLargeChildren (ε * n) t}) (lemma3_15 K hK hc hscale hε)
  have hs : Tendsto (fun n => (uniformFactorizationPMF n).toMeasure.real (A n) +
      (uniformFactorizationPMF n).toMeasure.real (B n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hB
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hs
  refine Eventually.of_forall fun n => le_trans ?_ (measureReal_union_le (A n) (B n))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro f hf
  by_contra h
  have hdeg : paperBlackDegreesAtMostTwo (paperPrefixTree (K n) f) :=
    not_not.mp fun hd => h (Or.inl hd)
  have hlarge : ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) f) :=
    fun ht => h (Or.inr (fun hb => hb ht))
  have he := fringeError_le hε.le hlarge
  change ε < dist (treeError n (paperPrefixTree (K n) f)) 0 at hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (treeError_nonneg _ _), treeError, ite_eq_left hdeg] at hf
  exact hf.not_ge he

private def pathObservation (K : ℕ → ℕ) (c : ℝ) (n : ℕ) (f : Factorization n) : D 2 ℝ :=
  paperZeroPad (blackResidualPath (paperPrefixTree (K n) f) (n / c))

private theorem pathObservationLaw_eq {K : ℕ → ℕ} {c : ℝ} {n : ℕ}
    (hk : 1 ≤ K n) (hkn : K n < n) :
    (pmfProbability (uniformFactorizationPMF n)).map (pathObservation K c n) =
      paperPaddedTreePathLaw (paperShiftedTreeLaw n (K n)) n c := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (pathObservation K c n) (uniformFactorizationPMF n).toMeasure =
    Measure.map paperZeroPad (((paperShiftedTreeLaw n (K n)).map
      (fun t => blackResidualPath t (n / c))).toMeasure)
  rw [← prefixTreePMF_eq_shifted hk hkn, ← PMF.toMeasure_map
    (fun t : PlaneTree => blackResidualPath t (n / c)) _ measurable_from_top,
    ← PMF.toMeasure_map (paperPrefixTree (K n)) _ measurable_from_top,
    Measure.map_map measurable_from_top measurable_from_top,
    Measure.map_map (show Measurable paperZeroPad from measurable_zeroPad) measurable_from_top]
  rfl

private theorem zeroPad_embedding : MeasurableEmbedding paperZeroPad := by
  apply measurable_zeroPad.measurableEmbedding
  intro f g h
  ext u
  let t : Icc (0 : ℝ) 2 := ⟨1 + u, by linarith [u.2.1], by linarith [u.2.2]⟩
  have ht : 1 ≤ (t : ℝ) := by dsimp [t]; linarith [u.2.1]
  have he : Set.projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) - 1) = u := by
    rw [show (t : ℝ) - 1 = u by dsimp [t]; ring, Set.projIcc_of_mem zero_le_one u.2]
  have hv := congrArg (fun p : D 2 ℝ => p t) h
  change zeroPad f t = zeroPad g t at hv
  simpa only [zeroPad_apply_of_one_le _ ht, he] using hv

private theorem dist_to_cadlag (A : NonemptyCompacts ClosedDisk) (Z : D 1 ℝ) :
    Metric.hausdorffDist (Subtype.val '' (A : Set ClosedDisk)) (paperCadlagSet Z) =
      dist A (paperCadlagCompacts Z) := by
  rw [paperCadlagSet, Metric.hausdorffDist_image isometry_subtype_coe, NonemptyCompacts.dist_eq]
  exact Metric.hausdorffDist_closure₂.symm

local notation "sampleMeasure" => Measure.prod (volume : Measure unitInterval) (volume : Measure unitInterval)

private theorem varying_factorization_coupling
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (g : ∀ n, Factorization n → S) (Q : ProbabilityMeasure S)
    (h : Tendsto (fun n => (pmfProbability (uniformFactorizationPMF n)).map (g n))
      atTop (𝓝 Q)) :
    ∃ (F : ∀ n, unitInterval × unitInterval → Factorization n)
      (Y : unitInterval × unitInterval → S),
      (∀ n, Measurable (F n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (F n) sampleMeasure = (uniformFactorizationPMF n).toMeasure) ∧
      Measure.map Y sampleMeasure = (Q : Measure S) ∧
      ∀ᵐ ω ∂sampleMeasure, Tendsto (fun n => g n (F n ω)) atTop (𝓝 (Y ω)) := by
  let P n := pmfProbability (uniformFactorizationPMF n)
  let J n := (P n).map (fun f => (f, g n f))
  have hg (n : ℕ) : Measurable (fun f => (f, g n f)) := measurable_from_top
  have hJ (n : ℕ) : (J n).map Prod.snd = (P n).map (g n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_snd (hg n)
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hconv⟩ := exists_tendsto_ae_of_tendsto h
  choose F hF hFlaw using fun n => exists_countable_resampling
    (volume : Measure unitInterval) (J n) (X n) (hX n) (by rw [hJ n]; exact hXlaw n)
  have hfst : MeasurePreserving (Prod.fst : unitInterval × unitInterval → unitInterval)
      sampleMeasure volume := measurePreserving_fst
  have hFm (n : ℕ) : Measurable (fun ω => (F n ω, X n ω.1)) :=
    (hF n).prodMk ((hX n).comp measurable_fst)
  have hFmarg (n : ℕ) : Measure.map (F n) sampleMeasure =
      (uniformFactorizationPMF n).toMeasure := by
    rw [← show Measure.map Prod.fst (Measure.map (fun ω => (F n ω, X n ω.1)) sampleMeasure) =
      Measure.map (F n) sampleMeasure from Measure.map_map measurable_fst (hFm n)]
    change _ = (P n : Measure (Factorization n))
    rw [hFlaw n]
    change Measure.map Prod.fst (Measure.map (fun f => (f, g n f)) (P n : Measure _)) = _
    rw [Measure.map_map measurable_fst (hg n)]
    exact Measure.map_id
  have hgraph (n : ℕ) : ∀ᵐ ω ∂sampleMeasure, X n ω.1 = g n (F n ω) := by
    apply ae_of_ae_map (hFm n).aemeasurable (p := fun p : Factorization n × S => p.2 = g n p.1)
    rw [hFlaw n]
    change ∀ᵐ p ∂Measure.map (fun f => (f, g n f)) (P n : Measure _), p.2 = g n p.1
    apply (ae_map_iff (hg n).aemeasurable (measurableSet_eq_fun measurable_snd
      (measurable_from_top.comp measurable_fst))).mpr
    exact Eventually.of_forall fun _ => rfl
  refine ⟨F, Y ∘ Prod.fst, hF, hY.comp measurable_fst, hFmarg, ?_, ?_⟩
  · rw [← Measure.map_map hY measurable_fst, hfst.map_eq, hYlaw]
  · filter_upwards [hfst.quasiMeasurePreserving.ae hconv, ae_all_iff.mpr hgraph] with ω ho he
    exact ho.congr he

private theorem eventually_treeConditions {K : ℕ → ℕ} {f : ∀ n, Factorization n}
    (h : Tendsto (fun n => treeError n (paperPrefixTree (K n) (f n))) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n))) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n))) := by
  constructor
  · filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    exact (treeError_controls ⟨zero_lt_one, le_rfl⟩ hn).1
  · intro ε hε
    let δ := min ε 1
    have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right _ _⟩
    filter_upwards [h.eventually (gt_mem_nhds hδ.1)] with n hn hbad
    exact (treeError_controls hδ hn).2
      (twoLarge_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hbad)

private def compactObservation (K : ℕ → ℕ) (n : ℕ) (f : Factorization n) :
    NonemptyCompacts ClosedDisk × NonemptyCompacts ClosedDisk :=
  (forestCompact n (K n) f, partitionCompact (prefixPartition n (K n) f))

/-- Theorem 1.3(i) at positive finite parameter, conditional on Theorem 3.6. -/
theorem theorem1_3_i_pos_of_theorem3_6 (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν)
    (h36 : ∀ (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
      (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
      (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν),
      let limit : ProbabilityMeasure (D 2 ℝ) :=
        ⟨igPaddedExcursionLaw c ν, by unfold igPaddedExcursionLaw igExcursionLaw; infer_instance⟩
      Tendsto (fun n => paperPaddedTreePathLaw (paperTreeLaw n (K n)) n c) atTop (𝓝 limit) ∧
      Tendsto (fun n => paperPaddedTreePathLaw (paperShiftedTreeLaw n (K n)) n c) atTop (𝓝 limit)) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (ProbabilityMeasure.map
        ⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩
        (fun L => (L, L)))) := by
  have _ := hKinf
  let E : ProbabilityMeasure (D 1 ℝ) := ⟨igExcursionLaw c ν, by unfold igExcursionLaw; infer_instance⟩
  let L : ProbabilityMeasure (D 2 ℝ) := E.map paperZeroPad
  have hpath : Tendsto (fun n => (pmfProbability (uniformFactorizationPMF n)).map
      (pathObservation K c n)) atTop (𝓝 L) := by
    refine (h36 K hK hc hscale ν hν).2.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hk := hK n hn
    exact (pathObservationLaw_eq hk.1 (by omega)).symm
  let g (n : ℕ) (f : Factorization n) :=
    (pathObservation K c n f, treeError n (paperPrefixTree (K n) f))
  let pad (z : D 1 ℝ) := (paperZeroPad z, (0 : ℝ))
  have hpad : Measurable pad := measurable_zeroPad.prodMk measurable_const
  have hlim : Tendsto (fun n => (pmfProbability (uniformFactorizationPMF n)).map (g n))
      atTop (𝓝 (E.map pad)) := by
    have h := tendsto_map_prodMk_of_tendsto_of_error
      (fun n => pmfProbability (uniformFactorizationPMF n))
      (X := pathObservation K c) (Y := fun n f => treeError n (paperPrefixTree (K n) f))
      (fun _ => measurable_from_top) (fun _ => measurable_from_top) hpath
      (tendsto_treeError_tail K hK hc hscale)
    have hmap : L.map (fun x => (x, (0 : ℝ))) = E.map pad := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map (measurable_id.prodMk measurable_const) measurable_zeroPad
    rwa [hmap] at h
  obtain ⟨F, Y, hF, hY, hFlaw, hYlaw, hconv⟩ := varying_factorization_coupling g (E.map pad) hlim
  obtain ⟨unpad, hunpad, hleft⟩ := zeroPad_embedding.exists_measurable_extend
    (g := id) measurable_id (fun _ => E.nonempty)
  let Z := (unpad ∘ Prod.fst) ∘ Y
  have hZ : Measurable Z := hunpad.comp (measurable_fst.comp hY)
  have hzpad (z : D 1 ℝ) : unpad (paperZeroPad z) = z := congrFun hleft z
  have hZlaw : Measure.map Z sampleMeasure = (E : Measure (D 1 ℝ)) := by
    dsimp only [Z]
    rw [← Measure.map_map (hunpad.comp measurable_fst) hY, hYlaw]
    change Measure.map (unpad ∘ Prod.fst) (Measure.map pad (E : Measure _)) = _
    rw [Measure.map_map (hunpad.comp measurable_fst) hpad]
    have he : (unpad ∘ Prod.fst) ∘ pad = id := funext hzpad
    rw [he, Measure.map_id]
  have hYeq : ∀ᵐ ω ∂sampleMeasure, Y ω = pad (Z ω) := by
    apply ae_of_ae_map hY.aemeasurable (p := fun y => y = pad (unpad y.1))
    rw [hYlaw]
    apply (ae_map_iff hpad.aemeasurable
      (measurableSet_eq_fun measurable_id (hpad.comp (hunpad.comp measurable_fst)))).mpr
    exact Eventually.of_forall fun z => congrArg pad (hzpad z).symm
  have hreg : ∀ᵐ ω ∂sampleMeasure,
      CadlagStandingConditions (Z ω) ∧ H0 (Z ω) ∧ H1' (Z ω) ∧ H2 (Z ω) ∧ H3 (Z ω) := by
    apply ae_of_ae_map hZ.aemeasurable
      (p := fun z => CadlagStandingConditions z ∧ H0 z ∧ H1' z ∧ H2 z ∧ H3 z)
    rw [hZlaw]
    exact lemma4_2 hν
  have hcomp : ∀ᵐ ω ∂sampleMeasure,
      Tendsto (fun n => compactObservation K n (F n ω)) atTop
        (𝓝 (paperCadlagCompacts (Z ω), paperCadlagCompacts (Z ω))) := by
    filter_upwards [hconv, hYeq, hreg] with ω hw hy ⟨hs, h0, h1, h2, h3⟩
    rw [hy] at hw
    obtain ⟨hB2, hB3⟩ := eventually_treeConditions (K := K) (f := fun n => F n ω) hw.snd_nhds
    obtain ⟨hforest, hpart⟩ := proposition4_5 K hK (fun n => F n ω) hc hscale (Z ω)
      hs h0 h1 h2 h3 hw.fst_nhds hB2 hB3
    simp only [dist_to_cadlag] at hforest hpart
    exact (tendsto_iff_dist_tendsto_zero.mpr hforest).prodMk_nhds
      (tendsto_iff_dist_tendsto_zero.mpr hpart)
  have hcode : AEMeasurable paperCadlagCompacts (E : Measure (D 1 ℝ)) :=
    aemeasurable_paperCadlagCompacts hc hν
  let P : ProbabilityMeasure (unitInterval × unitInterval) := ⟨sampleMeasure, inferInstance⟩
  let diag : NonemptyCompacts ClosedDisk → NonemptyCompacts ClosedDisk × NonemptyCompacts ClosedDisk :=
    fun L => (L, L)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  have hObs (n : ℕ) : Measurable (fun ω => compactObservation K n (F n ω)) :=
    (show Measurable (compactObservation K n) from measurable_from_top).comp (hF n)
  have hcodeZ : AEMeasurable (fun ω => diag (paperCadlagCompacts (Z ω))) sampleMeasure :=
    hdiag.comp_aemeasurable ((show AEMeasurable paperCadlagCompacts
      (Measure.map Z sampleMeasure) by rwa [hZlaw]).comp_measurable hZ)
  have hweak := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto P hObs
    hcodeZ.measurable_mk (hcomp.mp (hcodeZ.ae_eq_mk.mono fun _ he ht => he ▸ ht))
  have hObsLaw (n : ℕ) : P.map (fun ω => compactObservation K n (F n ω)) =
      forestPartitionLaw n (K n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (compactObservation K n ∘ F n) sampleMeasure =
      ((uniformFactorizationPMF n).map (compactObservation K n)).toMeasure
    rw [← Measure.map_map measurable_from_top (hF n), hFlaw n,
      PMF.toMeasure_map _ _ measurable_from_top]
  have hlimit : P.map (hcodeZ.mk _) =
      ProbabilityMeasure.map
        (⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩ :
          ProbabilityMeasure (NonemptyCompacts ClosedDisk)) diag := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (hcodeZ.mk _) sampleMeasure = Measure.map diag
      (Measure.map paperCadlagCompacts (E : Measure _))
    rw [← Measure.map_congr hcodeZ.ae_eq_mk, AEMeasurable.map_map_of_aemeasurable hdiag.aemeasurable hcode]
    have hcode' : AEMeasurable paperCadlagCompacts (Measure.map Z sampleMeasure) := by
      rwa [hZlaw]
    rw [← hZlaw]
    exact (AEMeasurable.map_map_of_aemeasurable (hdiag.comp_aemeasurable hcode')
      hZ.aemeasurable).symm
  rw [hlimit] at hweak
  simpa only [hObsLaw] using hweak

private theorem sqrt_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem complementary_scale {K : ℕ → ℕ}
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ}
    (h : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n - K n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c) := by
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_tendsto_atTop
  have ht := h.sub he
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hk := (hK n hn).2
  simp only [← sub_div, Nat.cast_sub (show 1 ≤ n - K n by omega),
    Nat.cast_sub (show K n ≤ n by omega), Nat.cast_one]

private theorem complementary_density {K : ℕ → ℕ}
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ}
    (h : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  refine (h.div_atTop sqrt_tendsto_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hk := (hK n hn).2
  simp only [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Nat.cast_sub (show K n ≤ n by omega)]

private theorem ae_circle_le_LcLaw {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ P ∂LcLaw c ν, unitCircleCompact ≤ P := by
  have hmeas : MeasurableSet {P : NonemptyCompacts ClosedDisk | unitCircleCompact ≤ P} := by
    have he : {P : NonemptyCompacts ClosedDisk | unitCircleCompact ≤ P} =
        {P | P ⊔ unitCircleCompact = P} := by
      ext P
      change unitCircleCompact ≤ P ↔ P ⊔ unitCircleCompact = P
      exact ⟨sup_eq_left.mpr, sup_eq_left.mp⟩
    rw [he]
    have hcont : Continuous (fun P : NonemptyCompacts ClosedDisk => P ⊔ unitCircleCompact) :=
      continuous_id.sup continuous_const
    exact measurableSet_eq_fun hcont.measurable measurable_id
  rw [LcLaw, ae_map_iff (aemeasurable_paperCadlagCompacts hc hν) hmeas]
  exact Eventually.of_forall N11.unitCircle_le_cadlag

/-- Theorem 1.3(iii) for the dotted partition, conditional on Theorem 3.6. -/
theorem theorem1_3_iii_partition_of_theorem3_6 (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c))
    (h36 : ∀ (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
      (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
      (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν),
      let limit : ProbabilityMeasure (D 2 ℝ) :=
        ⟨igPaddedExcursionLaw c ν, by unfold igPaddedExcursionLaw igExcursionLaw; infer_instance⟩
      Tendsto (fun n => paperPaddedTreePathLaw (paperTreeLaw n (K n)) n c) atTop (𝓝 limit) ∧
      Tendsto (fun n => paperPaddedTreePathLaw (paperShiftedTreeLaw n (K n)) n c) atTop (𝓝 limit)) :
    (c = 0 → Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L0Law)) ∧
      (0 < c → ∀ (ν : ProbabilityMeasure (D 1 ℝ)), IsIGBridgeLaw c ν →
        Tendsto (fun n => partitionLaw n (K n)) atTop
          (𝓝 (⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩ :
            ProbabilityMeasure (NonemptyCompacts ClosedDisk)))) := by
  have _ := hc
  let C (n : ℕ) := n - K n - 1
  have hC : ∀ n ≥ 2, C n ≤ n - 1 := by
    intro n _
    dsimp [C]
    omega
  have hCs : Tendsto (fun n : ℕ => (C n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c) :=
    complementary_scale hK hscale
  have hk : ∀ᶠ n in atTop, 1 ≤ K n ∧ K n < n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hh := hK n hn
    omega
  have htransfer (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
      (h : Tendsto (fun n => vertexAugmentedPrefixLaw n (C n)) atTop (𝓝 L)) :
      Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L) :=
    N11.tendsto_partition_of_augmented K hk (complementary_density hK hscale) L
      (tendsto_vertexAugmentedPrefixLaw_of_complement K (hk.mono fun _ hn => hn.2) L h)
  constructor
  · intro hzero
    apply htransfer L0Law
    exact N11.tendsto_augmented_zero C hC (hzero ▸ hCs)
  · intro hpos ν hν
    let J (n : ℕ) := max 1 (C n)
    have hJ : ∀ n ≥ 2, 1 ≤ J n ∧ J n ≤ n - 1 := by
      intro n hn
      exact ⟨le_max_left _ _, max_le (by omega) (hC n hn)⟩
    have hCJ : C =ᶠ[atTop] J := by
      filter_upwards [hCs.eventually (lt_mem_nhds hpos)] with n hn
      have hcn : 1 ≤ C n := by
        by_contra h
        have h0 : C n = 0 := by omega
        change 0 < (C n : ℝ) / Real.sqrt (n : ℝ) at hn
        simp [h0] at hn
      exact (max_eq_right hcn).symm
    have hJs : Tendsto (fun n : ℕ => (J n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c) :=
      hCs.congr' (hCJ.mono fun n hn => by rw [hn])
    have hJinf : Tendsto J atTop atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      refine (sqrt_tendsto_atTop.atTop_mul_pos hpos hJs).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      exact mul_div_cancel₀ _ hs
    let L : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
      ⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩
    apply htransfer L
    have hpart : Tendsto (fun n => partitionLaw n (J n)) atTop (𝓝 L) :=
      N11.tendsto_partition_of_joint J L
        (theorem1_3_i_pos_of_theorem3_6 J hJ hpos hJinf hJs ν hν h36)
    exact (N11.tendsto_augmented_of_partition J L (ae_circle_le_LcLaw hpos hν) hpart).congr'
      (hCJ.symm.mono fun n hn => by rw [hn])

end

end MinimalFactorizationsLongCycle.Proofs
