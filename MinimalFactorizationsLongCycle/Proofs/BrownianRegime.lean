/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
public import MinimalFactorizationsLongCycle.StatementDefs.Trees
public import MinimalFactorizationsLongCycle.Proofs.LocalLimitsAux
public import MinimalFactorizationsLongCycle.Proofs.BrownianRegimeAuxScalar
public import MinimalFactorizationsLongCycle.Proofs.BrownianRegimeAuxForest
public import MinimalFactorizationsLongCycle.Proofs.BrownianRegimeAuxShifted
public import BGW.Multitype.TwoType.ExceptionalRootTransferMassAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRatioAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferLimitAux
public import BGW.Multitype.TwoType.FactorizationBrownianRegime
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling
public import BGW.Probability.TotalVariation.Discrete
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Probability.ProductMeasure
public import BGW.StableTrees.DiscreteHeightApproxLadderLaw
public import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
public import BGW.Laminations.FactorizationBrownianReductionsAuxClock
public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding
public import BGW.Laminations.TreeDissectionBridgeAux
public import BGW.Laminations.FactorizationBrownianReductionsAuxComplement

/-!
# The Brownian regime (Section 4.3)

Proofs for Section 4.3, adapted to the project definitions.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Laminations BGW.Skorokhod
open BGW.Multitype.TwoType BGW.ContinuumTrees.BrownianD
open BGW.Multitype.TwoType.LongCycleFactorization (Dbullet Dcirc borelCountNormalizer_pos)
open BGW.Probability.BridgeConvergence
open scoped Topology NNReal

namespace MinimalFactorizationsLongCycle.Proofs

private theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have hsq : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
    le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
  rcases le_or_gt |x| 1 with hx | hx
  · have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  · rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx hsq
      have h1 : 1 ≤ x ^ 2 := by nlinarith
      have h2 : Real.exp x ≤ x ^ 2 * Real.exp x :=
        le_mul_of_one_le_left (Real.exp_pos x).le h1
      rw [abs_of_nonneg h0]
      linarith
    · rw [abs_of_neg h0] at hx
      have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      have h2 : -x ≤ x ^ 2 := by nlinarith
      linarith

private theorem sq_le_mul_exp_mul_abs {a : ℝ} (ha : 0 < a) (y : ℝ) :
    y ^ 2 ≤ 4 / a ^ 2 * Real.exp (a * |y|) := by
  have ha' := ha.ne'
  have hz : 0 ≤ a * |y| / 2 := by positivity
  have h1 : a * |y| / 2 ≤ Real.exp (a * |y| / 2) := by
    linarith [Real.add_one_le_exp (a * |y| / 2)]
  have h2 : (a * |y| / 2) ^ 2 ≤ Real.exp (a * |y|) := by
    calc (a * |y| / 2) ^ 2 ≤ Real.exp (a * |y| / 2) ^ 2 := pow_le_pow_left₀ hz h1 2
      _ = Real.exp (a * |y|) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : y ^ 2 = 4 / a ^ 2 * (a * |y| / 2) ^ 2 := by
    rw [← sq_abs y]
    field_simp
    ring
  rw [h3]
  gcongr

private theorem integrable_of_exp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) {r : ℝ} (hr : 0 < r)
    (he : Integrable (fun ω => Real.exp (r * |Y ω|)) μ) : Integrable Y μ := by
  refine (he.const_mul (1 / r)).mono' hY.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, one_div_mul_eq_div, le_div_iff₀ hr]
  linarith [Real.add_one_le_exp (r * |Y ω|)]

private theorem centered_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hmean : ∫ ω, Y ω ∂μ = 0) {r M : ℝ} (hr : 0 < r)
    (he : Integrable (fun ω => Real.exp (r * |Y ω|)) μ)
    (hM : ∫ ω, Real.exp (r * |Y ω|) ∂μ ≤ M)
    {l : ℝ} (hl : |l| ≤ r / 2) :
    Integrable (fun ω => Real.exp (l * Y ω)) μ ∧
      ∫ ω, Real.exp (l * Y ω) ∂μ ≤ Real.exp ((16 / r ^ 2 * M) * l ^ 2) := by
  let W := fun ω => Y ω ^ 2 * Real.exp (r / 2 * |Y ω|)
  have hW (ω : Ω) : W ω ≤ 16 / r ^ 2 * Real.exp (r * |Y ω|) := by
    have h := sq_le_mul_exp_mul_abs (a := r / 2) (by positivity) (Y ω)
    calc
      W ω ≤ (4 / (r / 2) ^ 2 * Real.exp (r / 2 * |Y ω|)) * Real.exp (r / 2 * |Y ω|) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hiW : Integrable W μ := by
    refine (he.const_mul (16 / r ^ 2)).mono'
      ((hY.pow_const 2).mul (Real.measurable_exp.comp
        ((continuous_abs.measurable.comp hY).const_mul _))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W ω by dsimp [W]; positivity)]
    exact hW ω
  have hWe : ∫ ω, W ω ∂μ ≤ 16 / r ^ 2 * M := by
    refine (integral_mono hiW (he.const_mul _) hW).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have harg (ω : Ω) : |l * Y ω| ≤ r / 2 * |Y ω| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  have hiE : Integrable (fun ω => Real.exp (l * Y ω)) μ :=
    he.mono' (Real.measurable_exp.comp (hY.const_mul l)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        exact (le_abs_self _).trans ((harg ω).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))))
  have hiY := (integrable_of_exp_abs hY hr he).const_mul l
  have hpt (ω : Ω) : Real.exp (l * Y ω) ≤ 1 + l * Y ω + l ^ 2 * W ω := by
    refine (exp_le_one_add_add_sq_mul_exp_abs _).trans ?_
    rw [mul_pow, mul_assoc]
    dsimp [W]
    gcongr
    exact harg ω
  refine ⟨hiE, (integral_mono hiE (((integrable_const 1).add hiY).add
    (hiW.const_mul (l ^ 2))) hpt).trans ?_⟩
  have hW' : Integrable (fun ω => l ^ 2 * W ω) μ := hiW.const_mul (l ^ 2)
  have hY' : Integrable (fun ω => 1 + l * Y ω) μ := (integrable_const 1).add hiY
  change (∫ ω, (1 + l * Y ω) + l ^ 2 * W ω ∂μ) ≤ _
  rw [integral_add hY' hW', integral_add (integrable_const (1 : ℝ)) hiY,
    integral_const_mul, hmean, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  calc
    _ ≤ 1 + l ^ 2 * (16 / r ^ 2 * M) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hWe (sq_nonneg _)) _
    _ ≤ _ := by rw [mul_comm (l ^ 2), add_comm]; exact Real.add_one_le_exp _

/-- Lemma 4.17(i), in uniform form. -/
theorem lemma4_17_i {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ)
    (hY : ∀ n ≥ 1, Measurable (Y n))
    (hcenter : ∀ n ≥ 1, (∫ ω, Y n ω ∂μ) = 0)
    {a C₁ : ℝ} (ha : 0 < a) (hC₁ : 0 < C₁)
    (hmoment : ∀ n ≥ 1, Integrable (fun ω => Real.exp (a * |Y n ω|)) μ ∧
      (∫ ω, Real.exp (a * |Y n ω|) ∂μ) ≤ C₁) :
    ∃ C₂ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l : ℝ, 0 < l → l < η →
      ∀ n ≥ 1, Integrable (fun ω => Real.exp (l * Y n ω)) μ ∧
        (∫ ω, Real.exp (l * Y n ω) ∂μ) ≤ Real.exp (C₂ * l ^ 2) := by
  refine ⟨16 / a ^ 2 * C₁, by positivity, a / 2, by positivity, ?_⟩
  intro l hl hlη n hn
  exact centered_mgf_le (hY n hn) (hcenter n hn) ha (hmoment n hn).1 (hmoment n hn).2
    (by rw [abs_of_pos hl]; exact hlη.le)

private theorem prefix_lt (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (n : ℕ) : K (n + 2) < n + 2 := by
  have h := (hK (n + 2) (by omega)).2
  omega

private theorem prefix_tendsto (K : ℕ → ℕ)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop) :
    Tendsto K atTop atTop := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  apply (hsqrt.atTop_mul_atTop₀ hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'

/-- Lemma 4.12 in the zero-density regime. -/
theorem N10.lemma4_12_zero (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => paperCenteredWalkLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map (fun p => pairedPath p.1 p.2))) := by
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply (LongCycleFactorization.borelZeroDensity_walk m L (prefix_lt K hK) hm
    (hsqrt.comp hm) (hratio.comp hm)).congr
  intro n
  rw [jointWalkLaw, paperCenteredWalkLaw, paperPairSequenceLaw]
  congr 1
  let μ j := LongCycleFactorization.rowPMF
    (LongCycleFactorization.parameter (m j - L j) (L j + 1) .even)
  let ν j := LongCycleFactorization.rowPMF
    (LongCycleFactorization.parameter (m j - L j) (L j + 1) .odd)
  change twoCoordinateWalkSequenceLaw μ ν n =
    twoCoordinateWalkSequenceLaw (fun _ => μ n) (fun _ => ν n) (n + 2)
  obtain ⟨Q, hQ, hM⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi μ ν n
  obtain ⟨Q', hQ', hM'⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => μ n) (fun _ => ν n) (n + 2)
  have he : (Q : Measure (ℕ × ℕ)) = Q' :=
    Measure.ext_of_singleton fun x => (hQ x).trans (hQ' x).symm
  exact ProbabilityMeasure.toMeasure_injective (by rw [hM, hM', he])

/-- Lemma 4.13 in the zero-density regime. -/
theorem N10.lemma4_13_zero (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => paperCenteredBridgeLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply (LongCycleFactorization.borelZeroDensity_bridge m L (prefix_lt K hK) hm
    (hsqrt.comp hm) (hratio.comp hm)).congr
  intro n
  erw [paperCenteredBridgeLaw, dite_eq_left (prefix_lt K hK n)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [jointBridgeLaw_eq_map, jointBridgeLaw_eq_map]
  rfl

/-- Corollary 4.14 in the zero-density regime. -/
theorem N10.corollary4_14_zero (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => paperBridgePathClockLaw n (K n)) atTop
      (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath 0)).prod
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hs := LongCycleFactorization.tendsto_borelZeroDensity_scaleRatio m L hLm hm
    (hsqrt.comp hm) (hratio.comp hm)
  have hDb : ∀ᶠ n in atTop, 0 < Dbullet (m n) (L n) := Eventually.of_forall fun n => by
    have hN := Nat.sub_pos_of_lt (hLm n)
    have hA := Nat.succ_pos (L n)
    have hp := LongCycleFactorization.parameter_pos hN hA .even
    have hq := LongCycleFactorization.parameter_lt_one hN hA .even
    exact Real.sqrt_pos.mpr (mul_pos (LongCycleFactorization.variance_pos hp hq)
      (by exact_mod_cast hN))
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply (ordinaryJointClock_tendsto (fun n => LongCycleFactorization.rows (m n - L n) (L n + 1))
    (fun n => m n - L n) (fun n => L n + 1) L
    (fun n => Dbullet (m n) (L n)) (fun n => Dcirc (m n) (L n)) 0
    (fun n => Nat.sub_pos_of_lt (hLm n))
    (fun n => twoCoordinateNormalizer_pos_of_countNormalizer_pos _
      (borelCountNormalizer_pos (hLm n))) (Eventually.of_forall fun _ => rfl)
    ((prefix_tendsto K hsqrt).comp hm) hDb hs.2.2.1
    (LongCycleFactorization.borelZeroDensity_bridge m L hLm hm (hsqrt.comp hm)
      (hratio.comp hm)) hs.1).congr
  intro n
  erw [paperBridgePathClockLaw, dite_eq_left (prefix_lt K hK n)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ordinaryResidualClockLaw_eq_map, ordinaryResidualClockLaw_eq_map]
  rfl

private theorem dotted_eq_insert {n : ℕ} (P : NonCrossingPartition n) :
    (BGW.Laminations.LongCycleFactorization.dottedCompacts P : Set ClosedDisk) =
      insert (boundaryPoint 0) (partitionCompact P : Set ClosedDisk) := by
  rw [BGW.Laminations.LongCycleFactorization.coe_dottedCompacts, codedSet, partitionCompact,
    finiteChordCompact]
  split_ifs with h
  · ext z
    simp [paperChordUnion, chord, segment_same, Subtype.ext_iff]
  · have hempty := Set.not_nonempty_iff_eq_empty.mp h
    ext z
    simp [hempty, chord, segment_same, Subtype.ext_iff]

private theorem boundary_near_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ t : unitInterval, 0 < dist (boundaryPoint t) (boundaryPoint 0) ∧
      dist (boundaryPoint t) (boundaryPoint 0) < ε := by
  let u := min (1 / 2 : ℝ) (ε / (4 * Real.pi))
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu' : u ≤ 1 / 2 := min_le_left _ _
  let t : unitInterval := ⟨u, hu.le, by linarith⟩
  refine ⟨t, dist_pos.mpr ?_, ?_⟩
  · intro h
    have hei := BGW.Laminations.ConditionedDissection.boundaryPoint_injOn_lt_one
      (show (t : ℝ) < 1 by change u < 1; linarith)
      (show ((0 : unitInterval) : ℝ) < 1 by norm_num) h
    exact hu.ne' (congrArg Subtype.val hei)
  · refine (BGW.Laminations.LongCycleFactorization.AuxComplement.dist_boundaryPoint_le t 0).trans_lt ?_
    change 2 * Real.pi * |u - 0| < ε
    rw [sub_zero, abs_of_pos hu]
    calc
      _ ≤ 2 * Real.pi * (ε / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by
        field_simp [Real.pi_ne_zero]
        norm_num
      _ < ε := by linarith

private theorem tendsto_partitionCompact {m : ℕ → ℕ} (P : ∀ n, NonCrossingPartition (m n))
    (Z : C(unitInterval, ℝ))
    (h : Tendsto (fun n => BGW.Laminations.LongCycleFactorization.dottedCompacts (P n))
      atTop (𝓝 (continuousCompacts Z))) :
    Tendsto (fun n => partitionCompact (P n)) atTop (𝓝 (continuousCompacts Z)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨t, htpos, ht⟩ := boundary_near_zero (ε / 4) (by positivity)
  let r := min (ε / 4) (dist (boundaryPoint t) (boundaryPoint 0))
  have hr : 0 < r := lt_min (by positivity) htpos
  filter_upwards [Metric.tendsto_nhds.1 h r hr] with n hn
  let A := partitionCompact (P n)
  let B := BGW.Laminations.LongCycleFactorization.dottedCompacts (P n)
  let L := continuousCompacts Z
  have hBL : Metric.hausdorffEDist (B : Set ClosedDisk) L ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded B.nonempty L.nonempty
      B.isCompact.isBounded L.isCompact.isBounded
  have hBA := dotted_eq_insert (P n)
  have hsub : (A : Set ClosedDisk) ⊆ B := by rw [hBA]; exact Set.subset_insert _ _
  obtain ⟨a, haB, hta⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
    (boundaryPoint_mem_continuousCompacts Z t) hn hBL
  have ha : a ∈ (A : Set ClosedDisk) := by
    rw [hBA, Set.mem_insert_iff] at haB
    rcases haB with rfl | ha
    · exact False.elim ((not_lt_of_ge (min_le_right _ _)) (by rwa [dist_comm] at hta))
    · exact ha
  have h0a : dist a (boundaryPoint 0) < ε / 2 := by
    have htri := dist_triangle a (boundaryPoint t) (boundaryPoint 0)
    have hle : r ≤ ε / 4 := min_le_left _ _
    linarith
  refine (Metric.hausdorffDist_le_of_mem_dist (show 0 ≤ 3 * ε / 4 by positivity)
    ?_ ?_).trans_lt (by linarith)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (hsub hx) hn hBL
    exact ⟨y, hy, by linarith [show r ≤ ε / 4 from min_le_left _ _]⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hn hBL
    rw [hBA, Set.mem_insert_iff] at hx
    have hle : r ≤ ε / 4 := min_le_left _ _
    rcases hx with rfl | hx
    · have htri := dist_triangle y (boundaryPoint 0) a
      rw [dist_comm y (boundaryPoint 0), dist_comm (boundaryPoint 0) a] at htri
      exact ⟨a, ha, by linarith⟩
    · exact ⟨x, hx, by rw [dist_comm]; linarith⟩

/-- Proposition 4.10, with the raw dotted chord union. -/
theorem proposition4_10 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (Z : C(unitInterval, ℝ)) (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0) (hC1 : C1 Z)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (paperPrefixTree (K n) (f n)) (scale n))
      atTop (𝓝 (ofContinuous (T := 1) Z)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (paperPrefixTree (K n) (f n)) (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (treeBlackRightCornerMax (paperPrefixTree (K n) (f n)) : ℝ) / n)
        atTop (𝓝 0)) :
    Tendsto (fun n => partitionCompact (prefixPartition n (K n) (f n))) atTop
      (𝓝 (paperContinuousCompacts Z)) := by
  let m (n : ℕ) := n + 2
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply tendsto_partitionCompact
  exact BGW.Laminations.LongCycleFactorization.tendsto_dottedCompacts_of_D0_D1_D2_of_C1_reindexed
    m hm (K ∘ m) (fun n => prefixPartition (m n) (K (m n)) (f (m n)))
    (fun n => LongCycleFactorizationAuxPrefix.blockCount_prefixPartition_of_lt (prefix_lt K hK n) (f (m n)))
    hγ0 hγ1 (hsqrt.comp hm) (hratio.comp hm) Z hZ0 hZ1 hC1 (scale ∘ m)
    (hscale.comp hm) (hD1.comp hm) (fun h => ⟨(hD2 h).1.comp hm, (hD2 h).2.comp hm⟩)

private theorem clockError_dist {N K : ℕ} (t : CountCell .even N (K + 1)) (hK : 0 < K) :
    dist (whiteChildPrefixClockError t.1.tree K)
      (whiteChildPrefixClockError t.1.tree (K + 1)) ≤ 1 / (K : ℝ) := by
  let d := (parityDegrees t.1.tree).1
  let S (u : unitInterval) : ℝ := ((d.take ⌊(d.length : ℝ) * (u : ℝ)⌋₊).sum : ℕ)
  have hsum : d.sum = K + 1 := by
    have hc := t.2.2.2
    have he : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [← he, count_mk_even_odd] at hc
    exact (parityDegrees_sums _).1.trans hc
  have hS (u : unitInterval) : S u ≤ (K : ℝ) + 1 := by
    have ht : (d.take ⌊(d.length : ℝ) * (u : ℝ)⌋₊).sum ≤ d.sum := by
      rw [← List.sum_take_add_sum_drop d ⌊(d.length : ℝ) * (u : ℝ)⌋₊]
      omega
    dsimp [S]
    exact_mod_cast ht.trans_eq hsum
  have hS0 (u : unitInterval) : 0 ≤ S u := Nat.cast_nonneg _
  let f (A : ℕ) (u : unitInterval) := |S u / A - (u : ℝ)|
  have hb (A : ℕ) : BddAbove (Set.range (f A)) := by
    refine ⟨(K + 1 : ℝ) / A + 1, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (div_nonneg (hS0 u) (Nat.cast_nonneg A))]
          exact div_le_div_of_nonneg_right (hS u) (Nat.cast_nonneg A))
      (by rw [abs_of_nonneg u.2.1]; exact u.2.2))
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hdiff (u : unitInterval) : |f K u - f (K + 1) u| ≤ 1 / (K : ℝ) := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have he : S u / (K : ℝ) - (u : ℝ) - (S u / ((K + 1 : ℕ) : ℝ) - (u : ℝ)) =
        S u / ((K : ℝ) * ((K : ℝ) + 1)) := by
      push_cast
      field_simp [hk.ne', show (K : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [he, abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity) hk).2
    nlinarith [mul_le_mul_of_nonneg_right (hS u) hk.le]
  change dist (whiteChildPrefixClockError t.1.tree K)
    (whiteChildPrefixClockError t.1.tree (K + 1)) ≤ _
  rw [BGW.Laminations.LongCycleFactorization.AuxClock.whiteChildPrefixClockError_eq_parityDegrees
    _ _ d.length rfl,
    BGW.Laminations.LongCycleFactorization.AuxClock.whiteChildPrefixClockError_eq_parityDegrees
    _ _ d.length rfl, Real.dist_eq, abs_le]
  change -(1 / (K : ℝ)) ≤ iSup (f K) - iSup (f (K + 1)) ∧
    iSup (f K) - iSup (f (K + 1)) ≤ 1 / (K : ℝ)
  have h₁ : iSup (f K) ≤ iSup (f (K + 1)) + 1 / (K : ℝ) := by
    apply ciSup_le
    intro u
    linarith [(abs_le.mp (hdiff u)).2, le_ciSup (hb (K + 1)) u]
  have h₂ : iSup (f (K + 1)) ≤ iSup (f K) + 1 / (K : ℝ) := by
    apply ciSup_le
    intro u
    linarith [(abs_le.mp (hdiff u)).1, le_ciSup (hb K) u]
  exact ⟨by linarith, by linarith⟩

private def translatedTime (u : unitInterval) : Set.Icc (0 : ℝ) 2 :=
  ⟨1 + u, by linarith [u.2.1], by linarith [u.2.2]⟩

private noncomputable def translatedIncrement (f : D 2 ℝ) : D 1 ℝ := by
  have hc : Continuous translatedTime :=
    Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  have hm : StrictMono translatedTime := by
    intro a b hab
    change 1 + (a : ℝ) < 1 + (b : ℝ)
    linarith [show (a : ℝ) < (b : ℝ) from hab]
  have hcad : IsCadlag (f ∘ translatedTime) := by
    constructor
    · intro u
      exact (isCadlag f).isRightContinuous (translatedTime u) |>.comp
        hc.continuousAt.continuousWithinAt (fun _ hv => hm hv)
    · intro u
      obtain ⟨l, hl⟩ := (isCadlag f).tendsto_nhdsLT (translatedTime u)
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)⟩
      · exact tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact hm hv
  exact ⟨fun u => f (translatedTime u) - f (translatedTime 0),
    hcad.continuous_comp (g := fun y : ℝ => y - f (translatedTime 0)) (by fun_prop)⟩

private theorem translatedIncrement_apply (f : D 2 ℝ) (u : unitInterval) :
    translatedIncrement f u = f (translatedTime u) - f (translatedTime 0) := rfl

private theorem measurable_translatedIncrement : Measurable translatedIncrement := by
  apply JointBridgeLimitPrefixAux.measurable_D_of_eval zero_le_one
  intro u
  simp only [translatedIncrement_apply]
  have h₁ : Measurable (fun x : D 2 ℝ => x (translatedTime u)) := measurable_eval _
  have h₂ : Measurable (fun x : D 2 ℝ => x (translatedTime 0)) := measurable_eval _
  exact Measurable.sub h₁ h₂

private theorem continuousAt_translatedIncrement {f : C(Set.Icc (0 : ℝ) 2, ℝ)} :
    ContinuousAt translatedIncrement (ofContinuous f) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := tendsto_iSup_dist_of_tendsto_ofContinuous
    (tendsto_id : Tendsto id (𝓝 (ofContinuous f)) (𝓝 (ofContinuous f)))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun g => ?_) (by simpa using h.add h)
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun u => ?_)
  rw [translatedIncrement_apply, translatedIncrement_apply]
  have hb := bddAbove_comp_dist (T := 2) (by norm_num) g (ofContinuous f) (OrderIso.refl _)
  have h₁ := le_ciSup hb (translatedTime u)
  have h₂ := le_ciSup hb (translatedTime 0)
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add h₁ h₂)

private theorem translatedIncrement_zeroPad (f : D 1 ℝ) (hf : f 0 = 0) :
    translatedIncrement (zeroPad f) = f := by
  have h (u : unitInterval) : zeroPad f (translatedTime u) = f u := by
    rw [zeroPad_apply_of_one_le _ (by change 1 ≤ 1 + (u : ℝ); linarith [u.2.1])]
    congr 1
    apply Subtype.ext
    rw [Set.projIcc_of_mem]
    · change 1 + (u : ℝ) - 1 = (u : ℝ)
      ring
    · convert u.2 using 1
      change 1 + (u : ℝ) - 1 = (u : ℝ)
      ring
  ext u
  rw [translatedIncrement_apply, h u, h 0, hf, sub_zero]

private theorem continuous_zeroPad_of_zero (f : C(unitInterval, ℝ)) (hf : f 0 = 0) :
    Continuous (zeroPad (ofContinuous f) : Set.Icc (0 : ℝ) 2 → ℝ) := by
  let g (t : Set.Icc (0 : ℝ) 2) := f (Set.projIcc 0 1 zero_le_one ((t : ℝ) - 1))
  have hg : Continuous g := f.continuous.comp
    (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const))
  have he (t : Set.Icc (0 : ℝ) 2) :
      zeroPad (ofContinuous f) t = if (t : ℝ) < 1 then 0 else g t := by
    split_ifs with ht
    · exact zeroPad_apply_of_lt _ ht
    · exact zeroPad_apply_of_one_le _ (le_of_not_gt ht)
  apply Continuous.congr _ (fun t => (he t).symm)
  refine continuous_if (fun t ht => ?_) continuousOn_const hg.continuousOn
  have hc : (t : ℝ) ≤ 1 :=
    (closure_minimal (fun x hx => le_of_lt hx) (isClosed_le continuous_subtype_val
      continuous_const)) ht.1
  dsimp [g]
  rw [Set.projIcc_of_le_left _ (sub_nonpos.mpr hc)]
  exact hf.symm

private theorem paddedLimit_zero :
    paddedOrdinaryExcursionLimitLaw 0 = brownianExcursionLaw.map zeroPad := by
  rw [paddedOrdinaryExcursionLimitLaw, ordinaryExcursionLimitLaw]
  congr 1
  norm_num
  have hid : mulPath (T := 1) (1 : ℝ) = id := by
    funext f
    ext t
    change 1 * f t = f t
    rw [one_mul]
  rw [hid]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]

private theorem unpad_excursion_prod {P : ℕ → ProbabilityMeasure (D 2 ℝ × ℝ)}
    (h : Tendsto P atTop (𝓝 ((brownianExcursionLaw.map zeroPad).prod (diracProba 0)))) :
    Tendsto (fun n => (P n).map (Prod.map translatedIncrement id)) atTop
      (𝓝 (brownianExcursionLaw.prod (diracProba 0))) := by
  let F : D 2 ℝ × ℝ → D 1 ℝ × ℝ := Prod.map translatedIncrement id
  have hF : Measurable F := measurable_translatedIncrement.prodMap measurable_id
  let I : (ℝ≥0 → ℝ) → D 2 ℝ × ℝ := fun ω =>
    (zeroPad (ofContinuous (BGW.ContinuumTrees.VervaatBridge.path ω)), 0)
  have hI : Measurable I := (measurable_zeroPad.comp
    (BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
      BGW.ContinuumTrees.VervaatBridge.measurable_path)).prodMk measurable_const
  have hμ : (((brownianExcursionLaw.map zeroPad).prod (diracProba (0 : ℝ))) :
      Measure (D 2 ℝ × ℝ)) = Measure.map I gaussianLimit := by
    rw [ProbabilityMeasure.toMeasure_prod, show (diracProba (0 : ℝ) : Measure ℝ) = Measure.dirac 0 from rfl, Measure.prod_dirac, ProbabilityMeasure.toMeasure_map]
    change Measure.map (fun x : D 2 ℝ => (x, (0 : ℝ))) (Measure.map zeroPad
      (Measure.map ofContinuous (BGW.ContinuumTrees.VervaatBridge.law : Measure _))) = _
    rw [BGW.ContinuumTrees.VervaatBridge.coe_law,
      Measure.map_map BGW.ContinuumTrees.BrownianD.measurable_ofContinuous
        BGW.ContinuumTrees.VervaatBridge.measurable_path,
      Measure.map_map measurable_zeroPad
        (BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
          BGW.ContinuumTrees.VervaatBridge.measurable_path),
      Measure.map_map (show Measurable (fun x : D 2 ℝ => (x, (0 : ℝ))) from
        measurable_id.prodMk measurable_const)
        (measurable_zeroPad.comp (BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
          BGW.ContinuumTrees.VervaatBridge.measurable_path))]
    rfl
  have hc : ∀ᵐ p ∂(((brownianExcursionLaw.map zeroPad).prod (diracProba (0 : ℝ))) :
      Measure (D 2 ℝ × ℝ)), ContinuousAt F p := by
    rw [hμ]
    apply (ae_map_iff hI.aemeasurable (measurableSet_of_continuousAt F)).mpr
    filter_upwards with ω
    let f := BGW.ContinuumTrees.VervaatBridge.path ω
    have hz := BGW.ContinuumTrees.VervaatBridge.path_zero ω
    let g : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨_, continuous_zeroPad_of_zero f hz⟩
    have he : I ω = (ofContinuous g, 0) := rfl
    rw [he]
    have hp : ContinuousAt (Prod.fst : D 2 ℝ × ℝ → D 2 ℝ) (ofContinuous g, 0) :=
      continuous_fst.continuousAt
    have hi : ContinuousAt translatedIncrement (ofContinuous g) :=
      continuousAt_translatedIncrement
    exact (ContinuousAt.comp (f := Prod.fst) (g := translatedIncrement) hi hp).prodMk
      continuous_snd.continuousAt
  have hmap := BGW.Probability.tendsto_map_of_ae_continuousAt h (fun _ => hF.aemeasurable) hc
  convert hmap using 2
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hμ, Measure.map_map hF hI,
    ProbabilityMeasure.toMeasure_prod, show (diracProba (0 : ℝ) : Measure ℝ) = Measure.dirac 0 from rfl,
    Measure.prod_dirac]
  change Measure.map (fun x : D 1 ℝ => (x, (0 : ℝ))) (Measure.map ofContinuous
    (BGW.ContinuumTrees.VervaatBridge.law : Measure _)) = _
  rw [BGW.ContinuumTrees.VervaatBridge.coe_law,
    Measure.map_map BGW.ContinuumTrees.BrownianD.measurable_ofContinuous
      BGW.ContinuumTrees.VervaatBridge.measurable_path,
    Measure.map_map (show Measurable (fun x : D 1 ℝ => (x, (0 : ℝ))) from
      measurable_id.prodMk measurable_const)
      (BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
        BGW.ContinuumTrees.VervaatBridge.measurable_path)]
  congr 1
  funext ω
  exact (congrArg (fun x : D 1 ℝ => (x, (0 : ℝ)))
    (translatedIncrement_zeroPad _ (BGW.ContinuumTrees.VervaatBridge.path_zero ω))).symm

/-- Proposition 4.15 in the zero-density regime. -/
theorem N10.proposition4_15_zero (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => paperTreePathClockLaw (paperTreeLaw n (K n)) (K n)
      (paperWhiteScale n (K n))) atTop
      (𝓝 (brownianExcursionLaw.prod (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  let m n := n + 2
  let L n := K (m n)
  let N n := m n - L n
  let A n := L n + 1
  let w n := LongCycleFactorization.rows (N n) (A n)
  let Db n := Dbullet (m n) (L n)
  let Dc n := Dcirc (m n) (L n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hc n : 0 < countNormalizer (w n) .even (N n) (A n) :=
    borelCountNormalizer_pos (hLm n)
  have hL : Tendsto L atTop atTop := (prefix_tendsto K hsqrt).comp hm
  have hs := LongCycleFactorization.tendsto_borelZeroDensity_scaleRatio m L hLm hm
    (hsqrt.comp hm) (hratio.comp hm)
  have hdb : ∀ᶠ n in atTop, 0 < Db n := Eventually.of_forall fun n => by
    have hN := Nat.sub_pos_of_lt (hLm n)
    have hA := Nat.succ_pos (L n)
    exact Real.sqrt_pos.mpr (mul_pos (LongCycleFactorization.variance_pos
      (LongCycleFactorization.parameter_pos hN hA .even)
      (LongCycleFactorization.parameter_lt_one hN hA .even)) (by exact_mod_cast hN))
  have hd : ∀ᶠ n in atTop, 0 < Dc n := hs.2.2.2.eventually_gt_atTop 0
  have hh := tendsto_ordinaryTreeExcursionLaw w N A L Db Dc 0 hc
    (Eventually.of_forall fun _ => rfl) hL hdb hs.2.2.1 hd
    (LongCycleFactorization.borelZeroDensity_bridge m L hLm hm (hsqrt.comp hm)
      (hratio.comp hm)) hs.1
  rw [paddedLimit_zero] at hh
  have hu := unpad_excursion_prod hh
  let Ω n := CountCell .even (N n) (A n)
  let (n : ℕ) : MeasurableSpace (Ω n) := ⊤
  let μ (n : ℕ) : ProbabilityMeasure (Ω n) :=
    ⟨(countPMF (w n) .even (N n) (A n) (hc n)).toMeasure, inferInstance⟩
  let X (n : ℕ) (t : Ω n) := blackResidualPath t.1.tree (Dc n)
  let F (n : ℕ) (t : Ω n) := (X n t, whiteChildPrefixClockError t.1.tree (L n))
  let G (n : ℕ) (t : Ω n) := (X n t, whiteChildPrefixClockError t.1.tree (A n))
  have hG : Tendsto (fun n => (μ n).map (G n)) atTop
      (𝓝 (brownianExcursionLaw.prod (diracProba (0 : ℝ)))) := by
    apply hu.congr'
    filter_upwards [hd] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    change Measure.map (Prod.map translatedIncrement id)
      (Measure.map (fun t : Ω n =>
        (paddedVervaat (X n t), whiteChildPrefixClockError t.1.tree (A n))) (μ n : Measure _)) =
      Measure.map (G n) (μ n : Measure _)
    rw [Measure.map_map
        (measurable_translatedIncrement.prodMap measurable_id) Measurable.of_discrete]
    congr 1
    funext t
    simp only [Function.comp_apply, Prod.map_apply, id_eq, paddedVervaat,
      vervaatD_blackResidualPath _ _ hn, G, X]
    congr 1
    apply translatedIncrement_zeroPad
    change (((blackIncrements t.1.tree).take ⌊((blackIncrements t.1.tree).length : ℝ) * 0⌋₊).sum : ℝ) / _ = 0
    simp
  have hF := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (F := F) (G := G) (fun _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete) ?_ hG
  · apply (tendsto_add_atTop_iff_nat 2).mp
    apply hF.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have he : paperTreeLaw (m n) (L n) =
        (countPMF (w n) .even (N n) (A n) (hc n)).map (fun t => t.1.tree) := by
      erw [paperTreeLaw, dite_eq_left (hLm n)]
      rfl
    change Measure.map (F n) (μ n : Measure _) =
      ((paperTreeLaw (m n) (L n)).map (fun t =>
        (blackResidualPath t (Dc n), whiteChildPrefixClockError t (L n)))).toMeasure
    rw [he, PMF.map_comp]
    exact (PMF.toMeasure_map (F n) (countPMF (w n) .even (N n) (A n) (hc n))
      Measurable.of_discrete)
  · intro ε hε
    have hsmall : Tendsto (fun n => (1 : ℝ) / L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
    apply tendsto_const_nhds.congr'
    filter_upwards [hL.eventually_gt_atTop 0, hsmall.eventually_le_const hε] with n hn he
    have hset : {t : Ω n | ε < dist (F n t) (G n t)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      change ε < dist (F n t) (G n t) at ht
      dsimp only [F, G] at ht
      rw [dist_prod_same_left] at ht
      exact (not_lt_of_ge ((clockError_dist t hn).trans he)) ht
    simp [hset, Measure.real]

/-- The clock and corner conclusions of Proposition 4.8. -/
theorem N10.proposition4_8_tails (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => paperTreeProbability (paperShiftedTreeLaw n (K n))
      {t | ε ≤ whiteChildPrefixClockError t (K n)}) atTop (𝓝 0) ∧
    Tendsto (fun n => paperShiftedCornerTail n (K n) ε) atTop (𝓝 0) := by
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hsmall : Tendsto (fun n => (1 : ℝ) / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((prefix_tendsto K hsqrt).comp hm))
  have hb (δ : ℝ) (hδ : 0 < δ) :=
    LongCycleFactorization.tendsto_shiftedClock_and_corner m L hLm hm
      (hratio.comp hm) hγ0 hγ1 hδ
  constructor
  · apply (tendsto_add_atTop_iff_nat 2).mp
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      ?_ (hb (ε / 2) (half_pos hε)).1
    filter_upwards [hsmall.eventually_le_const (half_pos hε)] with n hn
    have hLn : 0 < L n := (hK _ (by dsimp [m]; omega)).1
    have he : paperShiftedTreeLaw (m n) (L n) =
        (LongCycleFactorization.shiftedRootCountLaw (m n) (L n) (hLm n)).map
          (fun t => t.1.tree) := by
      erw [paperShiftedTreeLaw, dite_eq_left (hLm n)]
    change paperTreeProbability (paperShiftedTreeLaw (m n) (L n))
      {t | ε ≤ whiteChildPrefixClockError t (L n)} ≤ _
    rw [he, paperTreeProbability, PMF.toOuterMeasure_map_apply]
    let p := LongCycleFactorization.shiftedRootCountLaw (m n) (L n) (hLm n)
    have hfin : p.toOuterMeasure {s | ε / 2 ≤ whiteChildPrefixClockError s.1.tree (L n + 1)} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (p.toOuterMeasure_mono (Set.subset_univ _)) (by
        rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
        exact ENNReal.one_lt_top))
    apply ENNReal.toReal_mono hfin
    apply p.toOuterMeasure_mono
    intro t ht
    have ht' : ε ≤ whiteChildPrefixClockError t.1.tree (L n) := ht.1
    change ε / 2 ≤ whiteChildPrefixClockError t.1.tree (L n + 1)
    have h := (abs_le.mp (by simpa only [Real.dist_eq] using clockError_dist t hLn)).2
    linarith
  · apply (tendsto_add_atTop_iff_nat 2).mp
    apply (hb ε hε).2.congr
    intro n
    erw [paperShiftedCornerTail, dite_eq_left (hLm n)]

open BGW.Multitype.TwoType.LongCycleFactorization (row rowPMF parameter row_prob rowPMF_apply
  limitingRows limitingParameter variance variance_eq variance_pos parameter_pos parameter_lt_one)
open BGW.Probability.WeightedBridge (normalizer)
open scoped ENNReal Asymptotics

private theorem parameter_limit_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (c : VertexType) : 0 < limitingParameter γ c ∧ limitingParameter γ c < 1 := by
  cases c
  · have h : ((limitingParameter γ .even : ℝ≥0) : ℝ) = γ := Real.coe_toNNReal _ hγ0.le
    exact ⟨by exact_mod_cast (show 0 < ((limitingParameter γ .even : ℝ≥0) : ℝ) by rw [h]; exact hγ0),
      by exact_mod_cast (show ((limitingParameter γ .even : ℝ≥0) : ℝ) < 1 by rw [h]; exact hγ1)⟩
  · have hh : 0 < 1 - γ := sub_pos.mpr hγ1
    have h : ((limitingParameter γ .odd : ℝ≥0) : ℝ) = 1 - γ := Real.coe_toNNReal _ hh.le
    exact ⟨by exact_mod_cast (show 0 < ((limitingParameter γ .odd : ℝ≥0) : ℝ) by rw [h]; exact hh),
      by exact_mod_cast (show ((limitingParameter γ .odd : ℝ≥0) : ℝ) < 1 by rw [h]; linarith)⟩

private theorem rowVariance_tendsto {p : ℕ → ℝ≥0} {q : ℝ≥0}
    (hp : ∀ n, p n < 1) (hq : q < 1) (h : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => LongCycleFactorization.variance (p n)) atTop (𝓝 (LongCycleFactorization.variance q)) := by
  have hc : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (q : ℝ)) := NNReal.tendsto_coe.mpr h
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  rw [variance_eq hq]
  apply (hc.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hc).pow 3)
    (pow_ne_zero _ (sub_pos.mpr hq').ne')).congr
  intro n
  exact (variance_eq (hp n)).symm

private theorem row_geom (p : ℝ≥0) (k : ℕ) :
    (row p k : ℝ) ≤ Real.exp 1 * ((p : ℝ) * Real.exp (1 - p)) ^ k := by
  have he : Real.exp (-(p : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)
  have hk : ((k : ℝ) + 1) ^ k / ((k + 1).factorial : ℝ) ≤ Real.exp ((k : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    exact (div_le_div_of_nonneg_left (by positivity) h
      (show (k.factorial : ℝ) ≤ ((k : ℝ) + 1) * k.factorial by nlinarith)).trans
      (Real.pow_div_factorial_le_exp ((k : ℝ) + 1) (by positivity) k)
  rw [LongCycleFactorization.coe_row]
  calc
    _ ≤ 1 * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k * Real.exp ((k : ℝ) + 1) := by gcongr
    _ = _ := by
      rw [Real.exp_add, show Real.exp (k : ℝ) = Real.exp 1 ^ k by
        rw [← Real.exp_nat_mul, mul_one]]
      rw [show 1 - (p : ℝ) = -p + 1 by ring, Real.exp_add, ← mul_assoc, mul_pow]
      ring

private theorem eventual_row_envelope {p : ℕ → ℝ≥0} {q : ℝ≥0}
    (hq : q < 1) (h : Tendsto p atTop (𝓝 q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ k : ℕ,
      (row (p n) k : ℝ) ≤ Real.exp 1 * Real.exp (-r * k) := by
  let g (x : ℝ≥0) : ℝ := x * Real.exp (1 - x)
  have hg : Continuous g := by unfold g; fun_prop
  have hqr : (q : ℝ) < 1 := by exact_mod_cast hq
  have hqg : g q < 1 := by
    have := Real.add_one_lt_exp (x := (q : ℝ) - 1) (sub_ne_zero.mpr hqr.ne)
    change (q : ℝ) * Real.exp (1 - q) < 1
    rw [show 1 - (q : ℝ) = -((q : ℝ) - 1) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    linarith
  let d := (g q + 1) / 2
  have hd0 : 0 < d := by unfold d g; positivity
  have hd1 : d < 1 := by dsimp [d]; linarith
  refine ⟨-Real.log d, neg_pos.mpr (Real.log_neg hd0 hd1), ?_⟩
  filter_upwards [((hg.tendsto q).comp h).eventually_le_const
    (show g q < d by dsimp [d]; linarith)] with n hn k
  refine (row_geom (p n) k).trans ?_
  rw [neg_neg, mul_comm (Real.log d), Real.exp_nat_mul, Real.exp_log hd0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [g]; positivity) hn _) (by positivity)

private theorem stepWeights_borel (p : ℝ≥0) (hp : p < 1) :
    stepWeights (rowPMF p) = row p := by
  funext k
  unfold stepWeights
  rw [rowPMF_apply p hp k]
  simp

private theorem normalizer_gaussian_tendsto
    {p : ℕ → ℝ≥0} {q : ℝ≥0} {m ell z : ℕ → ℕ} {u : ℝ}
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (hm : Tendsto m atTop atTop) (μ : ℕ → ℝ)
    (hμ : ∀ n, stepMean (rowPMF (p n)) = μ n)
    (hu : 0 < u) (hu' : u < 2)
    (hell : Tendsto (fun n => (ell n : ℝ) / m n) atTop (𝓝 u))
    (hz : Tendsto (fun n => ((z n : ℝ) - (ell n : ℝ) * μ n) /
      Real.sqrt (LongCycleFactorization.variance (p n) * (m n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (m n) * normalizer (row (p n)) (ell n) (z n))
      atTop (𝓝 (normalDensity u 0 / Real.sqrt (LongCycleFactorization.variance q))) := by
  have hsame : Tendsto (fun n => (m n : ℝ) / m n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact (div_self (by exact_mod_cast hn.ne')).symm
  have hllt := N6.rowLLT p p q hp0 hp1 hp0 hp1 hq0 hq1 hp hp m m μ hμ hm hm hsame
  let B n := Real.sqrt (LongCycleFactorization.variance (p n) * (m n : ℝ))
  have hclose : Tendsto (fun n => B n * (normalizer (row (p n)) (ell n) (z n) : ℝ) -
      normalDensity ((ell n : ℝ) / m n) (((z n : ℝ) - (ell n : ℝ) * μ n) / B n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    filter_upwards [hllt (u / 2) e (half_pos hu) he,
      hell.eventually_const_le (half_lt_self hu), hell.eventually_le_const hu',
      hm.eventually_gt_atTop 0] with n hn hl hh hmn
    have hmR : 0 < (m n : ℝ) := by exact_mod_cast hmn
    have h := hn (ell n) (le_div_iff₀ hmR |>.mp hl) (div_le_iff₀ hmR |>.mp hh) (z n : ℤ)
    simpa only [Real.dist_eq, sub_zero, Int.cast_natCast, Int.toNat_natCast,
      ite_eq_right (not_lt_of_ge (Int.natCast_nonneg (z n))), stepWeights_borel _ (hp1 n)] using h
  have hden : 0 < Real.sqrt (2 * Real.pi * u) := by positivity
  have hφ : Tendsto (fun n => normalDensity ((ell n : ℝ) / m n)
      (((z n : ℝ) - (ell n : ℝ) * μ n) / B n)) atTop (𝓝 (normalDensity u 0)) := by
    unfold normalDensity
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      ((hz.pow 2).neg.div (hell.const_mul 2) (by positivity))).div
      ((hell.const_mul (2 * Real.pi)).sqrt) hden.ne'
  have hv := (rowVariance_tendsto hp1 hq1 hp).sqrt
  have ht := ((hclose.add hφ).div hv (Real.sqrt_pos.mpr (variance_pos hq0 hq1)).ne')
  rw [zero_add] at ht
  apply ht.congr
  intro n
  have hvn := (variance_pos (hp0 n) (hp1 n))
  dsimp [B]
  rw [sub_add_cancel, Real.sqrt_mul hvn.le, mul_assoc,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hvn).ne']

private theorem positive_count_limits (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ}
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    (∀ s : ℕ, Tendsto (fun n => ((m n - K n - s : ℕ) : ℝ) / m n) atTop (𝓝 (1 - γ))) ∧
    (∀ s : ℕ, Tendsto (fun n => ((K n + 1 - s : ℕ) : ℝ) / m n) atTop (𝓝 γ)) := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hmain : Tendsto (fun n => ((m n - K n : ℕ) : ℝ) / m n) atTop (𝓝 (1 - γ)) := by
    apply (tendsto_const_nhds.sub hr).congr
    intro n
    rw [Nat.cast_sub (hKm n).le, sub_div, div_self (by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne')]
  have hsmall (s : ℕ) : Tendsto (fun n => (s : ℝ) / m n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmR
  have hsub (x : ℕ → ℕ) {a : ℝ} (hx : Tendsto (fun n => (x n : ℝ) / m n) atTop (𝓝 a))
      (s : ℕ) : Tendsto (fun n => ((x n - s : ℕ) : ℝ) / m n) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using hx.sub (hsmall s)) hx
    · intro n
      dsimp only
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by exact_mod_cast (show x n ≤ x n - s + s by omega)))
        (Nat.cast_nonneg _)
    · intro n
      dsimp only
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le (x n) s)) (Nat.cast_nonneg _)
  have hA : Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) / m n) atTop (𝓝 γ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hr.add (hsmall 1)
  exact ⟨hsub (fun n => m n - K n) hmain, hsub (fun n => K n + 1) hA⟩

private theorem count_to_top {x m : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hm : Tendsto m atTop atTop) (hx : Tendsto (fun n => (x n : ℝ) / m n) atTop (𝓝 a)) :
    Tendsto x atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  apply (hx.pos_mul_atTop ha (tendsto_natCast_atTop_atTop.comp hm)).congr'
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

private theorem fixed_offsets_gaussian
    {p : ℕ → ℝ≥0} {q : ℝ≥0} {m L M : ℕ → ℕ} {u v : ℝ}
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (hm : Tendsto m atTop atTop)
    (hL : ∀ s : ℕ, Tendsto (fun n => ((L n - s : ℕ) : ℝ) / m n) atTop (𝓝 u))
    (hM : Tendsto (fun n => (M n : ℝ) / m n) atTop (𝓝 v))
    (hu : 0 < u) (hu' : u < 2) (hv : 0 < v)
    (hmean : ∀ n, stepMean (rowPMF (p n)) = (M n : ℝ) / L n) (s t : ℕ) :
    Tendsto (fun n => Real.sqrt (m n) * normalizer (row (p n)) (L n - s) (M n - t))
      atTop (𝓝 (normalDensity u 0 / Real.sqrt (LongCycleFactorization.variance q))) := by
  have hL0 := count_to_top hu hm (by simpa only [Nat.sub_zero] using hL 0)
  have hM0 := count_to_top hv hm hM
  have hR : Tendsto (fun n => (M n : ℝ) / L n) atTop (𝓝 (v / u)) := by
    have hL' := hL 0
    simp only [Nat.sub_zero] at hL'
    apply (hM.div hL' hu.ne').congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne') _ _
  have hD : Tendsto (fun n => Real.sqrt (LongCycleFactorization.variance (p n) * (m n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((rowVariance_tendsto hp1 hq1 hp).pos_mul_atTop
      (variance_pos hq0 hq1) (tendsto_natCast_atTop_atTop.comp hm))
  apply normalizer_gaussian_tendsto hp0 hp1 hq0 hq1 hp hm _ hmean hu hu' (hL s)
  apply (((hR.const_mul (s : ℝ)).sub_const (t : ℝ)).div_atTop hD).congr'
  filter_upwards [hL0.eventually_ge_atTop s, hL0.eventually_gt_atTop 0,
    hM0.eventually_ge_atTop t] with n hs hLn ht
  congr 1
  rw [Nat.cast_sub hs, Nat.cast_sub ht]
  field_simp [show (L n : ℝ) ≠ 0 by exact_mod_cast hLn.ne']
  ring

private theorem bulk_normalizer_LLTS (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    let w n := paperOffspringWeights (m n) (K n)
    let Lb := normalDensity (1 - γ) 0 / Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .even))
    let Lw := normalDensity γ 0 / Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .odd))
    (∀ s t : ℕ, Tendsto (fun n => Real.sqrt (m n) *
      normalizer (w n .even) (m n - K n - s) (K n + 1 - t)) atTop (𝓝 Lb)) ∧
    (∀ s t : ℕ, Tendsto (fun n => Real.sqrt (m n) *
      normalizer (w n .odd) (K n + 1 - s) (m n - K n - t)) atTop (𝓝 Lw)) := by
  let N n := m n - K n
  let A n := K n + 1
  have hn n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have ha n : 0 < A n := Nat.succ_pos _
  obtain ⟨hN, hA⟩ := positive_count_limits m K hKm hm hr
  have hN0 : Tendsto (fun n => (N n : ℝ) / m n) atTop (𝓝 (1 - γ)) := by
    simpa only [Nat.sub_zero] using hN 0
  have hA0 : Tendsto (fun n => (A n : ℝ) / m n) atTop (𝓝 γ) := by
    simpa only [Nat.sub_zero] using hA 0
  have hp := N6.parameter_tendsto m K hKm hm hγ0 hγ1 hr
  have h₁ := parameter_limit_bounds hγ0 hγ1 .even
  have h₂ := parameter_limit_bounds hγ0 hγ1 .odd
  exact ⟨fixed_offsets_gaussian (fun n => parameter_pos (hn n) (ha n) .even)
    (fun n => parameter_lt_one (hn n) (ha n) .even) h₁.1 h₁.2 (hp .even) hm
    hN hA0 (sub_pos.mpr hγ1) (by linarith) hγ0
    (fun n => N6.parameter_mean (hn n) (ha n) .even),
    fixed_offsets_gaussian (fun n => parameter_pos (hn n) (ha n) .odd)
      (fun n => parameter_lt_one (hn n) (ha n) .odd) h₂.1 h₂.2 (hp .odd) hm
      hA hN0 hγ0 (by linarith) (sub_pos.mpr hγ1)
      (fun n => N6.parameter_mean (hn n) (ha n) .odd)⟩

private theorem bulk_black_local_bound (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k : ℕ, Real.sqrt (m n) *
      normalizer (paperOffspringWeights (m n) (K n) .even) (m n - K n - 1) k ≤ C := by
  let N n := m n - K n
  let A n := K n + 1
  let p n := parameter (N n) (A n) .even
  let q := limitingParameter γ .even
  let u := 1 - γ
  have hu : 0 < u := sub_pos.mpr hγ1
  let J n := N n - 1
  have hn n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hp0 n := parameter_pos (hn n) (Nat.succ_pos (K n)) .even
  have hp1 n := parameter_lt_one (hn n) (Nat.succ_pos (K n)) .even
  have hq := parameter_limit_bounds hγ0 hγ1 .even
  have hp := N6.parameter_tendsto m K hKm hm hγ0 hγ1 hr .even
  have hvar := (rowVariance_tendsto hp1 hq.2 hp).sqrt
  have hJ := (positive_count_limits m K hKm hm hr).1 1
  have hsame : Tendsto (fun n => (m n : ℝ) / m n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn'
    exact (div_self (by exact_mod_cast hn'.ne')).symm
  have hLLT := N6.rowLLT p p q hp0 hp1 hp0 hp1 hq.1 hq.2 hp hp m m _
    (fun n => N6.parameter_mean (hn n) (Nat.succ_pos (K n)) .even) hm hm hsame
  let c := Real.sqrt (LongCycleFactorization.variance q) / 2
  have hc : 0 < c := half_pos (Real.sqrt_pos.mpr (variance_pos hq.1 hq.2))
  refine ⟨(1 + 1 / Real.sqrt (2 * Real.pi * (u / 2))) / c, ?_⟩
  filter_upwards [hLLT (u / 2) 1 (half_pos hu) one_pos, hJ.eventually_const_le (half_lt_self hu),
    hm.eventually_gt_atTop 0, hvar.eventually_const_le (half_lt_self
      (Real.sqrt_pos.mpr (variance_pos hq.1 hq.2)))] with n he hj hmn hv
  intro k
  have hmR : 0 < (m n : ℝ) := by exact_mod_cast hmn
  have hJle : (J n : ℝ) ≤ m n := by exact_mod_cast
    ((Nat.sub_le (N n) 1).trans (Nat.sub_le (m n) (K n)))
  have ht := (abs_lt.mp (he (J n) ((le_div_iff₀ hmR).mp hj)
    (by linarith) (k : ℤ))).2
  simp only [Int.cast_natCast, Int.toNat_natCast, ite_eq_right (not_lt_of_ge (Int.natCast_nonneg k))] at ht
  have hp1n : p n < 1 := hp1 n
  rw [stepWeights_borel _ hp1n] at ht
  let x := ((k : ℝ) - (J n : ℝ) * ((A n : ℝ) / N n)) /
    Real.sqrt (LongCycleFactorization.variance (p n) * (m n : ℝ))
  have hs : 0 < Real.sqrt (2 * Real.pi * (u / 2)) := by positivity
  have hy : 0 ≤ (J n : ℝ) / m n := by positivity
  have hbound : normalDensity ((J n : ℝ) / m n) x ≤ 1 / Real.sqrt (2 * Real.pi * (u / 2)) :=
    (normalDensity_le hy x).trans (one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt (by gcongr)))
  change Real.sqrt (LongCycleFactorization.variance (p n) * (m n : ℝ)) *
    (normalizer (row (p n)) (J n) k : ℝ) - normalDensity ((J n : ℝ) / m n) x < 1 at ht
  have hpn := variance_pos (hp0 n) (hp1 n)
  rw [show LongCycleFactorization.variance (parameter (N n) (K n).succ .even) =
    LongCycleFactorization.variance (p n) from rfl] at hpn
  rw [Real.sqrt_mul hpn.le, mul_assoc] at ht
  apply (le_div_iff₀ hc).2
  have hf : 0 ≤ Real.sqrt (m n) * (normalizer (row (p n)) (J n) k : ℝ) := by positivity
  change Real.sqrt (m n) * (normalizer (row (p n)) (J n) k : ℝ) * c ≤ _
  calc
    _ ≤ Real.sqrt (LongCycleFactorization.variance (p n)) * (Real.sqrt (m n) *
        (normalizer (row (p n)) (J n) k : ℝ)) := by rw [mul_comm]; gcongr
    _ ≤ _ := by linarith

private theorem ordinary_shifted_ratio (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (a U V : ℕ) :
    Tendsto (fun n =>
      (countNormalizer (paperOffspringWeights (m n) (K n)) .even
        (m n - K n - 1 - V) (K n + 1 - a - U) : ℝ) /
        paperShiftedCountMass (m n) (K n)) atTop (𝓝 γ) := by
  let w n := paperOffspringWeights (m n) (K n)
  let qb := limitingParameter γ .even
  let qw := limitingParameter γ .odd
  let Lb := normalDensity (1 - γ) 0 / Real.sqrt (LongCycleFactorization.variance qb)
  let Lw := normalDensity γ 0 / Real.sqrt (LongCycleFactorization.variance qw)
  have hqb := parameter_limit_bounds hγ0 hγ1 .even
  have hqw := parameter_limit_bounds hγ0 hγ1 .odd
  have hLb : 0 < Lb := div_pos (normalDensity_pos (sub_pos.mpr hγ1) _)
    (Real.sqrt_pos.mpr (variance_pos hqb.1 hqb.2))
  have hLw : 0 < Lw := div_pos (normalDensity_pos hγ0 _)
    (Real.sqrt_pos.mpr (variance_pos hqw.1 hqw.2))
  obtain ⟨hB, hW⟩ := bulk_normalizer_LLTS m K hKm hm hγ0 hγ1 hr
  obtain ⟨r, hr0, he⟩ := eventual_row_envelope hqb.2 (N6.parameter_tendsto m K hKm hm hγ0 hγ1 hr .even)
  exact countNormalizer_div_shifted_tendsto w (limitingRows γ .even) m K γ hm hγ0 hγ1 hr
    (LongCycleFactorization.tendsto_rows_of_ratio m K hm hr hγ0 hγ1 .even)
    (row_prob _ hqb.2) (LongCycleFactorization.limitingRows_mean hγ0 hγ1).1
    ⟨Lb, Lw, hLb, hLw, hB, hW⟩ (bulk_black_local_bound m K hKm hm hγ0 hγ1 hr)
    ⟨Real.exp 1, r, Real.exp_pos _, hr0, he⟩ a U V

private theorem shifted_mass_limit (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    let σb := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .even))
    let σw := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .odd))
    Tendsto (fun n => paperShiftedCountMass (m n) (K n) * (m n : ℝ) ^ 2)
      atTop (𝓝 (normalDensity (1 - γ) 0 / σb * (normalDensity γ 0 / σw) / ((1 - γ) * γ))) := by
  let N n := m n - K n - 1
  let A n := K n + 1
  let w n := paperOffspringWeights (m n) (K n)
  have hN := (positive_count_limits m K hKm hm hr).1 1
  have hNt := count_to_top (sub_pos.mpr hγ1) hm hN
  obtain ⟨hB, hW⟩ := bulk_normalizer_LLTS m K hKm hm hγ0 hγ1 hr
  have hB' := hB 1 0
  have hW' := hW 0 2
  simp only [Nat.sub_zero] at hB' hW'
  have hnum := (hB'.mul hW').div hN ((sub_pos.mpr hγ1).ne')
  have hnum' : Tendsto (fun n => (countNormalizer (w n) .even (N n) (A n) : ℝ) *
      (m n : ℝ) ^ 2) atTop (𝓝
        ((normalDensity (1 - γ) 0 / Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .even))) *
          (normalDensity γ 0 / Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .odd))) /
          (1 - γ))) := by
    apply hnum.congr'
    filter_upwards [hNt.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with n hn hm'
    have hn' : 0 < N n := hn
    have h := natCast_mul_countNormalizer_eq_twoCoordinateNormalizer (w n) (A n) hn'
    rw [twoCoordinateNormalizer_eq_mul] at h
    have hreal := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    push_cast at hreal
    have he : m n - K n - 2 = N n - 1 := by dsimp [N]; omega
    simp only [Pi.div_apply, he]
    change Real.sqrt (m n) * (normalizer (w n .even) (N n) (A n) : ℝ) *
      (Real.sqrt (m n) * (normalizer (w n .odd) (A n) (N n - 1) : ℝ)) /
        ((N n : ℝ) / (m n : ℝ)) = _
    rw [show ∀ x y z a : ℝ, x * y * (x * z) / a = (x * x) * (y * z) / a by
      intros; ring]
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), ← hreal]
    field_simp [show (N n : ℝ) ≠ 0 by exact_mod_cast hn.ne',
      show (m n : ℝ) ≠ 0 by exact_mod_cast hm'.ne']
  have hrat := ordinary_shifted_ratio m K hKm hm hγ0 hγ1 hr 0 0 0
  have hh := hnum'.div hrat hγ0.ne'
  rw [div_div] at hh
  apply hh.congr'
  filter_upwards [hrat.eventually_const_lt hγ0] with n hn
  have hco : (countNormalizer (w n) .even (N n) (A n) : ℝ) ≠ 0 := by
    intro hz
    change 0 < (countNormalizer (w n) .even (N n) (A n) : ℝ) /
      paperShiftedCountMass (m n) (K n) at hn
    rw [hz, zero_div] at hn
    exact (lt_irrefl _ hn)
  have hs : paperShiftedCountMass (m n) (K n) ≠ 0 := by
    change (rootCountNormalizer
      (Function.update (w n) .even (degreeShift (w n .even))) (w n) .even
        (m n - K n) (K n + 1) : ℝ) ≠ 0
    exact_mod_cast (LongCycleFactorization.rootCountNormalizer_pos (hKm n)).ne'
  change (countNormalizer (w n) .even (N n) (A n) : ℝ) * (m n : ℝ) ^ 2 /
      ((countNormalizer (w n) .even (N n) (A n) : ℝ) / paperShiftedCountMass (m n) (K n)) = _
  field_simp

private theorem limitingRootMean_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∑' a : ℕ, (a + 1 : ℝ) * (limitingRows γ .even a : ℝ)) = 1 / (1 - γ) := by
  let w := limitingRows γ .even
  have hprob : (∑' k, (w k : ℝ≥0∞)) = 1 :=
    row_prob _ (parameter_limit_bounds hγ0 hγ1 .even).2
  have hw : Summable (fun k => (w k : ℝ)) := NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp (hprob ▸ ENNReal.one_ne_top))
  have hsum : ∑' k, (w k : ℝ) = 1 := by
    simpa only [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top), ENNReal.toReal_one,
      ENNReal.coe_toReal] using congrArg ENNReal.toReal hprob
  have hmean := (LongCycleFactorization.limitingRows_mean hγ0 hγ1).1
  have hkw : Summable (fun k : ℕ => (k : ℝ) * w k) := by
    by_contra hn
    have hz := tsum_eq_zero_of_not_summable hn
    exact (div_pos hγ0 (sub_pos.mpr hγ1)).ne' (hmean.symm.trans hz)
  change (∑' a : ℕ, (a + 1 : ℝ) * (w a : ℝ)) = _
  change (∑' k : ℕ, (k : ℝ) * w k) = γ / (1 - γ) at hmean
  simp only [add_mul, one_mul, hkw.tsum_add hw, hmean, hsum]
  field_simp [show (1 : ℝ) - γ ≠ 0 by linarith]
  ring

set_option linter.unusedVariables false in
/-- Lemma 4.16(i), with the explicit constant in the shifted count mass. -/
theorem lemma4_16_i (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    let σb := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .even))
    let σw := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .odd))
    let rootMean := ∑' a : ℕ, (a + 1 : ℝ) * (limitingRows γ .even a : ℝ)
    (fun n => paperShiftedCountMass n (K n)) ~[atTop]
      (fun n : ℕ => rootMean / (2 * Real.pi * σb * σw * γ * Real.sqrt (γ * (1 - γ))) /
        (n : ℝ) ^ 2) := by
  dsimp only
  let σb := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .even))
  let σw := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .odd))
  have hb : 0 < σb := Real.sqrt_pos.mpr
    (variance_pos (parameter_limit_bounds hγ0 hγ1 .even).1 (parameter_limit_bounds hγ0 hγ1 .even).2)
  have hw : 0 < σw := Real.sqrt_pos.mpr
    (variance_pos (parameter_limit_bounds hγ0 hγ1 .odd).1 (parameter_limit_bounds hγ0 hγ1 .odd).2)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [limitingRootMean_eq hγ0 hγ1]
  let c := (1 / (1 - γ)) / (2 * Real.pi * σb * σw * γ * Real.sqrt (γ * (1 - γ)))
  have hc : 0 < c := by dsimp [c]; positivity
  apply Asymptotics.isEquivalent_of_tendsto_one
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hl := shifted_mass_limit m L (prefix_lt K hK) hm hγ0 hγ1 (hratio.comp hm)
  have hv : normalDensity (1 - γ) 0 / σb * (normalDensity γ 0 / σw) / ((1 - γ) * γ) = c := by
    simp only [normalDensity, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    dsimp [c]
    rw [Real.sqrt_mul hγ0.le]
    have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp [h1γ.ne', hγ0.ne', hb.ne', hw.ne', hπ.ne',
      (Real.sqrt_pos.mpr h1γ).ne', (Real.sqrt_pos.mpr hγ0).ne']
    exact (Real.sq_sqrt (by positivity)).symm
  change Tendsto _ atTop (𝓝 (normalDensity (1 - γ) 0 / σb *
    (normalDensity γ 0 / σw) / ((1 - γ) * γ))) at hl
  rw [hv] at hl
  apply (tendsto_add_atTop_iff_nat 2).mp
  have ht := hl.div_const c
  rw [div_self hc.ne'] at ht
  apply ht.congr
  intro n
  exact (div_div_eq_mul_div _ _ _).symm

private theorem pmf_tendsto_of_atoms_of_tight {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [DiscreteTopology S] [OpensMeasurableSpace S] [PseudoMetrizableSpace S] [BorelSpace S]
    (p : ℕ → PMF S) (f : S → ℝ≥0∞)
    (hf : ∀ s, Tendsto (fun n => p n s) atTop (𝓝 (f s)))
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Finset S,
      ∀ᶠ n in atTop, 1 - ε ≤ (p n).toOuterMeasure A) :
    ∃ Q : ProbabilityMeasure S,
      Tendsto (β := ProbabilityMeasure S) (fun n => ⟨(p n).toMeasure, inferInstance⟩) atTop (𝓝 Q) := by
  classical
  have hA (A : Finset S) : Tendsto (fun n => ∑ s ∈ A, p n s) atTop (𝓝 (∑ s ∈ A, f s)) :=
    tendsto_finsetSum _ fun s _ => hf s
  have hle (A : Finset S) : ∑ s ∈ A, f s ≤ 1 := by
    refine le_of_tendsto' (hA A) ?_
    intro n
    exact (ENNReal.sum_le_tsum _).trans_eq (PMF.tsum_coe (p n))
  have hsum : ∑' s, f s = 1 := by
    apply le_antisymm
    · rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le hle
    · by_contra! h
      let ε : ℝ≥0∞ := (1 - ∑' s, f s) / 2
      have he : 0 < ε := ENNReal.div_pos (tsub_pos_of_lt h).ne' (by norm_num)
      obtain ⟨A, hAt⟩ := ht ε he
      have hA' : 1 - ε ≤ ∑ s ∈ A, f s :=
        ge_of_tendsto (hA A) (by simpa only [PMF.toOuterMeasure_apply_finset] using hAt)
      have hεlt : ε < 1 - ∑' s, f s := ENNReal.half_lt_self (tsub_pos_of_lt h).ne'
        (ne_of_lt ((tsub_le_self : 1 - ∑' s, f s ≤ 1).trans_lt ENNReal.one_lt_top))
      have hh : 1 ≤ (∑' s, f s) + ε := (tsub_le_iff_right.mp
        (hA'.trans (ENNReal.sum_le_tsum _)))
      exact (not_lt_of_ge hh) ((ENNReal.add_lt_add_left (ne_of_lt (h.trans ENNReal.one_lt_top)) hεlt).trans_le
        (add_tsub_cancel_of_le h.le).le)
  let q : PMF S := ⟨f, ENNReal.summable.hasSum_iff.mpr hsum⟩
  let Q : ProbabilityMeasure S := ⟨q.toMeasure, inferInstance⟩
  refine ⟨Q, tendsto_of_forall_isOpen_le_liminf' fun G _ => ?_⟩
  change q.toMeasure G ≤ atTop.liminf (fun n => (p n).toMeasure G)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure _ G,
    PMF.toOuterMeasure_apply, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro A
  let B := A.filter (· ∈ G)
  change (∑ a ∈ A, G.indicator f a) ≤ _
  rw [show (∑ a ∈ A, G.indicator f a) = ∑ a ∈ B, f a by simp [B, Finset.sum_filter, Set.indicator]]
  change ∑ s ∈ B, f s ≤ _
  rw [← (hA B).liminf_eq]
  apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [← PMF.toOuterMeasure_apply_finset, ← PMF.toMeasure_apply_eq_toOuterMeasure _ _]
  exact measure_mono fun s hs => (Finset.mem_filter.mp hs).2

private theorem first_step_root_summary (t : BGW.PlaneTree) :
    (paperTreeH t 1, paperTreeB t 1) =
      let s := rootConditioningSummary (rootGraftData t)
      (s.1.1, (s.1.2 : ℤ) - 1) := by
  cases t with
  | node ts =>
      have he : evenDepthAddresses (.node ts) = [] ::
          (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0) := by
        simp [evenDepthAddresses, BGW.PlaneTree.vertices_node]
      unfold paperTreeH paperTreeB blackIncrements
      rw [he]
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.length_cons, Nat.le_add_left, ite_eq_left,
        rootConditioningSummary, RootGraftData.whiteDegree, RootGraftData.graftCount,
        rootGraftData, rootGrafts, List.length_flatMap, List.length_map]
      have h := BGW.Laminations.LongCycleFactorization.AuxCoding.childDegrees_cast_eq_parityDegrees
        (.node ts)
      rw [he, List.map_cons, parityDegrees_node, List.map_cons] at h
      have hh := (List.cons.inj h).1
      rw [grandchildDegreeAt, BGW.PlaneTree.fringe?_nil]
      simp only [BGW.PlaneTree.children_node] at hh ⊢
      exact Prod.ext (by exact_mod_cast hh) rfl

set_option linter.unusedVariables false in
/-- Lemma 4.16(ii), obtained by projecting the root and graft counts of the summary law. -/
theorem lemma4_16_ii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ law : ProbabilityMeasure (ℕ × ℤ),
      Tendsto (fun n => paperFirstTreeStepLaw (paperShiftedTreeLaw n (K n))) atTop (𝓝 law) := by
  let m n := n + 2
  let L n := K (m n)
  let w n := paperOffspringWeights (m n) (L n)
  let S := (ℕ × ℕ) × (ℕ × ℕ)
  let p n : PMF S := rootConditioningSummaryLaw (w n) (m n - L n) (L n + 1)
    (LongCycleFactorization.rootCountNormalizer_pos (prefix_lt K hK n))
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hatom (s : S) : Tendsto (fun n => p n s) atTop
      (𝓝 (rootSummaryLimitMass (limitingRows γ) γ s)) :=
    rootConditioningSummaryLaw_tendsto_apply w (limitingRows γ) m L γ hm hγ0 hγ1
      (hratio.comp hm) (fun n => LongCycleFactorization.rootCountNormalizer_pos (prefix_lt K hK n))
      (LongCycleFactorization.tendsto_rows_of_ratio m L hm (hratio.comp hm) hγ0 hγ1)
      (ordinary_shifted_ratio m L (prefix_lt K hK) hm hγ0 hγ1 (hratio.comp hm)) s
  have ht (ε : ℝ≥0∞) (he : 0 < ε) : ∃ A : Finset S,
      ∀ᶠ n in atTop, 1 - ε ≤ (p n).toOuterMeasure A := by
    classical
    let r := (min 1 ε).toReal
    have hr : 0 < r := ENNReal.toReal_pos (lt_min zero_lt_one he).ne'
      (ne_of_lt ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top))
    have hrε : ENNReal.ofReal r ≤ ε := (ENNReal.ofReal_toReal_le).trans (min_le_right _ _)
    obtain ⟨C, hC⟩ := LongCycleFactorization.shiftedRootData_tight m L (prefix_lt K hK)
      hm (hratio.comp hm) hγ0 hγ1 hr
    let A : Finset S := (Finset.range (C + 1) ×ˢ Finset.range (C + 1)) ×ˢ
      (Finset.range (C + 1) ×ˢ Finset.range (C + 1))
    refine ⟨A, ?_⟩
    filter_upwards [hC] with n hn
    refine (tsub_le_tsub_left hrε 1).trans (hn.trans ?_)
    change _ ≤ ((shiftedRootDataLaw _ _ _ _).map rootConditioningSummary).toOuterMeasure _
    rw [PMF.toOuterMeasure_map_apply]
    apply OuterMeasure.mono
    intro d hd
    simp only [Set.mem_preimage, Finset.mem_coe, A, Finset.mem_product, Finset.mem_range,
      rootConditioningSummary, Nat.lt_succ_iff]
    exact ⟨⟨hd.2.1, hd.2.2.1⟩, hd.2.2.2⟩
  obtain ⟨Q, hQ⟩ := pmf_tendsto_of_atoms_of_tight p _ hatom ht
  let F : S → ℕ × ℤ := fun s => (s.1.1, (s.1.2 : ℤ) - 1)
  have hF : Continuous F := continuous_of_discreteTopology
  refine ⟨Q.map F, (tendsto_add_atTop_iff_nat 2).mp ?_⟩
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hF).congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  erw [ProbabilityMeasure.toMeasure_map]
  change Measure.map F (p n).toMeasure =
    ((paperShiftedTreeLaw (m n) (L n)).map (fun t => (paperTreeH t 1, paperTreeB t 1))).toMeasure
  erw [paperShiftedTreeLaw, dite_eq_left (prefix_lt K hK n)]
  rw [PMF.toMeasure_map _ _ hF.measurable, PMF.map_comp]
  unfold p rootConditioningSummaryLaw shiftedRootDataLaw
  simp only [PMF.map_comp]
  apply congrArg PMF.toMeasure
  apply congrArg (fun g : CountCell .even (m n - L n) (L n + 1) → ℕ × ℤ =>
    (LongCycleFactorization.shiftedRootCountLaw (m n) (L n) (prefix_lt K hK n)).map g)
  funext t
  exact (first_step_root_summary t.1.tree).symm

private theorem row_eq_tilt {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) :
    row p = BGW.Probability.WeightedBridge.tilt (row q)
      (Real.toNNReal (Real.exp ((q : ℝ) - p)))
      (Real.toNNReal (((p : ℝ) * Real.exp (-p)) / ((q : ℝ) * Real.exp (-q)))) := by
  funext k
  apply NNReal.coe_injective
  simp only [BGW.Probability.WeightedBridge.tilt, LongCycleFactorization.coe_row,
    NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal _ (show 0 ≤ ((p : ℝ) * Real.exp (-p)) / ((q : ℝ) * Real.exp (-q)) by positivity)]
  have he : Real.exp ((q : ℝ) - p) * Real.exp (-(q : ℝ)) = Real.exp (-(p : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hn : (q : ℝ) * Real.exp (-q) ≠ 0 := by positivity
  calc
    _ = (Real.exp ((q : ℝ) - p) * Real.exp (-(q : ℝ))) *
        ((((p : ℝ) * Real.exp (-p)) / ((q : ℝ) * Real.exp (-q))) ^ k *
          ((q : ℝ) * Real.exp (-q)) ^ k) *
        (((k : ℝ) + 1) ^ k / ((k + 1).factorial : ℝ)) := by
      rw [he, ← mul_pow, div_mul_cancel₀ _ hn]
    _ = _ := by ring

private theorem countPMF_borel_rows_congr {N A N' A' B C : ℕ}
    (hn : 0 < N) (ha : 0 < A) (hn' : 0 < N') (ha' : 0 < A')
    (h : 0 < countNormalizer (LongCycleFactorization.rows N A) .even B C)
    (h' : 0 < countNormalizer (LongCycleFactorization.rows N' A') .even B C) :
    countPMF (LongCycleFactorization.rows N A) .even B C h =
      countPMF (LongCycleFactorization.rows N' A') .even B C h' := by
  let p := parameter N A
  let q := parameter N' A'
  let a c := Real.toNNReal (Real.exp ((q c : ℝ) - p c))
  let b c := Real.toNNReal (((p c : ℝ) * Real.exp (-(p c : ℝ))) /
    ((q c : ℝ) * Real.exp (-(q c : ℝ))))
  have he : LongCycleFactorization.rows N A =
      twoTypeTilt (LongCycleFactorization.rows N' A') a b := by
    funext c
    exact row_eq_tilt (parameter_pos hn ha c) (parameter_pos hn' ha' c)
  have ht : 0 < countNormalizer (twoTypeTilt (LongCycleFactorization.rows N' A') a b) .even B C := he ▸ h
  have transport {v u : VertexType → ℕ → ℝ≥0} (e : v = u)
      (hv : 0 < countNormalizer v .even B C) (hu : 0 < countNormalizer u .even B C) :
      countPMF v .even B C hv = countPMF u .even B C hu := by
    subst u
    rfl
  exact (transport he h ht).trans (countPMF_tilt_even _ _ _ _ _ h' ht)

private theorem ordinaryResidualPathLaw_eq_map (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hc : 0 < countNormalizer w .even N A) (B : ℝ) (hB : 0 < B) :
    let _ : MeasurableSpace (CountCell .even N A) := ⊤
    (ordinaryResidualPathLaw w N A hc B : Measure (D 1 ℝ)) =
      (countPMF w .even N A hc).toMeasure.map (fun t => blackResidualPath t.1.tree B) := by
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  have hN := count_pos_of_countNormalizer_pos w hc
  rw [ordinaryTreeLaw_vervaat w N A hc B hB, ProbabilityMeasure.toMeasure_map,
    ordinaryResidualLaw_eq_map, Measure.map_map measurable_vervaatD Measurable.of_discrete]
  have hfst : Measurable (pairFst : D 1 (ℝ × ℝ) → D 1 ℝ) :=
    (D.continuous_postcomp (⟨Prod.fst, continuous_fst⟩ : C(ℝ × ℝ, ℝ))).measurable
  have hj := congrArg (Measure.map pairFst) (jointBridgeLaw_vervaat w N A hc B)
  rw [Measure.map_map hfst Measurable.of_discrete,
    Measure.map_map hfst Measurable.of_discrete] at hj
  dsimp only
  erw [show (fun t : CountCell .even N A => blackResidualPath t.1.tree B) =
    pairFst ∘ (fun t => pairedPath (blackResidualPath t.1.tree B)
      (whiteChildPrefixClock t.1.tree A)) from rfl, hj]
  congr 1
  funext p
  let x (i : ℕ) :=
    (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)
  change vervaatD (ordinaryResidualPath N B x) =
    stepPath ((ordinaryResidualIncrements N x).rotate
      (vervaatIndex (ordinaryResidualIncrements N x))) B
  apply vervaatD_ordinaryResidualPath_eq_stepPath N B x ?_ hB
  refine ⟨N, hN, le_rfl, ?_⟩
  rw [show (ordinaryResidualIncrements N x).take N = ordinaryResidualIncrements N x by
    simp [ordinaryResidualIncrements]]
  change ((List.range N).map (fun i => (extendIncrements (fun k => (p.1 k).2) i : ℤ) - 1)).sum < 0
  have hf (f : ℕ → ℤ) (n : ℕ) :
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append,
        Finset.sum_range_succ, ih]; simp
  rw [hf, ← Fin.sum_univ_eq_sum_range, Finset.sum_sub_distrib]
  have hs : (∑ i : Fin N, (extendIncrements (fun k => (p.1 k).2) i : ℤ)) = ((N - 1 : ℕ) : ℤ) := by
    simp only [extendIncrements, dite_eq_left (Fin.isLt _), ← Nat.cast_sum]
    exact_mod_cast p.2.2
  rw [hs]
  simp
  omega

private theorem proposition4_15_pos (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperTreePathClockLaw (paperTreeLaw n (K n)) (K n)
      ((1 / Real.sqrt (1 - γ)) * paperWhiteScale n (K n))) atTop
      (𝓝 (brownianExcursionLaw.prod (diracProba (0 : ℝ)))) := by
  let m n := n + 2
  let m' n := n + 3
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hm' : Tendsto m' atTop atTop := tendsto_add_atTop_nat 3
  have hLm := prefix_lt K hK
  have hLm' (n : ℕ) : L n < m' n := by
    have := hLm n
    dsimp [L, m, m']
    omega
  have hmm' : Tendsto (fun n => (m n : ℝ) / m' n) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp hm') :
      Tendsto (fun n => (1 : ℝ) / m' n) atTop (𝓝 0))
    rw [sub_zero] at hh
    apply hh.congr
    intro n
    have hpos : (0 : ℝ) < m' n := by dsimp [m']; positivity
    calc
      _ = ((m' n : ℝ) - 1) / m' n := by rw [sub_div, div_self hpos.ne']
      _ = _ := by
        congr 1
        dsimp [m, m']
        push_cast
        ring
  have hr' : Tendsto (fun n => (L n : ℝ) / m' n) atTop (𝓝 γ) := by
    apply (by simpa only [mul_one, Function.comp_apply] using (hratio.comp hm).mul hmm' :
      Tendsto (fun n => (L n : ℝ) / m n * ((m n : ℝ) / m' n)) atTop (𝓝 γ)).congr
    intro n
    exact div_mul_div_cancel₀ (show (m n : ℝ) ≠ 0 by dsimp [m]; positivity)
  obtain ⟨n₀, hc, hlim⟩ := LongCycleFactorization.tendsto_ordinaryResidualPathLaw_boundedCell
    m' L hm' hr' hγ0 hγ1 0
  let i (n : ℕ) : Set.Ici n₀ := ⟨n + n₀, Nat.le_add_left _ _⟩
  have hi : Tendsto i atTop atTop := tendsto_Ici_atTop.mpr (tendsto_add_atTop_nat _)
  let N n := m (i n) - L (i n)
  let A n := L (i n) + 1
  let w n := LongCycleFactorization.rows (m' (i n) - L (i n)) (A n)
  let w₀ n := paperOffspringWeights (m (i n)) (L (i n))
  let D n := Dcirc (m' (i n)) (L (i n))
  let D₀ n := Dcirc (m (i n)) (L (i n))
  let c := LongCycleFactorization.BrownianScaleFactor γ
  have hcpos : 0 < c := by unfold c LongCycleFactorization.BrownianScaleFactor; positivity
  have hN (n : ℕ) : m' (i n) - L (i n) - 1 - 0 = N n := by
    have := hLm (i n)
    dsimp [i, m, m', N] at *
    omega
  have hcell n : 0 < countNormalizer (w n) .even (N n) (A n) := by
    simpa only [w, A, Nat.sub_zero, hN n] using
      (hc (i n) 0 0 0 le_rfl le_rfl le_rfl)
  let Ω n := CountCell .even (N n) (A n)
  let (n : ℕ) : MeasurableSpace (Ω n) := ⊤
  let p n := countPMF (w n) .even (N n) (A n) (hcell n)
  let μ (n : ℕ) : ProbabilityMeasure (Ω n) := ⟨(p n).toMeasure, inferInstance⟩
  have hpd (n : ℕ) : 0 < D n := by
    have hL : 0 < L (i n) := (hK _ (by dsimp [m]; omega)).1
    have hp := parameter_pos (Nat.sub_pos_of_lt (hLm' (i n))) (Nat.succ_pos (L (i n))) .odd
    have hp' := parameter_lt_one (Nat.sub_pos_of_lt (hLm' (i n))) (Nat.succ_pos (L (i n))) .odd
    exact Real.sqrt_pos.mpr (mul_pos (variance_pos hp hp') (by exact_mod_cast hL))
  have hp0d (n : ℕ) : 0 < D₀ n := by
    have hL : 0 < L (i n) := (hK _ (by dsimp [m]; omega)).1
    have hp := parameter_pos (Nat.sub_pos_of_lt (hLm (i n))) (Nat.succ_pos (L (i n))) .odd
    have hp' := parameter_lt_one (Nat.sub_pos_of_lt (hLm (i n))) (Nat.succ_pos (L (i n))) .odd
    exact Real.sqrt_pos.mpr (mul_pos (variance_pos hp hp') (by exact_mod_cast hL))
  have hpath : Tendsto (fun n => (μ n).map (fun t => blackResidualPath t.1.tree (D n))) atTop
      (𝓝 (ordinaryExcursionLimitLaw (LongCycleFactorization.alpha γ))) := by
    apply ((hlim 0 0 0 le_rfl le_rfl le_rfl).1.comp hi).congr
    intro n
    have he : ordinaryResidualPathLaw (w n) (N n) (A n) (hcell n) (D n) =
        ordinaryResidualPathLaw (w n) (m' (i n) - L (i n) - 1 - 0)
          (L (i n) + 1 - 0 - 0) (hc (i n) 0 0 0 le_rfl le_rfl le_rfl) (D n) := by
      congr
      · exact (hN n).symm
    change ordinaryResidualPathLaw (w n) _ _ _ (D n) = _
    rw [← he]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ordinaryResidualPathLaw_eq_map _ _ _ _ _ (hpd n), ProbabilityMeasure.toMeasure_map]
    rfl
  have hsc : Tendsto (fun n => D n / D₀ n) atTop (𝓝 1) := by
    have hp := N6.parameter_tendsto m L hLm hm hγ0 hγ1 (hratio.comp hm) .odd
    have hp' := N6.parameter_tendsto m' L hLm' hm' hγ0 hγ1 hr' .odd
    have hq := parameter_limit_bounds hγ0 hγ1 .odd
    have ht := ((rowVariance_tendsto (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hLm' n))
      (Nat.succ_pos _) .odd) hq.2 hp').div
      (rowVariance_tendsto (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hLm n))
        (Nat.succ_pos _) .odd) hq.2 hp) (variance_pos hq.1 hq.2).ne').sqrt
    rw [div_self (variance_pos hq.1 hq.2).ne', Real.sqrt_one] at ht
    have hi' : Tendsto (fun n => (i n : ℕ)) atTop atTop := tendsto_Ici_atTop.mp hi
    apply (ht.comp hi').congr
    intro n
    have hv (r : ℕ) (hr : L (i n) < r) :
        0 < LongCycleFactorization.variance (parameter (r - L (i n)) (L (i n) + 1) .odd) :=
      variance_pos (parameter_pos (Nat.sub_pos_of_lt hr) (Nat.succ_pos _) .odd)
        (parameter_lt_one (Nat.sub_pos_of_lt hr) (Nat.succ_pos _) .odd)
    have hL : (0 : ℝ) < L (i n) := by exact_mod_cast (hK (m (i n)) (by dsimp [m]; omega)).1
    change Real.sqrt (LongCycleFactorization.variance (parameter
      (m' (i n) - L (i n)) (L (i n) + 1) .odd) /
      LongCycleFactorization.variance (parameter (m (i n) - L (i n)) (L (i n) + 1) .odd)) = D n / D₀ n
    rw [Real.sqrt_div (hv (m' (i n)) (hLm' (i n))).le]
    unfold D D₀ Dcirc
    rw [Real.sqrt_mul (hv (m' (i n)) (hLm' (i n))).le,
      Real.sqrt_mul (hv (m (i n)) (hLm (i n))).le,
      mul_div_mul_right _ _ (Real.sqrt_pos.mpr hL).ne']
  have hmapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpath
    (BGW.Skorokhod.D.continuous_postcomp (⟨fun x => c⁻¹ * x, continuous_const.mul continuous_id⟩ : C(ℝ, ℝ)))
  have hemap : (ordinaryExcursionLimitLaw (LongCycleFactorization.alpha γ)).map (mulPath c⁻¹) =
      brownianExcursionLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (mulPath c⁻¹) (Measure.map (mulPath c) (brownianExcursionLaw : Measure (BGW.Skorokhod.D 1 ℝ))) = _
    rw [Measure.map_map (measurable_mulPath _) (measurable_mulPath _)]
    have hid : mulPath c⁻¹ ∘ mulPath c = (id : BGW.Skorokhod.D 1 ℝ → _) := by
      funext f
      ext t
      change c⁻¹ * (c * f t) = f t
      rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    rw [hid, Measure.map_id]
  have hscale1 : Tendsto (fun n => ((μ n).map
      (fun t => blackResidualPath t.1.tree (D n))).map (mulPath c⁻¹)) atTop
      (𝓝 brownianExcursionLaw) := by
    rw [← hemap]
    exact hmapped
  let X (n : ℕ) (t : Ω n) := blackResidualPath t.1.tree (c * D₀ n)
  let Y (n : ℕ) (t : Ω n) := whiteChildPrefixClockError t.1.tree (L (i n))
  have hX : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 brownianExcursionLaw) := by
    apply (tendsto_map_mulPath hscale1 hsc).congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_mulPath _) (measurable_mulPath _),
      Measure.map_map ((measurable_mulPath _).comp (measurable_mulPath _)) Measurable.of_discrete]
    congr 1
    funext t
    ext u
    change (D n / D₀ n) * (c⁻¹ * (_ / D n)) = _ / (c * D₀ n)
    field_simp [hcpos.ne', (hpd n).ne', (hp0d n).ne']
  have htail : ∀ ε > 0, Tendsto (fun n =>
      (μ n : Measure (Ω n)).real {t | ε < dist (Y n t) (0 : ℝ)}) atTop (𝓝 0) := by
    intro ε hε
    have hp := ((hlim 0 0 0 le_rfl le_rfl le_rfl).2 (ε / 2) (half_pos hε)).comp hi
    have ht : Tendsto (fun n => ((p n).toOuterMeasure
      {t | ε / 2 ≤ whiteChildPrefixClockError t.1.tree (A n)}).toReal) atTop (𝓝 0) := by
      apply hp.congr
      intro n
      have he {M M' B : ℕ} (e : M = M') (v : VertexType → ℕ → ℝ≥0)
          (hv : 0 < countNormalizer v .even M B) (hv' : 0 < countNormalizer v .even M' B) :
          ((countPMF v .even M B hv).toOuterMeasure
            {t | ε / 2 ≤ whiteChildPrefixClockError t.1.tree B}).toReal =
          ((countPMF v .even M' B hv').toOuterMeasure
            {t | ε / 2 ≤ whiteChildPrefixClockError t.1.tree B}).toReal := by subst M'; rfl
      simpa only [Function.comp_apply, Nat.sub_zero] using
        (he (by simpa only [Nat.sub_zero] using hN n) (w n)
          (by simpa only [Nat.sub_zero] using hc (i n) 0 0 0 le_rfl le_rfl le_rfl) (hcell n))
    have hi' : Tendsto (fun n => (i n : ℕ)) atTop atTop := tendsto_Ici_atTop.mp hi
    have hL := ((prefix_tendsto K hsqrt).comp hm).comp hi'
    have hsmall : Tendsto (fun n => (1 : ℝ) / L (i n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
    filter_upwards [hL.eventually_gt_atTop 0, hsmall.eventually_le_const (half_pos hε)] with n hn he
    change ((p n).toMeasure {t | ε < dist (Y n t) 0}).toReal ≤ _
    rw [PMF.toMeasure_apply_eq_toOuterMeasure]
    apply ENNReal.toReal_mono (ne_of_lt ((p n).toOuterMeasure_mono (Set.subset_univ _) |>.trans_lt (by
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]; exact ENNReal.one_lt_top)))
    apply OuterMeasure.mono
    intro t ht
    have hpos (J : ℕ) : 0 ≤ whiteChildPrefixClockError t.1.tree J := by
      unfold whiteChildPrefixClockError
      exact Real.iSup_nonneg fun _ => abs_nonneg _
    change ε < dist (whiteChildPrefixClockError t.1.tree (L (i n))) (0 : ℝ) at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos _)] at ht
    have hd := (abs_le.mp (by simpa only [Real.dist_eq] using clockError_dist t hn)).2
    change ε / 2 ≤ whiteChildPrefixClockError t.1.tree (A n)
    linarith
  have hj := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error μ
    (fun _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete) hX htail
  have hprod : brownianExcursionLaw.map (fun x => (x, (0 : ℝ))) =
      brownianExcursionLaw.prod (diracProba (0 : ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    exact (Measure.prod_dirac _).symm
  rw [hprod] at hj
  apply (tendsto_add_atTop_iff_nat (n₀ + 2)).mp
  apply hj.congr
  intro n
  have hwt : p n = countPMF (w₀ n) .even (N n) (A n) (borelCountNormalizer_pos (hLm (i n))) :=
    countPMF_borel_rows_congr (Nat.sub_pos_of_lt (hLm' (i n))) (Nat.succ_pos _)
      (Nat.sub_pos_of_lt (hLm (i n))) (Nat.succ_pos _) _ _
  have htree : paperTreeLaw (m (i n)) (L (i n)) = (p n).map (fun t => t.1.tree) := by
    erw [paperTreeLaw, dite_eq_left (hLm (i n))]
    rw [hwt]
  have hscale := LongCycleFactorization.BrownianScaleFactor_eq hγ0 hγ1
  have hind : m (i n) = n + (n₀ + 2) := Nat.add_assoc _ _ _
  rw [← hind]
  apply ProbabilityMeasure.toMeasure_injective
  erw [ProbabilityMeasure.toMeasure_map]
  change Measure.map _ (p n).toMeasure = ((paperTreeLaw (m (i n)) (L (i n))).map
    (fun t => (blackResidualPath t ((1 / Real.sqrt (1 - γ)) * D₀ n),
      whiteChildPrefixClockError t (L (i n))))).toMeasure
  rw [htree, PMF.map_comp, ← hscale]
  exact PMF.toMeasure_map _ _ Measurable.of_discrete

/-- Corrected Proposition 4.15. -/
theorem proposition4_15 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperTreePathClockLaw (paperTreeLaw n (K n)) (K n)
      ((1 / Real.sqrt (1 - γ)) * paperWhiteScale n (K n))) atTop
      (𝓝 (brownianExcursionLaw.prod (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  rcases hγ0.eq_or_lt with he | hp
  · subst γ
    simpa only [sub_zero, Real.sqrt_one, div_one, one_mul] using
      N10.proposition4_15_zero K hK hsqrt hratio
  · exact proposition4_15_pos K hK hp hγ1 hsqrt hratio

open BGW.Probability.TotalVariation

private theorem probability_tendsto_of_tv {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {P Q : ℕ → ProbabilityMeasure S}
    {L : ProbabilityMeasure S} (h : Tendsto P atTop (𝓝 L))
    (htv : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 L) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)
  have hP : Tendsto (fun n => e (P n)) atTop (𝓝 (e L)) :=
    e.continuous.continuousAt.tendsto.comp h
  have hd : Tendsto (fun n => dist (e (P n)) (e (Q n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) htv
    let p : Measure S := P n
    let q : Measure S := Q n
    change levyProkhorovDist p q ≤ tvDist p q
    apply levyProkhorovDist_le_of_forall_le p q tvDist_nonneg
    intro ε s hε hs
    let V := p.toSignedMeasure - q.toSignedMeasure
    have hv : ENNReal.ofReal |p.real s - q.real s| ≤ etvDist p q := by
      rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
      change _ ≤ V.variation Set.univ
      rw [← Measure.toSignedMeasure_sub_apply hs, ← Real.enorm_eq_ofReal_abs]
      exact (V.enorm_measure_le_variation s).trans (measure_mono (Set.subset_univ s))
    have ha := ENNReal.toReal_mono (etvDist_ne_top p q) hv
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at ha
    have hb : p.real s ≤ q.real s + ε := by
      linarith [(le_abs_self (p.real s - q.real s)).trans ha]
    have hε' : 0 < ε := tvDist_nonneg.trans_lt hε
    have hm := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_add measureReal_nonneg hε'.le, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top p s), ENNReal.ofReal_toReal (measure_ne_top q s)] at hm
    exact hm.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε' s)) le_rfl)
  have he : Tendsto (fun n => e (Q n)) atTop (𝓝 (e L)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle (e (Q n)) (e (P n)) (e L)).trans_eq (by rw [dist_comm
        (e (Q n)) (e (P n))]))
      (by simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hP))
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp he

/-- The shifted-path conclusion of Proposition 4.8 in zero density. -/
theorem N10.proposition4_8_zero (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => paperTreePathLaw (paperShiftedTreeLaw n (K n))
      (paperWhiteScale n (K n))) atTop (𝓝 brownianExcursionLaw) := by
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  let Ω n := CountCell .even (m n - L n) (L n + 1)
  let (n : ℕ) : MeasurableSpace (Ω n) := ⊤
  let p n : PMF (Ω n) := countPMF (paperOffspringWeights (m n) (L n)) .even
    (m n - L n) (L n + 1) (borelCountNormalizer_pos (hLm n))
  let q n : PMF (Ω n) := LongCycleFactorization.shiftedRootCountLaw (m n) (L n) (hLm n)
  let X (n : ℕ) (t : Ω n) := blackResidualPath t.1.tree (paperWhiteScale (m n) (L n))
  let P (n : ℕ) : ProbabilityMeasure (D 1 ℝ) := ⟨(p n).toMeasure.map (X n), inferInstance⟩
  let Q (n : ℕ) : ProbabilityMeasure (D 1 ℝ) := ⟨(q n).toMeasure.map (X n), inferInstance⟩
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((N10.proposition4_15_zero K hK hsqrt hratio).comp hm)
    (f := Prod.fst) continuous_fst
  have hproj : (brownianExcursionLaw.prod (diracProba (0 : ℝ))).map Prod.fst =
      brownianExcursionLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod,
      measure_univ, one_smul]
  change Tendsto _ atTop (𝓝 ((brownianExcursionLaw.prod (diracProba (0 : ℝ))).map Prod.fst)) at hp
  rw [hproj] at hp
  have hP : Tendsto P atTop (𝓝 brownianExcursionLaw) := by
    apply hp.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have he : paperTreeLaw (m n) (L n) = (p n).map (fun t => t.1.tree) := by
      erw [paperTreeLaw, dite_eq_left (hLm n)]
    change Measure.map Prod.fst (((paperTreeLaw (m n) (L n)).map
      (fun t => (blackResidualPath t (paperWhiteScale (m n) (L n)),
        whiteChildPrefixClockError t (L n)))).toMeasure) = _
    rw [he, PMF.map_comp, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.map_map measurable_fst Measurable.of_discrete]
    rfl
  have htv := LongCycleFactorization.borelZeroDensity_root_tv m L hLm hm
    (hsqrt.comp hm) (hratio.comp hm)
  have hPQ : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0) :=
    squeeze_zero (fun _ => tvDist_nonneg) (fun n =>
      tvDist_map_le (p n).toMeasure (q n).toMeasure (X n) Measurable.of_discrete) htv
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply (probability_tendsto_of_tv hP hPQ).congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (X n) (q n).toMeasure = ((paperShiftedTreeLaw (m n) (L n)).map
    (fun t => blackResidualPath t (paperWhiteScale (m n) (L n)))).toMeasure
  erw [paperShiftedTreeLaw, dite_eq_left (hLm n)]
  rw [PMF.map_comp]
  exact PMF.toMeasure_map (X n) (q n) Measurable.of_discrete

private theorem uniform_row_envelope {p : ℕ → ℝ≥0} {q : ℝ≥0}
    (hp : ∀ n, p n < 1) (hq : q < 1) (h : Tendsto p atTop (𝓝 q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ n k : ℕ, (row (p n) k : ℝ) ≤ Real.exp 1 * Real.exp (-r * k) := by
  let g (x : ℝ≥0) : ℝ := x * Real.exp (1 - x)
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 (x : ℝ≥0) : 0 ≤ g x := by unfold g; positivity
  have hg1 {x : ℝ≥0} (hx : x < 1) : g x < 1 := by
    have hx' : (x : ℝ) < 1 := by exact_mod_cast hx
    have := Real.add_one_lt_exp (x := (x : ℝ) - 1) (sub_ne_zero.mpr hx'.ne)
    change (x : ℝ) * Real.exp (1 - x) < 1
    rw [show 1 - (x : ℝ) = -((x : ℝ) - 1) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    linarith
  let d := (g q + 1) / 2
  have hd0 : 0 < d := by dsimp [d]; linarith [hg0 q]
  have hd1 : d < 1 := by dsimp [d]; linarith [hg1 hq]
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    (((hg.tendsto q).comp h).eventually_le_const (show g q < d by dsimp [d]; linarith [hg1 hq]))
  let R := Finset.range (j + 1)
  have hR : R.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let d' := max d (R.sup' hR (g ∘ p))
  have hd'0 : 0 < d' := hd0.trans_le (le_max_left _ _)
  have hd'1 : d' < 1 := max_lt hd1 ((Finset.sup'_lt_iff _).mpr fun n _ => hg1 (hp n))
  have hgd (n : ℕ) : g (p n) ≤ d' := by
    by_cases hn : j ≤ n
    · exact (hj n hn).trans (le_max_left _ _)
    · exact (Finset.le_sup' (s := R) (g ∘ p)
        (Finset.mem_range.mpr (by omega : n < j + 1))).trans (le_max_right _ _)
  refine ⟨-Real.log d', neg_pos.mpr (Real.log_neg hd'0 hd'1), fun n k => (row_geom _ _).trans ?_⟩
  rw [neg_neg, mul_comm (Real.log d'), Real.exp_nat_mul, Real.exp_log hd'0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg0 _) (hgd n) _) (by positivity)

private theorem tsum_normalizer_weighted (v : ℕ → ℝ≥0) (a : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' b, g b * (normalizer v a b : ℝ≥0∞) =
      ∑' p : Fin a → ℕ, g (∑ i, p i) * ∏ i, (v (p i) : ℝ≥0∞) := by
  let e : (Σ b, BGW.Probability.WeightedBridge.Bridge a b) ≃ (Fin a → ℕ) :=
    ⟨fun x => x.2.1, fun p => ⟨∑ i, p i, p, rfl⟩, by
      rintro ⟨b, p, rfl⟩
      rfl, fun _ => rfl⟩
  rw [← e.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun b => ?_
  rw [tsum_fintype, normalizer, ENNReal.ofNNReal_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [e, Equiv.coe_fn_mk, BGW.Probability.WeightedBridge.weight, ENNReal.ofNNReal_finsetProd, p.2]

private theorem tsum_packet_product (v : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' p : Fin n → ℕ, ∏ i, v (p i) = (∑' k, v k) ^ n := by
  induction n with
  | zero =>
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun p hp => absurd (Subsingleton.elim p _) hp]
      simp
  | succ n ih =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq (fun p => ∏ i, v (p i)),
        ENNReal.tsum_prod', pow_succ', ← ih, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun q => by simp [Fin.prod_univ_succ]

private theorem tsum_packet_mean (v : ℕ → ℝ≥0∞) (hv : ∑' k, v k = 1) (n : ℕ) :
    ∑' p : Fin n → ℕ, (∑ i, (p i : ℝ≥0∞)) * ∏ i, v (p i) =
      n * ∑' k : ℕ, (k : ℝ≥0∞) * v k := by
  induction n with
  | zero =>
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun p hp => absurd (Subsingleton.elim p _) hp]
      simp
  | succ n ih =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq
        (fun p => (∑ i, (p i : ℝ≥0∞)) * ∏ i, v (p i)), ENNReal.tsum_prod']
      have hstep (k : ℕ) (q : Fin n → ℕ) :
          (∑ i, ((Fin.consEquiv fun _ : Fin (n + 1) => ℕ) (k, q) i : ℝ≥0∞)) *
            ∏ i, v ((Fin.consEquiv fun _ : Fin (n + 1) => ℕ) (k, q) i) =
          ((k : ℝ≥0∞) * v k) * ∏ i, v (q i) + v k * ((∑ i, (q i : ℝ≥0∞)) * ∏ i, v (q i)) := by
        simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        ring
      simp only [hstep, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_packet_product v n, hv, ih, one_pow, one_mul, mul_one]
      push_cast
      ring

private theorem tsum_normalizer_exp (v : ℕ → ℝ≥0) (a : ℕ) (s : ℝ) :
    ∑' b : ℕ, ENNReal.ofReal (Real.exp (s * b)) * (normalizer v a b : ℝ≥0∞) =
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (s * k)) * (v k : ℝ≥0∞)) ^ a := by
  rw [tsum_normalizer_weighted, ← tsum_packet_product]
  refine tsum_congr fun p => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => Real.exp_nonneg _

private theorem row_exp_bound (v : ℕ → ℝ≥0) {M r s : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hs : 0 ≤ s) (hsr : s ≤ r / 2) (hprob : (∑' k, (v k : ℝ≥0∞)) = 1)
    (henv : ∀ k : ℕ, (v k : ℝ) ≤ M * Real.exp (-r * k)) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (s * k)) * (v k : ℝ≥0∞)) ≤
      ENNReal.ofReal (1 + s * (M * ∑' k : ℕ, (k : ℝ) * Real.exp (-(r / 2) * k))) := by
  have hv : Summable (fun k => (v k : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by rw [hprob]; simp)
  have hV : (∑' k, (v k : ℝ)) = 1 := by
    simpa only [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top),
      ENNReal.toReal_one, ENNReal.coe_toReal] using congrArg ENNReal.toReal hprob
  have hm := Real.summable_pow_mul_exp_neg_nat_mul 1 (half_pos hr)
  simp only [pow_one] at hm
  let g (k : ℕ) := (v k : ℝ) + (s * M) * (k * Real.exp (-(r / 2) * k))
  have hg : Summable g := hv.add (hm.mul_left _)
  have hg0 (k : ℕ) : 0 ≤ g k := by unfold g; positivity
  have hsum : ∑' k, g k = 1 + s * (M * ∑' k : ℕ, (k : ℝ) * Real.exp (-(r / 2) * k)) := by
    unfold g
    rw [hv.tsum_add (hm.mul_left _), tsum_mul_left, hV, mul_assoc]
  rw [← hsum, ENNReal.ofReal_tsum_of_nonneg hg0 hg]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (s * k) ≤ 1 + (s * k) * Real.exp (s * k) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(s * k))) (Real.exp_pos (s * k)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have hb : Real.exp (s * k) * (v k : ℝ) ≤ M * Real.exp (-(r / 2) * k) := by
    calc
      _ ≤ Real.exp (s * k) * (M * Real.exp (-r * k)) :=
        mul_le_mul_of_nonneg_left (henv k) (Real.exp_pos _).le
      _ = M * Real.exp ((s - r) * k) := by rw [sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ (1 + (s * k) * Real.exp (s * k)) * (v k : ℝ) :=
      mul_le_mul_of_nonneg_right he (v k).coe_nonneg
    _ = (v k : ℝ) + (s * k) * (Real.exp (s * k) * (v k : ℝ)) := by ring
    _ ≤ (v k : ℝ) + (s * k) * (M * Real.exp (-(r / 2) * k)) := by gcongr
    _ = g k := by unfold g; ring

private theorem packet_exp_moment (w : ℕ → VertexType → ℕ → ℝ≥0) {M r : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hprob : ∀ n c, (∑' k, (w n c k : ℝ≥0∞)) = 1)
    (henv : ∀ n c k, (w n c k : ℝ) ≤ M * Real.exp (-r * k)) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ n,
      (∑' z : ℕ × ℕ, ENNReal.ofReal (Real.exp (t * |(z.2 : ℝ) - 1|)) *
        ((w n .odd z.1 : ℝ≥0∞) * (normalizer (w n .even) z.1 z.2 : ℝ≥0∞))) ≤
          ENNReal.ofReal C := by
  let J := M * ∑' k : ℕ, (k : ℝ) * Real.exp (-(r / 2) * k)
  have hJ : 0 ≤ J := by unfold J; positivity
  let t := min (r / 2) ((r / 2) / (J + 1))
  have ht : 0 < t := lt_min (half_pos hr) (by positivity)
  have htJ : t * J ≤ r / 2 := by
    have h := (le_div_iff₀ (show 0 < J + 1 by positivity)).mp
      (min_le_right (r / 2) ((r / 2) / (J + 1)))
    dsimp [t]
    linarith
  let C := Real.exp t * (1 + (r / 2) * J)
  refine ⟨t, C, ht, by unfold C; positivity, fun n => ?_⟩
  have hB := row_exp_bound (w n .even) hM hr ht.le (min_le_left _ _)
    (hprob n .even) (henv n .even)
  have hB' : (∑' k : ℕ, ENNReal.ofReal (Real.exp (t * k)) * (w n .even k : ℝ≥0∞)) ≤
      ENNReal.ofReal (Real.exp (r / 2)) :=
    hB.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (r / 2)]))
  calc
    _ ≤ ∑' z : ℕ × ℕ, ENNReal.ofReal (Real.exp t) * (w n .odd z.1 : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (t * z.2)) * (normalizer (w n .even) z.1 z.2 : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro z
      have h : |(z.2 : ℝ) - 1| ≤ 1 + (z.2 : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.2]
      have he : t * |(z.2 : ℝ) - 1| ≤ t + t * (z.2 : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left h ht.le]
      calc
        _ ≤ ENNReal.ofReal (Real.exp (t + t * (z.2 : ℝ))) *
            ((w n .odd z.1 : ℝ≥0∞) * (normalizer (w n .even) z.1 z.2 : ℝ≥0∞)) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)) _
        _ = _ := by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
          ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp t) *
        (∑' a : ℕ, ENNReal.ofReal (Real.exp ((r / 2) * a)) * (w n .odd a : ℝ≥0∞)) := by
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro a
      dsimp only [Prod.fst, Prod.snd]
      rw [ENNReal.tsum_mul_left, tsum_normalizer_exp,
        mul_left_comm (ENNReal.ofReal (Real.exp t)) (ENNReal.ofReal (Real.exp ((r / 2) * a))),
        ← mul_assoc]
      have h := pow_le_pow_left' hB' a
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (a : ℝ)] at h
      exact (mul_le_mul_right h _).trans_eq (by ac_rfl)
    _ ≤ _ := by
      rw [show ENNReal.ofReal C = ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (1 + r / 2 * J)
          from ENNReal.ofReal_mul (Real.exp_nonneg _)]
      gcongr
      exact row_exp_bound (w n .odd) hM hr (half_pos hr).le le_rfl (hprob n .odd) (henv n .odd)

private theorem packet_mean_lintegral (v u : ℕ → ℝ≥0)
    (hv : (∑' k, (v k : ℝ≥0∞)) = 1) :
    ∑' z : ℕ × ℕ, (z.2 : ℝ≥0∞) * ((u z.1 : ℝ≥0∞) * (normalizer v z.1 z.2 : ℝ≥0∞)) =
      (∑' k : ℕ, (k : ℝ≥0∞) * u k) * (∑' k : ℕ, (k : ℝ≥0∞) * v k) := by
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  have h : (∑' b : ℕ, (b : ℝ≥0∞) * (normalizer v a b : ℝ≥0∞)) =
      a * ∑' k : ℕ, (k : ℝ≥0∞) * v k := by
    rw [tsum_normalizer_weighted v a (fun b => (b : ℝ≥0∞))]
    push_cast
    exact tsum_packet_mean _ hv a
  dsimp only [Prod.fst, Prod.snd]
  simp only [mul_left_comm _ (u a : ℝ≥0∞), ENNReal.tsum_mul_left, h]
  ac_rfl

private theorem white_packet_marginal {n K : ℕ} (h : K < n) :
    ∃ Q : ProbabilityMeasure (ℕ × ℕ),
      (∀ z, (Q : Measure (ℕ × ℕ)) {z} =
        (paperOffspringWeights n K .odd z.1 : ℝ≥0∞) *
          (normalizer (paperOffspringWeights n K .even) z.1 z.2 : ℝ≥0∞)) ∧
      (paperWhitePacketLaw n K).toMeasure = Measure.infinitePi (fun _ : ℕ => Q.toMeasure) ∧
      MeasurePreserving (fun x : ℕ → ℕ × ℕ => x 0)
        (paperWhitePacketLaw n K).toMeasure Q.toMeasure := by
  obtain ⟨Q, hQ, hM⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => paperOffspring n K .odd) (fun _ => paperOffspring n K .even) n
  refine ⟨Q, fun z => ?_, hM, ?_⟩
  · rw [hQ]
    rw [twoCoordinateStepWeight, ENNReal.coe_mul]
    simp only [paperOffspring, stepWeights_borel _ (parameter_lt_one
      (Nat.sub_pos_of_lt h) (Nat.succ_pos _) _), ite_eq_left rfl,
      ite_eq_right (by decide : VertexType.odd ≠ .even)]
    rfl
  · change MeasurePreserving _ (twoCoordinateWalkSequenceLaw _ _ n).toMeasure _
    rw [hM]
    exact measurePreserving_eval_infinitePi _ 0

private theorem white_packet_step (x : ℕ → ℕ × ℕ) :
    (paperWhitePacketWalk x 1 : ℝ) = ((x 0).2 : ℝ) - 1 := by
  simp [paperWhitePacketWalk, paperWalkCode, rawEndpoint]

private theorem white_packet_second_mean {n K : ℕ} (h : K < n)
    (Q : ProbabilityMeasure (ℕ × ℕ))
    (hQ : ∀ z, (Q : Measure (ℕ × ℕ)) {z} =
      (paperOffspringWeights n K .odd z.1 : ℝ≥0∞) *
        (normalizer (paperOffspringWeights n K .even) z.1 z.2 : ℝ≥0∞)) :
    (∫⁻ z : ℕ × ℕ, (z.2 : ℝ≥0∞) ∂(Q : Measure _)).toReal = 1 := by
  let w := paperOffspringWeights n K
  rw [lintegral_countable']
  simp only [hQ]
  have hN := Nat.sub_pos_of_lt h
  have hA := Nat.succ_pos K
  have hv : (∑' k, (w .even k : ℝ≥0∞)) = 1 := row_prob _ (parameter_lt_one hN hA .even)
  rw [packet_mean_lintegral (w .even) (w .odd) hv, ENNReal.toReal_mul]
  have hmean (c : VertexType) :
      (∑' k : ℕ, (k : ℝ≥0∞) * w c k).toReal = ∑' k : ℕ, (k : ℝ) * w c k := by
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  rw [hmean .odd, hmean .even]
  obtain ⟨hb, hw⟩ := LongCycleFactorization.rows_mean hN hA
  dsimp [w, paperOffspringWeights]
  rw [hw, hb]
  have hNb : (0 : ℝ) < (n - K : ℕ) := by exact_mod_cast hN
  field_simp [hNb.ne']

private theorem white_packet_moments (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ n ≥ 2,
      let μ := (paperWhitePacketLaw n (K n)).toMeasure
      Measurable (fun x => (paperWhitePacketWalk x 1 : ℝ)) ∧
      (∫ x, (paperWhitePacketWalk x 1 : ℝ) ∂μ) = 0 ∧
      Integrable (fun x => Real.exp (t * |(paperWhitePacketWalk x 1 : ℝ)|)) μ ∧
      (∫ x, Real.exp (t * |(paperWhitePacketWalk x 1 : ℝ)|) ∂μ) ≤ C := by
  let m n := n + 2
  let L n := K (m n)
  let w n := paperOffspringWeights (m n) (L n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hp (c : VertexType) := N6.parameter_tendsto m L hLm hm hγ0 hγ1 (hratio.comp hm) c
  have hc n c := parameter_lt_one (Nat.sub_pos_of_lt (hLm n)) (Nat.succ_pos (L n)) c
  obtain ⟨rb, hrb, hB⟩ := uniform_row_envelope (fun n => hc n .even)
    (parameter_limit_bounds hγ0 hγ1 .even).2 (hp .even)
  obtain ⟨rw, hrw, hW⟩ := uniform_row_envelope (fun n => hc n .odd)
    (parameter_limit_bounds hγ0 hγ1 .odd).2 (hp .odd)
  have hprob n c : (∑' k, (w n c k : ℝ≥0∞)) = 1 := row_prob _ (hc n c)
  obtain ⟨t, C, ht, hC, hbound⟩ := packet_exp_moment w (Real.exp_pos _)
    (lt_min hrb hrw) hprob (fun n c k => by
      have h (r : ℝ) (hr : min rb rw ≤ r) :
          Real.exp 1 * Real.exp (-r * (k : ℝ)) ≤
            Real.exp 1 * Real.exp (-min rb rw * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))) (Real.exp_nonneg _)
      cases c
      · exact (hB n k).trans (h rb (min_le_left _ _))
      · exact (hW n k).trans (h rw (min_le_right _ _)))
  refine ⟨t, C, ht, hC, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = m j := ⟨n - 2, by dsimp [m]; omega⟩
  obtain ⟨Q, hQ, -, he⟩ := white_packet_marginal (hLm j)
  let g (z : ℕ × ℕ) : ℝ := (z.2 : ℝ) - 1
  let e (z : ℕ × ℕ) := Real.exp (t * |g z|)
  simp_rw [white_packet_step]
  have hG : Measurable g := measurable_of_countable _
  have hE : Measurable e := measurable_of_countable _
  have hF : (∫⁻ z, ENNReal.ofReal (e z) ∂(Q : Measure _)) ≤ ENNReal.ofReal C := by
    rw [lintegral_countable']
    simp only [hQ]
    exact hbound j
  have hei : Integrable e Q.toMeasure :=
    ⟨hE.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  have h₂ := white_packet_second_mean (hLm j) Q hQ
  have hZ : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) Q.toMeasure := by
    have hne (hh : (∫⁻ z : ℕ × ℕ, (z.2 : ℝ≥0∞) ∂(Q : Measure _)) = ⊤) : False := by
      rw [hh, ENNReal.toReal_top] at h₂
      exact zero_ne_one h₂
    exact ⟨(measurable_of_countable _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Nat.cast_nonneg _)).mpr (by
        simpa only [ENNReal.ofReal_natCast] using (lt_top_iff_ne_top.mpr hne))⟩
  have hmean : ∫ z, g z ∂(Q : Measure _) = 0 := by
    change (∫ z : ℕ × ℕ, (z.2 : ℝ) - 1 ∂(Q : Measure (ℕ × ℕ))) = 0
    rw [integral_sub hZ (integrable_const 1), integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => Nat.cast_nonneg _) hZ.aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast, integral_const, probReal_univ, one_smul,
      h₂, sub_self]
  refine ⟨hG.comp he.measurable, ?_, by exact (he.map_eq.symm ▸ hei).comp_measurable he.measurable, ?_⟩
  · change (∫ x, g (x 0) ∂(paperWhitePacketLaw (m j) (L j)).toMeasure) = 0
    rw [← integral_map he.measurable.aemeasurable hG.aestronglyMeasurable, he.map_eq]
    exact hmean
  · change (∫ x, e (x 0) ∂(paperWhitePacketLaw (m j) (L j)).toMeasure) ≤ C
    rw [← integral_map he.measurable.aemeasurable hE.aestronglyMeasurable, he.map_eq]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) hE.aestronglyMeasurable).trans_le
      (by simpa only [ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hF)

set_option linter.unusedVariables false in
/-- Lemma 4.17(ii), for the unit step of the centered white packet walk. -/
theorem lemma4_17_ii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l : ℝ, 0 < l → l < η →
      ∀ n ≥ 2,
        let μ := (paperWhitePacketLaw n (K n)).toMeasure
        let mgfIntegrand := fun x => Real.exp (l * (paperWhitePacketWalk x 1 : ℝ))
        Integrable mgfIntegrand μ ∧ (∫ x, mgfIntegrand x ∂μ) ≤ Real.exp (C * l ^ 2) := by
  obtain ⟨t, M, ht, hM, h⟩ := white_packet_moments K hK hγ0 hγ1 hratio
  refine ⟨16 / t ^ 2 * M, by positivity, t / 2, by positivity, ?_⟩
  intro l hl hlt n hn
  obtain ⟨hm, hz, hi, hle⟩ := h n hn
  exact centered_mgf_le hm hz ht hi hle (by rw [abs_of_pos hl]; exact hlt.le)

open BGW.StableTrees (IsCritical)
open BGW.StableTrees.DiscreteHeightApprox
open BGW.StableTrees.DiscreteForest (offspringSeqLaw walk)

private theorem white_ladder_time_eq (x : ℕ → ℕ × ℕ) :
    paperWhiteLadderTime x = weakEpoch (fun i => (x i).2) 1 := by
  rw [weakEpoch_succ, weakEpoch_zero]
  unfold nextEpoch paperWhiteLadderTime
  simp only [walk, Finset.range_zero, Finset.sum_empty, paperWhitePacketWalk,
    paperWalkCode, rawEndpoint]
  let W (k : ℕ) := walk (fun i => (x i).2) k
  change sInf {k : ℕ | 0 < k ∧ ∀ j ≤ k, W j ≤ W k} =
    sInf {k : ℕ | 0 < k ∧ 0 ≤ W k}
  have hw : W 0 = 0 := by simp [W, walk]
  let S := {k : ℕ | 0 < k ∧ 0 ≤ W k}
  let R := {k : ℕ | 0 < k ∧ ∀ j ≤ k, W j ≤ W k}
  have hsub : R ⊆ S := by
    intro k hk
    exact ⟨hk.1, hw ▸ hk.2 0 (Nat.zero_le _)⟩
  by_cases h : S.Nonempty
  · have hs : sInf S ∈ S := Nat.sInf_mem h
    have hr : sInf S ∈ R := by
      refine ⟨hs.1, fun j hj => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact le_rfl
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hw]
        exact hs.2
      have hneg : W j < 0 := lt_of_not_ge fun hjw =>
        (not_lt_of_ge (Nat.sInf_le (show j ∈ S from ⟨hj0, hjw⟩))) hj'
      exact hneg.le.trans hs.2
    exact le_antisymm (Nat.sInf_le hr) (Nat.sInf_le (hsub (Nat.sInf_mem ⟨_, hr⟩)))
  · have hempty := Set.not_nonempty_iff_eq_empty.mp h
    have hr : R = ∅ := Set.eq_empty_of_subset_empty (hempty ▸ hsub)
    change sInf R = sInf S
    rw [hr, hempty]

private theorem white_ladder_height_eq (x : ℕ → ℕ × ℕ) :
    paperWhitePacketWalk x (paperWhiteLadderTime x) =
      (weakEpochHeight (fun i => (x i).2) 1 : ℤ) := by
  let W (k : ℕ) := walk (fun i => (x i).2) k
  have h0 : W 0 = 0 := by simp [W, walk]
  have hpos : 0 ≤ W (paperWhiteLadderTime x) := by
    let S := {k : ℕ | 0 < k ∧ ∀ j ≤ k, W j ≤ W k}
    change 0 ≤ W (sInf S)
    by_cases h : S.Nonempty
    · have hS := (Nat.sInf_mem h).2 0 (Nat.zero_le _)
      rwa [h0] at hS
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty, h0]
  have h := Int.toNat_of_nonneg hpos
  rw [white_ladder_time_eq] at h ⊢
  exact h.symm

private theorem white_ladder_transport {n K : ℕ} (h : K < n) :
    ∀ a : ℕ, (paperWhitePacketLaw n K).toMeasure
      {x | paperWhitePacketWalk x (paperWhiteLadderTime x) = (a : ℤ)} =
      (paperWhitePacketLaw n K).toMeasure {x | (a : ℤ) ≤ paperWhitePacketWalk x 1} := by
  obtain ⟨Q, hQ, hprod, h0⟩ := white_packet_marginal h
  let ρ := Measure.map (Prod.snd : ℕ × ℕ → ℕ) Q.toMeasure
  let ν : PMF ℕ := ⟨fun j => ρ {j}, ENNReal.summable.hasSum_iff.mpr (by
    simpa using Measure.tsum_indicator_apply_singleton ρ Set.univ MeasurableSet.univ)⟩
  have hm : ρ = ν.toMeasure := Measure.ext_of_singleton fun j => by
    rw [PMF.toMeasure_apply_singleton ν j (measurableSet_singleton _)]
    rfl
  have hm₁ : ∑' j : ℕ, (j : ℝ≥0∞) * ν j =
      ∫⁻ z : ℕ × ℕ, (z.2 : ℝ≥0∞) ∂Q.toMeasure := by
    rw [← lintegral_map (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))) measurable_snd,
      show Measure.map (Prod.snd : ℕ × ℕ → ℕ) Q.toMeasure = ν.toMeasure from hm,
      lintegral_countable']
    simp only [PMF.toMeasure_apply_singleton ν _ (measurableSet_singleton _)]
  have he := white_packet_second_mean h Q hQ
  rw [← hm₁] at he
  have hν : IsCritical ν := by
    apply (ENNReal.toReal_eq_toReal_iff' (fun hh => by
      rw [hh, ENNReal.toReal_top] at he
      exact zero_ne_one he) ENNReal.one_ne_top).mp
    simpa only [ENNReal.toReal_one] using he
  have hzero : 0 < ν 0 := by
    change 0 < ρ {0}
    have hpos : 0 < (Q : Measure (ℕ × ℕ)) {(0, 0)} := by
      rw [hQ]
      have hb : normalizer (paperOffspringWeights n K .even) 0 0 = 1 := by
        simp [normalizer, BGW.Probability.WeightedBridge.weight]
      rw [hb, ENNReal.coe_one, mul_one]
      exact_mod_cast LongCycleFactorization.row_pos
        (parameter_pos (Nat.sub_pos_of_lt h) (Nat.succ_pos K) .odd) 0
    rw [show ρ {0} = Measure.map (Prod.snd : ℕ × ℕ → ℕ) Q.toMeasure {0} from rfl,
      Measure.map_apply measurable_snd (measurableSet_singleton _)]
    apply hpos.trans_le
    apply measure_mono
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    rfl
  have hn : ν 1 ≠ 1 := by
    intro h1
    have H := (PMF.apply_eq_one_iff ν 1).mp h1
    have H₀ : 0 ∈ ν.support := (PMF.mem_support_iff ν 0).mpr hzero.ne'
    rw [H] at H₀
    exact (by decide : (0 : ℕ) ∉ ({1} : Set ℕ)) H₀
  let F (x : ℕ → ℕ × ℕ) (j : ℕ) := (x j).2
  have hF : Measurable F := Measurable.of_eval fun j => measurable_snd.comp (measurable_pi_apply j)
  have heq : Measure.map F (paperWhitePacketLaw n K).toMeasure = (offspringSeqLaw ν).toMeasure := by
    rw [hprod, Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
    change Measure.infinitePi (fun _ : ℕ => ρ) = _
    rw [hm]
    rfl
  intro a
  calc
    _ = ν.toMeasure (Set.Ici (a + 1)) := by
      have hset : MeasurableSet {ω | weakEpochHeight ω 1 = a} :=
        (measurable_weakEpochHeight 1) (measurableSet_singleton a)
      rw [← weakEpochHeight_one_law ν hν hn a, ← heq, Measure.map_apply hF hset]
      congr 1
      ext x
      simp only [white_ladder_height_eq, Set.mem_ofPred_eq, Set.mem_preimage, F, Nat.cast_inj]
    _ = _ := by
      rw [← hm, show ρ = Measure.map (Prod.snd : ℕ × ℕ → ℕ) Q.toMeasure from rfl, ← h0.map_eq,
        Measure.map_map measurable_snd h0.measurable, Measure.map_apply
          (measurable_snd.comp h0.measurable) measurableSet_Ici]
      congr 1
      ext x
      change a + 1 ≤ (x 0).2 ↔ (a : ℤ) ≤ paperWhitePacketWalk x 1
      simp only [paperWhitePacketWalk, paperWalkCode, rawEndpoint, Finset.sum_range_one]
      omega

private theorem tsum_packet_factorialMoment (v : ℕ → ℝ≥0∞) (hv : ∑' k, v k = 1) (n : ℕ) :
    ∑' p : Fin n → ℕ, ((∑ i, p i) * ((∑ i, p i) - 1) : ℕ) * ∏ i, v (p i) =
      (n : ℝ≥0∞) * (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * v k) +
      (n * (n - 1) : ℕ) * (∑' k : ℕ, (k : ℝ≥0∞) * v k) ^ 2 := by
  induction n with
  | zero =>
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun p hp => absurd (Subsingleton.elim p _) hp]
      simp
  | succ n ih =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq
        (fun p => ((∑ i, p i) * ((∑ i, p i) - 1) : ℕ) * ∏ i, v (p i)), ENNReal.tsum_prod']
      have hnat (x y : ℕ) : (x + y) * (x + y - 1) =
          x * (x - 1) + y * (y - 1) + 2 * x * y := by
        cases x with
        | zero => simp
        | succ x =>
          cases y with
          | zero => simp
          | succ y =>
            simp only [← add_assoc, Nat.add_sub_cancel]
            ring
      have hstep (k : ℕ) (q : Fin n → ℕ) :
          ((∑ i, (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)) (k, q) i) *
            ((∑ i, (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)) (k, q) i) - 1) : ℕ) *
              ∏ i, v ((Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)) (k, q) i) =
          ((k * (k - 1) : ℕ) * v k) * ∏ i, v (q i) +
            v k * (((∑ i, q i) * ((∑ i, q i) - 1) : ℕ) * ∏ i, v (q i)) +
            (2 * (k : ℝ≥0∞) * v k) * ((∑ i, (q i : ℝ≥0∞)) * ∏ i, v (q i)) := by
        simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, hnat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
        ring
      simp only [hstep, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_packet_product v n, hv, tsum_packet_mean v hv n, ih, one_pow, one_mul, mul_one]
      have hcast : ((n + 1) * ((n + 1) - 1) : ℕ) =
          n * (n - 1) + 2 * n := by
        cases n with
        | zero => simp
        | succ k => simp; ring
      rw [show (n + 1 - 1 : ℕ) = n by omega] at hcast ⊢
      conv_rhs => rw [hcast]
      push_cast
      have h₂ : (∑' i : ℕ, 2 * (i : ℝ≥0∞) * v i) =
          2 * (∑' i : ℕ, (i : ℝ≥0∞) * v i) := by
        simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      rw [h₂]
      ring

private theorem packet_factorialMoment (v u : ℕ → ℝ≥0)
    (hv : (∑' k, (v k : ℝ≥0∞)) = 1) :
    ∑' z : ℕ × ℕ, (z.2 * (z.2 - 1) : ℕ) * ((u z.1 : ℝ≥0∞) * (normalizer v z.1 z.2 : ℝ≥0∞)) =
      (∑' k : ℕ, (k : ℝ≥0∞) * u k) * (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * v k) +
      (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * u k) * (∑' k : ℕ, (k : ℝ≥0∞) * v k) ^ 2 := by
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine tsum_congr fun a => ?_
  have h : (∑' b : ℕ, (b * (b - 1) : ℕ) * (normalizer v a b : ℝ≥0∞)) =
      (a : ℝ≥0∞) * (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * v k) +
      (a * (a - 1) : ℕ) * (∑' k : ℕ, (k : ℝ≥0∞) * v k) ^ 2 := by
    rw [tsum_normalizer_weighted v a (fun b => ((b * (b - 1) : ℕ) : ℝ≥0∞))]
    exact tsum_packet_factorialMoment _ hv a
  dsimp only [Prod.fst, Prod.snd]
  simp only [mul_left_comm _ (u a : ℝ≥0∞), ENNReal.tsum_mul_left, h, mul_add]
  ac_rfl

private theorem row_factorialMoment {p : ℝ≥0} (hp : p < 1) :
    (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * (row p k : ℝ≥0∞)) ≠ ⊤ ∧
    (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * (row p k : ℝ≥0∞)).toReal =
      LongCycleFactorization.variance p + stepMean (rowPMF p) ^ 2 - stepMean (rowPMF p) := by
  have hs (d : ℕ) : Summable fun k : ℕ => (k : ℝ) ^ d * (row p k : ℝ) := by
    have hi := LongCycleFactorization.row_pow_integrable p hp d
    have hf := (hasFiniteIntegral_iff_ofReal (μ := (rowPMF p).toMeasure)
      (Eventually.of_forall fun k : ℕ => pow_nonneg (Nat.cast_nonneg k) d)).mp hi.hasFiniteIntegral
    rw [lintegral_countable'] at hf
    have ht := ENNReal.summable_toReal (ne_of_lt hf)
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      rowPMF_apply p hp, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal
        (pow_nonneg (Nat.cast_nonneg _) _)] using ht
  have h1 := hs 1
  simp only [pow_one] at h1
  have hcast (k : ℕ) : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) ^ 2 - k := by
    cases k with
    | zero => norm_num
    | succ k => simp; ring
  have hsum : Summable (fun k : ℕ => ((k * (k - 1) : ℕ) : ℝ) * (row p k : ℝ)) := by
    simpa only [hcast, sub_mul] using (hs 2).sub h1
  constructor
  · have H := ENNReal.ofReal_tsum_of_nonneg
      (fun k : ℕ => show 0 ≤ ((k * (k - 1) : ℕ) : ℝ) * (row p k : ℝ) by positivity) hsum
    simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_coe_nnreal] at H
    exact H ▸ ENNReal.ofReal_ne_top
  · rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal, hcast, sub_mul,
      (hs 2).tsum_sub h1, LongCycleFactorization.variance, stepVariance, sub_add_cancel,
      stepSecondMoment, stepMean, rowPMF_apply p hp]

private theorem white_packet_factorialMoment {n K : ℕ} (h : K < n)
    (Q : ProbabilityMeasure (ℕ × ℕ))
    (hQ : ∀ z, (Q : Measure (ℕ × ℕ)) {z} =
      (paperOffspringWeights n K .odd z.1 : ℝ≥0∞) *
        (normalizer (paperOffspringWeights n K .even) z.1 z.2 : ℝ≥0∞)) :
    (∫⁻ z : ℕ × ℕ, (z.2 * (z.2 - 1) : ℕ) ∂(Q : Measure _)) =
      ENNReal.ofReal (paperWhitePacketVariance n K) := by
  let p := parameter (n - K) (K + 1)
  have hc c := parameter_lt_one (Nat.sub_pos_of_lt h) (Nat.succ_pos K) c
  rw [lintegral_countable']
  simp only [hQ]
  have hv : (∑' k, (paperOffspringWeights n K .even k : ℝ≥0∞)) = 1 := row_prob _ (hc .even)
  rw [packet_factorialMoment _ _ hv]
  let M c := ∑' k : ℕ, (k : ℝ≥0∞) * (paperOffspringWeights n K c k : ℝ≥0∞)
  let F c := ∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * (paperOffspringWeights n K c k : ℝ≥0∞)
  change M .odd * F .even + F .odd * M .even ^ 2 = _
  have hM c : (M c).toReal = stepMean (rowPMF (p c)) := by
    unfold M stepMean
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
    exact tsum_congr fun k => by rw [rowPMF_apply (p c) (hc c), ENNReal.coe_toReal]; rfl
  have hb : stepMean (rowPMF (p .even)) = paperOffspringMean n K .even := by
    convert N6.parameter_mean (Nat.sub_pos_of_lt h) (Nat.succ_pos K) .even
    simp [paperOffspringMean]
  have hw : stepMean (rowPMF (p .odd)) = paperOffspringMean n K .odd := by
    convert N6.parameter_mean (Nat.sub_pos_of_lt h) (Nat.succ_pos K) .odd
    simp [paperOffspringMean]
  have hb0 : 0 < paperOffspringMean n K .even := by
    unfold paperOffspringMean
    exact div_pos (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt h)
  have hw0 : 0 < paperOffspringMean n K .odd := by
    unfold paperOffspringMean
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt h) (by positivity)
  have hMfin c : M c ≠ ⊤ := by
    intro he
    cases c with
    | even => have hh := hM .even; rw [he, ENNReal.toReal_top, hb] at hh; linarith
    | odd => have hh := hM .odd; rw [he, ENNReal.toReal_top, hw] at hh; linarith
  have hFb := row_factorialMoment (hc .even)
  have hFw := row_factorialMoment (hc .odd)
  have hprod : paperOffspringMean n K .odd * paperOffspringMean n K .even = 1 := by
    unfold paperOffspringMean
    have hh : (0 : ℝ) < (n - K : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h
    field_simp [hh.ne']
  have hv0 : 0 ≤ paperWhitePacketVariance n K := by
    unfold paperWhitePacketVariance paperOffspringVariance
    exact add_nonneg
      (mul_nonneg hw0.le (variance_pos (parameter_pos (Nat.sub_pos_of_lt h) (Nat.succ_pos K) .even)
        (hc .even)).le)
      (mul_nonneg (sq_nonneg _) (variance_pos (parameter_pos (Nat.sub_pos_of_lt h) (Nat.succ_pos K) .odd)
        (hc .odd)).le)
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (hMfin _) hFb.1,
      ENNReal.mul_ne_top hFw.1 (ENNReal.pow_ne_top (hMfin _))⟩) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (hMfin _) hFb.1)
    (ENNReal.mul_ne_top hFw.1 (ENNReal.pow_ne_top (hMfin _))), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hv0, hM, hM, hw, hb]
  change paperOffspringMean n K .odd * (F .even).toReal +
    (F .odd).toReal * paperOffspringMean n K .even ^ 2 = _
  have hFb' : (F .even).toReal = paperOffspringVariance n K .even +
      paperOffspringMean n K .even ^ 2 - paperOffspringMean n K .even := by
    rw [← hb]
    exact hFb.2
  have hFw' : (F .odd).toReal = paperOffspringVariance n K .odd +
      paperOffspringMean n K .odd ^ 2 - paperOffspringMean n K .odd := by
    rw [← hw]
    exact hFw.2
  rw [hFb', hFw', paperWhitePacketVariance]
  linear_combination hprod * (paperOffspringMean n K .odd * paperOffspringMean n K .even)

private theorem white_ladder_integral {n K : ℕ} (h : K < n)
    (g : ℕ → ℝ≥0∞) :
    let μ := (paperWhitePacketLaw n K).toMeasure
    (∫⁻ x, g ((paperWhitePacketWalk x (paperWhiteLadderTime x)).toNat) ∂μ) =
      ∫⁻ x, ∑ k ∈ Finset.range (x 0).2, g k ∂μ := by
  let μ := (paperWhitePacketLaw n K).toMeasure
  let H (x : ℕ → ℕ × ℕ) := (paperWhitePacketWalk x (paperWhiteLadderTime x)).toNat
  have hm : Measurable H := by
    have hh := (measurable_weakEpochHeight 1).comp
      (Measurable.of_eval fun j => (measurable_snd : Measurable (Prod.snd : ℕ × ℕ → ℕ)).comp (measurable_pi_apply j))
    simpa [H, white_ladder_height_eq, Function.comp_def] using hh
  have hlin : (∫⁻ x, g (H x) ∂μ) =
      ∑' k, g k * μ {x | (k : ℤ) ≤ paperWhitePacketWalk x 1} := by
    rw [← lintegral_map (measurable_of_countable g) hm, lintegral_countable']
    apply tsum_congr
    intro k
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    congr 1
    rw [← white_ladder_transport h k]
    congr 1
    ext x
    simp [H, white_ladder_height_eq]
  change (∫⁻ x, g (H x) ∂μ) = _
  rw [hlin]
  let S (k : ℕ) : Set (ℕ → ℕ × ℕ) := {x | k < (x 0).2}
  have hs (k : ℕ) : MeasurableSet (S k) :=
    (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_Ioi (a := k))
  have he (k : ℕ) : {x | (k : ℤ) ≤ paperWhitePacketWalk x 1} = S k := by
    ext x
    change (k : ℤ) ≤ paperWhitePacketWalk x 1 ↔ k < (x 0).2
    simp only [paperWhitePacketWalk, paperWalkCode, rawEndpoint, Finset.sum_range_one]
    omega
  simp_rw [he, ← lintegral_indicator_const (hs _) _]
  rw [← lintegral_tsum (fun k => (measurable_const.indicator (hs k)).aemeasurable)]
  congr 1
  funext x
  rw [tsum_eq_sum (s := Finset.range (x 0).2)]
  · exact Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (by simpa [S] using hk) _
  · intro k hk
    exact Set.indicator_of_notMem (by simpa [S] using hk) _

set_option linter.unusedVariables false in
/-- Lemma 4.17(iii), using the first weak ladder height law. -/
theorem lemma4_17_iii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l : ℝ, 0 < l → l < η →
      ∀ n ≥ 2,
        let μ := (paperWhitePacketLaw n (K n)).toMeasure
        let mgfIntegrand := fun x =>
          Real.exp (l * ((paperWhitePacketWalk x (paperWhiteLadderTime x) : ℝ) -
            paperWhitePacketVariance n (K n) / 2))
        Integrable mgfIntegrand μ ∧ (∫ x, mgfIntegrand x ∂μ) ≤ Real.exp (C * l ^ 2) := by
  obtain ⟨t, C, ht, hC, hbound⟩ := white_packet_moments K hK hγ0 hγ1 hratio
  let s := t / 2
  have hs : 0 < s := half_pos ht
  let M := (1 + 1 / s) * C
  have hM : 0 < M := by unfold M; positivity
  let M' := Real.exp M * M
  refine ⟨16 / s ^ 2 * M', by unfold M'; positivity, s / 2, by positivity, ?_⟩
  intro l hl hls n hn
  let μ := (paperWhitePacketLaw n (K n)).toMeasure
  let X (x : ℕ → ℕ × ℕ) := (paperWhitePacketWalk x 1 : ℝ)
  let H (x : ℕ → ℕ × ℕ) := (paperWhitePacketWalk x (paperWhiteLadderTime x) : ℝ)
  have hH : Measurable H := by
    have hh := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      ((measurable_weakEpochHeight 1).comp
        (Measurable.of_eval fun j => (measurable_snd : Measurable (Prod.snd : ℕ × ℕ → ℕ)).comp (measurable_pi_apply j)))
    simpa [H, white_ladder_height_eq, Function.comp_def] using hh
  have hH0 (x : ℕ → ℕ × ℕ) : 0 ≤ H x := by simp [H, white_ladder_height_eq]
  have hKlt : K n < n := by have := (hK n hn).2; omega
  obtain ⟨hm, hz, hi, hle⟩ := hbound n hn
  have hHexp : Integrable (fun x => Real.exp (s * H x)) μ ∧
      (∫ x, Real.exp (s * H x) ∂μ) ≤ M := by
    have hmag (x : ℕ → ℕ × ℕ) : (∑ k ∈ Finset.range (x 0).2, Real.exp (s * k)) ≤
        (1 + 1 / s) * Real.exp (t * |X x|) := by
      have hb : ((x 0).2 : ℝ) ≤ 1 + |X x| := by
        dsimp [X]
        rw [white_packet_step]
        linarith [le_abs_self (((x 0).2 : ℝ) - 1)]
      have hle' : (1 + |X x|) ≤ (1 + 1 / s) * Real.exp (s * |X x|) := by
        have h₁ := Real.one_le_exp (mul_nonneg hs.le (abs_nonneg (X x)))
        have h₂ := Real.add_one_le_exp (s * |X x|)
        have h₃ : |X x| ≤ (1 / s) * Real.exp (s * |X x|) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]
          linarith
        linarith
      calc
        _ ≤ ((x 0).2 : ℝ) * Real.exp (s * |X x|) := by
          have hsum : (∑ _ ∈ Finset.range (x 0).2, Real.exp (s * |X x|)) =
              ((x 0).2 : ℝ) * Real.exp (s * |X x|) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← hsum]
          apply Finset.sum_le_sum
          intro k hk
          have hk' : (k : ℝ) ≤ (x 0).2 - 1 := by
            have hh : (k : ℝ) + 1 ≤ (x 0).2 := by exact_mod_cast Finset.mem_range.mp hk
            linarith
          rw [show |X x| = |((x 0).2 : ℝ) - 1| from congrArg abs (white_packet_step x)]
          gcongr
          exact hk'.trans (le_abs_self _)
        _ ≤ ((1 + 1 / s) * Real.exp (s * |X x|)) * Real.exp (s * |X x|) := by
          gcongr
          exact hb.trans hle'
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add, show s * |X x| + s * |X x| = t * |X x| by dsimp [s]; ring]
    have hb : (∫⁻ x, ENNReal.ofReal (Real.exp (s * H x)) ∂μ) ≤ ENNReal.ofReal M := by
      have he := white_ladder_integral hKlt (fun k => ENNReal.ofReal (Real.exp (s * k)))
      have hc (x : ℕ → ℕ × ℕ) : ((paperWhitePacketWalk x (paperWhiteLadderTime x)).toNat : ℝ) =
          H x := by simp [H, white_ladder_height_eq]
      simp_rw [hc, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)] at he
      rw [he]
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal ((1 + 1 / s) * Real.exp (t * |X x|)) ∂μ :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hmag x)
        _ = ENNReal.ofReal ((1 + 1 / s) * ∫ x, Real.exp (t * |X x|) ∂μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (1 + 1 / s))
            (Eventually.of_forall fun _ => by positivity), integral_const_mul]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (by positivity))
    have hme : Measurable (fun x => Real.exp (s * H x)) := Real.measurable_exp.comp (hH.const_mul s)
    refine ⟨⟨hme.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => Real.exp_nonneg _)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Real.exp_nonneg _)
      hme.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hHint : Integrable H μ :=
    integrable_of_exp_abs hH hs (by simpa only [abs_of_nonneg (hH0 _)] using hHexp.1)
  have hmH : (∫ x, H x ∂μ) = paperWhitePacketVariance n (K n) / 2 := by
    obtain ⟨Q, hQ, -, he⟩ := white_packet_marginal hKlt
    have hh := white_packet_factorialMoment hKlt Q hQ
    have hcalc (b : ℕ) : (∑ k ∈ Finset.range b, (k : ℝ≥0∞)) = ((b * (b - 1) : ℕ) : ℝ≥0∞) / 2 := by
      rw [← Nat.cast_sum]
      apply (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2
      rw [← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_mul, mul_comm 2, Finset.sum_range_id_mul_two]
    have hE := white_ladder_integral hKlt (fun k => (k : ℝ≥0∞))
    have hc (x : ℕ → ℕ × ℕ) : ((paperWhitePacketWalk x (paperWhiteLadderTime x)).toNat : ℝ≥0∞) =
        ENNReal.ofReal (H x) := by simp [H, white_ladder_height_eq]
    simp_rw [hc, hcalc] at hE
    simp only [div_eq_mul_inv] at hE
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hH0) hH.aestronglyMeasurable, hE,
      lintegral_mul_const _ (by fun_prop), ← lintegral_map
        (measurable_of_countable (fun z : ℕ × ℕ => ((z.2 * (z.2 - 1) : ℕ) : ℝ≥0∞)))
        he.measurable, he.map_eq, hh, ← div_eq_mul_inv, ENNReal.toReal_div, ENNReal.toReal_ofReal]
    try norm_num
    exact add_nonneg
      (mul_nonneg (by unfold paperOffspringMean; positivity) (variance_pos
        (parameter_pos (Nat.sub_pos_of_lt hKlt) (Nat.succ_pos _) .even)
        (parameter_lt_one (Nat.sub_pos_of_lt hKlt) (Nat.succ_pos _) .even)).le)
      (mul_nonneg (sq_nonneg _) (variance_pos
        (parameter_pos (Nat.sub_pos_of_lt hKlt) (Nat.succ_pos _) .odd)
        (parameter_lt_one (Nat.sub_pos_of_lt hKlt) (Nat.succ_pos _) .odd)).le)
  let b := paperWhitePacketVariance n (K n) / 2
  have hb : 0 ≤ b := by dsimp [b]; rw [← hmH]; exact integral_nonneg hH0
  have hsb : s * b ≤ M := by
    dsimp [b]
    rw [← hmH, ← integral_const_mul]
    exact (integral_mono (hHint.const_mul _) hHexp.1
      (fun x => by linarith [Real.add_one_le_exp (s * H x)])).trans hHexp.2
  have hshift (x : ℕ → ℕ × ℕ) : Real.exp (s * |H x - b|) ≤
      Real.exp M * Real.exp (s * H x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (abs_sub (H x) b) hs.le
    rw [abs_of_nonneg (hH0 x), abs_of_nonneg hb, mul_add] at h
    linarith
  have hg := hH.sub (measurable_const (a := b))
  have hgE := Real.measurable_exp.comp ((continuous_abs.measurable.comp hg).const_mul s)
  have hIE : Integrable (fun x => Real.exp (s * |H x - b|)) μ :=
    (hHexp.1.const_mul _).mono' hgE.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hshift x)
  have hE : (∫ x, Real.exp (s * |H x - b|) ∂μ) ≤ M' := by
    refine (integral_mono hIE (hHexp.1.const_mul _) hshift).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hHexp.2 (Real.exp_nonneg _)
  have hbmean : (∫ x, H x - b ∂μ) = 0 := by
    rw [integral_sub hHint (integrable_const b), hmH]
    simp [b]
  exact centered_mgf_le hg hbmean hs hIE hE (by rw [abs_of_pos hl]; exact hls.le)

private theorem bulk_Dbullet_div (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    Tendsto (fun n => Dbullet (m n) (K n) / (K n : ℝ)) atTop (𝓝 0) := by
  let p n := parameter (m n - K n) (K n + 1) .even
  have hp := N6.parameter_tendsto m K hKm hm hγ0 hγ1 hr .even
  have hv := rowVariance_tendsto (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm n))
    (Nat.succ_pos (K n)) .even) (parameter_limit_bounds hγ0 hγ1 .even).2 hp
  have hN := (positive_count_limits m K hKm hm hr).1 0
  simp only [Nat.sub_zero] at hN
  have hden := hr.pos_mul_atTop hγ0
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hl := ((hv.mul hN).sqrt).div_atTop hden
  apply hl.congr'
  filter_upwards [hm.eventually_gt_atTop 0, (count_to_top hγ0 hm hr).eventually_gt_atTop 0] with n hn hk
  have hmR : 0 < (m n : ℝ) := by exact_mod_cast hn
  have hKR : 0 < (K n : ℝ) := by exact_mod_cast hk
  have hV : 0 ≤ LongCycleFactorization.variance (p n) := (variance_pos
    (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
    (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)).le
  change Real.sqrt (LongCycleFactorization.variance (p n) * (((m n - K n : ℕ) : ℝ) / m n)) /
    ((K n : ℝ) / m n * Real.sqrt (m n)) = Dbullet (m n) (K n) / (K n : ℝ)
  rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg hV (Nat.cast_nonneg _))]
  unfold Dbullet
  have hms := Real.sq_sqrt hmR.le
  field_simp [hmR.ne', hKR.ne', (Real.sqrt_pos.mpr hmR).ne']
  rw [hms, mul_comm (LongCycleFactorization.variance (p n)) ((m n - K n : ℕ) : ℝ)]
  ring

private theorem joint_walk_paper_eq (m K : ℕ → ℕ) (n : ℕ) :
    jointWalkLaw
      (fun j => rowPMF (parameter (m j - K j) (K j + 1) .even))
      (fun j => rowPMF (parameter (m j - K j) (K j + 1) .odd))
      (fun j => m j - K j) (fun j => K j + 1)
      (fun j => Dbullet (m j) (K j)) (fun j => Dcirc (m j) (K j)) n =
    paperCenteredWalkLaw (m n) (K n) (Dbullet (m n) (K n)) (Dcirc (m n) (K n)) := by
  rw [jointWalkLaw, paperCenteredWalkLaw, paperPairSequenceLaw]
  congr 1
  let μ j := rowPMF (parameter (m j - K j) (K j + 1) .even)
  let ν j := rowPMF (parameter (m j - K j) (K j + 1) .odd)
  change twoCoordinateWalkSequenceLaw μ ν n =
    twoCoordinateWalkSequenceLaw (fun _ => μ n) (fun _ => ν n) (m n)
  obtain ⟨Q, hQ, hM⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi μ ν n
  obtain ⟨Q', hQ', hM'⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => μ n) (fun _ => ν n) (m n)
  have he : (Q : Measure (ℕ × ℕ)) = Q' :=
    Measure.ext_of_singleton fun x => (hQ x).trans (hQ' x).symm
  exact ProbabilityMeasure.toMeasure_injective (by rw [hM, hM', he])

private theorem bulk_white_count_ratio {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) / K n) atTop (𝓝 1) := by
  have h' : Tendsto (fun n => (1 : ℝ) + 1 / K n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hK))
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [hK.eventually_gt_atTop 0] with n hn
  rw [Nat.cast_add, Nat.cast_one, add_div, div_self (by exact_mod_cast hn.ne')]

private theorem bulk_joint_walk (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    Tendsto (jointWalkLaw
      (fun j => rowPMF (parameter (m j - K j) (K j + 1) .even))
      (fun j => rowPMF (parameter (m j - K j) (K j + 1) .odd))
      (fun j => m j - K j) (fun j => K j + 1)
      (fun j => Dbullet (m j) (K j)) (fun j => Dcirc (m j) (K j))) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map (fun p => pairedPath p.1 p.2))) := by
  let N n := m n - K n
  let A n := K n + 1
  let p n c := parameter (N n) (A n) c
  let q c := limitingParameter γ c
  let Db n := Dbullet (m n) (K n)
  let Dc n := Dcirc (m n) (K n)
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  have hp0 (c) n := parameter_pos (hN n) (hA n) c
  have hp1 (c) n := parameter_lt_one (hN n) (hA n) c
  have hq := parameter_limit_bounds hγ0 hγ1
  have hp := N6.parameter_tendsto m K hKm hm hγ0 hγ1 hr
  have hKtop := count_to_top hγ0 hm hr
  have hNtop : Tendsto N atTop atTop := count_to_top (sub_pos.mpr hγ1) hm
    (by simpa only [Nat.sub_zero] using (positive_count_limits m K hKm hm hr).1 0)
  have hAtop : Tendsto A atTop atTop := (tendsto_add_atTop_nat 1).comp hKtop
  have hDb : ∀ᶠ n in atTop, 0 < Db n := Eventually.of_forall fun n =>
    Real.sqrt_pos.mpr (mul_pos (variance_pos (hp0 .even n) (hp1 .even n))
      (by exact_mod_cast hN n))
  have hDc : Tendsto Dc atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((rowVariance_tendsto (hp1 .odd) (hq .odd).2 (hp .odd)).pos_mul_atTop
      (variance_pos (hq .odd).1 (hq .odd).2) (tendsto_natCast_atTop_atTop.comp hKtop))
  have hAK := bulk_white_count_ratio hKtop
  have hKA : Tendsto (fun n => (K n : ℝ) / A n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hAK.inv₀ one_ne_zero
  have hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0) := by
    apply (by simpa only [zero_mul] using
      (bulk_Dbullet_div m K hKm hm hγ0 hγ1 hr).mul hKA :
        Tendsto (fun n => Db n / (K n : ℝ) * ((K n : ℝ) / A n)) atTop (𝓝 0)).congr'
    filter_upwards [hKtop.eventually_gt_atTop 0] with n hn
    exact div_mul_div_cancel₀ (by exact_mod_cast hn.ne')
  have hmeanB n : stepMean (rowPMF (p n .even)) = (A n : ℝ) / N n :=
    N6.parameter_mean (hN n) (hA n) .even
  have hmeanW n : stepMean (rowPMF (p n .odd)) = (N n : ℝ) / A n :=
    N6.parameter_mean (hN n) (hA n) .odd
  exact jointWalkLaw_tendsto (fun n => rowPMF (p n .even)) (fun n => rowPMF (p n .odd))
    N A K Db Dc (Eventually.of_forall fun _ => rfl) hDb hDc hDbA
    (Eventually.of_forall hmeanW)
    (Eventually.of_forall fun n => Real.sq_sqrt
      (mul_nonneg (variance_pos (hp0 .odd n) (hp1 .odd n)).le (Nat.cast_nonneg _)))
    (N10.row_blackWalk _ (q .even) (hp0 .even) (hp1 .even) (hq .even).1 (hq .even).2
      (hp .even) N A hN hNtop hmeanB)
    (N10.row_whiteWalk _ (q .odd) (hp0 .odd) (hp1 .odd) (hq .odd).1 (hq .odd).2
      (hp .odd) N A K hAtop hKtop hAK hmeanW)

/-- Corrected Lemma 4.12. -/
theorem lemma4_12 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperCenteredWalkLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map (fun p => pairedPath p.1 p.2))) := by
  rcases hγ0.eq_or_lt with rfl | hγ
  · exact N10.lemma4_12_zero K hK hsqrt hratio
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  apply (tendsto_add_atTop_iff_nat 2).mp
  exact (bulk_joint_walk m L (prefix_lt K hK) hm hγ hγ1 (hratio.comp hm)).congr
    (joint_walk_paper_eq m L)

private theorem bulk_joint_bridge (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    let N n := m n - K n
    let A n := K n + 1
    let w n := LongCycleFactorization.rows (N n) (A n)
    let Db n := Dbullet (m n) (K n)
    let Dc n := Dcirc (m n) (K n)
    Tendsto (fun n => jointBridgeLaw w N A Db Dc n (Nat.sub_pos_of_lt (hKm n))
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
        (borelCountNormalizer_pos (hKm n)))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  dsimp only
  let N n := m n - K n
  let A n := K n + 1
  let p n c := parameter (N n) (A n) c
  let q c := limitingParameter γ c
  let μ n := rowPMF (p n .even)
  let ν n := rowPMF (p n .odd)
  let w n := LongCycleFactorization.rows (N n) (A n)
  let Db n := Dbullet (m n) (K n)
  let Dc n := Dcirc (m n) (K n)
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  have hp0 (c) n := parameter_pos (hN n) (hA n) c
  have hp1 (c) n := parameter_lt_one (hN n) (hA n) c
  have hq := parameter_limit_bounds hγ0 hγ1
  have hp := N6.parameter_tendsto m K hKm hm hγ0 hγ1 hr
  have hKtop := count_to_top hγ0 hm hr
  obtain ⟨hNm, hAm⟩ := positive_count_limits m K hKm hm hr
  have hNm' : Tendsto (fun n => (N n : ℝ) / m n) atTop (𝓝 (1 - γ)) := by
    simpa only [Nat.sub_zero] using hNm 0
  have hAm' : Tendsto (fun n => (A n : ℝ) / m n) atTop (𝓝 γ) := by
    simpa only [Nat.sub_zero] using hAm 0
  have hNtop := count_to_top (sub_pos.mpr hγ1) hm hNm'
  have hAtop := count_to_top hγ0 hm hAm'
  have hDb : ∀ᶠ n in atTop, 0 < Db n := Eventually.of_forall fun n =>
    Real.sqrt_pos.mpr (mul_pos (variance_pos (hp0 .even n) (hp1 .even n))
      (by exact_mod_cast hN n))
  have hDbtop : Tendsto Db atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((rowVariance_tendsto (hp1 .even) (hq .even).2 (hp .even)).pos_mul_atTop
      (variance_pos (hq .even).1 (hq .even).2) (tendsto_natCast_atTop_atTop.comp hNtop))
  have hDctop : Tendsto Dc atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((rowVariance_tendsto (hp1 .odd) (hq .odd).2 (hp .odd)).pos_mul_atTop
      (variance_pos (hq .odd).1 (hq .odd).2) (tendsto_natCast_atTop_atTop.comp hKtop))
  have hAK := bulk_white_count_ratio hKtop
  have hKA : Tendsto (fun n => (K n : ℝ) / A n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hAK.inv₀ one_ne_zero
  have hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0) := by
    apply (by simpa only [zero_mul] using
      (bulk_Dbullet_div m K hKm hm hγ0 hγ1 hr).mul hKA :
        Tendsto (fun n => Db n / (K n : ℝ) * ((K n : ℝ) / A n)) atTop (𝓝 0)).congr'
    filter_upwards [hKtop.eventually_gt_atTop 0] with n hn
    exact div_mul_div_cancel₀ (by exact_mod_cast hn.ne')
  have hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 (γ / (1 - γ))) := by
    apply (hAm'.div hNm' (sub_pos.mpr hγ1).ne').congr
    intro n
    exact div_div_div_cancel_right₀ (by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne') _ _
  have hmesh : Tendsto (fun n => (A n : ℝ) / (N n * Db n)) atTop (𝓝 0) :=
    (hAN.div_atTop hDbtop).congr fun _ => div_div _ _ _
  have hmeanB n : stepMean (μ n) = (A n : ℝ) / N n :=
    N6.parameter_mean (hN n) (hA n) .even
  have hmeanW n : stepMean (ν n) = (N n : ℝ) / A n :=
    N6.parameter_mean (hN n) (hA n) .odd
  have hNN : Tendsto (fun n => (N n : ℝ) / N n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    exact (div_self (by exact_mod_cast (hN n).ne')).symm
  have hlltB : UniformRowNormalizerGaussianLLT μ N (fun n => (A n : ℝ) / N n) Db :=
    N6.rowLLT _ _ (q .even) (hp0 .even) (hp1 .even) (hp0 .even) (hp1 .even)
      (hq .even).1 (hq .even).2 (hp .even) (hp .even) N N _ hmeanB hNtop hNtop hNN
  have hlltW : UniformRowNormalizerGaussianLLT ν A (fun n => (N n : ℝ) / A n) Dc :=
    N6.rowLLT _ _ (q .odd) (hp0 .odd) (hp1 .odd) (hp0 .odd) (hp1 .odd)
      (hq .odd).1 (hq .odd).2 (hp .odd) (hp .odd) A K _ hmeanW hAtop hKtop hKA
  have hw n : w n .even = stepWeights (μ n) ∧ w n .odd = stepWeights (ν n) :=
    ⟨(stepWeights_borel _ (hp1 .even n)).symm, (stepWeights_borel _ (hp1 .odd n)).symm⟩
  have hpos n : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1) :=
    twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos (hKm n))
  have hposPair n : 0 < normalizer (stepWeights (μ n)) (N n) (A n) ∧
      0 < normalizer (stepWeights (ν n)) (A n) (N n - 1) := by
    have h := hpos n
    rw [twoCoordinateNormalizer_eq_mul, (hw n).1, (hw n).2, mul_pos_iff] at h
    exact h.resolve_right (fun h => (not_lt_of_ge zero_le) h.1)
  have hendB : Tendsto (fun n => ((A n : ℝ) - (N n : ℝ) *
      stepMean (μ n)) / Real.sqrt (N n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [hmeanB n, mul_div_cancel₀ _ (by exact_mod_cast (hN n).ne'), sub_self, zero_div]
  have hendW : Tendsto (fun n => (((N n - 1 : ℕ) : ℝ) - (A n : ℝ) *
      stepMean (ν n)) / Real.sqrt (A n)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hAtop))).neg
    rw [neg_zero] at h
    apply h.congr
    intro n
    rw [hmeanW n, mul_div_cancel₀ _ (by exact_mod_cast (hA n).ne'),
      Nat.cast_sub (hN n), Nat.cast_one, sub_sub_cancel_left, neg_div, one_div]
    rfl
  have htermB {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) := N10.row_bridge_terminal _ (q .even) (hp0 .even) (hp1 .even)
    (hq .even).1 (hq .even).2 (hp .even) A N hNtop Db
    (N10.row_norm_ratio _ (q .even) (hp0 .even) (hp1 .even)
      (hq .even).1 (hq .even).2 (hp .even) N N hNtop hNN)
    hendB (fun n => (hposPair n).1) hε hη
  have htermW {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) := N10.row_bridge_terminal _ (q .odd) (hp0 .odd) (hp1 .odd)
    (hq .odd).1 (hq .odd).2 (hp .odd) (fun n => N n - 1) A hAtop Dc
    (N10.row_norm_ratio _ (q .odd) (hp0 .odd) (hp1 .odd)
      (hq .odd).1 (hq .odd).2 (hp .odd) A K hKtop hAK)
    hendW (fun n => (hposPair n).2) hε hη
  have hterm {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :=
    jointBridgeLaw_terminalWindow μ ν w N A Db Dc hN hpos hw
      (Eventually.of_forall hA) hDb hDctop hDbA
      (fun he hh => htermB he hh) (fun he hh => htermW he hh) hε hη
  exact jointBridgeLaw_tendsto μ ν w N A Db Dc hN hpos hw hNtop
    (Eventually.of_forall hA) hDb hDctop hDbA hmesh
    (bulk_joint_walk m K hKm hm hγ0 hγ1 hr) hlltB hlltW
    (fun hε hη => let ⟨δ, hδ, ht⟩ := hterm hε hη; ⟨δ, hδ, ht.mono fun _ h => h.1⟩)
    (fun hε hη => let ⟨δ, hδ, ht⟩ := hterm hε hη; ⟨δ, hδ, ht.mono fun _ h => h.2⟩)

/-- Corrected Lemma 4.13. -/
theorem lemma4_13 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperCenteredBridgeLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  rcases hγ0.eq_or_lt with rfl | hγ
  · exact N10.lemma4_13_zero K hK hsqrt hratio
  let m n := n + 2
  let L n := K (m n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply (bulk_joint_bridge m L (prefix_lt K hK) hm hγ hγ1 (hratio.comp hm)).congr
  intro n
  erw [paperCenteredBridgeLaw, dite_eq_left (prefix_lt K hK n)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [jointBridgeLaw_eq_map, jointBridgeLaw_eq_map]
  rfl

/-- Corollary 4.14 follows from the centered bridge limit at positive density. -/
theorem N10.corollary4_14_of_centered_bridge (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (hbridge : Tendsto (fun n => paperCenteredBridgeLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2)))) :
    Tendsto (fun n => paperBridgePathClockLaw n (K n)) atTop
      (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath (Real.sqrt (γ / (1 - γ))))).prod
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  let m n := n + 2
  let L n := K (m n)
  let N n := m n - L n
  let A n := L n + 1
  let w n := LongCycleFactorization.rows (N n) (A n)
  let Db n := Dbullet (m n) (L n)
  let Dc n := Dcirc (m n) (L n)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hp n : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1) :=
    twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos (hLm n))
  have hdb : ∀ᶠ n in atTop, 0 < Db n := Eventually.of_forall fun n => by
    have hn := Nat.sub_pos_of_lt (hLm n)
    exact Real.sqrt_pos.mpr (mul_pos (variance_pos (parameter_pos hn (Nat.succ_pos _) .even)
      (parameter_lt_one hn (Nat.succ_pos _) .even)) (by exact_mod_cast hn))
  have hb : Tendsto (fun n => jointBridgeLaw w N A Db Dc n (Nat.sub_pos_of_lt (hLm n)) (hp n))
      atTop (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
    apply (hbridge.comp hm).congr
    intro n
    change paperCenteredBridgeLaw (m n) (L n) (Db n) (Dc n) = _
    erw [paperCenteredBridgeLaw, dite_eq_left (hLm n)]
    apply ProbabilityMeasure.toMeasure_injective
    rw [jointBridgeLaw_eq_map, jointBridgeLaw_eq_map]
    rfl
  have hα := LongCycleFactorization.tendsto_alpha m L hm (hratio.comp hm) hγ0 hγ1
  rw [LongCycleFactorization.alpha_eq hγ0 hγ1] at hα
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply (ordinaryJointClock_tendsto w N A L Db Dc _ (fun n => Nat.sub_pos_of_lt (hLm n))
    hp (Eventually.of_forall fun _ => rfl) (count_to_top hγ0 hm (hratio.comp hm))
    hdb (bulk_Dbullet_div m L hLm hm hγ0 hγ1 (hratio.comp hm)) hb hα).congr
  intro n
  erw [paperBridgePathClockLaw, dite_eq_left (hLm n)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ordinaryResidualClockLaw_eq_map, ordinaryResidualClockLaw_eq_map]
  rfl

/-- Corrected Corollary 4.14. -/
theorem corollary4_14 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperBridgePathClockLaw n (K n)) atTop
      (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath (Real.sqrt (γ / (1 - γ))))).prod
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  rcases hγ0.eq_or_lt with rfl | hγ
  · simpa only [zero_div, Real.sqrt_zero] using N10.corollary4_14_zero K hK hsqrt hratio
  · exact N10.corollary4_14_of_centered_bridge K hK hγ hγ1 hratio
      (lemma4_13 K hK hγ.le hγ1 hsqrt hratio)

/-- For one component, the remainder in Lemma 4.16(iii) is the zero pair. -/
theorem N10.paperForestRemainderLaw_one (n K i₀ : ℕ) :
    paperForestRemainderLaw n K 1 i₀ = diracProba (0, 0) := by
  by_cases h : 0 < orderedBlackForestNormalizer (paperOffspringWeights n K) 1
      (n - K - 1) (K + 1 - i₀)
  · erw [paperForestRemainderLaw, dite_eq_left h, dite_eq_left Nat.one_pos]
    apply ProbabilityMeasure.toMeasure_injective
    change (PMF.map _ (orderedBlackForestPMF _ 1 _ _ h)).toMeasure = Measure.dirac (0, 0)
    have hF (f : OrderedBlackForest 1 (n - K - 1) (K + 1 - i₀)) :
        ofLex (Finset.univ.inf' (⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩)
          (fun i : Fin 1 => toLex (K + 1 - i₀ - (f.1 i).2.1.1, n - K - 1 - (f.1 i).1.1))) =
          (0, 0) := by
      have hb : (f.1 0).1.1 = n - K - 1 := by simpa using f.2.1
      have hw : (f.1 0).2.1.1 = K + 1 - i₀ := by simpa using f.2.2
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp
      simp only [hu, Finset.inf'_singleton, hw, hb, Nat.sub_self]
      rfl
    have he : (fun f : OrderedBlackForest 1 (n - K - 1) (K + 1 - i₀) =>
        ofLex (Finset.univ.inf' (⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩)
          (fun i : Fin 1 => toLex (K + 1 - i₀ - (f.1 i).2.1.1, n - K - 1 - (f.1 i).1.1)))) =
        fun _ => (0, 0) := funext hF
    let _ : MeasurableSpace (OrderedBlackForest 1 (n - K - 1) (K + 1 - i₀)) := ⊤
    rw [he, ← PMF.toMeasure_map _ _ measurable_const, Measure.map_const, measure_univ, one_smul]
  · erw [paperForestRemainderLaw, dite_eq_right h]
    rfl

/-- Lemma 4.16(iii). -/
theorem lemma4_16_iii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (k i₀ : ℕ) (hk : 1 ≤ k) :
    ∃ law : ProbabilityMeasure (ℕ × ℕ),
      Tendsto (fun n => paperForestRemainderLaw n (K n) k i₀) atTop (𝓝 law) := by
  classical
  by_cases hk1 : k = 1
  · subst k
    exact ⟨diracProba (0, 0), tendsto_const_nhds.congr
      (fun n => (N10.paperForestRemainderLaw_one n (K n) i₀).symm)⟩
  let m n := n + 2
  let L n := K (m n)
  let N n := m n - L n
  let M n := L n + 1 - i₀
  let m' n := N n + M n
  let w n := LongCycleFactorization.rows (N n) (M n + 1)
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hr := hratio.comp hm
  obtain ⟨hNm, hAm⟩ := positive_count_limits m L hLm hm hr
  have hNm' : Tendsto (fun n => (N n : ℝ) / m n) atTop (𝓝 (1 - γ)) := by
    simpa only [Nat.sub_zero] using hNm 0
  have hMM : Tendsto (fun n => (M n : ℝ) / m n) atTop (𝓝 γ) := hAm i₀
  have hNtop := count_to_top (sub_pos.mpr hγ1) hm hNm'
  have hMtop : Tendsto M atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [((prefix_tendsto K hsqrt).comp hm).eventually_ge_atTop (b + i₀)] with n hn
    dsimp [M, L] at *
    omega
  have hmt : Tendsto (fun n => (m' n : ℝ) / m n) atTop (𝓝 1) := by
    have h := hNm'.add hMM
    rw [sub_add_cancel] at h
    simpa only [m', Nat.cast_add, add_div] using h
  have hm' : Tendsto m' atTop atTop := count_to_top one_pos hm hmt
  have hr' : Tendsto (fun n => (M n : ℝ) / m' n) atTop (𝓝 γ) := by
    have h := hMM.div hmt one_ne_zero
    rw [div_one] at h
    exact h.congr fun n =>
      div_div_div_cancel_right₀ (by exact_mod_cast (Nat.zero_lt_of_lt (hLm n)).ne') _ _
  have hNpos n : 0 < N n := Nat.sub_pos_of_lt (hLm n)
  have hMlt n : M n < m' n := by dsimp [m']; have := hNpos n; omega
  have hN' n : m' n - M n = N n := Nat.add_sub_cancel _ _
  have hw n : 0 < rootCountNormalizer (Function.update (w n) .even (degreeShift (w n .even)))
      (w n) .even (N n) (M n + 1) := by
    simpa only [hN'] using LongCycleFactorization.rootCountNormalizer_pos (hMlt n)
  let S := (ℕ × ℕ) × (ℕ × ℕ)
  let p n : PMF S := rootConditioningSummaryLaw (w n) (N n) (M n + 1) (hw n)
  let f := rootSummaryLimitMass (limitingRows γ) γ
  have hwp c i : 0 < limitingRows γ c i := LongCycleFactorization.row_pos
    (parameter_limit_bounds hγ0 hγ1 c).1 i
  have hweights c : (∑' i, (limitingRows γ c i : ℝ≥0∞)) = 1 :=
    row_prob _ (parameter_limit_bounds hγ0 hγ1 c).2
  have hmean := LongCycleFactorization.limitingRows_mean hγ0 hγ1
  have hsum : ∑' x, f x = 1 :=
    rootSummaryLimitMass_sum (limitingRows γ) γ hγ0 hγ1 hwp hweights hmean.1 hmean.2
  let P : PMF S := ⟨f, ENNReal.summable.hasSum_iff.mpr hsum⟩
  have hatom (s : S) : Tendsto (fun n => p n s) atTop (𝓝 (P s)) := by
    have hrows : ∀ c i, Tendsto (fun n => w n c i) atTop (𝓝 (limitingRows γ c i)) := fun c i => by
      simpa only [hN'] using LongCycleFactorization.tendsto_rows_of_ratio m' M hm' hr' hγ0 hγ1 c i
    have hrat := ordinary_shifted_ratio m' M hMlt hm' hγ0 hγ1 hr'
    have h := rootConditioningSummaryLaw_tendsto_apply
      (fun n => LongCycleFactorization.rows (m' n - M n) (M n + 1)) (limitingRows γ)
      m' M γ hm' hγ0 hγ1 hr' (fun n => LongCycleFactorization.rootCountNormalizer_pos (hMlt n))
      (by simpa only [hN'] using hrows) hrat s
    change Tendsto (fun n => rootConditioningSummaryLaw (w n) (N n) (M n + 1) (hw n) s)
      atTop (𝓝 (f s))
    simpa only [hN', w, f] using h
  let q n : PMF (ℕ × ℕ) :=
    if h : 0 < orderedBlackForestNormalizer (w n) k (N n - 1) (M n) then
      (orderedBlackForestPMF (w n) k (N n - 1) (M n) h).map (N10.forestRemainder hk)
    else PMF.pure (0,0)
  have hrowpos n c j : 0 < w n c j := LongCycleFactorization.row_pos
    (parameter_pos (hNpos n) (Nat.succ_pos (M n)) c) j
  have hcell : ∀ᶠ n in atTop, 0 < orderedBlackForestNormalizer (w n) k (N n - 1) (M n) := by
    filter_upwards [hNtop.eventually_ge_atTop (k + 1), hMtop.eventually_gt_atTop 0] with n hn ha
    exact N10.orderedForest_pos (hrowpos n) hk (by omega) ha
  have hcond : ∀ᶠ n in atTop, ∀ r, p n ((1, k), r) = ((p n).map Prod.fst) (1, k) * q n r := by
    filter_upwards [hcell] with n hn r
    simp only [q, dite_eq_left hn]
    exact N10.forestRemainder_cond_atom (w n) (N n) (M n + 1) 1 k hk (hw n) hn r
  let Q : ProbabilityMeasure S := ⟨P.toMeasure, inferInstance⟩
  have hQ : Tendsto (β := ProbabilityMeasure S) (fun n => ⟨(p n).toMeasure, inferInstance⟩)
      atTop (𝓝 Q) := N10.tendsto_discrete_pmf p P hatom
  let E : Set S := Prod.fst ⁻¹' {(1, k)}
  have hQroot : Tendsto (fun n => ((p n).map Prod.fst) (1, k)) atTop (𝓝 ((Q : Measure S) E)) := by
    apply (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ
      (E := E) (by simp)).congr
    intro n
    change (p n).toMeasure E = ((p n).map Prod.fst) (1, k)
    rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← PMF.toMeasure_map _ _ measurable_fst, Measure.map_apply measurable_fst
        (measurableSet_singleton _)]
  let d n := countNormalizer (w n) .even (N n - 1 - (k - 1)) (M n)
  let Z n := rootCountNormalizer (Function.update (w n) .even (degreeShift (w n .even)))
    (w n) .even (N n) (M n + 1)
  have hrat : Tendsto (fun n => (d n : ℝ) / Z n) atTop (𝓝 γ) := by
    simpa only [paperShiftedCountMass, paperOffspringWeights, hN', Nat.add_sub_cancel, Nat.sub_zero] using
      ordinary_shifted_ratio m' M hMlt hm' hγ0 hγ1 hr' 1 0 (k - 1)
  have htRow c i : Tendsto (fun n => (w n c i : ℝ)) atTop (𝓝 (limitingRows γ c i : ℝ)) :=
    NNReal.tendsto_coe.mpr (by simpa only [hN'] using
      LongCycleFactorization.tendsto_rows_of_ratio m' M hm' hr' hγ0 hγ1 c i)
  let l := (limitingRows γ .even 0 : ℝ) * (limitingRows γ .odd k : ℝ) *
    (limitingRows γ .even 0 : ℝ) ^ (k - 1) * γ
  have hl : 0 < l := mul_pos
    (mul_pos (mul_pos (by exact_mod_cast hwp .even 0) (by exact_mod_cast hwp .odd k))
      (pow_pos (by exact_mod_cast hwp .even 0) _)) hγ0
  have hlow := ENNReal.tendsto_ofReal
    ((((htRow .even 0).mul (htRow .odd k)).mul ((htRow .even 0).pow (k - 1))).mul hrat)
  have hpos : 0 < (Q : Measure S) E := by
    apply (ENNReal.ofReal_pos.mpr hl).trans_le
    apply le_of_tendsto_of_tendsto hlow hQroot
    filter_upwards [hNtop.eventually_ge_atTop k] with n hn
    have h := N10.one_white_root_mass_lower (w n) (N n) (M n + 1) k hk hn (by omega) (hw n)
    have h' : (↑(w n .even 0 * w n .odd k * w n .even 0 ^ (k - 1) * d n) : ℝ≥0∞) /
        (Z n : ℝ≥0∞) ≤ ((p n).map Prod.fst) (1, k) := h
    rw [← ENNReal.coe_div (hw n).ne', ← ENNReal.ofReal_coe_nnreal] at h'
    push_cast at h'
    exact h'.trans_eq' (congrArg ENNReal.ofReal (by ring))
  obtain ⟨law, hlaw⟩ := N10.tendsto_discrete_conditional p q Q hQ (1, k) hpos hcond
  refine ⟨law, (tendsto_add_atTop_iff_nat 2).mp (hlaw.congr' ?_)⟩
  filter_upwards [hcell] with n hn
  let u := parameter (N n) (M n + 1)
  let v := parameter (N n) (L n + 1)
  let c i := Real.toNNReal (Real.exp ((u i : ℝ) - v i))
  let d i := Real.toNNReal (((v i : ℝ) * Real.exp (-(v i : ℝ))) /
    ((u i : ℝ) * Real.exp (-(u i : ℝ))))
  have hu i := parameter_pos (hNpos n) (Nat.succ_pos (M n)) i
  have hv i := parameter_pos (hNpos n) (Nat.succ_pos (L n)) i
  have hc i : 0 < c i := Real.toNNReal_pos.mpr (Real.exp_pos _)
  have hd i : 0 < d i := Real.toNNReal_pos.mpr
    (div_pos (mul_pos (by exact_mod_cast hv i) (Real.exp_pos _))
      (mul_pos (by exact_mod_cast hu i) (Real.exp_pos _)))
  have he : paperOffspringWeights (m n) (L n) = twoTypeTilt (w n) c d := by
    funext i
    exact row_eq_tilt (hv i) (hu i)
  obtain ⟨ht, ht'⟩ := N10.orderedForest_tilt (w n) c d hc hd k (N n - 1) (M n) hn
  have hpaper : 0 < orderedBlackForestNormalizer
      (paperOffspringWeights (m n) (L n)) k (N n - 1) (M n) := he.symm ▸ ht
  change (⟨(q n).toMeasure, inferInstance⟩ : ProbabilityMeasure (ℕ × ℕ)) =
    paperForestRemainderLaw (m n) (L n) k i₀
  apply ProbabilityMeasure.toMeasure_injective
  change (q n).toMeasure = (paperForestRemainderLaw (m n) (L n) k i₀ : Measure (ℕ × ℕ))
  simp only [q, dite_eq_left hn]
  erw [paperForestRemainderLaw, dite_eq_left hpaper, dite_eq_left hk]
  change ((orderedBlackForestPMF (w n) k (N n - 1) (M n) hn).map
    (N10.forestRemainder hk)).toMeasure =
      ((orderedBlackForestPMF (paperOffspringWeights (m n) (L n)) k (N n - 1) (M n) hpaper).map
        (N10.forestRemainder hk)).toMeasure
  have hp :
      orderedBlackForestPMF (paperOffspringWeights (m n) (L n)) k (N n - 1) (M n) hpaper =
      orderedBlackForestPMF (twoTypeTilt (w n) c d) k (N n - 1) (M n) ht := by
    congr 1
  rw [hp, ht']

private theorem scaled_blackResidualPath (t : BGW.PlaneTree) (c B : ℝ) (hc : c ≠ 0) :
    mulPath c⁻¹ (blackResidualPath t B) = blackResidualPath t (c * B) := by
  let x := blackIncrements t
  change mulPath c⁻¹ (stepPath x B) = stepPath x (c * B)
  apply BGW.Skorokhod.ext
  intro s
  change c⁻¹ * (((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B) =
    ((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / (c * B)
  by_cases hB : B = 0
  · simp [hB]
  · field_simp

private theorem proposition4_8_pos (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperTreePathLaw (paperShiftedTreeLaw n (K n))
      ((1 / Real.sqrt (1 - γ)) * paperWhiteScale n (K n))) atTop (𝓝 brownianExcursionLaw) := by
  let m n := n + 2
  let L n := K (m n)
  let N n := m n - L n
  let A n := L n + 1
  let w n := LongCycleFactorization.rows (N n) (A n)
  let B n := Dcirc (m n) (L n)
  let c := LongCycleFactorization.BrownianScaleFactor γ
  have hc : 0 < c := by unfold c LongCycleFactorization.BrownianScaleFactor; positivity
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 2
  have hLm := prefix_lt K hK
  have hr := hratio.comp hm
  have hL n : 0 < L n := (hK (n + 2) (by omega)).1
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hLm n)
  have hB n : 0 < B n := Real.sqrt_pos.mpr (mul_pos
    (variance_pos (parameter_pos (hN n) (Nat.succ_pos (L n)) .odd)
      (parameter_lt_one (hN n) (Nat.succ_pos (L n)) .odd)) (by exact_mod_cast hL n))
  have hNt := count_to_top (sub_pos.mpr hγ1) hm
    (by simpa only [Nat.sub_zero] using (positive_count_limits m L hLm hm hr).1 0)
  have hBt : Tendsto B atTop atTop := by
    have hp := N6.parameter_tendsto m L hLm hm hγ0 hγ1 hr .odd
    have hq := parameter_limit_bounds hγ0 hγ1 .odd
    have hV := rowVariance_tendsto (fun n =>
      parameter_lt_one (hN n) (Nat.succ_pos (L n)) .odd) hq.2 hp
    exact Real.tendsto_sqrt_atTop.comp
      (hV.pos_mul_atTop (variance_pos hq.1 hq.2)
        (tendsto_natCast_atTop_atTop.comp (count_to_top hγ0 hm hr)))
  have hp n := LongCycleFactorization.rootCountNormalizer_pos (hLm n)
  have hgraft := N10.tendsto_shifted_tree_path w N A B hp
    (ordinaryExcursionLimitLaw (LongCycleFactorization.alpha γ)) hNt hBt
    (fun C => by
      obtain ⟨n₀, hcell, hl⟩ :=
        LongCycleFactorization.tendsto_ordinaryResidualPathLaw_boundedCell m L hm hr hγ0 hγ1 C
      refine ⟨n₀, hcell, ?_⟩
      intro a U V ha hU hV
      apply (hl a U V ha hU hV).1.congr
      intro n
      apply ProbabilityMeasure.toMeasure_injective
      exact ordinaryResidualPathLaw_eq_map _ _ _ _ _ (hB n))
    (fun ε hε => LongCycleFactorization.shiftedRootData_tight m L hLm hm hr hγ0 hγ1 hε)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hgraft
    (f := mulPath c⁻¹)
    (D.continuous_postcomp (⟨fun x => c⁻¹ * x, continuous_const.mul continuous_id⟩ : C(ℝ, ℝ)))
  have hexc : (ordinaryExcursionLimitLaw (LongCycleFactorization.alpha γ)).map (mulPath c⁻¹) =
      brownianExcursionLaw := by
    change (brownianExcursionLaw.map (mulPath c)).map (mulPath c⁻¹) = _
    have hid : mulPath c⁻¹ ∘ mulPath c = (id : D 1 ℝ → D 1 ℝ) := by
      funext f
      apply BGW.Skorokhod.ext
      intro t
      change c⁻¹ * (c * f t) = f t
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_mulPath _) (measurable_mulPath _), hid, Measure.map_id]
  rw [hexc] at hmap
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply hmap.congr
  intro n
  have hscale : c = 1 / Real.sqrt (1 - γ) :=
    LongCycleFactorization.BrownianScaleFactor_eq hγ0 hγ1
  let _ : MeasurableSpace (CountCell .even (N n) (A n)) := ⊤
  let p := LongCycleFactorization.shiftedRootCountLaw (m n) (L n) (hLm n)
  have hpaper : paperShiftedTreeLaw (m n) (L n) = p.map (fun t => t.1.tree) := by
    erw [paperShiftedTreeLaw, dite_eq_left (hLm n)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (mulPath c⁻¹) (Measure.map
    (fun t => blackResidualPath t.1.tree (B n)) p.toMeasure) =
      ((paperShiftedTreeLaw (m n) (L n)).map
        (fun t => blackResidualPath t ((1 / Real.sqrt (1 - γ)) * B n))).toMeasure
  rw [Measure.map_map (measurable_mulPath _) Measurable.of_discrete, hpaper, PMF.map_comp,
    ← hscale, ← PMF.toMeasure_map _ _ Measurable.of_discrete]
  apply Measure.map_congr
  exact Eventually.of_forall fun t => scaled_blackResidualPath t.1.tree c (B n) hc.ne'

/-- Corrected Proposition 4.8. -/
theorem proposition4_8 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperTreePathLaw (paperShiftedTreeLaw n (K n))
      ((1 / Real.sqrt (1 - γ)) * paperWhiteScale n (K n))) atTop (𝓝 brownianExcursionLaw) ∧
    (0 < γ → ∀ ε > (0 : ℝ),
      Tendsto (fun n => paperTreeProbability (paperShiftedTreeLaw n (K n))
        {t | ε ≤ whiteChildPrefixClockError t (K n)}) atTop (𝓝 0) ∧
      Tendsto (fun n => paperShiftedCornerTail n (K n) ε) atTop (𝓝 0)) := by
  rcases hγ0.eq_or_lt with rfl | hγ
  · refine ⟨?_, fun h => (lt_irrefl _ h).elim⟩
    simpa only [sub_zero, Real.sqrt_one, div_one, one_mul] using
      N10.proposition4_8_zero K hK hsqrt hratio
  · exact ⟨proposition4_8_pos K hK hγ hγ1 hratio,
      fun _ => N10.proposition4_8_tails K hK hγ hγ1 hsqrt hratio⟩

end MinimalFactorizationsLongCycle.Proofs
