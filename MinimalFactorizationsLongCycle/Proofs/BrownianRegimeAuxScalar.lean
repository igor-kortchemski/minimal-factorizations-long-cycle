/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.JointBridgeLimit
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian
public import BGW.StableTrees.StableProcessLimits
public import BGW.Skorokhod.PathWindowInf
public import BGW.Skorokhod.Scaling
public import BGW.Multitype.TwoType.BorelOffspringRows

/-!
# Scalar limits for the Brownian regime

The bulk Gaussian limits apply along varying lengths by extending an increasing subsequence
of row lengths. The white walk uses twice its row length and then changes the time interval
from the unit interval to `[0,2]`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Skorokhod BGW.ContinuumTrees.BrownianD BGW.StableTrees
local notation "rowVariance" => BGW.Multitype.TwoType.LongCycleFactorization.variance

open BGW.Multitype.TwoType.LongCycleFactorization (row rowPMF rowPMF_apply rowPMF_mean row_pos
  coe_row row_prob variance_pos variance_eq)
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace MinimalFactorizationsLongCycle.Proofs.N10

/-- The tree kernel `(k+1)^k/(k+1)!`, including its value at zero. -/
private noncomputable def kernel (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ k / (k + 1).factorial
/-- The exponential-tilt parameter `p * exp (-p)`. -/
private noncomputable def tilt (p : ℝ≥0) : ℝ := p * Real.exp (-(p : ℝ))

private theorem tilt_pos {p : ℝ≥0} (hp : 0 < p) : 0 < tilt p := by
  unfold tilt
  positivity
private theorem tilt_exp_lt_one {p : ℝ≥0} (hp : p < 1) :
    tilt p * Real.exp 1 < 1 := by
  have hp' : (p : ℝ) < 1 := by exact_mod_cast hp
  have h := Real.add_one_lt_exp (x := (p : ℝ) - 1) (sub_ne_zero.mpr hp'.ne)
  have he : (p : ℝ) < Real.exp ((p : ℝ) - 1) := by linarith
  rw [tilt, mul_assoc, ← Real.exp_add, show -(p : ℝ) + 1 = -((p : ℝ) - 1) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).2 he
private theorem kernel_le_exp (k : ℕ) : kernel k ≤ Real.exp ((k : ℝ) + 1) := by
  unfold kernel
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ) + 1) (by positivity) k
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) h
  have hfac : (0 : ℝ) ≤ k.factorial := by positivity
  nlinarith
private theorem row_le_geom (p : ℝ≥0) (k : ℕ) :
    (row p k : ℝ) ≤ Real.exp 1 * (tilt p * Real.exp 1) ^ k := by
  have he : Real.exp (-(p : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)
  have htilt : 0 ≤ tilt p := by unfold tilt; positivity
  rw [coe_row]
  change Real.exp (-(p : ℝ)) * tilt p ^ k * kernel k ≤ _
  calc
    _ ≤ 1 * tilt p ^ k * kernel k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (pow_nonneg htilt _))
        (by unfold kernel; positivity)
    _ ≤ 1 * tilt p ^ k * Real.exp ((k : ℝ) + 1) := by gcongr; exact kernel_le_exp k
    _ = _ := by
      rw [Real.exp_add, ← mul_one (k : ℝ), Real.exp_nat_mul, mul_pow]
      ring
private theorem continuous_tilt : Continuous tilt := by
  unfold tilt
  fun_prop

private theorem rowPMF_real (p : ℝ≥0) (hp : p < 1) (k : ℕ) :
    (rowPMF p k).toReal = (row p k : ℝ) := by
  rw [rowPMF_apply p hp]
  exact ENNReal.coe_toReal _
private theorem rowPMF_pos {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 < rowPMF p k := by
  rw [rowPMF_apply p hp1]
  exact ENNReal.coe_pos.mpr (row_pos hp0 k)

private theorem row_summable (p : ℝ≥0) (hp : p < 1) :
    Summable (fun k => (row p k : ℝ)) :=
  ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by rw [row_prob p hp]; simp)
private theorem row_exp_summable (p : ℝ≥0) (θ : ℝ)
    (hθ : Real.exp θ * (tilt p * Real.exp 1) < 1) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (row p k : ℝ)) := by
  have hq : 0 ≤ Real.exp θ * (tilt p * Real.exp 1) := by unfold tilt; positivity
  apply ((summable_geometric_of_lt_one hq hθ).mul_left (Real.exp 1)).of_nonneg_of_le
    (fun _ => by positivity)
  intro k
  calc
    _ ≤ Real.exp (θ * (k : ℝ)) * (Real.exp 1 * (tilt p * Real.exp 1) ^ k) :=
      mul_le_mul_of_nonneg_left (row_le_geom p k) (Real.exp_pos _).le
    _ = _ := by rw [mul_comm θ, Real.exp_nat_mul, mul_pow]; ring
private theorem row_hasExp (p : ℝ≥0) (hp : p < 1) :
    ∃ η : ℝ, HasExponentialMomentNeighborhood (rowPMF p) η := by
  have hc : Continuous (fun x : ℝ => Real.exp x * (tilt p * Real.exp 1)) := by fun_prop
  have hsmall : ∀ᶠ x : ℝ in 𝓝 0, Real.exp x * (tilt p * Real.exp 1) < 1 := by
    exact (hc.tendsto 0).eventually_lt_const (by simpa using tilt_exp_lt_one hp)
  rcases Metric.eventually_nhds_iff.mp hsmall with ⟨r, hr, hsmall⟩
  refine ⟨r / 2, half_pos hr, fun θ hθ => ?_⟩
  have hh := hsmall (show dist θ 0 < r by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  simpa only [rowPMF_real p hp] using row_exp_summable p θ hh


private noncomputable def logTilt (p q : ℝ≥0) : ℝ := Real.log (tilt p / tilt q)

private theorem logTilt_tendsto {p : ℕ → ℝ≥0} {q : ℝ≥0}
    (hq : 0 < q) (h : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => logTilt (p n) q) atTop (𝓝 0) := by
  have hq' := (tilt_pos hq).ne'
  have ht := (continuous_tilt.tendsto q).comp h |>.div_const (tilt q)
  rw [div_self hq'] at ht
  simpa [logTilt, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp ht

private theorem row_tilt_term {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    Real.exp (logTilt p q * (k : ℝ)) * (row q k : ℝ) =
      Real.exp ((p : ℝ) - q) * (row p k : ℝ) := by
  rw [coe_row, coe_row, mul_comm (logTilt p q), Real.exp_nat_mul, logTilt,
    Real.exp_log (div_pos (tilt_pos hp) (tilt_pos hq)), Real.exp_sub,
    Real.exp_neg (p : ℝ), ← mul_assoc, div_pow]
  unfold tilt
  field_simp [(tilt_pos hq).ne', Real.exp_ne_zero]
  rw [Real.exp_neg (q : ℝ)]
  field_simp
  rw [Real.exp_neg]
  simp only [div_eq_mul_inv]

private theorem row_tilt_sum {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Summable (fun k : ℕ => Real.exp (logTilt p q * (k : ℝ)) * (rowPMF q k).toReal) := by
  simp_rw [rowPMF_real q hq1, row_tilt_term hp hq]
  exact (row_summable p hp1).mul_left _

private theorem rowPMF_eq_tilt {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) :
    rowPMF p = tiltedStepLaw (rowPMF q) (logTilt p q) (row_tilt_sum hp hq hp1 hq1) := by
  ext k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [tiltedStepLaw_apply_toReal, rowPMF_real p hp1, rowPMF_real q hq1,
    row_tilt_term hp hq, tiltMass]
  simp_rw [rowPMF_real q hq1, row_tilt_term hp hq, tsum_mul_left]
  have h : ∑' j, (row p j : ℝ) = 1 := by
    have he := congrArg ENNReal.toReal (row_prob p hp1)
    simpa only [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top),
      ENNReal.coe_toReal] using he
  rw [h, mul_one, mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

private theorem tiltedStepLaw_congr_angle (μ : PMF ℕ) {x y : ℝ} (h : x = y)
    (hx : Summable (fun k : ℕ => Real.exp (x * (k : ℝ)) * (μ k).toReal))
    (hy : Summable (fun k : ℕ => Real.exp (y * (k : ℝ)) * (μ k).toReal)) :
    tiltedStepLaw μ x hx = tiltedStepLaw μ y hy := by
  subst y
  rfl

private theorem tendsto_floor_mean_endpoint (μ : PMF ℕ) (hmean : 0 ≤ stepMean μ) :
    Tendsto (fun n : ℕ => (((⌊(n : ℝ) * stepMean μ⌋₊ : ℕ) : ℝ) -
      (n : ℝ) * stepMean μ) / Real.sqrt n) atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n => (((⌊(n : ℝ) * stepMean μ⌋₊ : ℕ) : ℝ) -
    (n : ℝ) * stepMean μ) / Real.sqrt n
  have hinv : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hbound (n : ℕ) : |F n| ≤ 1 / Real.sqrt n := by
    have hx : 0 ≤ (n : ℝ) * stepMean μ := mul_nonneg (Nat.cast_nonneg _) hmean
    have hl := Nat.floor_le hx
    have hu := Nat.lt_floor_add_one ((n : ℝ) * stepMean μ)
    have ha : |((⌊(n : ℝ) * stepMean μ⌋₊ : ℕ) : ℝ) -
      (n : ℝ) * stepMean μ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    dsimp [F]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _)
  have habs : Tendsto (fun n => |F n|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound hinv
  simpa only [F] using (tendsto_zero_iff_abs_tendsto_zero F).2 habs

private theorem variance_old (p : ℝ≥0) :
    stepVariance (rowPMF p) = rowVariance p := rfl

private theorem row_scale_ratio {ι : Type*} [Preorder ι] (r : ι → ℝ≥0) (q : ℝ≥0)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (_hq0 : 0 < q) (hq1 : q < 1)
    (hr : Tendsto r atTop (𝓝 q)) (J : ι → ℕ) (hJ : Tendsto J atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2) :
    Tendsto (fun n => bulkNorm σ (J n) /
      Real.sqrt (rowVariance (r n) * (J n : ℝ))) atTop (𝓝 1) := by
  have hqR : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hpR : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (q : ℝ)) := NNReal.tendsto_coe.2 hr
  have hden : (1 : ℝ) - q ≠ 0 := by linarith
  have hvlim : Tendsto (fun n => rowVariance (r n)) atTop (𝓝 (rowVariance q)) := by
    have h := hpR.div ((tendsto_const_nhds.sub hpR).pow 3) (pow_ne_zero 3 hden)
    rw [← variance_eq hq1] at h
    apply h.congr'
    filter_upwards with n
    exact (variance_eq (hr1 n)).symm
  have hroot : Real.sqrt (rowVariance q) = σ := by
    rw [← variance_old q, hvar, Real.sqrt_sq hσ.le]
  have hs := hvlim.sqrt
  rw [hroot] at hs
  have h := (tendsto_const_nhds (x := σ)).div hs hσ.ne'
  rw [div_self hσ.ne'] at h
  apply h.congr'
  filter_upwards [hJ.eventually_gt_atTop 0] with n hnJ
  have hnJR : (0 : ℝ) < J n := by exact_mod_cast hnJ
  have hvpos : 0 < rowVariance (r n) := variance_pos (hr0 n) (hr1 n)
  rw [bulkNorm_eq_mul_sqrt hσ,
    Real.sqrt_mul hvpos.le]
  field_simp [hσ.ne', hnJR.ne', (Real.sqrt_pos.mpr hvpos).ne']
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hvpos).ne'

private theorem measurable_movingWalkPath (m : ℕ) (B : ℝ) (n : ℕ) :
    Measurable (movingWalkPath m B n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (movingWalkPath m B n)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
    dense_univ zero_le_one (Set.mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have heval : Measurable (fun ω : ℕ → ℕ => movingWalkPath m B n ω t) := by
    change Measurable (fun ω : ℕ → ℕ =>
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (ω i : ℝ)) / B -
        (m / B) * (t : ℝ))
    fun_prop
  exact heval.comap_le

private theorem continuous_mulPath_T {T : ℝ} (c : ℝ) : Continuous (mulPath (T := T) c) :=
  D.continuous_postcomp ⟨fun x => c * x, continuous_const.mul continuous_id⟩

private theorem measurable_mulPath_T {T : ℝ} (c : ℝ) : Measurable (mulPath (T := T) c) :=
  (D.continuous_postcomp ⟨fun x => c * x, continuous_const.mul continuous_id⟩).measurable

private theorem movingWalkLaw_map_mulPath_aux (ν : ℕ → PMF ℕ) (P : ℕ → ℕ)
    (B B' : ℕ → ℝ)
    (n : ℕ) (hB : B n ≠ 0) :
    (movingWalkLaw ν P B n).map (mulPath (B n / B' n)) = movingWalkLaw ν P B' n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  unfold movingWalkLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_mulPath_T _) (measurable_movingWalkPath (P n) (B n) n)]
  congr 1
  funext ω
  exact (movingWalkPath_eq_mulPath (P n) (B' n) hB n ω).symm

private theorem reindex_rows (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P size : ℕ → ℕ) (hsize : StrictMono size)
    (hend : Tendsto (fun n => ((P n : ℝ) - (size n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (size n)) atTop (𝓝 0)) :
    ∃ (θ : ℕ → ℝ) (E : ℕ → ℕ)
      (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (rowPMF q k).toReal)),
      Tendsto θ atTop (𝓝 0) ∧
      (∀ a, movingStepLaw (rowPMF q) θ hθsum (size a) = rowPMF (p a)) ∧
      (∀ a, E (size a) = P a) ∧
      (∀ n, (¬∃ a, size a = n) → E n = ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊) ∧
      Tendsto (fun n => ((E n : ℝ) - (n : ℝ) *
        stepMean (movingStepLaw (rowPMF q) θ hθsum n)) / Real.sqrt n) atTop (𝓝 0) := by
  let θ := Function.extend size (fun a => logTilt (p a) q) (fun _ => 0)
  let E := Function.extend size P
    (fun n => ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊)
  have hθapp (a : ℕ) : θ (size a) = logTilt (p a) q :=
    hsize.injective.extend_apply _ _ _
  have hEapp (a : ℕ) : E (size a) = P a := hsize.injective.extend_apply _ _ _
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hsmall := logTilt_tendsto hq0 hp
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hsmall e he)
    filter_upwards [eventually_ge_atTop (size a)] with n hn'
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact ha b (hsize.le_iff_le.mp hn')
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h, dist_self]
      exact he
  have hθsum (n : ℕ) : Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) *
      (rowPMF q k).toReal) := by
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact row_tilt_sum (hp0 _) hq0 (hp1 _) hq1
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h]
      simpa only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1,
        ENNReal.coe_toReal] using row_summable q hq1
  have hmoving (a : ℕ) : movingStepLaw (rowPMF q) θ hθsum (size a) =
      rowPMF (p a) := by
    change tiltedStepLaw (rowPMF q) (θ (size a)) (hθsum (size a)) = rowPMF (p a)
    exact (tiltedStepLaw_congr_angle (rowPMF q) (hθapp a) (hθsum (size a))
      (row_tilt_sum (hp0 _) hq0 (hp1 _) hq1)).trans
      (rowPMF_eq_tilt (hp0 _) hq0 (hp1 _) hq1).symm
  have hzero (n : ℕ) (hn : ¬∃ a, size a = n) :
      movingStepLaw (rowPMF q) θ hθsum n = rowPMF q := by
    have hz : θ n = 0 := Function.extend_apply' _ _ _ hn
    change tiltedStepLaw (rowPMF q) (θ n) (hθsum n) = rowPMF q
    exact (tiltedStepLaw_congr_angle (rowPMF q) hz (hθsum n) (by
      simpa only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1] using
        row_summable q hq1)).trans (tiltedStepLaw_zero _ _)
  have hEoutside (n : ℕ) (hn : ¬∃ a, size a = n) :
      E n = ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊ := Function.extend_apply' _ _ _ hn
  have hendRange : Tendsto (fun a => ((E (size a) : ℝ) - (size a : ℝ) *
      stepMean (movingStepLaw (rowPMF q) θ hθsum (size a))) / Real.sqrt (size a))
      atTop (𝓝 0) := by
    apply hend.congr'
    filter_upwards with a
    rw [hEapp a, hmoving a]
  have hendOther := tendsto_floor_mean_endpoint (rowPMF q) (stepMean_nonneg _)
  have hend' : Tendsto (fun n => ((E n : ℝ) - (n : ℝ) *
      stepMean (movingStepLaw (rowPMF q) θ hθsum n)) / Real.sqrt n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hendRange e he)
    filter_upwards [eventually_ge_atTop (size a), Metric.tendsto_nhds.1 hendOther e he]
      with n hn hn'
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      exact ha b (hsize.le_iff_le.mp hn)
    · have hE : E n = ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊ := Function.extend_apply' _ _ _ h
      rw [hE, hzero n h]
      exact hn'
  exact ⟨θ, E, hθsum, hθ, hmoving, hEapp, hEoutside, hend'⟩

private theorem row_movingWalk_scaled (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P J : ℕ → ℕ) (hJ : Tendsto J atTop atTop)
    (hend : Tendsto (fun n => ((P n : ℝ) - (J n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (J n)) atTop (𝓝 0))
    (σ : ℝ) (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2)
    (Δ : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => bulkNorm σ (J n) / (c * Δ n)) atTop (𝓝 1)) :
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (movingWalkPath (P n) (Δ n) (J n))) atTop (𝓝 ((wienerD 1 1).map (mulPath c))) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g, hg, hsize'⟩ := strictMono_subseq_of_tendsto_atTop (hJ.comp hf)
  let j := f ∘ g
  let size := J ∘ j
  have hj : Tendsto j atTop atTop := hf.comp hg.tendsto_atTop
  have hsize : StrictMono size := hsize'
  obtain ⟨θ, E, hθsum, hθ, hmoving, hEapp, _, hend'⟩ :=
    reindex_rows (p ∘ j) q (fun a => hp0 (j a)) (fun a => hp1 (j a)) hq0 hq1
      (hp.comp hj) (P ∘ j) size hsize (hend.comp hj)
  have hbase := movingWalkLaw_tendsto (rowPMF q) θ E (row_hasExp q hq1)
    hθ hθsum hσ hvar hend'
  have hdrift : driftPath (0 / σ) = (id : BGW.Skorokhod.D 1 ℝ → BGW.Skorokhod.D 1 ℝ) := by
    rw [zero_div]
    funext f
    apply BGW.Skorokhod.ext
    intro t
    change f t - 0 * (t : ℝ) = f t
    ring
  rw [hdrift] at hbase
  have hid : (wienerD 1 1).map id = wienerD 1 1 :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hid] at hbase
  have hcomp := hbase.comp hsize.tendsto_atTop
  have hccomp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hcomp (continuous_mulPath_T c)
  have hscale' := hscale.comp hj
  have hmap := tendsto_map_mulPath hccomp hscale'
  refine ⟨g, ?_⟩
  apply hmap.congr'
  filter_upwards [hsize.tendsto_atTop.eventually_gt_atTop 0] with a ha
  have hB : bulkNorm σ (size a) / c ≠ 0 := by
    apply div_ne_zero _ hc.ne'
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < size a := by exact_mod_cast ha
    positivity
  have hB0 : bulkNorm σ (size a) ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < size a := by exact_mod_cast ha
    positivity
  have hs := movingWalkLaw_map_mulPath_aux (movingStepLaw (rowPMF q) θ hθsum) E
    (bulkNorm σ) (fun n => bulkNorm σ n / c) (size a) hB0
  have hratio : bulkNorm σ (size a) / (bulkNorm σ (size a) / c) = c := by
    field_simp
  rw [hratio] at hs
  have hcs := movingWalkLaw_map_mulPath_aux (movingStepLaw (rowPMF q) θ hθsum) E
    (fun n => bulkNorm σ n / c) (fun _ => Δ (j a)) (size a) hB
  rw [← hs] at hcs
  unfold movingWalkLaw at hcs ⊢
  dsimp [Function.comp_def] at hcs ⊢
  rw [hEapp a, hmoving a] at hcs ⊢
  dsimp [Function.comp_def, j, size] at hcs ⊢
  rw [div_div] at hcs
  exact hcs

/-- The endpoint-centered black walk with its row variance scale. -/
theorem row_blackWalk (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (N A : ℕ → ℕ) (hN : ∀ n, 0 < N n) (hNtop : Tendsto N atTop atTop)
    (hmean : ∀ n, stepMean (rowPMF (p n)) = (A n : ℝ) / N n) :
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map (movingWalkPath (A n)
      (Real.sqrt (rowVariance (p n) * (N n : ℝ))) (N n))) atTop (𝓝 (wienerD 1 1)) := by
  let σ := Real.sqrt (rowVariance q)
  have hσ := Real.sqrt_pos.mpr (variance_pos hq0 hq1)
  have hvar : stepVariance (rowPMF q) = σ ^ 2 :=
    (Real.sq_sqrt (variance_pos hq0 hq1).le).symm
  have hend : Tendsto (fun n => ((A n : ℝ) - (N n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (N n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [hmean n, mul_div_cancel₀ _ (by exact_mod_cast (hN n).ne'), sub_self, zero_div]
  have h := row_movingWalk_scaled p q hp0 hp1 hq0 hq1 hp A N hNtop hend σ hσ hvar
    (fun n => Real.sqrt (rowVariance (p n) * (N n : ℝ))) (c := 1) one_pos (by
      simpa only [one_mul] using row_scale_ratio p q hp0 hp1 hq0 hq1 hp N hNtop hσ hvar)
  have hid : mulPath (T := 1) (1 : ℝ) = id := by
    funext f
    ext t
    change 1 * f t = f t
    exact one_mul _
  simpa only [hid, show (wienerD 1 1).map id = wienerD 1 1 from
    ProbabilityMeasure.toMeasure_injective Measure.map_id] using h

private noncomputable def halfTwoPoint (t : Set.Icc (0 : ℝ) 2) : Set.Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, div_nonneg t.2.1 (by norm_num),
    (div_le_iff₀ (by norm_num)).2 (by simpa using t.2.2)⟩

private noncomputable def oneToTwoOrderIso : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 2 where
  toFun t := ⟨2 * (t : ℝ), mul_nonneg (by norm_num) t.2.1,
    by simpa using mul_le_mul_of_nonneg_left t.2.2 (by norm_num : (0 : ℝ) ≤ 2)⟩
  invFun := halfTwoPoint
  left_inv t := Subtype.ext (by dsimp [halfTwoPoint]; ring)
  right_inv t := Subtype.ext (by dsimp [halfTwoPoint]; ring)
  map_rel_iff' {a b} := by
    change 2 * (a : ℝ) ≤ 2 * (b : ℝ) ↔ (a : ℝ) ≤ b
    constructor <;> intro h <;> linarith

private noncomputable def horizonTwoPath (f : BGW.Skorokhod.D 1 ℝ) : BGW.Skorokhod.D 2 ℝ :=
  timeSpaceScale 2 zero_le_one (f, 1, ⟨1 / 2, by norm_num⟩)

private noncomputable def horizonTwoTimeChange (σ : TimeChange 1) : TimeChange 2 :=
  oneToTwoOrderIso.symm.trans (σ.trans oneToTwoOrderIso)

private theorem horizonTwoPath_apply (f : BGW.Skorokhod.D 1 ℝ) (t : Set.Icc (0 : ℝ) 2) :
    horizonTwoPath f t = f (halfTwoPoint t) := by
  unfold horizonTwoPath timeSpaceScale
  change 1 * f _ = f _
  rw [one_mul]
  congr 1
  apply Subtype.ext
  simp only [min_eq_left (by linarith [t.2.2] : (1 / 2 : ℝ) * t ≤ 1), halfTwoPoint]
  ring

private theorem horizonTwoTimeChange_apply (σ : TimeChange 1) (t : Set.Icc (0 : ℝ) 2) :
    (horizonTwoTimeChange σ t : ℝ) = 2 * (σ (halfTwoPoint t) : ℝ) := by
  unfold horizonTwoTimeChange oneToTwoOrderIso halfTwoPoint
  rfl

private theorem continuous_horizonTwoPath : Continuous horizonTwoPath := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, hd, hp⟩ := (tendsto_iff_exists_timeChange (u := id) (f := id f)).mp tendsto_id
  simp only [id_eq] at hd hp
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let τ := fun g : BGW.Skorokhod.D 1 ℝ => horizonTwoTimeChange (σ g)
  have hτ : Tendsto (fun g => ⨆ t, |((τ g t : ℝ)) - t|) (𝓝 f) (𝓝 0) := by
    have hd2 : Tendsto (fun g => 2 * ⨆ t, |((σ g t : ℝ)) - t|) (𝓝 f) (𝓝 0) := by
      simpa only [mul_zero] using hd.const_mul 2
    apply hd2.congr'
    filter_upwards with g
    symm
    apply le_antisymm
    · apply ciSup_le
      intro t
      let s : Set.Icc (0 : ℝ) 1 := ⟨(t : ℝ) / 2, div_nonneg t.2.1 (by norm_num),
        (div_le_iff₀ (by norm_num)).2 (by simpa using t.2.2)⟩
      rw [horizonTwoTimeChange_apply]
      calc
        |2 * (σ g (halfTwoPoint t) : ℝ) - (t : ℝ)| =
            |2 * (σ g s : ℝ) - 2 * s| := congrArg abs (by dsimp [s, halfTwoPoint]; ring)
        _ = 2 * |(σ g s : ℝ) - s| := by
          rw [← mul_sub, abs_mul]
          norm_num
        _ ≤ 2 * ⨆ s : Set.Icc (0 : ℝ) 1, |((σ g s : ℝ)) - s| := by
          gcongr
          exact le_ciSup (bddAbove_displacement zero_le_one (σ g)) s
    · let e := OrderIso.mulLeft₀ (2 : ℝ) (by norm_num)
      change e (⨆ t, |((σ g t : ℝ)) - t|) ≤ _
      rw [e.map_ciSup (bddAbove_displacement zero_le_one (σ g))]
      apply ciSup_le
      intro s
      let t : Set.Icc (0 : ℝ) 2 := ⟨2 * (s : ℝ), mul_nonneg (by norm_num) s.2.1,
        by simpa using mul_le_mul_of_nonneg_left s.2.2 (by norm_num : (0 : ℝ) ≤ 2)⟩
      change 2 * |(σ g s : ℝ) - s| ≤ _
      have hb := le_ciSup_of_le (bddAbove_displacement (by norm_num : 0 ≤ (2 : ℝ)) (τ g)) t
        (show |(τ g t : ℝ) - t| ≤ _ from le_rfl)
      rw [horizonTwoTimeChange_apply] at hb
      dsimp [t, halfTwoPoint] at hb
      simpa [← mul_sub, abs_mul] using hb
  have hp' : Tendsto (fun g => ⨆ t : Set.Icc (0 : ℝ) 2,
      dist (horizonTwoPath g (τ g t)) (horizonTwoPath f t)) (𝓝 f) (𝓝 0) := by
    apply hp.congr'
    filter_upwards with g
    symm
    apply le_antisymm
    · apply ciSup_le
      intro t
      let s : Set.Icc (0 : ℝ) 1 := ⟨(t : ℝ) / 2, div_nonneg t.2.1 (by norm_num),
        (div_le_iff₀ (by norm_num)).2 (by simpa using t.2.2)⟩
      exact le_ciSup_of_le (by
        simpa only [dist_comm] using bddAbove_range_dist f g (σ g)) s (by
        rw [horizonTwoPath_apply, horizonTwoPath_apply]
        have hs : s = halfTwoPoint t := by apply Subtype.ext; rfl
        have ht : halfTwoPoint (τ g t) = σ g s := by
          apply Subtype.ext
          change ((τ g t : ℝ)) / 2 = (σ g s : ℝ)
          rw [horizonTwoTimeChange_apply, ← hs]
          ring
        rw [ht, hs])
    · apply ciSup_le
      intro s
      let t : Set.Icc (0 : ℝ) 2 := ⟨2 * (s : ℝ), mul_nonneg (by norm_num) s.2.1,
        by simpa using mul_le_mul_of_nonneg_left s.2.2 (by norm_num : (0 : ℝ) ≤ 2)⟩
      exact le_ciSup_of_le (by
        simpa only [dist_comm] using
          bddAbove_range_dist (horizonTwoPath f) (horizonTwoPath g) (τ g)) t (by
        rw [horizonTwoPath_apply, horizonTwoPath_apply]
        have hs : s = halfTwoPoint t := by
          apply Subtype.ext
          change (s : ℝ) = (t : ℝ) / 2
          dsimp [t]
          ring
        have ht : halfTwoPoint (τ g t) = σ g s := by
          apply Subtype.ext
          change ((τ g t : ℝ)) / 2 = (σ g s : ℝ)
          rw [horizonTwoTimeChange_apply, ← hs]
          ring
        rw [ht, hs])
  exact (tendsto_iff_exists_timeChange (l := 𝓝 f)
    (u := horizonTwoPath) (f := horizonTwoPath f)).mpr ⟨τ, hτ, hp'⟩

private theorem measurable_horizonTwoPath : Measurable horizonTwoPath :=
  continuous_horizonTwoPath.measurable

private theorem measurable_brownianPath_smul (c : ℝ≥0) (T : ℝ) :
    Measurable (fun ω => (c : ℝ) • brownianPath T ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hτ : Measurable (fun ω : ℝ≥0 → ℝ => brownian ⟨(t : ℝ), t.property.1⟩ ω -
      brownian 0 ω) := by fun_prop
  change Measurable (fun ω => (c : ℝ) * brownianPath T ω t)
  simpa [brownianPath] using hτ.const_mul (c : ℝ)

private theorem wienerD_map_mulPath (c : ℝ≥0) (T : ℝ) :
    (wienerD 1 T).map (mulPath (c : ℝ)) = wienerD c T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [coe_wienerD, coe_wienerD]
  unfold wienerPathLaw
  change Measure.map (mulPath (c : ℝ)) (Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω) gaussianLimit)) =
    Measure.map ofContinuous (Measure.map (fun ω => (c : ℝ) • brownianPath T ω) gaussianLimit)
  rw [Measure.map_map (measurable_mulPath_T _) BGW.Skorokhod.measurable_ofContinuous,
    Measure.map_map ((measurable_mulPath_T _).comp BGW.Skorokhod.measurable_ofContinuous)
      (measurable_brownianPath_smul 1 T),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous (measurable_brownianPath_smul c T)]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  change (c : ℝ) * (((1 : ℝ≥0) : ℝ) * brownianPath T ω t) =
    (c : ℝ) * brownianPath T ω t
  simp

private theorem wienerD_sqrtTwo_map_inv (T : ℝ) :
    (wienerD (NNReal.sqrt 2) T).map (mulPath (Real.sqrt 2)⁻¹) = wienerD 1 T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [coe_wienerD, coe_wienerD]
  unfold wienerPathLaw
  change Measure.map (mulPath (Real.sqrt 2)⁻¹) (Measure.map ofContinuous
      (Measure.map (fun ω => ((NNReal.sqrt 2 : ℝ≥0) : ℝ) • brownianPath T ω)
        gaussianLimit)) =
    Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω) gaussianLimit)
  rw [Measure.map_map (measurable_mulPath_T _) BGW.Skorokhod.measurable_ofContinuous,
    Measure.map_map ((measurable_mulPath_T _).comp BGW.Skorokhod.measurable_ofContinuous)
      (measurable_brownianPath_smul (NNReal.sqrt 2) T),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous (measurable_brownianPath_smul 1 T)]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  change (Real.sqrt 2)⁻¹ * (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * brownianPath T ω t) =
    ((1 : ℝ≥0) : ℝ) * brownianPath T ω t
  rw [Real.coe_sqrt, NNReal.coe_ofNat, NNReal.coe_one, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem half_rpow_neg : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  simp

private noncomputable def stableHorizonTwoPathFrom {T : ℝ} (hT : 0 ≤ T)
    (f : BGW.Skorokhod.D T ℝ) : BGW.Skorokhod.D 2 ℝ :=
  timeSpaceScale 2 hT (f, (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)), ⟨1 / 2, by norm_num⟩)

private noncomputable def stableHorizonTwoPath (f : BGW.Skorokhod.D 1 ℝ) :
    BGW.Skorokhod.D 2 ℝ :=
  stableHorizonTwoPathFrom zero_le_one f

private theorem stableHorizonTwoPath_wiener :
    (wienerD (NNReal.sqrt 2) 1).map stableHorizonTwoPath = wienerD (NNReal.sqrt 2) 2 := by
  have hs : IsStableLevyLaw 2 1 (wienerD (NNReal.sqrt 2) 1) := by
    rw [← stableProcessLaw_two zero_lt_one]
    exact isStableLevyLaw_stableProcessLaw (by norm_num) zero_lt_one
  have he : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hs' : IsStableLevyLaw 2 (1 / 2 * 2) (wienerD (NNReal.sqrt 2) (1 / 2 * 2)) :=
    he.symm ▸ hs
  have hm₀ := hs'.map_timeSpaceScale (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hm := hm₀.unique (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 2)
    (isStableLevyLaw_stableProcessLaw (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 2))
  rw [stableProcessLaw_two (by norm_num : (0 : ℝ) < 2)] at hm
  let Q : ℝ → Prop := fun T => ∀ hT : 0 ≤ T,
    (wienerD (NNReal.sqrt 2) T).map (stableHorizonTwoPathFrom hT) = wienerD (NNReal.sqrt 2) 2
  have hq : Q (1 / 2 * 2) := by
    intro hT
    exact hm
  have hq1 : Q 1 := he ▸ hq
  exact hq1 zero_le_one

private theorem measurable_stableHorizonTwoPath : Measurable stableHorizonTwoPath := by
  have h : stableHorizonTwoPath =
      (mulPath (T := 2) ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ∘ horizonTwoPath := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    simp [stableHorizonTwoPath, stableHorizonTwoPathFrom, horizonTwoPath, timeSpaceScale, mulPath]
  rw [h]
  exact (measurable_mulPath_T _).comp measurable_horizonTwoPath

private theorem horizonTwoPath_wiener :
    (wienerD (NNReal.sqrt 2) 1).map horizonTwoPath = wienerD 1 2 := by
  have hm := congrArg (fun P : ProbabilityMeasure (BGW.Skorokhod.D 2 ℝ) =>
    P.map (mulPath (Real.sqrt 2)⁻¹)) stableHorizonTwoPath_wiener
  rw [wienerD_sqrtTwo_map_inv] at hm
  have hm' := congrArg (fun P : ProbabilityMeasure (BGW.Skorokhod.D 2 ℝ) =>
    (P : Measure (BGW.Skorokhod.D 2 ℝ))) hm
  simp only [ProbabilityMeasure.toMeasure_map] at hm'
  rw [Measure.map_map (measurable_mulPath_T _) measurable_stableHorizonTwoPath] at hm'
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hm']
  apply Measure.map_congr
  filter_upwards with f
  apply BGW.Skorokhod.ext
  intro t
  symm
  change (mulPath (Real.sqrt 2)⁻¹) (stableHorizonTwoPath f) t = horizonTwoPath f t
  rw [horizonTwoPath_apply]
  simp only [mulPath, stableHorizonTwoPath]
  change (Real.sqrt 2)⁻¹ * ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
    f ⟨min ((1 / 2 : ℝ) * (t : ℝ)) 1,
      ⟨le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one, min_le_right _ _⟩⟩) =
      f (halfTwoPoint t)
  have hc : ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) = Real.sqrt 2 := half_rpow_neg
  have harg : (⟨min ((1 / 2 : ℝ) * (t : ℝ)) 1,
      ⟨le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one, min_le_right _ _⟩⟩ :
      Set.Icc (0 : ℝ) 1) = halfTwoPoint t := by
    apply Subtype.ext
    simp only [halfTwoPoint]
    have ht : (1 / 2 : ℝ) * (t : ℝ) ≤ 1 := by nlinarith [t.2.2]
    exact (min_eq_left ht).trans (by ring)
  rw [harg, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]

private theorem movingWalkPath_apply (m n : ℕ) (Δ : ℝ) (ω : ℕ → ℕ)
    (t : Set.Icc (0 : ℝ) 1) :
    movingWalkPath m Δ n ω t =
      BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ /
        Δ -
        (m : ℝ) / Δ * (t : ℝ) := rfl

private theorem movingDrift_apply (m n : ℕ) (Δ μ : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    movingDrift m Δ n μ t =
      BGW.Probability.RealWalk.partialSum (fun _ => μ) ⌊(n : ℝ) * (t : ℝ)⌋₊ / Δ -
        (m : ℝ) / Δ * (t : ℝ) := rfl

private theorem movingDrift_neg_uniform_zero (m J : ℕ → ℕ) (Δ μ : ℕ → ℝ)
    (hJ : Tendsto J atTop atTop) (hΔ : ∀ᶠ n in atTop, 0 < Δ n)
    {L C : ℝ} (hμ : Tendsto μ atTop (𝓝 L))
    (hend : Tendsto (fun n => ((m n : ℝ) - (J n : ℝ) * μ n) /
      Real.sqrt (J n)) atTop (𝓝 0))
    (hscale : Tendsto (fun n => Real.sqrt (J n) / Δ n) atTop (𝓝 C)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |mulPath (-1) (movingDrift (m n) (Δ n) (J n) (μ n)) t - linearPath 0 t| ≤ ε := by
  let e : ℕ → ℝ := fun n => ((m n : ℝ) - (J n : ℝ) * μ n) / Real.sqrt (J n)
  have he : Tendsto e atTop (𝓝 0) := hend
  have hInv : Tendsto (fun n : ℕ => (Real.sqrt (J n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hJ))
  have hsmall : Tendsto (fun n => |μ n| * (Real.sqrt (J n))⁻¹ + |e n|)
      atTop (𝓝 (0 + 0)) := by
    simpa only [mul_zero, abs_zero, add_zero] using (hμ.abs.mul hInv).add he.abs
  have hbound := hsmall.mul hscale
  simp only [zero_add, zero_mul] at hbound
  intro ε hε
  filter_upwards [hbound.eventually (gt_mem_nhds hε), hΔ,
    hJ.eventually_gt_atTop 0] with n hn hΔn hJn
  intro t
  have hJr : (0 : ℝ) < J n := by exact_mod_cast hJn
  have hsqrt : 0 < Real.sqrt (J n) := Real.sqrt_pos.mpr hJr
  have hm : (m n : ℝ) = (J n : ℝ) * μ n + e n * Real.sqrt (J n) := by
    dsimp [e]
    field_simp
    ring
  set K : ℕ := ⌊(J n : ℝ) * (t : ℝ)⌋₊ with hK
  have hKle : (K : ℝ) ≤ (J n : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hKgt : (J n : ℝ) * (t : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hKt : |(K : ℝ) - (J n : ℝ) * (t : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hratio : 0 ≤ Real.sqrt (J n) / Δ n := div_nonneg hsqrt.le hΔn.le
  have hpoint : movingDrift (m n) (Δ n) (J n) (μ n) t =
      (((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n) - e n * (t : ℝ)) *
        (Real.sqrt (J n) / Δ n) := by
    rw [movingDrift_apply, ← hK, hm]
    simp only [BGW.Probability.RealWalk.partialSum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp [hΔn.ne', hsqrt.ne']
    ring
  have hmain : |((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n) -
      e n * (t : ℝ)| ≤ |μ n| / Real.sqrt (J n) + |e n| := by
    calc
      _ ≤ |((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n)| +
          |e n * (t : ℝ)| := abs_sub _ _
      _ = |(K : ℝ) - (J n : ℝ) * (t : ℝ)| * |μ n| / Real.sqrt (J n) +
          |e n| * |(t : ℝ)| := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hsqrt]
      _ ≤ 1 * |μ n| / Real.sqrt (J n) + |e n| * 1 := by
        apply add_le_add
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKt (abs_nonneg _)) hsqrt.le
        · exact mul_le_mul_of_nonneg_left
            (by simpa only [abs_of_nonneg t.2.1] using t.2.2) (abs_nonneg _)
      _ = |μ n| / Real.sqrt (J n) + |e n| := by ring
  change |(-1 : ℝ) * movingDrift (m n) (Δ n) (J n) (μ n) t - 0 * (t : ℝ)| ≤ ε
  rw [neg_one_mul, zero_mul, sub_zero, abs_neg, hpoint, abs_mul,
    abs_of_nonneg hratio]
  calc
    |((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n) - e n * (t : ℝ)| *
        (Real.sqrt (J n) / Δ n) ≤
        (|μ n| / Real.sqrt (J n) + |e n|) * (Real.sqrt (J n) / Δ n) :=
      mul_le_mul_of_nonneg_right hmain hratio
    _ = (|μ n| * (Real.sqrt (J n))⁻¹ + |e n|) * (Real.sqrt (J n) / Δ n) := by
      rw [div_eq_mul_inv]
    _ ≤ ε := hn.le

private theorem row_whiteWalk_at_length (p r : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 q))
    (N A : ℕ → ℕ) (hA : Tendsto A atTop atTop)
    (hmean : ∀ n, stepMean (rowPMF (p n)) = (N n : ℝ) / A n) :
    let Δ : ℕ → ℝ := fun n => Real.sqrt (rowVariance (r n) * (A n : ℝ))
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (fun ω => realStepPath 2 (A n) (Δ n)
        (fun i => (ω i : ℝ) - stepMean (rowPMF (p n))))) atTop (𝓝 (wienerD 1 2)) := by
  dsimp only
  let σ := Real.sqrt (rowVariance q)
  let Δ : ℕ → ℝ := fun n => Real.sqrt (rowVariance (r n) * (A n : ℝ))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (variance_pos hq0 hq1)
  have hvar : stepVariance (rowPMF q) = σ ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos hq0 hq1).le).symm
  have hend : Tendsto (fun n => (((2 * N n : ℕ) : ℝ) - ((2 * A n : ℕ) : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (2 * A n)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [hA.eventually_gt_atTop 0] with n hn
    have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
    rw [hmean n]
    push_cast
    field_simp
    ring
  have hscale0 := row_scale_ratio r q hr0 hr1 hq0 hq1 hr A hA hσ hvar
  have hscale : Tendsto (fun n => bulkNorm σ (2 * A n) / (Real.sqrt 2 * Δ n)) atTop (𝓝 1) := by
    apply hscale0.congr'
    filter_upwards with n
    have hb : bulkNorm σ (2 * A n) = Real.sqrt 2 * bulkNorm σ (A n) := by
      rw [bulkNorm_eq_mul_sqrt hσ, bulkNorm_eq_mul_sqrt hσ, Nat.cast_mul, Nat.cast_ofNat,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hb]
    exact (mul_div_mul_left (bulkNorm σ (A n)) (Δ n)
      (by positivity : Real.sqrt 2 ≠ 0)).symm
  have hlaw : (wienerD 1 1).map (mulPath (Real.sqrt 2)) = wienerD (NNReal.sqrt 2) 1 := by
    simpa only [Real.coe_sqrt, NNReal.coe_ofNat] using wienerD_map_mulPath (NNReal.sqrt 2) 1
  have hwalk := row_movingWalk_scaled p q hp0 hp1 hq0 hq1 hp (fun n => 2 * N n)
    (fun n => 2 * A n) (tendsto_atTop_mono (fun n => by omega) hA)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hend) σ hσ hvar Δ
    (show 0 < Real.sqrt 2 by positivity) hscale
  rw [hlaw] at hwalk
  have hΔ : ∀ᶠ n in atTop, 0 < Δ n := by
    filter_upwards [hA.eventually_gt_atTop 0] with n hn
    have hv : 0 < rowVariance (r n) := variance_pos (hr0 n) (hr1 n)
    have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
    dsimp [Δ]
    positivity
  have hμ : Tendsto (fun n => stepMean (rowPMF (p n))) atTop
      (𝓝 ((q : ℝ) / (1 - q))) := by
    have hpR : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (q : ℝ)) := NNReal.tendsto_coe.2 hp
    have hqR : (1 : ℝ) - q ≠ 0 := by
      have hq' : (q : ℝ) < 1 := by exact_mod_cast hq1
      linarith
    have h := hpR.div (tendsto_const_nhds.sub hpR) hqR
    apply h.congr'
    filter_upwards with n
    exact (rowPMF_mean (p n) (hp1 n)).symm
  have hR : Tendsto (fun n => Real.sqrt (((2 * A n : ℕ) : ℝ)) / Δ n) atTop
      (𝓝 (Real.sqrt 2 / σ)) := by
    have h := hscale.const_mul (Real.sqrt 2 / σ)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hΔ] with n hn
    rw [bulkNorm_eq_mul_sqrt hσ]
    field_simp [hn.ne', hσ.ne', (by positivity : Real.sqrt 2 ≠ 0)]
  let g : ℕ → BGW.Skorokhod.D 1 ℝ := fun n => mulPath (-1)
    (movingDrift (2 * N n) (Δ n) (2 * A n) (stepMean (rowPMF (p n))))
  have hshift := tendsto_map_shiftScale hwalk
    (BGW.ContinuumTrees.BrownianD.ae_mem_range_ofContinuous_wienerD _ 1) (1 : ℝ)
    (g := g) (g₀ := linearPath 0)
    (movingDrift_neg_uniform_zero (fun n => 2 * N n) (fun n => 2 * A n) Δ
      (fun n => stepMean (rowPMF (p n))) (tendsto_atTop_mono (fun n => by omega) hA)
      hΔ hμ (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hend) hR)
  have hid : shiftScale (1 : ℝ) (linearPath 0) = (id : BGW.Skorokhod.D 1 ℝ → _) := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    rw [shiftScale_apply]
    change 1 * f t + 0 * (t : ℝ) = f t
    ring
  have hidlaw : (wienerD (NNReal.sqrt 2) 1).map (shiftScale 1 (linearPath 0)) =
      wienerD (NNReal.sqrt 2) 1 := by
    rw [hid]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [hidlaw] at hshift
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hshift continuous_horizonTwoPath
  rw [horizonTwoPath_wiener] at hmap
  apply hmap.congr'
  filter_upwards [hA.eventually_gt_atTop 0] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_shiftScale _ _) (measurable_movingWalkPath _ _ _),
    Measure.map_map continuous_horizonTwoPath.measurable
      ((measurable_shiftScale _ _).comp (measurable_movingWalkPath _ _ _))]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  have hfloor : ⌊((2 * A n : ℕ) : ℝ) * ((t : ℝ) / 2)⌋₊ = ⌊(A n : ℝ) * t⌋₊ := by
    have he : ((2 * A n : ℕ) : ℝ) * ((t : ℝ) / 2) = (A n : ℝ) * t := by
      push_cast
      ring
    rw [he]
  change horizonTwoPath (shiftScale 1 (g n) (movingWalkPath (2 * N n) (Δ n) (2 * A n) ω)) t = _
  rw [horizonTwoPath_apply, shiftScale_apply, movingWalkPath_apply, realStepPath_apply]
  change 1 * (BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ))
      ⌊((2 * A n : ℕ) : ℝ) * ((halfTwoPoint t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊ / Δ n -
      ((2 * N n : ℕ) : ℝ) / Δ n * ((halfTwoPoint t : Set.Icc (0 : ℝ) 1) : ℝ)) +
      (-1 : ℝ) * movingDrift (2 * N n) (Δ n) (2 * A n) (stepMean (rowPMF (p n)))
        (halfTwoPoint t) = _
  rw [movingDrift_apply]
  rw [show ((halfTwoPoint t : Set.Icc (0 : ℝ) 1) : ℝ) = (t : ℝ) / 2 from rfl]
  rw [hfloor, hmean]
  have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
  have hv : 0 < rowVariance (r n) := variance_pos (hr0 n) (hr1 n)
  have hΔ0 : Δ n ≠ 0 := by dsimp [Δ]; positivity
  simp only [BGW.Probability.RealWalk.partialSum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  simp only [Δ] at hΔ0 ⊢
  field_simp [hΔ0, hAr.ne']
  ring

private noncomputable def rowTiltA (p q : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.exp ((q : ℝ) - p))

private noncomputable def rowTiltB (p q : ℝ≥0) : ℝ≥0 := Real.toNNReal (tilt p / tilt q)

private theorem rowTiltA_pos (p q : ℝ≥0) : 0 < rowTiltA p q := by
  exact Real.toNNReal_pos.mpr (Real.exp_pos _)

private theorem rowTiltB_pos {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) : 0 < rowTiltB p q := by
  exact Real.toNNReal_pos.mpr (div_pos (tilt_pos hp) (tilt_pos hq))

private theorem row_eq_tilt (p q : ℝ≥0) (hp0 : 0 < p) (hq0 : 0 < q) :
    row p = _root_.BGW.Probability.WeightedBridge.tilt (row q) (rowTiltA p q) (rowTiltB p q) := by
  funext k
  apply NNReal.coe_injective
  simp only [_root_.BGW.Probability.WeightedBridge.tilt, coe_row, NNReal.coe_mul, NNReal.coe_pow,
    rowTiltA, rowTiltB,
    Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal _ (div_nonneg (tilt_pos hp0).le (tilt_pos hq0).le)]
  rw [div_pow, Real.exp_sub, Real.exp_neg]
  unfold tilt
  field_simp [(tilt_pos hq0).ne', Real.exp_ne_zero]
  ring_nf
  have he : Real.exp (q : ℝ) * Real.exp (-(q : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    ↑p ^ k * (Real.exp ↑p)⁻¹ ^ k = ↑p ^ k * (Real.exp ↑p)⁻¹ ^ k *
        (Real.exp ↑q * Real.exp (-↑q)) := by rw [he, mul_one]
    _ = ↑p ^ k * Real.exp ↑q * Real.exp (-↑p) ^ k * Real.exp (-↑q) := by
      rw [Real.exp_neg]
      ring_nf
      simp only [Real.exp_neg]
      ac_rfl

private theorem stepWeights_row (p : ℝ≥0) (hp : p < 1) : stepWeights (rowPMF p) = row p := by
  funext k
  simp [stepWeights, rowPMF_apply p hp]

private theorem movingBridgeLaw_row_tilt (p q : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (P : ℕ) (B : ℕ → ℝ) (n : ℕ)
    (hpp : 0 < normalizer (stepWeights (rowPMF p)) n P)
    (hqp : 0 < normalizer (stepWeights (rowPMF q)) n P) :
    movingBridgeLaw (rowPMF p) (fun _ => P) B n hpp =
      movingBridgeLaw (rowPMF q) (fun _ => P) B n hqp := by
  have ha := rowTiltA_pos p q
  have hb := rowTiltB_pos hp0 hq0
  have hw : stepWeights (rowPMF p) = _root_.BGW.Probability.WeightedBridge.tilt
      (stepWeights (rowPMF q))
      (rowTiltA p q) (rowTiltB p q) := by
    rw [stepWeights_row p hp1, stepWeights_row q hq1, row_eq_tilt p q hp0 hq0]
  have hlaw := _root_.BGW.Probability.WeightedBridge.law_tilt
    (stepWeights (rowPMF q)) ha hb n P hqp
  have hpp' : 0 < normalizer
      (_root_.BGW.Probability.WeightedBridge.tilt (stepWeights (rowPMF q))
        (rowTiltA p q) (rowTiltB p q)) n P := by
    rw [← hw]
    exact hpp
  have hlaw0 : law (stepWeights (rowPMF p)) n P hpp = law
      (_root_.BGW.Probability.WeightedBridge.tilt (stepWeights (rowPMF q))
        (rowTiltA p q) (rowTiltB p q)) n P hpp' := by
    congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingBridgeLaw, hlaw0.trans hlaw]

private theorem movingBridgeLaw_congr_endpoint (μ : PMF ℕ) {m m' : ℕ → ℕ}
    {n : ℕ} (h : m n = m' n) (B : ℕ → ℝ)
    (hp : 0 < normalizer (stepWeights μ) n (m n))
    (hp' : 0 < normalizer (stepWeights μ) n (m' n)) :
    movingBridgeLaw μ m B n hp = movingBridgeLaw μ m' B n hp' := by
  let G : {x : ℕ // 0 < normalizer (stepWeights μ) n x} → ProbabilityMeasure
      (BGW.Skorokhod.D 1 ℝ) := fun a =>
    movingBridgeLaw μ (fun _ => a.1) B n a.2
  have hs : (⟨m n, hp⟩ : {x : ℕ // 0 < normalizer (stepWeights μ) n x}) = ⟨m' n, hp'⟩ :=
    Subtype.ext h
  unfold movingBridgeLaw
  simpa only [G, movingBridgeLaw] using congrArg G hs

private theorem normalizer_row_pos {p : ℝ≥0} (hp : 0 < p) (n k : ℕ) (hn : 0 < n) :
    0 < normalizer (row p) n k := by
  classical
  let x : Bridge n k := ⟨fun i => if i = ⟨0, hn⟩ then k else 0, by simp⟩
  unfold normalizer
  refine Finset.sum_pos' (fun _ _ => zero_le) ⟨x, Finset.mem_univ _, ?_⟩
  exact Finset.prod_pos fun i _ => row_pos hp _

private theorem row_movingBridge_tendsto (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) (σ : ℝ) (hσ : 0 < σ)
    (hvar : stepVariance (rowPMF q) = σ ^ 2) (Δ : ℕ → ℝ)
    (hscale : Tendsto (fun n => bulkNorm σ (J n) / Δ n) atTop (𝓝 1))
    (hend : Tendsto (fun n => ((P n : ℝ) - (J n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (J n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < normalizer (stepWeights (rowPMF (p n))) (J n) (P n)) :
    Tendsto (fun n => movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n)
      (hpos n)) atTop (𝓝 (bridgeD 1)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g, hg, hsize'⟩ := strictMono_subseq_of_tendsto_atTop (hJ.comp hf)
  let j := f ∘ g
  let size := J ∘ j
  have hj : Tendsto j atTop atTop := hf.comp hg.tendsto_atTop
  have hsize : StrictMono size := hsize'
  obtain ⟨θ, E, hθsum, hθ, _, hEapp, hEoutside, hend'⟩ :=
    reindex_rows (p ∘ j) q (fun a => hp0 (j a)) (fun a => hp1 (j a)) hq0 hq1
      (hp.comp hj) (P ∘ j) size hsize (hend.comp hj)
  have hposq (n : ℕ) : 0 < normalizer (stepWeights (rowPMF q)) n (E n) := by
    by_cases h : ∃ a, size a = n
    · obtain ⟨a, rfl⟩ := h
      rw [hEapp]
      have hp' : 0 < normalizer (stepWeights (rowPMF (p (j a)))) (size a) (P (j a)) :=
        hpos (j a)
      rw [stepWeights_row _ (hp1 _), row_eq_tilt (p (j a)) q (hp0 _) hq0] at hp'
      rw [stepWeights_row q hq1]
      exact (normalizer_tilt_pos_iff _ (rowTiltA_pos _ _) (rowTiltB_pos (hp0 _) hq0) _ _).mp hp'
    · have hE := hEoutside n h
      rw [hE, stepWeights_row q hq1]
      by_cases hn : n = 0
      · subst n
        simp
      · exact normalizer_row_pos hq0 _ _ (Nat.pos_of_ne_zero hn)
  have hbase := bulkMovingBridge_tendsto (rowPMF q) θ E
    (ne_of_gt (rowPMF_pos hq0 hq1 0)) (ne_of_gt (rowPMF_pos hq0 hq1 1))
    (row_hasExp q hq1) hθ hθsum hσ hvar hend' hposq
  have hcomp := hbase.comp hsize.tendsto_atTop
  have hscale' := hscale.comp hj
  have hmap := tendsto_map_mulPath hcomp hscale'
  refine ⟨g, ?_⟩
  apply hmap.congr'
  filter_upwards [hsize.tendsto_atTop.eventually_gt_atTop 0] with a ha
  have hB : bulkNorm σ (size a) ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < size a := by exact_mod_cast ha
    positivity
  have hs := movingBridgeLaw_map_mulPath (rowPMF q) E (bulkNorm σ)
    (fun _ => Δ (j a)) (hposq (size a)) hB
  have hEa : E (size a) = P (j a) := hEapp a
  have ht := movingBridgeLaw_row_tilt (p (j a)) q (hp0 _) (hp1 _) hq0 hq1
    (P (j a)) (fun _ => Δ (j a)) (size a)
    (by simpa only [Function.comp_def, size] using hpos (j a))
    (by simpa only [hEa] using hposq (size a))
  dsimp only [Function.comp_def, size] at hs ⊢
  have heq := movingBridgeLaw_congr_endpoint (rowPMF q) (m := E)
    (m' := fun _ => P (j a)) (show E (J (j a)) = P (j a) from hEa)
    (fun _ => Δ (j a)) (hposq (size a)) (by
      exact hEa ▸ hposq (size a))
  exact hs.trans heq |>.trans ht.symm

private noncomputable def negAbsMap : C(ℝ, ℝ) := ⟨fun x => -|x|, by fun_prop⟩

private noncomputable def absWindowSup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (f : BGW.Skorokhod.D 1 ℝ) : ℝ :=
  -windowInf (D.postcomp negAbsMap f) hc0 hc1 le_rfl

private theorem absWindowSup_exceed {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (f : BGW.Skorokhod.D 1 ℝ) (r : ℝ) :
    r < absWindowSup hc0 hc1 f ↔ f ∈ windowExceed c r := by
  let g := D.postcomp negAbsMap f
  let _ : Nonempty (Set.Icc c (1 : ℝ)) := ⟨⟨c, le_rfl, hc1⟩⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ x y : Set.Icc (0 : ℝ) 1, dist (g x) (g y) ≤ C := by
    rw [← Metric.isBounded_range_iff]
    exact isBounded_range g
  let u₀ : Set.Icc (0 : ℝ) 1 := ⟨c, hc0, hc1⟩
  have hb : BddBelow (Set.range fun u : Set.Icc c 1 => g ⟨u, hc0.trans u.2.1,
      u.2.2⟩) := by
    refine ⟨g u₀ - C, ?_⟩
    rintro _ ⟨u, rfl⟩
    have he := hC u₀ ⟨u, hc0.trans u.2.1, u.2.2⟩
    rw [Real.dist_eq, abs_le] at he
    linarith [he.1]
  constructor
  · intro hr
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (show windowInf g hc0 hc1 le_rfl < -r by
      exact lt_neg.mp hr)
    refine ⟨⟨u, hc0.trans u.2.1, u.2.2⟩, u.2.1, ?_⟩
    exact neg_lt_neg_iff.mp hu
  · rintro ⟨t, ht, habs⟩
    apply lt_neg.mpr
    calc
      windowInf g hc0 hc1 le_rfl ≤ g t := by
        let u : Set.Icc c 1 := ⟨t, ht, t.2.2⟩
        exact ciInf_le hb u
      _ < -r := by exact neg_lt_neg habs

private theorem measurable_absWindowSup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Measurable (absWindowSup hc0 hc1) := by
  apply measurable_of_Ioi
  intro r
  change MeasurableSet {f | r < absWindowSup hc0 hc1 f}
  rw [show {f | r < absWindowSup hc0 hc1 f} = windowExceed c r from
    Set.ext fun f => absWindowSup_exceed hc0 hc1 f r]
  exact measurableSet_windowExceed hc0 hc1

private theorem continuousAt_absWindowSup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f : BGW.Skorokhod.D 1 ℝ} (hf : Continuous f) :
    ContinuousAt (absWindowSup hc0 hc1) f := by
  apply ContinuousAt.neg
  have hout := continuousAt_windowInf hc0 hc1 le_rfl (f := D.postcomp negAbsMap f)
    (by
      change ContinuousAt (fun t : Set.Icc (0 : ℝ) 1 => -|f t|) ⟨c, hc0, hc1⟩
      fun_prop)
    (Or.inl rfl)
  exact hout.comp (D.continuous_postcomp negAbsMap).continuousAt

private theorem realStepPath_mulPath_div {T : ℝ} (n : ℕ) (B D : ℝ)
    (hB : B ≠ 0) (hD : D ≠ 0) (ω : ℕ → ℝ) :
    mulPath (B / D) (realStepPath T n B ω) = realStepPath T n D ω := by
  apply BGW.Skorokhod.ext
  intro t
  change (B / D) * (BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / B) =
    BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / D
  field_simp

private theorem tendsto_map_mulPath_of_tendsto {T : ℝ} (hT : 0 ≤ T)
    {P : ℕ → ProbabilityMeasure (BGW.Skorokhod.D T ℝ)}
    {Q : ProbabilityMeasure (BGW.Skorokhod.D T ℝ)} (hP : Tendsto P atTop (𝓝 Q))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun n => (P n).map (mulPath (c n))) atTop (𝓝 Q) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hP
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have ht := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
    (g := fun n ω => mulPath (c n) (X n ω)) (f := Y)
    (fun n => (measurable_mulPath_T (c n)).comp (hXm n)) hYm (by
      filter_upwards [hXY] with ω hω
      exact tendsto_mulPath_one hT hω hc)
  have hleft (n : ℕ) : V.map (fun ω => mulPath (c n) (X n ω)) =
      (P n).map (mulPath (c n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hXlaw n, Measure.map_map (measurable_mulPath_T _) (hXm n)]
    rfl
  have hright : V.map Y = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ← hYlaw]
    rfl
  simpa only [hleft, hright] using ht

/-- Gaussian scale comparison when the length used for the norming is asymptotic
to the length of the walk. -/
theorem row_norm_ratio (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (J L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1)) :
    Tendsto (fun n => bulkNorm (Real.sqrt (rowVariance q)) (J n) /
      Real.sqrt (rowVariance (p n) * (L n : ℝ))) atTop (𝓝 1) := by
  let σ := Real.sqrt (rowVariance q)
  have hσ := Real.sqrt_pos.mpr (variance_pos hq0 hq1)
  have hvar : stepVariance (rowPMF q) = σ ^ 2 :=
    (Real.sq_sqrt (variance_pos hq0 hq1).le).symm
  have h := hJL.sqrt.mul (row_scale_ratio p q hp0 hp1 hq0 hq1 hp L hL hσ hvar)
  rw [Real.sqrt_one, one_mul] at h
  apply h.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have hLr : 0 < (L n : ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_div (Nat.cast_nonneg _), bulkNorm_eq_mul_sqrt hσ, bulkNorm_eq_mul_sqrt hσ]
  field_simp [(Real.sqrt_pos.mpr hLr).ne']

/-- Centered white walk convergence on the doubled time interval at the paper's scale. -/
theorem row_whiteWalk (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (N A K : ℕ → ℕ) (hA : Tendsto A atTop atTop) (hK : Tendsto K atTop atTop)
    (hAK : Tendsto (fun n => (A n : ℝ) / K n) atTop (𝓝 1))
    (hmean : ∀ n, stepMean (rowPMF (p n)) = (N n : ℝ) / A n) :
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map (fun ω =>
      realStepPath 2 (A n) (Real.sqrt (rowVariance (p n) * (K n : ℝ)))
        (fun i => (ω i : ℝ) - stepMean (rowPMF (p n))))) atTop (𝓝 (wienerD 1 2)) := by
  let B n := Real.sqrt (rowVariance (p n) * (A n : ℝ))
  let D n := Real.sqrt (rowVariance (p n) * (K n : ℝ))
  have hscale : Tendsto (fun n => B n / D n) atTop (𝓝 1) := by
    have h := hAK.sqrt
    rw [Real.sqrt_one] at h
    apply h.congr'
    filter_upwards with n
    have hv := variance_pos (hp0 n) (hp1 n)
    dsimp [B, D]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hv.le, Real.sqrt_mul hv.le,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr hv).ne']
  have h := tendsto_map_mulPath_of_tendsto (by norm_num : (0 : ℝ) ≤ 2)
    (row_whiteWalk_at_length p p q hp0 hp1 hp0 hp1 hq0 hq1 hp hp N A hA hmean) hscale
  apply h.congr'
  filter_upwards [hA.eventually_gt_atTop 0, hK.eventually_gt_atTop 0] with n hnA hnK
  have hv := variance_pos (hp0 n) (hp1 n)
  have hb : B n ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hv (by exact_mod_cast hnA))).ne'
  have hd : D n ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hv (by exact_mod_cast hnK))).ne'
  have hctr : Measurable (fun ω : ℕ → ℕ => fun i => (ω i : ℝ) -
      stepMean (rowPMF (p n))) := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean (rowPMF (p n)))).comp
      (measurable_pi_apply i)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  have hstep : Measurable (fun ω : ℕ → ℕ => realStepPath 2 (A n)
      (Real.sqrt (rowVariance (p n) * (A n : ℝ)))
      (fun i => (ω i : ℝ) - stepMean (rowPMF (p n)))) :=
    (measurable_realStepPath 2 (A n) _).comp hctr
  rw [Measure.map_map (measurable_mulPath_T _) hstep]
  apply Measure.map_congr
  exact Eventually.of_forall fun ω => realStepPath_mulPath_div (A n) (B n) (D n) hb hd _

/-- Terminal-window control for an endpoint-conditioned Borel row at a scale
asymptotic to the Gaussian bulk normalization. -/
theorem row_bridge_terminal (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) (Δ : ℕ → ℝ)
    (hscale : Tendsto (fun n => bulkNorm (Real.sqrt (rowVariance q)) (J n) / Δ n) atTop (𝓝 1))
    (hend : Tendsto (fun n => ((P n : ℝ) - (J n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (J n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < normalizer (stepWeights (rowPMF (p n))) (J n) (P n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n) (hpos n) :
        Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let L n := movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n) (hpos n)
  have hv := variance_pos hq0 hq1
  have hlim := row_movingBridge_tendsto p q hp0 hp1 hq0 hq1 hp P J hJ _
    (Real.sqrt_pos.mpr hv) (Real.sq_sqrt hv.le).symm Δ hscale hend hpos
  obtain ⟨δ, hδ, hsmall⟩ := brownianBridge_terminalWindow (half_pos hε) hη
  have hc0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2.le
  have hc1 : 1 - δ ≤ 1 := sub_le_self _ hδ.1.le
  let F := absWindowSup hc0 hc1
  have hF : Measurable F := measurable_absWindowSup hc0 hc1
  have ht := BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (h := F) (fun _ => hF.aemeasurable) (by
      filter_upwards [ae_mem_range_ofContinuous_bridgeD 1] with f hf
      obtain ⟨g, rfl⟩ := hf
      exact continuousAt_absWindowSup hc0 hc1 g.continuous)
  have hpre :
      F ⁻¹' Ici ε ⊆ windowExceed (1 - δ) (ε / 2) := fun f hf =>
    (absWindowSup_exceed hc0 hc1 f _).mp ((half_lt_self hε).trans_le hf)
  have htarget : (((bridgeD 1).map F : ProbabilityMeasure ℝ) : Measure ℝ) (Ici ε) <
      ENNReal.ofReal η := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hF measurableSet_Ici]
    exact (measure_mono hpre).trans_lt hsmall
  have hbound := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht isClosed_Ici).trans_lt htarget)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbound] with n hn
  change ((L n).map F : Measure ℝ) (Ici ε) < ENNReal.ofReal η at hn
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hF measurableSet_Ici] at hn
  exact (measure_mono (fun f hf => ((absWindowSup_exceed hc0 hc1 f _).2 hf).le)).trans_lt hn

end MinimalFactorizationsLongCycle.Proofs.N10
