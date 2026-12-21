/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLT
public import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge
public import BGW.Skorokhod.Scaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Auxiliary local-limit adapters

Reusable specializations of the small-endpoint and triangular Gaussian local limit theorems.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Multitype.TwoType BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators

namespace MinimalFactorizationsLongCycle.Proofs.N6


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
/-- The PMF has the same mean as the underlying row on its subcritical range. -/
private theorem rowPMF_mean (p : ℝ≥0) (hp : p < 1) :
    stepMean (rowPMF p) = (p : ℝ) / (1 - p) := by
  unfold stepMean
  simpa only [rowPMF_real p hp] using row_mean p hp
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

private theorem sumMeasureZ_eq_map_sum (ν : PMF ℕ) (n : ℕ) :
    sumMeasureZ ν n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => ν.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private theorem sumMeasureZ_row_atom (p : ℝ≥0) (hp : p < 1) (n k : ℕ) :
    (sumMeasureZ (rowPMF p) n {(k : ℤ)}).toReal = (normalizer (row p) n k : ℝ) := by
  have ht : stepTotalMass (row p) = 1 := row_prob p hp
  have h0 : stepTotalMass (row p) ≠ 0 := by simp [ht]
  have h1 : stepTotalMass (row p) ≠ ⊤ := by simp [ht]
  have he : normalizedStepLaw (row p) h0 h1 = rowPMF p := by
    ext j
    simp [ht]
    exact (rowPMF_apply p hp j).symm
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  have hs : (fun x : Fin n → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {(k : ℤ)} = sumEvent n k := by
    ext x
    simp [sumEvent, ← Nat.cast_sum]
  rw [hs, ← he]
  change (iidStepMeasure (row p) h0 h1 n (sumEvent n k)).toReal = _
  rw [iidStepMeasure_sumEvent, ht, one_pow, div_one, ENNReal.coe_toReal]

/-- Change the size parameter in the triangular Gaussian estimate. On a subsequence
of counterexamples one can extend the tilt sequence along strictly increasing sizes. -/
private theorem gaussianLLT_sizes (q : ℝ≥0) (hq0 : 0 < q) (hq1 : q < 1)
    (p : ℕ → ℝ≥0) (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j < 1)
    (hp : Tendsto p atTop (𝓝 q)) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2)
    {d T ε : ℝ} (hd : 0 < d) (hdT : d ≤ T) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k : ℕ, d * (m j : ℝ) ≤ (k : ℝ) →
      (k : ℝ) ≤ T * (m j : ℝ) →
      ∀ z : ℤ, |triangularLLTError (fun _ => rowPMF (p j)) σ (m j) k z| < ε := by
  classical
  by_contra! hn
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hn
  obtain ⟨g, hg, hmg⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hf.tendsto_atTop)
  let j := f ∘ g
  let size := m ∘ j
  have hj : StrictMono j := hf.comp hg
  have hsize : StrictMono size := hmg
  let θ := Function.extend size (fun a => logTilt (p (j a)) q) (fun _ => 0)
  have hθapp (a : ℕ) : θ (size a) = logTilt (p (j a)) q :=
    hsize.injective.extend_apply _ _ _
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hsmall := (logTilt_tendsto hq0 (hp.comp hj.tendsto_atTop))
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
  have hθsum (n : ℕ) : Summable (fun k : ℕ =>
      Real.exp (θ n * (k : ℝ)) * (rowPMF q k).toReal) := by
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact row_tilt_sum (hp0 _) hq0 (hp1 _) hq1
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h]
      simp only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1]
      exact row_summable q hq1
  have hLLT := triangularGaussianLLT (rowPMF q) θ
    (rowPMF_pos hq0 hq1 0).ne' (rowPMF_pos hq0 hq1 1).ne'
    (row_hasExp q hq1) hθ hθsum hσ hvar hd hdT ε hε
  obtain ⟨a, ha⟩ := (hsize.tendsto_atTop.eventually hLLT).exists
  obtain ⟨k, hk₁, hk₂, z, hz⟩ := hbad (g a)
  have ht := ha k hk₁ hk₂ z
  have he (x : ℝ) (hx : x = logTilt (p (j a)) q)
      (hs : Summable (fun k : ℕ => Real.exp (x * (k : ℝ)) * (rowPMF q k).toReal)) :
      tiltedStepLaw (rowPMF q) x hs = rowPMF (p (j a)) := by
    subst x
    exact (rowPMF_eq_tilt (hp0 _) hq0 (hp1 _) hq1).symm
  have hrow : movingStepLaw (rowPMF q) θ hθsum (size a) =
      rowPMF (p (j a)) :=
    he _ (hθapp a) _
  simp only [triangularLLTError, hrow] at ht
  exact (not_lt_of_ge hz) ht


private theorem stepWeights_row (p : ℝ≥0) (hp : p < 1) : stepWeights (rowPMF p) = row p := by
  funext k
  simp [stepWeights, rowPMF_apply p hp]



private theorem row_sumMeasureZ_if (p : ℝ≥0) (hp : p < 1) (n : ℕ) (z : ℤ) :
    (sumMeasureZ (rowPMF p) n {z}).toReal = if z < 0 then 0 else
      (normalizer (row p) n z.toNat : ℝ) := by
  by_cases hz : z < 0
  · simp only [hz, ite_eq_left]
    rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    have hempty : (fun (x : Fin n → ℕ) => ∑ i, (x i : ℤ)) ⁻¹' {z} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      have hnonneg : 0 ≤ ∑ i, (x i : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      omega
    rw [hempty]
    simp
  · rw [ite_eq_right hz, show z = (z.toNat : ℤ) by omega, sumMeasureZ_row_atom p hp]
    simp only [Int.toNat_natCast]

private theorem normalDensity_uniform {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ d > 0, ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, |v - w| < d → ∀ x : ℝ,
      |normalDensity v x - normalDensity w x| < ε := by
  have hb : 0 < b := ha.trans_le hab
  let s := Real.sqrt (2 * Real.pi * a)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have ht : Tendsto (fun R : ℝ => Real.exp (-R / (8 * b))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h : Tendsto (fun R : ℝ => R / (8 * b)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    rw [show (fun R : ℝ => -R / (8 * b)) = (fun R : ℝ => -(R / (8 * b))) by
      funext R
      rw [neg_div]]
    exact tendsto_neg_atTop_atBot.comp h
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 2 * s)))).exists
  let Q := Icc a b ×ˢ Icc (-R) R
  have hcont : ContinuousOn (fun p : ℝ × ℝ => normalDensity p.1 p.2) Q := by
    intro p hp
    have hv : 0 < p.1 := ha.trans_le hp.1.1
    have he := ((continuousAt_snd.pow 2).neg.div
      (continuousAt_const.mul continuousAt_fst) (by positivity : 2 * p.1 ≠ 0)).rexp
    exact (he.div ((continuousAt_const.mul continuousAt_fst).sqrt)
      (by positivity [Real.pi_pos] : Real.sqrt (2 * Real.pi * p.1) ≠ 0)).continuousWithinAt
  obtain ⟨d, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨d, hd, fun v hv w hw hdist x => ?_⟩
  by_cases hx : |x| ≤ R
  · apply hc (v, x) ⟨hv, abs_le.mp hx⟩ (w, x) ⟨hw, abs_le.mp hx⟩
    simpa [Prod.dist_eq, Real.dist_eq] using hdist
  · have hsmall (u : ℝ) (hu : u ∈ Icc a b) : |normalDensity u x| < ε / 2 := by
      have hu₀ := ha.trans_le hu.1
      have hs₁ : s ≤ Real.sqrt (2 * Real.pi * u) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.1 (by positivity [Real.pi_pos]))
      have hx' : R ≤ x ^ 2 := by
        have hx₁ : 1 ≤ |x| := hR.trans (le_of_lt (lt_of_not_ge hx))
        nlinarith [abs_nonneg x, sq_abs x]
      have he : -x ^ 2 / (2 * u) ≤ -R / (8 * b) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hu.2),
          mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hab)]
      rw [normalDensity, abs_of_nonneg (by positivity)]
      apply (div_lt_iff₀ (by positivity)).2
      exact ((Real.exp_le_exp.mpr he).trans_lt htail).trans_le
        (mul_le_mul_of_nonneg_left hs₁ (half_pos hε).le)
    calc
      _ ≤ |normalDensity v x| + |normalDensity w x| := abs_sub _ _
      _ < ε := by linarith [hsmall v hv, hsmall w hw]

private theorem scaled_row_error (p : ℝ≥0) (hp : p < 1) {σ D s : ℝ}
    (hσ : 0 < σ) (J k : ℕ) (z : ℤ) (hJ : 0 < J) (hD : D = s * σ * Real.sqrt J) :
    (D / Real.sqrt J) * triangularLLTError (fun _ => rowPMF p) σ J k z =
      D * (if z < 0 then 0 else (normalizer (row p) k z.toNat : ℝ)) -
        s * normalDensity ((k : ℝ) / J)
          (((z : ℝ) - k * stepMean (rowPMF p)) / (σ * Real.sqrt J)) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsqrt : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJr).ne'
  let x := ((z : ℝ) - k * stepMean (rowPMF p)) / (σ * Real.sqrt J)
  have hd := normalDensity_mul_sq hσ ((k : ℝ) / J) x
  have hσx : σ * x = ((z : ℝ) - k * stepMean (rowPMF p)) / Real.sqrt J := by
    dsimp [x]
    field_simp
  rw [hσx] at hd
  rw [show σ ^ 2 * ((k : ℝ) / J) = σ ^ 2 * (k : ℝ) / J by ring] at hd
  simp only [triangularLLTError, row_sumMeasureZ_if p hp, hD]
  rw [mul_sub, hd]
  dsimp [x] at *
  field_simp

private theorem scaled_density_mem {δ s t v : ℝ} (hδ : 0 < δ) (ht0 : 0 < t)
    (hse : 3 / 4 < s ∧ s < 5 / 4) (hte : 3 / 4 < t ∧ t < 5 / 4)
    (hv4 : δ / 4 ≤ v) (hv8 : v ≤ 8) : s ^ 2 * v * t ∈ Set.Icc (δ / 256) 16 := by
  have hs2 : (3 / 4 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith only [hse.1, hse.2]
  have hs2U : s ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith only [hse.1, hse.2]
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) < δ / 4).le.trans hv4
  constructor
  · calc
      δ / 256 ≤ 27 * δ / 256 := by nlinarith only [hδ.le]
      _ = (3 / 4 : ℝ) ^ 2 * (δ / 4) * (3 / 4) := by ring
      _ ≤ (3 / 4 : ℝ) ^ 2 * v * (3 / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3 / 4)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ((3 / 4 : ℝ)))
        exact hv4
      _ ≤ s ^ 2 * v * (3 / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3 / 4)
        apply mul_le_mul_of_nonneg_right _ hv0
        exact hs2
      _ ≤ s ^ 2 * v * t := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg s) hv0)
        exact hte.1.le
  · calc
      s ^ 2 * v * t ≤ (5 / 4 : ℝ) ^ 2 * v * t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        apply mul_le_mul_of_nonneg_right _ hv0
        exact hs2U
      _ ≤ (5 / 4 : ℝ) ^ 2 * 8 * t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ((5 / 4 : ℝ)))
        exact hv8
      _ ≤ (5 / 4 : ℝ) ^ 2 * 8 * (5 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hte.2.le
      _ ≤ 16 := by norm_num

private theorem scaled_factor_abs_lt_twenty {s t η : ℝ} (hη : 0 < η)
    (hsn : |s - 1| < η) (htn : |t - 1| < η) (hse : 3 / 4 < s ∧ s < 5 / 4) :
    |s ^ 2 * t - 1| < 20 * η := by
  have hst : s ^ 2 * |t - 1| < 2 * η := by
    calc
      s ^ 2 * |t - 1| ≤ 2 * |t - 1| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        nlinarith
      _ < 2 * η := mul_lt_mul_of_pos_left htn (by norm_num)
  have hss : |s - 1| * |s + 1| < 3 * η := by
    have hs1b : |s + 1| ≤ 9 / 4 := by
      rw [abs_of_pos (by linarith)]
      linarith [hse.2]
    calc
      |s - 1| * |s + 1| ≤ |s - 1| * (9 / 4) :=
        mul_le_mul_of_nonneg_left hs1b (abs_nonneg _)
      _ < η * (9 / 4) := mul_lt_mul_of_pos_right hsn (by norm_num)
      _ ≤ 3 * η := by nlinarith [hη]
  calc
    |s ^ 2 * t - 1| = |s ^ 2 * (t - 1) + (s - 1) * (s+ 1)| := by
      congr 1
      ring
    _ ≤ |s ^ 2 * (t - 1)| + |(s - 1) * (s + 1)| := abs_add_le _ _
    _ = s ^ 2 * |t - 1| + |s - 1| * |s + 1| := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg s)]
    _ < 2 * η + 3 * η := add_lt_add hst hss
    _ = 5 * η := by ring
    _ < 20 * η := by nlinarith [hη]

private theorem row_uniformLLT (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (L J : ℕ → ℕ) (M D : ℕ → ℝ)
    (hM : ∀ n, stepMean (rowPMF (p n)) = M n)
    (hL : Tendsto L atTop atTop) (hJ : Tendsto J atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1))
    (σ : ℝ) (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2)
    (hs : Tendsto (fun n => D n / (σ * Real.sqrt (J n))) atTop (𝓝 1))
    (hD : ∀ n, D n = (D n / (σ * Real.sqrt (J n))) * σ * Real.sqrt (J n)) :
    UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L M D := by
  intro δ ε hδ hε
  by_cases hδ2 : δ ≤ 2
  · let s : ℕ → ℝ := fun n => D n / (σ * Real.sqrt (J n))
    let t : ℕ → ℝ := fun n => (J n : ℝ) / L n
    have hs1 : Tendsto s atTop (𝓝 1) := hs
    have ht1 : Tendsto t atTop (𝓝 1) := hJL
    obtain ⟨d, hd, hclose⟩ := normalDensity_uniform (a := δ / 256) (b := 16)
      (by positivity) (by linarith) (show 0 < ε / 4 by positivity)
    let η := min (1 / 4 : ℝ) (d / 400)
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη4 : η ≤ 1 / 4 := min_le_left _ _
    have hηd : 400 * η ≤ d := by
      have := min_le_right (1 / 4 : ℝ) (d / 400)
      dsimp [η]
      linarith
    have hbase := gaussianLLT_sizes q hq0 hq1 p hp0 hp1 hp J hJ hσ hvar
      (show 0 < δ / 2 by positivity) (show δ / 2 ≤ 4 by linarith)
      (show 0 < ε / (6 * (σ + 1)) by positivity)
    filter_upwards [hbase, hs1.eventually (Metric.ball_mem_nhds 1 hη),
      ht1.eventually (Metric.ball_mem_nhds 1 hη), hL.eventually_gt_atTop 0,
      hJ.eventually_gt_atTop 0,
      hs1.eventually (Metric.ball_mem_nhds 1 (show 0 < 1 / 4 by norm_num)),
      ht1.eventually (Metric.ball_mem_nhds 1 (show 0 < 1 / 4 by norm_num))]
      with n hn hsη htη hLn hJn hs4 ht4
    intro k hk hk' z
    have hJr : (0 : ℝ) < J n := by exact_mod_cast hJn
    have hLr : (0 : ℝ) < L n := by exact_mod_cast hLn
    have hsn : |s n - 1| < η := by simpa [s, Real.dist_eq] using hsη
    have htn : |t n - 1| < η := by simpa [t, Real.dist_eq] using htη
    have hsn4 : |s n - 1| < 1 / 4 := by simpa [s, Real.dist_eq] using hs4
    have htn4 : |t n - 1| < 1 / 4 := by simpa [t, Real.dist_eq] using ht4
    have hs0 : 0 < s n := by have := (abs_lt.mp hsn4).1; linarith
    have ht0 : 0 < t n := by have := (abs_lt.mp htn4).1; linarith
    have hLJ : (3 / 4 : ℝ) < (J n : ℝ) / L n ∧ (J n : ℝ) / L n < 5 / 4 := by
      change (3 / 4 : ℝ) < t n ∧ t n < 5 / 4
      constructor <;> linarith [abs_lt.mp htn4]
    have hkJ0 : δ / 2 * (J n : ℝ) ≤ k := by
      have hlow : (3 / 4 : ℝ) * L n ≤ J n := (le_div_iff₀ hLr).mp hLJ.1.le
      have hhigh : (J n : ℝ) ≤ (5 / 4 : ℝ) * L n := (div_le_iff₀ hLr).mp hLJ.2.le
      have hhigh2 : (J n : ℝ) ≤ 2 * L n := by nlinarith
      calc
        δ / 2 * (J n : ℝ) ≤ δ / 2 * (2 * L n) :=
          mul_le_mul_of_nonneg_left hhigh2 (by positivity)
        _ = δ * (L n : ℝ) := by ring
        _ ≤ k := hk
    have hkJ1 : (k : ℝ) ≤ 4 * J n := by
      have hlow : (3 / 4 : ℝ) * L n ≤ J n := (le_div_iff₀ hLr).mp hLJ.1.le
      have hhigh : (J n : ℝ) ≤ (5 / 4 : ℝ) * L n := (div_le_iff₀ hLr).mp hLJ.2.le
      calc
        (k : ℝ) ≤ 2 * L n := hk'
        _ ≤ 4 * J n := by nlinarith
    have he := hn k hkJ0 hkJ1 z
    let v := (k : ℝ) / J n
    let w := s n ^ 2 * v * t n
    have hv : v ∈ Icc (δ / 256) 16 := by
      constructor
      · dsimp [v]
        apply (le_div_iff₀ hJr).2
        nlinarith
      · dsimp [v]
        apply (div_le_iff₀ hJr).2
        nlinarith
    have hse : 3 / 4 < s n ∧ s n < 5 / 4 := by constructor <;> linarith [abs_lt.mp hsn4]
    have hte : 3 / 4 < t n ∧ t n < 5 / 4 := by constructor <;> linarith [abs_lt.mp htn4]
    have hv4 : δ / 4 ≤ v := by
      dsimp [v]
      apply (le_div_iff₀ hJr).2
      nlinarith
    have hv8 : v ≤ 8 := by
      dsimp [v]
      apply (div_le_iff₀ hJr).2
      nlinarith
    have hw : w ∈ Icc (δ / 256) 16 := scaled_density_mem hδ ht0 hse hte hv4 hv8
    have hfac : |s n ^ 2 * t n - 1| < 20 * η :=
      scaled_factor_abs_lt_twenty hη hsn htn hse
    have hvw : |v - w| < d := by
      rw [show v - w = v * (1 - s n ^ 2 * t n) by ring, abs_mul,
        abs_sub_comm (1 : ℝ) (s n ^ 2 * t n)]
      have hvb : |v| ≤ 16 := by
        rw [abs_of_nonneg (by dsimp [v]; positivity)]
        exact hv.2
      calc
        |v| * |s n ^ 2 * t n - 1| ≤ 16 * |s n ^ 2 * t n - 1| :=
          mul_le_mul_of_nonneg_right hvb (abs_nonneg _)
        _ < 16 * (20 * η) := mul_lt_mul_of_pos_left hfac (by norm_num : (0 : ℝ) < 16)
        _ ≤ d := by nlinarith
    have hclose' := hclose v hv w hw hvw
      (((z : ℝ) - k * stepMean (rowPMF (p n))) / (σ * Real.sqrt (J n)))
    have hsqrt : Real.sqrt (J n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJr).ne'
    have hsc := scaled_row_error (p n) (hp1 n) hσ (J n) k z hJn (hD n)
    let x := ((z : ℝ) - k * stepMean (rowPMF (p n))) / (σ * Real.sqrt (J n))
    have htarget : normalDensity ((k : ℝ) / L n)
        (((z : ℝ) - k * M n) / D n) = s n * normalDensity w x := by
      have hdens := normalDensity_mul_sq hs0 (v * t n) (x / s n)
      have hD0 : D n ≠ 0 := by rw [hD n]; positivity
      have hsx : s n * (x / s n) = x := mul_div_cancel₀ _ hs0.ne'
      rw [hsx] at hdens
      have hxD : x / s n = ((z : ℝ) - k * M n) / D n := by
        dsimp [x, s]
        rw [hM n, hD n]
        field_simp
      have hvt : v * t n = (k : ℝ) / L n := by
        dsimp [v, t]
        field_simp
      rw [hxD, hvt] at hdens
      dsimp [w]
      rw [show s n ^ 2 * v * t n = s n ^ 2 * (v * t n) by ring, hvt, mul_comm (s n)]
      exact (div_eq_iff hs0.ne').mp hdens.symm
    rw [htarget]
    have ha : |D n / Real.sqrt (J n)| ≤ 2 * (σ + 1) := by
      rw [show D n / Real.sqrt (J n) = s n * σ by
        dsimp [s]
        field_simp]
      rw [abs_mul, abs_of_pos hσ, abs_of_pos hs0]
      calc
        s n * σ ≤ (5 / 4) * σ := mul_le_mul_of_nonneg_right hse.2.le hσ.le
        _ ≤ 2 * σ := mul_le_mul_of_nonneg_right (by norm_num) hσ.le
        _ ≤ 2 * (σ + 1) := by
          rw [mul_add, mul_one]
          exact le_add_of_nonneg_right (by norm_num)
    calc
      |D n * (if z < 0 then 0 else
          (normalizer (stepWeights (rowPMF (p n))) k z.toNat : ℝ)) -
          s n * normalDensity w x| =
          |(D n / Real.sqrt (J n)) * triangularLLTError
              (fun _ => rowPMF (p n)) σ (J n) k z +
            s n * (normalDensity v x - normalDensity w x)| := by
              rw [stepWeights_row _ (hp1 n), hsc]
              dsimp [v, w, x]
              congr 1
              ring
      _ ≤ |(D n / Real.sqrt (J n)) * triangularLLTError
              (fun _ => rowPMF (p n)) σ (J n) k z| +
            |s n * (normalDensity v x - normalDensity w x)| := abs_add_le _ _
      _ = |D n / Real.sqrt (J n)| * |triangularLLTError
              (fun _ => rowPMF (p n)) σ (J n) k z| +
            |s n| * |normalDensity v x - normalDensity w x| := by rw [abs_mul, abs_mul]
      _ < ε / 3 + (5 / 4) * (ε / 4) := by
        have h₁ : |D n / Real.sqrt (J n)| * |triangularLLTError
            (fun _ => rowPMF (p n)) σ (J n) k z| < ε / 3 := by
          calc
            _ ≤ 2 * (σ + 1) * |triangularLLTError
                (fun _ => rowPMF (p n)) σ (J n) k z| := by gcongr
            _ < 2 * (σ + 1) * (ε / (6 * (σ + 1))) := by gcongr
            _ = ε / 3 := by field_simp; norm_num
        have h₂ : |s n| * |normalDensity v x - normalDensity w x| <
            (5 / 4) * (ε / 4) := by
          have hsabs : |s n| < 5 / 4 := by simpa only [abs_of_pos hs0] using hse.2
          calc
            |s n| * |normalDensity v x - normalDensity w x| ≤ |s n| * (ε / 4) :=
              mul_le_mul_of_nonneg_left hclose'.le (abs_nonneg _)
            _ < (5 / 4) * (ε / 4) := mul_lt_mul_of_pos_right hsabs (by positivity)
        exact add_lt_add h₁ h₂
      _ < ε := by linarith
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    intro k hk hk' z
    have hLr : (0 : ℝ) < L n := by exact_mod_cast hn
    exact False.elim (hδ2 (le_of_mul_le_mul_right (hk.trans hk') hLr))

private theorem variance_old (p : ℝ≥0) :
    stepVariance (rowPMF p) = variance p := rfl

private theorem row_uniformLLT_variance (p r : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 q))
    (L J : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ n, stepMean (rowPMF (p n)) = M n)
    (hL : Tendsto L atTop atTop) (hJ : Tendsto J atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1)) :
    UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L M
      (fun n => Real.sqrt (variance (r n) * (J n : ℝ))) := by
  let σ := Real.sqrt (variance q)
  let D : ℕ → ℝ := fun n => Real.sqrt (variance (r n) * (J n : ℝ))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (variance_pos hq0 hq1)
  have hvar : stepVariance (rowPMF q) = σ ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos hq0 hq1).le).symm
  have hrR : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hr
  have hV : Tendsto (fun n => variance (r n)) atTop (𝓝 (variance q)) := by
    rw [variance_eq hq1]
    exact (hrR.div ((tendsto_const_nhds.sub hrR).pow 3)
      (pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast hq1.ne')))).congr
        (fun n => (variance_eq (hr1 n)).symm)
  have hscale : Tendsto (fun n => D n / (σ * Real.sqrt (J n))) atTop (𝓝 1) := by
    have h := (hV.sqrt.div_const σ)
    change Tendsto _ _ (𝓝 (σ / σ)) at h
    rw [div_self hσ.ne'] at h
    apply h.congr'
    filter_upwards [hJ.eventually_gt_atTop 0] with n hn
    have hn' : 0 < (J n : ℝ) := by exact_mod_cast hn
    dsimp [D]
    rw [Real.sqrt_mul (variance_pos (hr0 n) (hr1 n)).le, mul_div_mul_right _ _
      (Real.sqrt_pos.mpr hn').ne']
  have hD (n : ℕ) : D n = (D n / (σ * Real.sqrt (J n))) * σ * Real.sqrt (J n) := by
    by_cases hz : σ * Real.sqrt (J n : ℝ) = 0
    · have hs0 : Real.sqrt (J n : ℝ) = 0 := (mul_eq_zero.mp hz).resolve_left hσ.ne'
      have hJ0 : J n = 0 := by
        have := Real.sqrt_eq_zero'.mp hs0
        exact_mod_cast (le_antisymm this (Nat.cast_nonneg (J n)))
      simp [D, hJ0]
    · rw [show D n / (σ * Real.sqrt (J n)) * σ * Real.sqrt (J n) =
        D n / (σ * Real.sqrt (J n)) * (σ * Real.sqrt (J n)) by ring,
        div_mul_cancel₀ _ hz]
  simpa only [σ, D] using row_uniformLLT p q hp0 hp1 hq0 hq1 hp L J M D
    hM hL hJ hJL σ hσ hvar hscale hD

private theorem zeroDensity_extend_eventually {α : Type*} {s : ℕ → ℕ}
    (hs : StrictMono s) (f g : ℕ → α) (P : ℕ → α → Prop)
    (hf : ∀ᶠ i in atTop, P (s i) (f i)) (hg : ∀ᶠ n in atTop, P n (g n)) :
    ∀ᶠ n in atTop, P n (Function.extend s f g n) := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (s i), hg] with n hn hgn
  by_cases h : ∃ j, s j = n
  · obtain ⟨j, rfl⟩ := h
    rw [hs.injective.extend_apply]
    exact hi j (hs.le_iff_le.mp hn)
  · rwa [Function.extend_apply' _ _ _ h]

private theorem zeroDensity_mean_even {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    stepMean (rowPMF (parameter N A .even)) = (A : ℝ) / N := by
  unfold stepMean
  simpa only [rows, rowPMF_real _ (parameter_lt_one hN hA .even)] using (rows_mean hN hA).1

private theorem zeroDensity_small_residual (N A k : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hNtop : Tendsto N atTop atTop) (hAtop : Tendsto A atTop atTop)
    (hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hk : Tendsto (fun n => (k n : ℝ) / N n) atTop (𝓝 c)) :
    UniformSmallEndpointResidualGaussianLLT
      (fun n => rowPMF (parameter (N n) (A n) .even)) A k c := by
  classical
  intro ε hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨g, hg, hsize⟩ := strictMono_subseq_of_tendsto_atTop (hNtop.comp hf.tendsto_atTop)
  let j := f ∘ g
  let s := N ∘ j
  have hs : StrictMono s := hsize
  have hj : Tendsto j atTop atTop := (hf.comp hg).tendsto_atTop
  let F (n : ℕ) := ⌊Real.sqrt (n : ℝ)⌋₊ + 1
  let X := Function.extend s (A ∘ j) F
  let L := Function.extend s (k ∘ j) (fun n => ⌊c * (n : ℝ)⌋₊)
  have hX (a : ℕ) : X (s a) = A (j a) := hs.injective.extend_apply _ _ _
  have hL (a : ℕ) : L (s a) = k (j a) := hs.injective.extend_apply _ _ _
  have hXpos (n : ℕ) : 0 < X n := by
    by_cases h : ∃ a, s a = n
    · obtain ⟨a, rfl⟩ := h
      rw [hX]
      exact hA _
    · rw [show X n = F n from Function.extend_apply' _ _ _ h]
      exact Nat.succ_pos _
  have hFtop : Tendsto F atTop atTop := by
    exact (tendsto_add_atTop_nat 1).comp
      (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hFzero : Tendsto (fun n => (F n : ℝ) / n) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hsqrt := Real.tendsto_sqrt_atTop.comp hR
    have hi := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt
    have hj' := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (by simpa only [zero_add] using hi.add hj')
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    have hb : (F n : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      simp only [F, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (Real.sqrt_nonneg _)) _
    calc
      (F n : ℝ) / n ≤ (Real.sqrt (n : ℝ) + 1) / n :=
        div_le_div_of_nonneg_right hb hn.le
      _ = 1 / Real.sqrt (n : ℝ) + 1 / n := by
        have hsq := Real.sq_sqrt hn.le
        rw [add_div]
        congr 1
        apply (div_eq_div_iff hn.ne' (Real.sqrt_pos.mpr hn).ne').mpr
        nlinarith
  have hXtop : Tendsto X atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    exact zeroDensity_extend_eventually hs _ _ (fun _ x => b ≤ x)
      ((hAtop.comp hj).eventually_ge_atTop b) (hFtop.eventually_ge_atTop b)
  have hXzero : Tendsto (fun n => (X n : ℝ) / n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    exact zeroDensity_extend_eventually hs _ _ (fun n (x : ℕ) => dist ((x : ℝ) / n) 0 < e)
      (Metric.tendsto_nhds.mp (hAN.comp hj) e he) (Metric.tendsto_nhds.mp hFzero e he)
  have hLc : Tendsto (fun n => (L n : ℝ) / n) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    exact zeroDensity_extend_eventually hs _ _ (fun n (x : ℕ) => dist ((x : ℝ) / n) c < e)
      (Metric.tendsto_nhds.mp (hk.comp hj) e he)
      (Metric.tendsto_nhds.mp ((tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
        tendsto_natCast_atTop_atTop) e he)
  let p n := parameter (max n 1) (X n) .even
  let q : ℝ≥0 := 1 / 2
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hp0 n : 0 < p n := parameter_pos (by omega) (hXpos n) .even
  have hp1 n : p n < 1 := parameter_lt_one (by omega) (hXpos n) .even
  let θ n := logTilt (p n) q
  have hθ n := row_tilt_sum (hp0 n) hq0 (hp1 n) hq1
  have hrow n : movingStepLaw (rowPMF q) θ hθ n = rowPMF (p n) :=
    (rowPMF_eq_tilt (hp0 n) hq0 (hp1 n) hq1).symm
  have hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw (rowPMF q) θ hθ n) = (X n : ℝ) / n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hrow]
    simpa only [p, max_eq_left hn] using
      zeroDensity_mean_even (N := n) ((by omega : 0 < n)) (hXpos n)
  have hLimit := smallEndpointResidualGaussianLLT (rowPMF q)
    (rowPMF_pos hq0 hq1 0).ne' (rowPMF_pos hq0 hq1 1).ne'
    θ hθ X hXtop hXzero hmatch L hc hLc ε hε
  obtain ⟨a, ha⟩ := (hs.tendsto_atTop.eventually hLimit).exists
  obtain ⟨z, hz⟩ := hbad (g a)
  have hpa : p (s a) = parameter (N (j a)) (A (j a)) .even := by
    rw [show p (s a) = parameter (max (s a) 1) (X (s a)) .even from rfl, hX]
    have h := hN (j a)
    change parameter (max (N (j a)) 1) (A (j a)) .even = _
    rw [max_eq_left (by omega : 1 ≤ N (j a))]
  have ht := ha z
  unfold smallEndpointResidualLLTError at ht
  rw [hrow, hpa, hX, hL] at ht
  exact (not_lt_of_ge hz) ht

private theorem zeroDensity_black_uniform (N A : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hNtop : Tendsto N atTop atTop) (hAtop : Tendsto A atTop atTop)
    (hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0)) :
    UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (N n) (A n) .even)) N
      (fun n => (A n : ℝ) / N n)
      (fun n => Real.sqrt (variance (parameter (N n) (A n) .even) * N n)) := by
  classical
  intro δ ε hδ hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  choose k hlo hhi z hz using hbad
  have hmem n : (k n : ℝ) / N (f n) ∈ Icc δ 2 := by
    have hn : (0 : ℝ) < (N (f n) : ℝ) := by exact_mod_cast hN (f n)
    exact ⟨(le_div_iff₀ hn).mpr (hlo n), (div_le_iff₀ hn).mpr (hhi n)⟩
  obtain ⟨c, hc, g, hg, hratio⟩ := isCompact_Icc.tendsto_subseq hmem
  have hc0 := hδ.trans_le hc.1
  let j := f ∘ g
  have hj : Tendsto j atTop atTop := (hf.comp hg).tendsto_atTop
  let Q n := rowPMF (parameter (N (j n)) (A (j n)) .even)
  let S n := Real.sqrt (A (j n) : ℝ)
  let r n := (k (g n) : ℝ) / N (j n)
  let s n := 1 + (A (j n) : ℝ) / N (j n)
  have hs : Tendsto s atTop (𝓝 1) := by
    simpa only [s, Function.comp_def, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hAN.comp hj)
  have hvar n : variance (parameter (N (j n)) (A (j n)) .even) * (N (j n) : ℝ) =
      (A (j n) : ℝ) * s n ^ 2 := by
    have hn : (0 : ℝ) < (N (j n) : ℝ) := by exact_mod_cast hN (j n)
    have ha : (0 : ℝ) < (A (j n) : ℝ) := by exact_mod_cast hA (j n)
    rw [variance_eq (parameter_lt_one (hN _) (hA _) .even)]
    simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add, s]
    have he : 1 - (A (j n) : ℝ) / (N (j n) + (A (j n) : ℝ)) =
        (N (j n) : ℝ) / (N (j n) + (A (j n) : ℝ)) := by
      field_simp
      ring
    rw [he]
    field_simp
  have hscale n : Real.sqrt
      (variance (parameter (N (j n)) (A (j n)) .even) * N (j n)) = S n * s n := by
    rw [hvar, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by dsimp [s]; positivity)]
  have hdens : Tendsto (fun n => s n ^ 2 * r n) atTop (𝓝 c) := by
    simpa only [r, j, Function.comp_def, one_pow, one_mul] using (hs.pow 2).mul hratio
  obtain ⟨d, hd, hclose⟩ := normalDensity_uniform (half_pos hc0)
    (show c / 2 ≤ c + 1 by linarith) (show 0 < ε / 4 by positivity)
  have hllt := zeroDensity_small_residual (N ∘ j) (A ∘ j) (k ∘ g)
    (fun n => hN (j n)) (fun n => hA (j n)) (hNtop.comp hj) (hAtop.comp hj)
    (hAN.comp hj) hc0 hratio (ε / 4) (by positivity)
  obtain ⟨n, hn, hs2, hlow, hhigh, hnear⟩ :=
    (hllt.and ((hs.eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
      ((hdens.eventually_const_le (half_lt_self hc0)).and
        ((hdens.eventually_le_const (by linarith : c < c + 1)).and
          (Metric.tendsto_nhds.mp hdens d hd))))).exists
  let x := ((z (g n) : ℝ) - (k (g n) : ℝ) * ((A (j n) : ℝ) / N (j n))) / S n
  have hs0 : 0 < s n := by dsimp [s]; positivity
  have hp := parameter_lt_one (hN (j n)) (hA (j n)) .even
  have ht := hn (z (g n))
  unfold smallEndpointResidualLLTError at ht
  change |S n * (sumMeasureZ (Q n) (k (g n)) {z (g n)}).toReal -
    normalDensity c (((z (g n) : ℝ) - (k (g n) : ℝ) * stepMean (Q n)) / S n)| < _ at ht
  rw [show stepMean (Q n) = (A (j n) : ℝ) / N (j n) from
    zeroDensity_mean_even (hN _) (hA _)] at ht
  let mass : ℝ := if z (g n) < 0 then 0 else
    (normalizer (stepWeights (Q n)) (k (g n)) (z (g n)).toNat : ℝ)
  have hmass : (sumMeasureZ (Q n) (k (g n)) {z (g n)}).toReal = mass := by
    dsimp only [Q, mass]
    rw [row_sumMeasureZ_if _ hp, stepWeights_row _ hp]
  rw [hmass] at ht
  change |S n * mass - normalDensity c x| < ε / 4 at ht
  have hchange := normalDensity_mul_sq hs0 (r n) (x / s n)
  rw [mul_div_cancel₀ _ hs0.ne'] at hchange
  have htarget := (div_eq_iff hs0.ne').mp hchange.symm
  have hnear' : |s n ^ 2 * r n - c| < d := by simpa only [Real.dist_eq] using hnear
  have hclose' := hclose _ ⟨hlow, hhigh⟩ c ⟨(half_lt_self hc0).le, by linarith⟩ hnear' x
  have hbound : |S n * mass - normalDensity (s n ^ 2 * r n) x| < ε / 2 := by
    calc
      _ ≤ |S n * mass - normalDensity c x| +
        |normalDensity c x - normalDensity (s n ^ 2 * r n) x| := abs_sub_le _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add ht (by rwa [abs_sub_comm])
      _ = ε / 2 := by ring
  apply (not_lt_of_ge (hz (g n)))
  change |Real.sqrt (variance (parameter (N (j n)) (A (j n)) .even) * N (j n)) * mass -
    normalDensity (r n)
      (((z (g n) : ℝ) - (k (g n) : ℝ) * ((A (j n) : ℝ) / N (j n))) /
        Real.sqrt (variance (parameter (N (j n)) (A (j n)) .even) * N (j n)))| < ε
  rw [hscale, ← div_div]
  change |S n * s n * mass - normalDensity (r n) (x / s n)| < ε
  rw [htarget]
  rw [show S n * s n * mass - normalDensity (s n ^ 2 * r n) x * s n =
    s n * (S n * mass - normalDensity (s n ^ 2 * r n) x) by ring,
    abs_mul, abs_of_pos hs0]
  calc
    _ < s n * (ε / 2) := mul_lt_mul_of_pos_left hbound hs0
    _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_right hs2 (by positivity)
    _ = ε := by ring


/-- The degenerate black-row Gaussian LLT at arbitrarily small positive endpoint densities. -/
theorem blackLLT_zero (N A : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hNtop : Tendsto N atTop atTop) (hAtop : Tendsto A atTop atTop)
    (hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0)) :
    UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (N n) (A n) .even)) N
      (fun n => (A n : ℝ) / N n)
      (fun n => Real.sqrt (variance (parameter (N n) (A n) .even) * N n)) :=
  zeroDensity_black_uniform N A hN hA hNtop hAtop hAN

/-- The nondegenerate moving-row Gaussian LLT with its exact varying scale. -/
theorem rowLLT (p r : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 q))
    (L J : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ n, stepMean (rowPMF (p n)) = M n)
    (hL : Tendsto L atTop atTop) (hJ : Tendsto J atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1)) :
    UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L M
      (fun n => Real.sqrt (variance (r n) * (J n : ℝ))) :=
  row_uniformLLT_variance p r q hp0 hp1 hr0 hr1 hq0 hq1 hp hr L J M hM hL hJ hJL

private theorem tendsto_countRatios {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    (m K : ι → ℕ) (hKm : ∀ j, K j < m j)
    (hm : Tendsto m atTop atTop) {γ : ℝ}
    (hr : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ)) :
    Tendsto (fun j => (((m j - K j : ℕ) : ℝ) / m j)) atTop (𝓝 (1 - γ)) ∧
    Tendsto (fun j => (((K j + 1 : ℕ) : ℝ) / m j)) atTop (𝓝 γ) := by
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  refine ⟨(tendsto_const_nhds.sub hr).congr fun j => ?_, ?_⟩
  · have hm0 : (m j : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm j)).ne'
    rw [Nat.cast_sub (hKm j).le, sub_div, div_self hm0]
  · simp only [Nat.cast_succ, add_div]
    simpa using hr.add (tendsto_const_nhds.div_atTop hmR :
      Tendsto (fun j => (1 : ℝ) / m j) atTop (𝓝 0))


private theorem tendsto_parameter_aux {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    (m K : ι → ℕ) (hKm : ∀ j, K j < m j)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ)) (c : VertexType) :
    Tendsto (fun j => match c with
      | .even => ((K j + 1 : ℕ) : ℝ≥0) / (m j - K j + (K j + 1) : ℕ)
      | .odd => ((m j - K j : ℕ) : ℝ≥0) / (m j - K j + (K j + 1) : ℕ)) atTop
      (𝓝 (match c with
        | .even => Real.toNNReal γ
        | .odd => Real.toNNReal (1 - γ))) := by
  obtain ⟨hN, hA⟩ := tendsto_countRatios m K hKm hm hr
  have hsum := hN.add hA
  rw [sub_add_cancel] at hsum
  have h (P : ι → ℕ) (x : ℝ)
      (hP : Tendsto (fun j => (P j : ℝ) / m j) atTop (𝓝 x)) :
      Tendsto (fun j => (P j : ℝ) / (((m j - K j : ℕ) : ℝ) + ((K j + 1 : ℕ) : ℝ)))
        atTop (𝓝 x) := by
    refine (by simpa only [div_one] using hP.div hsum one_ne_zero :
      Tendsto _ atTop (𝓝 x)).congr fun j => ?_
    simp only [Pi.div_apply]
    rw [← add_div, div_div_div_cancel_right₀ (by
      exact_mod_cast (Nat.zero_lt_of_lt (hKm j)).ne')]
  apply NNReal.tendsto_coe.mp
  cases c
  · simpa only [ Real.coe_toNNReal _ hγ0.le,
      NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add] using h _ _ hA
  · simpa only [ Real.coe_toNNReal _ (sub_nonneg.mpr hγ1.le),
      NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add] using h _ _ hN



/-- Convergence of either actual Borel parameter in the positive-proportion regime. -/
theorem parameter_tendsto (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (c : VertexType) :
    Tendsto (fun n => parameter (m n - K n) (K n + 1) c) atTop
      (𝓝 (limitingParameter γ c)) := by
  cases c
  · simpa only [parameter, limitingParameter] using
      tendsto_parameter_aux m K hKm hm hγ0 hγ1 hratio .even
  · simpa only [parameter, limitingParameter] using
      tendsto_parameter_aux m K hKm hm hγ0 hγ1 hratio .odd

/-- The actual Borel-row mean in either color. -/
theorem parameter_mean {N A : ℕ} (hN : 0 < N) (hA : 0 < A) (c : VertexType) :
    stepMean (rowPMF (parameter N A c)) =
      match c with | .even => (A : ℝ) / N | .odd => (N : ℝ) / A := by
  cases c
  · exact zeroDensity_mean_even hN hA
  · rw [rowPMF_mean _ (parameter_lt_one hN hA .odd)]
    have hm := (rows_mean hN hA).2
    unfold rows at hm
    rw [row_mean _ (parameter_lt_one hN hA .odd)] at hm
    exact hm

private theorem zeroDensity_window_error (K : ℕ → ℕ) (hKtop : Tendsto K atTop atTop)
    {u : ℝ} :
    Tendsto (fun n => ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ))
      atTop (𝓝 0) := by
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr hKtop
  have hp := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 4) (by norm_num)).comp hKR
  have hi := tendsto_inv_atTop_zero.comp hKR
  have h := (hi.const_mul (1 + u)).add hp
  have he : (fun n => (1 + u) * (K n : ℝ)⁻¹ + (K n : ℝ) ^ (-(1 / 4 : ℝ))) =ᶠ[atTop]
      (fun n => ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ)) := by
    filter_upwards [hKR.eventually_gt_atTop 0] with n hn
    have hpow : (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) =
        (K n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc
        (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) =
            (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (K n : ℝ) ^ (3 / 4 - 1 : ℝ) := (Real.rpow_sub hn _ _).symm
        _ = (K n : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
    rw [← hpow]
    simp only [div_eq_mul_inv, add_mul]
  have h' : Tendsto
      (fun n => (1 + u) * (K n : ℝ)⁻¹ + (K n : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 ((1 + u) * 0 + 0)) := by
    simpa only [Function.comp_apply] using h
  simpa only [mul_zero, add_zero] using h'.congr' he

private theorem zeroDensity_window_abs_length (u : ℝ) (K : ℕ) (j : ℤ)
    (hj : |(j : ℝ)| ≤ (K : ℝ) ^ (3 / 4 : ℝ)) :
    |(((⌊u * (K : ℝ)⌋ + j : ℤ) : ℝ) - u * (K : ℝ))| ≤
      1 + (K : ℝ) ^ (3 / 4 : ℝ) := by
  have hfloor := Int.floor_le (u * (K : ℝ))
  have hfloor' := Int.sub_one_lt_floor (u * (K : ℝ))
  have hj' := abs_le.mp hj
  push_cast
  rw [abs_le]
  constructor <;> linarith [hj'.1, hj'.2]


/-- Source-shaped black length window from a supplied zero-density row LLT. -/
theorem blackWindow_zero (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hNr : Tendsto (fun n => ((m n - K n : ℕ) : ℝ) / (m n : ℝ)) atTop (𝓝 1))
    (hbase : UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .even))
      (fun n => m n - K n)
      (fun n => ((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ))
      (fun n => Dbullet (m n) (K n)))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ell : ℕ,
      u * (m n : ℝ) ≤ (ell : ℝ) → (ell : ℝ) ≤ (m n : ℝ) → ∀ z : ℤ,
      let B := Real.sqrt
        (variance (parameter (m n - K n) (K n + 1) .even) * (ell : ℝ))
      let mean : ℝ := ((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ)
      |B * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .even)))
            ell z.toNat : ℝ)) -
        normalDensity 1 (((z : ℝ) - (ell : ℝ) * mean) / B)| < ε := by
  intro ε hε
  have hbase := hbase
    (min u 1 / 2) (ε / 2) (half_pos (lt_min hu0 one_pos)) (half_pos hε)
  rw [min_eq_left hu1] at hbase
  have hNratio := hNr
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [hbase, hNratio.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    hNratio.eventually_const_le (by norm_num : (1 : ℝ) / 2 < 1),
    hmR.eventually_gt_atTop 0] with n hllt hN2 hNhalf hmn
  intro ell hlo hhi z
  dsimp only
  have hNr : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
  have hNle : ((m n - K n : ℕ) : ℝ) ≤ 2 * (m n : ℝ) := by
    have ht := (div_lt_iff₀ hmn).mp hN2
    linarith
  have hNge : (m n : ℝ) ≤ 2 * ((m n - K n : ℕ) : ℝ) := by
    have ht := (le_div_iff₀ hmn).mp hNhalf
    linarith
  have hδ : u / 2 * ((m n - K n : ℕ) : ℝ) ≤ (ell : ℝ) := by
    calc
      u / 2 * ((m n - K n : ℕ) : ℝ) ≤ u / 2 * (2 * (m n : ℝ)) :=
        mul_le_mul_of_nonneg_left hNle (div_nonneg hu0.le (by norm_num))
      _ = u * (m n : ℝ) := by ring
      _ ≤ (ell : ℝ) := hlo
  have htwo : (ell : ℝ) ≤ 2 * ((m n - K n : ℕ) : ℝ) := hhi.trans hNge
  have hell : (0 : ℝ) < (ell : ℝ) :=
    (mul_pos hu0 hmn).trans_le hlo
  have hp0 : 0 < parameter (m n - K n) (K n + 1) .even :=
    parameter_pos (Nat.sub_pos_of_lt (hKm n)) (by omega) .even
  have hp1 : parameter (m n - K n) (K n + 1) .even < 1 :=
    parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (by omega) .even
  let v := variance (parameter (m n - K n) (K n + 1) .even)
  have hv : 0 < v := variance_pos hp0 hp1
  let N : ℝ := ((m n - K n : ℕ) : ℝ)
  let r : ℝ := (ell : ℝ) / N
  let s : ℝ := Real.sqrt r
  let D : ℝ := Dbullet (m n) (K n)
  let B : ℝ := Real.sqrt (v * (ell : ℝ))
  let x : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((K n + 1 : ℕ) : ℝ) / N)) / D
  let y : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((K n + 1 : ℕ) : ℝ) / N)) / B
  have hr : 0 < r := div_pos hell hNr
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hD : 0 < D := by
    dsimp [D, Dbullet, v]
    positivity
  have hB : B = D * s := by
    have hNpos : 0 < N := hNr
    have hcan : v * N * ((ell : ℝ) / N) = v * (ell : ℝ) := by
      field_simp [hNpos.ne']
    change Real.sqrt (v * (ell : ℝ)) =
      Real.sqrt (v * N) * Real.sqrt ((ell : ℝ) / N)
    rw [← Real.sqrt_mul (mul_nonneg hv.le hNpos.le), hcan]
  have hsquare : s ^ 2 = r := Real.sq_sqrt hr.le
  have hsy : s * y = x := by
    dsimp [y, x]
    rw [hB]
    field_simp [hs.ne', hD.ne']
  have hg := normalDensity_mul_sq hs 1 y
  rw [mul_one, hsquare, hsy] at hg
  have hGaussian : normalDensity 1 y = s * normalDensity r x := by
    have ht := (eq_div_iff hs.ne').mp hg
    simpa [mul_comm] using ht.symm
  have he := hllt ell hδ htwo z
  change |D * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
    normalDensity r x| < ε / 2 at he
  change |B * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
    normalDensity 1 y| < ε
  have hr2 : r ≤ 2 := (div_le_iff₀ hNr).mpr htwo
  have hs2 : s ≤ 2 := by
    have ht : s ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hr2
    have ht2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    exact ht.trans ht2
  calc
    |B * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity 1 y| = s * |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity r x| := by
        rw [hB, hGaussian]
        have hfactor :
            (D * s) * (if z < 0 then 0 else
              (normalizer (stepWeights
                (rowPMF (parameter (m n - K n) (K n + 1) .even)))
                ell z.toNat : ℝ)) - s * normalDensity r x =
            s * (D * (if z < 0 then 0 else
              (normalizer (stepWeights
                (rowPMF (parameter (m n - K n) (K n + 1) .even)))
                ell z.toNat : ℝ)) - normalDensity r x) := by ring
        rw [hfactor, abs_mul, abs_of_pos hs]
    _ ≤ 2 * |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity r x| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left he (by norm_num)
    _ = ε := by ring


/-- Source-shaped black length window from a supplied LLT with size `m`. -/
theorem blackWindow_unit (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hbase : UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .even))
      m
      (fun n => ((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ))
      (fun n => Real.sqrt
        (variance (parameter (m n - K n) (K n + 1) .even) * (m n : ℝ))))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ell : ℕ,
      u * (m n : ℝ) ≤ (ell : ℝ) → (ell : ℝ) ≤ (m n : ℝ) → ∀ z : ℤ,
      let B := Real.sqrt
        (variance (parameter (m n - K n) (K n + 1) .even) * (ell : ℝ))
      let mean : ℝ := ((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ)
      |B * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .even)))
            ell z.toNat : ℝ)) -
        normalDensity 1 (((z : ℝ) - (ell : ℝ) * mean) / B)| < ε := by
  intro ε hε
  have hbase := hbase
    (min u 1 / 2) (ε / 2) (half_pos (lt_min hu0 one_pos)) (half_pos hε)
  rw [min_eq_left hu1] at hbase
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [hbase, hmR.eventually_gt_atTop 0] with n hllt hmn
  intro ell hlo hhi z
  dsimp only
  have hNr : (0 : ℝ) < (m n : ℝ) := hmn
  have hδ : u / 2 * (m n : ℝ) ≤ (ell : ℝ) := by
    calc
      u / 2 * (m n : ℝ) ≤ u * (m n : ℝ) := by nlinarith
      _ ≤ (ell : ℝ) := hlo
  have htwo : (ell : ℝ) ≤ 2 * (m n : ℝ) := by nlinarith
  have hell : (0 : ℝ) < (ell : ℝ) :=
    (mul_pos hu0 hmn).trans_le hlo
  have hp0 : 0 < parameter (m n - K n) (K n + 1) .even :=
    parameter_pos (Nat.sub_pos_of_lt (hKm n)) (by omega) .even
  have hp1 : parameter (m n - K n) (K n + 1) .even < 1 :=
    parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (by omega) .even
  let v := variance (parameter (m n - K n) (K n + 1) .even)
  have hv : 0 < v := variance_pos hp0 hp1
  let N : ℝ := (m n : ℝ)
  let r : ℝ := (ell : ℝ) / N
  let s : ℝ := Real.sqrt r
  let D : ℝ := Real.sqrt (v * (m n : ℝ))
  let B : ℝ := Real.sqrt (v * (ell : ℝ))
  let x : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ))) / D
  let y : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ))) / B
  have hr : 0 < r := div_pos hell hNr
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hD : 0 < D := by
    dsimp [D, v]
    positivity
  have hB : B = D * s := by
    have hNpos : 0 < N := hNr
    have hcan : v * N * ((ell : ℝ) / N) = v * (ell : ℝ) := by
      field_simp [hNpos.ne']
    change Real.sqrt (v * (ell : ℝ)) =
      Real.sqrt (v * N) * Real.sqrt ((ell : ℝ) / N)
    rw [← Real.sqrt_mul (mul_nonneg hv.le hNpos.le), hcan]
  have hsquare : s ^ 2 = r := Real.sq_sqrt hr.le
  have hsy : s * y = x := by
    dsimp [y, x]
    rw [hB]
    field_simp [hs.ne', hD.ne']
  have hg := normalDensity_mul_sq hs 1 y
  rw [mul_one, hsquare, hsy] at hg
  have hGaussian : normalDensity 1 y = s * normalDensity r x := by
    have ht := (eq_div_iff hs.ne').mp hg
    simpa [mul_comm] using ht.symm
  have he := hllt ell hδ htwo z
  change |D * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
    normalDensity r x| < ε / 2 at he
  change |B * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
    normalDensity 1 y| < ε
  have hr2 : r ≤ 2 := (div_le_iff₀ hNr).mpr htwo
  have hs2 : s ≤ 2 := by
    have ht : s ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hr2
    have ht2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    exact ht.trans ht2
  calc
    |B * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity 1 y| = s * |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity r x| := by
        rw [hB, hGaussian]
        have hfactor :
            (D * s) * (if z < 0 then 0 else
              (normalizer (stepWeights
                (rowPMF (parameter (m n - K n) (K n + 1) .even)))
                ell z.toNat : ℝ)) - s * normalDensity r x =
            s * (D * (if z < 0 then 0 else
              (normalizer (stepWeights
                (rowPMF (parameter (m n - K n) (K n + 1) .even)))
                ell z.toNat : ℝ)) - normalDensity r x) := by ring
        rw [hfactor, abs_mul, abs_of_pos hs]
    _ ≤ 2 * |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity r x| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left he (by norm_num)
    _ = ε := by ring


/-- Source-shaped white offset window from a supplied moving-row LLT. -/
theorem whiteWindow (m K : ℕ → ℕ) (hKtop : Tendsto K atTop atTop)
    (hbase : UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .odd))
      (fun n => K n + 1)
      (fun n => ((m n - K n : ℕ) : ℝ) / ((K n + 1 : ℕ) : ℝ))
      (fun n => Dcirc (m n) (K n)))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℤ,
      |(j : ℝ)| ≤ (K n : ℝ) ^ (3 / 4 : ℝ) → ∀ z : ℤ,
      let ell : ℤ := ⌊u * (K n : ℝ)⌋ + j
      let mean : ℝ := ((m n - K n : ℕ) : ℝ) / ((K n + 1 : ℕ) : ℝ)
      |Dcirc (m n) (K n) * (if 0 < ell ∧ 0 ≤ z then
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
            ell.toNat z.toNat : ℝ) else 0) -
        normalDensity u (((z : ℝ) - (ell : ℝ) * mean) / Dcirc (m n) (K n))| < ε := by
  intro ε hε
  obtain ⟨d, hd, hclose⟩ := normalDensity_uniform
    (half_pos hu0) (by linarith : u / 2 ≤ 2) (half_pos hε)
  have hbase := hbase
    (u / 2) (ε / 2) (half_pos hu0) (half_pos hε)
  have hη := zeroDensity_window_error K hKtop (u := u)
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr hKtop
  have hmin : 0 < min (min (u / 2) 1) d :=
    lt_min (lt_min (half_pos hu0) zero_lt_one) hd
  filter_upwards [hbase, hη.eventually (gt_mem_nhds hmin),
    hKR.eventually_gt_atTop 0] with n hllt hηn hKn
  intro j hj z
  dsimp only
  let ell : ℤ := ⌊u * (K n : ℝ)⌋ + j
  let A : ℝ := ((K n + 1 : ℕ) : ℝ)
  let r : ℝ := (ell : ℝ) / A
  let D : ℝ := Dcirc (m n) (K n)
  let x : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((m n - K n : ℕ) : ℝ) / A)) / D
  have hK : (0 : ℝ) < (K n : ℝ) := hKn
  have hA : 0 < A := by dsimp [A]; positivity
  have hKA : (K n : ℝ) ≤ A := by dsimp [A]; push_cast; linarith
  have hfloor : |((ell : ℝ) - u * (K n : ℝ))| ≤
      1 + (K n : ℝ) ^ (3 / 4 : ℝ) :=
    zeroDensity_window_abs_length u (K n) j hj
  have hnum : |(ell : ℝ) - u * A| ≤
      (1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      |(ell : ℝ) - u * A| = |((ell : ℝ) - u * (K n : ℝ)) - u| := by
        congr 1
        dsimp [A]
        push_cast
        ring
      _ ≤ |(ell : ℝ) - u * (K n : ℝ)| + |u| := abs_sub _ _
      _ ≤ (1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [abs_of_pos hu0]
        linarith
  have hrError : |r - u| ≤
      ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ) := by
    calc
      |r - u| = |(ell : ℝ) - u * A| / A := by
        have hid : r - u = ((ell : ℝ) - u * A) / A := by
          dsimp [r]
          field_simp
        rw [hid, abs_div, abs_of_pos hA]
      _ ≤ |(ell : ℝ) - u * A| / (K n : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hK hKA
      _ ≤ ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ) := by
        apply (div_le_iff₀ hK).mpr
        simpa [div_mul_cancel₀ _ hK.ne'] using hnum
  have hsmall : |r - u| < min (min (u / 2) 1) d := hrError.trans_lt hηn
  have hhalf : |r - u| < u / 2 :=
    hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hone : |r - u| < 1 :=
    hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdr : |r - u| < d := hsmall.trans_le (min_le_right _ _)
  have hrlo : u / 2 < r := by
    have ht := (abs_lt.mp hhalf).1
    linarith
  have hrhi : r < 2 := by
    have ht := (abs_lt.mp hone).2
    linarith
  have hellR : (0 : ℝ) < (ell : ℝ) := by
    by_contra h
    have hle : (ell : ℝ) ≤ 0 := le_of_not_gt h
    have hrle : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hA.le
    linarith
  have hell : 0 < ell := by exact_mod_cast hellR
  have hcast : ((ell.toNat : ℕ) : ℝ) = (ell : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hell.le)
  have hrNat : ((ell.toNat : ℕ) : ℝ) / A = r := by rw [hcast]
  have hloN : u / 2 * A ≤ ((ell.toNat : ℕ) : ℝ) := by
    apply (le_div_iff₀ hA).mp
    rw [hrNat]
    exact hrlo.le
  have hhiN : ((ell.toNat : ℕ) : ℝ) ≤ 2 * A := by
    apply (div_le_iff₀ hA).mp
    rw [hrNat]
    exact hrhi.le
  have he := hllt ell.toNat hloN hhiN z
  rw [hcast] at he
  change |D * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
        ell.toNat z.toNat : ℝ)) - normalDensity r x| < ε / 2 at he
  have hdense : |normalDensity r x - normalDensity u x| < ε / 2 :=
    hclose r ⟨hrlo.le, hrhi.le⟩ u ⟨(half_lt_self hu0).le, by linarith⟩ hdr x
  have hatom : (if 0 < ell ∧ 0 ≤ z then
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
        ell.toNat z.toNat : ℝ) else 0) =
      (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
          ell.toNat z.toNat : ℝ)) := by
    by_cases hz : z < 0
    · simp [hz, not_le_of_gt hz]
    · have hz0 : 0 ≤ z := le_of_not_gt hz
      simp [hell, hz, hz0]
  change |D * (if 0 < ell ∧ 0 ≤ z then
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
        ell.toNat z.toNat : ℝ) else 0) - normalDensity u x| < ε
  rw [hatom]
  calc
    |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
          ell.toNat z.toNat : ℝ)) - normalDensity u x| ≤
        |D * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
            ell.toNat z.toNat : ℝ)) - normalDensity r x| +
          |normalDensity r x - normalDensity u x| := by
      have ht := abs_sub_le
        (D * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
            ell.toNat z.toNat : ℝ))) (normalDensity r x) (normalDensity u x)
      linarith
    _ < ε / 2 + ε / 2 := add_lt_add he hdense
    _ = ε := by ring


end MinimalFactorizationsLongCycle.Proofs.N6
