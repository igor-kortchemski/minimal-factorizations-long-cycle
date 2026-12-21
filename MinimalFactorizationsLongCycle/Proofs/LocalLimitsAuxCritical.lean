/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Borel–Tanner estimates for Lemma 3.10

Stirling's formula gives convergence at positive rescaled sites. Separate bounds
at zero and infinity yield uniform convergence over the lattice.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Multitype.TwoType BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators

namespace MinimalFactorizationsLongCycle.Proofs.N6

private theorem tanner_atom (p : ℝ≥0) (hp : p < 1) {ell : ℕ} (hell : 0 < ell) (k : ℕ) :
    let q : ℝ := (p : ℝ) * (ell + k : ℕ)
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) =
      (ell : ℝ) / (ell + k : ℕ) * (Real.exp (-q) * q ^ k / k.factorial) := by
  dsimp only
  rw [rowNormalizer_eq_borelTannerAtom p hp hell k, borelTannerAtom, Real.coe_toNNReal]
  positivity

private theorem stirling_atom (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    {ell k : ℕ} (hell : 0 < ell) (hk : 0 < k) :
    let q : ℝ := (p : ℝ) * (ell + k : ℕ)
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) =
      (ell : ℝ) / (ell + k : ℕ) *
        (Real.exp ((k : ℝ) * Real.log (q / k) + k - q) /
          (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k)) := by
  dsimp only
  rw [tanner_atom p hp1 hell]
  let q : ℝ := (p : ℝ) * (ell + k : ℕ)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hq : 0 < q := by dsimp [q]; positivity
  congr 1
  change Real.exp (-q) * q ^ k / k.factorial =
    Real.exp ((k : ℝ) * Real.log (q / k) + k - q) /
      (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k)
  rw [Stirling.stirlingSeq, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_nat_mul, Real.exp_log (div_pos hq hkR), div_pow, div_pow]
  rw [show Real.exp (k : ℝ) = Real.exp 1 ^ k by
    rw [← Real.exp_nat_mul, mul_one]]
  have hs : 0 < Real.sqrt (2 * (k : ℝ)) := by positivity
  field_simp

private theorem poisson_log_kernel_le {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    k * Real.log (q / k) + k - q ≤ -(Real.sqrt q - Real.sqrt k) ^ 2 := by
  have hs : 0 < Real.sqrt (q / k) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by positivity)] at hlog
  have hbound := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * k by positivity)
  have he : k * Real.sqrt (q / k) = Real.sqrt q * Real.sqrt k := by
    rw [Real.sqrt_div hq.le]
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.mpr hk).ne').mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt hk.le, mul_comm]
  rw [mul_sub, mul_one, show 2 * k * Real.sqrt (q / k) =
    2 * (k * Real.sqrt (q / k)) by ring, he] at hbound
  nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt hk.le]

private theorem stirling_atom_le (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    {ell k : ℕ} (hell : 0 < ell) (hk : 0 < k) :
    let q : ℝ := (p : ℝ) * (ell + k : ℕ)
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) ≤
      (ell : ℝ) / (ell + k : ℕ) *
        (Real.exp (-(Real.sqrt q - Real.sqrt k) ^ 2) /
          (Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi)) := by
  dsimp only
  rw [stirling_atom p hp0 hp1 hell hk]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  gcongr
  · exact poisson_log_kernel_le (by positivity) hkR
  · exact Stirling.sqrt_pi_le_stirlingSeq hk.ne'

/-- The log kernel differs from its quadratic term by a cubic remainder. -/
private theorem log_kernel_quadratic {t : ℝ} (ht : |t| < 1) :
    |Real.log (1 + t) - t + t ^ 2 / 2| ≤ |t| ^ 3 / (1 - |t|) := by
  have he := Real.abs_log_sub_add_sum_range_le (x := -t) (by simpa only [abs_neg] using ht) 2
  norm_num [Finset.sum_range_succ, abs_neg] at he
  convert he using 2
  ring

private theorem log_kernel_limit (k t : ℕ → ℝ) {y : ℝ}
    (hk : ∀ᶠ n in atTop, 0 ≤ k n) (ht : Tendsto t atTop (𝓝 0))
    (hkt : Tendsto (fun n => k n * t n ^ 2) atTop (𝓝 y)) :
    Tendsto (fun n => k n * (Real.log (1 + t n) - t n)) atTop (𝓝 (-y / 2)) := by
  have hat : Tendsto (fun n => |t n|) atTop (𝓝 0) := by simpa using ht.abs
  have hrem : Tendsto (fun n => k n * (Real.log (1 + t n) - t n + t n ^ 2 / 2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hat
    rw [sub_zero] at hden
    have hbound := (hkt.mul hat).div hden one_ne_zero
    rw [mul_zero, zero_div] at hbound
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hbound
    filter_upwards [hk, hat.eventually_lt_const zero_lt_one] with n hkn htn
    rw [abs_mul, abs_of_nonneg hkn]
    calc
      _ ≤ k n * (|t n| ^ 3 / (1 - |t n|)) :=
        mul_le_mul_of_nonneg_left (log_kernel_quadratic htn) hkn
      _ = _ := by change _ = (k n * t n ^ 2 * |t n|) / _; rw [pow_succ, sq_abs]; ring
  have h := hrem.sub (hkt.div_const 2)
  rw [zero_sub] at h
  rw [neg_div]
  refine h.congr fun n => ?_
  ring

private theorem tanner_gap_limit (p : ℕ → ℝ≥0) (ell k : ℕ → ℕ) (D : ℕ → ℝ)
    (hD : Tendsto D atTop atTop)
    (hp1 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 1)) {L A x : ℝ}
    (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n)) atTop (𝓝 L))
    (hGap : Tendsto (fun n => (1 - (p n : ℝ)) * Real.sqrt (D n)) atTop (𝓝 A))
    (hK : Tendsto (fun n => (k n : ℝ) / D n) atTop (𝓝 x)) :
    Tendsto (fun n => ((p n : ℝ) * ((ell n : ℝ) + k n) - k n) / Real.sqrt (D n))
      atTop (𝓝 (L - A * x)) := by
    have hh := (hp1.mul hEll).sub (hGap.mul hK)
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have hs := Real.sq_sqrt hn.le
    have hs0 := (Real.sqrt_pos.mpr hn).ne'
    field_simp [hn.ne', hs0]
    rw [hs]
    ring

private theorem ratio_div_scale (ell : ℕ → ℕ) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    {L : ℝ} (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n)) atTop (𝓝 L)) :
    Tendsto (fun n => (ell n : ℝ) / D n) atTop (𝓝 0) := by
    apply (hEll.div_atTop (Real.tendsto_sqrt_atTop.comp hD)).congr'
    filter_upwards [hD.eventually_gt_atTop 0] with n hn
    change (ell n : ℝ) / Real.sqrt (D n) / Real.sqrt (D n) = _
    rw [div_div, ← sq, Real.sq_sqrt hn.le]

private theorem tanner_interior (p : ℕ → ℝ≥0) (ell k : ℕ → ℕ) (D : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1)
    (hD : Tendsto D atTop atTop)
    (hp1 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 1))
    {L A x : ℝ} (hL : 0 < L) (hx : 0 < x)
    (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n)) atTop (𝓝 L))
    (hGap : Tendsto (fun n => (1 - (p n : ℝ)) * Real.sqrt (D n)) atTop (𝓝 A))
    (hK : Tendsto (fun n => (k n : ℝ) / D n) atTop (𝓝 x)) :
    Tendsto (fun n => D n * (normalizer (stepWeights (rowPMF (p n))) (ell n) (k n) : ℝ))
      atTop (𝓝 (L / (x * Real.sqrt (2 * x) * Real.sqrt Real.pi) *
        Real.exp (-((L - A * x) ^ 2 / x) / 2))) := by
  let q n : ℝ := (p n : ℝ) * (ell n + k n : ℕ)
  let t n : ℝ := (q n - k n) / k n
  let b n : ℝ := (q n - k n) / Real.sqrt (D n)
  have hD₀ := hD.eventually_gt_atTop 0
  have hB : Tendsto b atTop (𝓝 (L - A * x)) :=
    by simpa only [b, q, Nat.cast_add] using tanner_gap_limit p ell k D hD hp1 hEll hGap hK
  have hEllD := ratio_div_scale ell D hD hEll
  have hkTop : Tendsto k atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply (hD.atTop_mul_pos hx hK).congr'
    filter_upwards [hD₀] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have hellTop : Tendsto ell atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply ((Real.tendsto_sqrt_atTop.comp hD).atTop_mul_pos hL hEll).congr'
    filter_upwards [hD₀] with n hn
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn).ne'
  have hK₀ := hkTop.eventually_gt_atTop 0
  have ht : Tendsto t atTop (𝓝 0) := by
    have hh := (hB.div hK hx.ne').div_atTop (Real.tendsto_sqrt_atTop.comp hD)
    apply hh.congr'
    filter_upwards [hD₀, hK₀] with n hn hk
    have hkR : (0 : ℝ) < k n := by exact_mod_cast hk
    change b n / ((k n : ℝ) / D n) / Real.sqrt (D n) = _
    dsimp only [b, t]
    field_simp [hn.ne', hkR.ne', (Real.sqrt_pos.mpr hn).ne']
    rw [Real.sq_sqrt hn.le]
  have hkt : Tendsto (fun n => (k n : ℝ) * t n ^ 2) atTop (𝓝 ((L - A * x) ^ 2 / x)) := by
    apply ((hB.pow 2).div hK hx.ne').congr'
    filter_upwards [hD₀, hK₀] with n hn hk
    have hkR : (0 : ℝ) < k n := by exact_mod_cast hk
    dsimp [b, t]
    rw [div_pow, Real.sq_sqrt hn.le, div_div]
    field_simp [hn.ne', hkR.ne']
  have hlog := (Real.continuous_exp.tendsto _).comp
    (log_kernel_limit (fun n => (k n : ℝ)) t
      (Eventually.of_forall fun _ => Nat.cast_nonneg _) ht hkt)
  have hDen : Tendsto (fun n => (((ell n : ℝ) + k n) / D n) *
        Real.sqrt (2 * ((k n : ℝ) / D n)) * Stirling.stirlingSeq (k n))
      atTop (𝓝 (x * Real.sqrt (2 * x) * Real.sqrt Real.pi)) := by
    have hs := (hEllD.add hK).mul ((hK.const_mul 2).sqrt)
    rw [zero_add] at hs
    simpa only [add_div, Function.comp_apply] using hs.mul (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkTop)
  have hh := (hEll.div hDen (by positivity)).mul hlog
  apply hh.congr'
  filter_upwards [hD₀, hp, hK₀, hellTop.eventually_gt_atTop 0] with n hn hp' hk he
  rw [stirling_atom _ hp'.1 hp'.2 he hk]
  have hkR : (0 : ℝ) < k n := by exact_mod_cast hk
  change _ = D n * ((ell n : ℝ) / (ell n + k n : ℕ) *
    (Real.exp ((k n : ℝ) * Real.log (q n / k n) + k n - q n) /
      (Real.sqrt (2 * (k n : ℝ)) * Stirling.stirlingSeq (k n))))
  have harg : 1 + t n = q n / k n := by
    dsimp [t]
    field_simp
    ring
  have hexp : (k n : ℝ) * (Real.log (1 + t n) - t n) =
      (k n : ℝ) * Real.log (q n / k n) + k n - q n := by
    rw [harg, mul_sub]
    dsimp only [t]
    field_simp
    ring
  change ((ell n : ℝ) / Real.sqrt (D n)) /
      ((((ell n : ℝ) + k n) / D n) * Real.sqrt (2 * ((k n : ℝ) / D n)) *
        Stirling.stirlingSeq (k n)) *
      Real.exp ((k n : ℝ) * (Real.log (1 + t n) - t n)) = _
  rw [hexp, Nat.cast_add]
  rw [show 2 * ((k n : ℝ) / D n) = (2 * k n) / D n by ring,
    Real.sqrt_div (by positivity : 0 ≤ 2 * (k n : ℝ))]
  have hs0 := (Real.sqrt_pos.mpr hn).ne'
  have hs1 : 0 < (ell n : ℝ) + k n := by positivity
  have hs2 := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (k n : ℝ))).ne'
  have hs3 := (Stirling.sqrt_pi_le_stirlingSeq hk.ne').trans_lt' (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp [hn.ne', hs0, hs1.ne', hs2, hs3.ne']

private theorem tanner_sqrt_bound {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    {ell k : ℕ} (hell : 0 < ell) :
    let z : ℝ := (ell : ℝ) + k
    let q : ℝ := (p : ℝ) * z
    let B : ℝ := if k = 0 then 1 else (ell : ℝ) / (z * Real.sqrt k)
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) ≤
      B * Real.exp (-((q - k) ^ 2 / (4 * z))) := by
  dsimp only
  let z : ℝ := (ell : ℝ) + k
  let q : ℝ := (p : ℝ) * z
  have hz : 0 < z := by dsimp [z]; positivity
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hq : 0 < q := mul_pos hp0R hz
  have hqz : q ≤ z := by dsimp [q]; nlinarith
  by_cases hk : k = 0
  · subst k
    rw [tanner_atom p hp1 hell 0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      Nat.cast_zero, add_zero, sub_zero, ite_true, one_mul]
    rw [div_self (by exact_mod_cast hell.ne'), one_mul]
    apply Real.exp_le_exp.mpr
    have hqle : (p : ℝ) * ell ≤ (ell : ℝ) := by simpa [q, z] using hqz
    have hqge : 0 ≤ (p : ℝ) * ell := by positivity
    have hEll : (0 : ℝ) < ell := by exact_mod_cast hell
    rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hqge (sub_nonneg.mpr hqle)]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hkz : (k : ℝ) ≤ z := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) ell]
    have hs : Real.sqrt q + Real.sqrt k ≤ 2 * Real.sqrt z := by
      have h₁ := Real.sqrt_le_sqrt hqz
      have h₂ := Real.sqrt_le_sqrt hkz
      linarith
    have he : (q - k : ℝ) ^ 2 / (4 * z) ≤ (Real.sqrt q - Real.sqrt k) ^ 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt q + Real.sqrt k) hs 2
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (Real.sqrt q - Real.sqrt k))
      have hdiff : q - k = (Real.sqrt q - Real.sqrt k) * (Real.sqrt q + Real.sqrt k) := by
        nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt hkR.le]
      rw [hdiff, mul_pow]
      nlinarith [Real.sq_sqrt hz.le]
    have hden : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi := by
      calc
        _ ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ _ := le_mul_of_one_le_right (Real.sqrt_nonneg _) (by
          rw [← Real.sqrt_one]
          apply Real.sqrt_le_sqrt
          linarith [Real.one_le_pi_div_two])
    have h := stirling_atom_le p hp0 hp1 hell (Nat.pos_of_ne_zero hk)
    dsimp only at h
    simp only [Nat.cast_add] at h
    apply h.trans
    rw [ite_eq_right hk]
    change (ell : ℝ) / z * (Real.exp (-(Real.sqrt q - Real.sqrt k) ^ 2) /
      (Real.sqrt (2 * (k : ℝ)) * Real.sqrt Real.pi)) ≤ _
    rw [show (ell : ℝ) / (z * Real.sqrt k) * Real.exp (-((q - k) ^ 2 / (4 * z))) =
      (ell : ℝ) / z * (Real.exp (-((q - k) ^ 2 / (4 * z))) / Real.sqrt k) by ring]
    gcongr

private theorem tanner_small_bound {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    {ell k : ℕ} (hell : 0 < ell) {D B b : ℝ} (hD : 0 < D) (hB : 0 < B)
    (hb : 0 < b) (hEll : (ell : ℝ) ≤ B * Real.sqrt D)
    (hzD : (ell : ℝ) + k ≤ D)
    (hgap : b * Real.sqrt D ≤ (p : ℝ) * ((ell : ℝ) + k) - k) :
    let W := D / ((ell : ℝ) + k)
    D * (normalizer (stepWeights (rowPMF p)) ell k : ℝ) ≤
      (4 * B ^ 2 + 2 * B) * (W ^ 2 * Real.exp (-(b ^ 2 / 4) * W)) := by
  dsimp only
  let z : ℝ := (ell : ℝ) + k
  let W := D / z
  let q := (p : ℝ) * z
  let F : ℝ := if k = 0 then 1 else (ell : ℝ) / (z * Real.sqrt k)
  have hz : 0 < z := by dsimp [z]; positivity
  have hE : Real.exp (-((q - k) ^ 2 / (4 * z))) ≤ Real.exp (-(b ^ 2 / 4) * W) := by
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (mul_nonneg hb.le (Real.sqrt_nonneg D)) hgap 2
    rw [mul_pow, Real.sq_sqrt hD.le] at hh
    dsimp [W]
    have hh' := div_le_div_of_nonneg_right hh (show 0 ≤ 4 * z by positivity)
    linarith only [hh', show b ^ 2 * D / (4 * z) = b ^ 2 / 4 * (D / z) by ring]
  have hF : D * F ≤ (4 * B ^ 2 + 2 * B) * W ^ 2 := by
    by_cases h : k ≤ ell
    · have hF1 : F ≤ 1 := by
        by_cases hk : k = 0
        · simp [F, hk]
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hr : 1 ≤ Real.sqrt (k : ℝ) := by simpa using Real.sqrt_le_sqrt hk1
          dsimp only [F]
          rw [ite_eq_right hk, div_le_one (by positivity)]
          have hl : (ell : ℝ) ≤ z := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) k]
          exact hl.trans (le_mul_of_one_le_right hz.le hr)
      have hz2 : z ≤ 2 * B * Real.sqrt D := by
        have hcast : (k : ℝ) ≤ ell := by exact_mod_cast h
        dsimp [z]
        linarith
      have hsq := pow_le_pow_left₀ hz.le hz2 2
      rw [mul_pow, Real.sq_sqrt hD.le] at hsq
      have hW : D ≤ (4 * B ^ 2) * W ^ 2 := by
        dsimp [W]
        rw [div_pow, ← mul_div_assoc]
        apply (le_div_iff₀ (sq_pos_of_pos hz)).2
        nlinarith [mul_le_mul_of_nonneg_left hsq hD.le]
      calc
        _ ≤ D := mul_le_of_le_one_right hD.le hF1
        _ ≤ _ := hW.trans (by gcongr; linarith)
    · have hk : 0 < k := by omega
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      have hz2 : z ≤ 2 * (k : ℝ) := by
        have hcast : (ell : ℝ) ≤ k := by exact_mod_cast (show ell ≤ k by omega)
        dsimp [z]
        linarith
      have hkD : (k : ℝ) ≤ D := by
        linarith [Nat.cast_nonneg (α := ℝ) ell]
      have h1 : (ell : ℝ) * z ≤ 2 * B * D * Real.sqrt k := by
        calc
          _ ≤ (B * Real.sqrt D) * (2 * (k : ℝ)) := by gcongr
          _ = 2 * B * Real.sqrt D * Real.sqrt k * Real.sqrt k := by
            rw [mul_assoc (2 * B * Real.sqrt D), ← sq, Real.sq_sqrt hkR.le]
            ring
          _ ≤ 2 * B * Real.sqrt D * Real.sqrt D * Real.sqrt k := by
            gcongr
          _ = _ := by
            rw [mul_assoc (2 * B), ← sq, Real.sq_sqrt hD.le]
      have hh : D * F ≤ (2 * B) * W ^ 2 := by
        dsimp only [F]
        rw [ite_eq_right hk.ne']
        dsimp [W]
        rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hz)).mpr
        have hh := mul_le_mul_of_nonneg_left h1 (mul_nonneg hD.le hz.le)
        nlinarith
      exact hh.trans (by gcongr; linarith [sq_nonneg B])
  calc
    _ ≤ D * (F * Real.exp (-((q - k) ^ 2 / (4 * z)))) :=
      mul_le_mul_of_nonneg_left (tanner_sqrt_bound hp0 hp1 hell) hD.le
    _ = D * F * Real.exp (-((q - k) ^ 2 / (4 * z))) := by ring
    _ ≤ ((4 * B ^ 2 + 2 * B) * W ^ 2) * Real.exp (-(b ^ 2 / 4) * W) := by
      gcongr
    _ = _ := by ring

private theorem tanner_at_zero (p : ℕ → ℝ≥0) (ell k : ℕ → ℕ) (D : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1)
    (hD : Tendsto D atTop atTop)
    (hp1 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 1)) {L A : ℝ} (hL : 0 < L)
    (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n)) atTop (𝓝 L))
    (hGap : Tendsto (fun n => (1 - (p n : ℝ)) * Real.sqrt (D n)) atTop (𝓝 A))
    (hK : Tendsto (fun n => (k n : ℝ) / D n) atTop (𝓝 0)) :
    Tendsto (fun n => D n * (normalizer (stepWeights (rowPMF (p n))) (ell n) (k n) : ℝ))
      atTop (𝓝 0) := by
  let W n := D n / ((ell n : ℝ) + k n)
  have he := (ratio_div_scale ell D hD hEll).add hK
  simp only [zero_add, ← add_div] at he
  have hell : ∀ᶠ n in atTop, 0 < ell n := by
    filter_upwards [hEll.eventually_const_lt hL] with n hn
    by_contra! h
    have hz : ell n = 0 := by omega
    simp [hz] at hn
  have hW : Tendsto W atTop atTop := by
    have hh : Tendsto (fun n => ((ell n : ℝ) + k n) / D n) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨he, ?_⟩
      filter_upwards [hell, hD.eventually_gt_atTop 0] with n hn hd
      exact div_pos (by positivity) hd
    exact (tendsto_inv_nhdsGT_zero.comp hh).congr fun n => inv_div _ _
  have hg := tanner_gap_limit p ell k D hD hp1 hEll hGap hK
  rw [mul_zero, sub_zero] at hg
  have hlow : 0 < (L / 2) ^ 2 / 4 := by positivity
  have hdecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ hlow).comp hW
  simp only [Real.rpow_ofNat] at hdecay
  have hdecay' := hdecay.const_mul (4 * (L + 1) ^ 2 + 2 * (L + 1))
  rw [mul_zero] at hdecay'
  apply squeeze_zero' ?_ ?_ hdecay'
  · filter_upwards [hD.eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [hD.eventually_gt_atTop 0, hell, hp,
      hg.eventually_const_le (half_lt_self hL), he.eventually_le_const zero_lt_one,
      hEll.eventually_le_const (by linarith : L < L + 1)] with n hd hl hp' hg' hsum hhi
    exact tanner_small_bound hp'.1 hp'.2 hl hd (by positivity) (half_pos hL)
      ((div_le_iff₀ (Real.sqrt_pos.mpr hd)).mp hhi)
      (by simpa only [one_mul] using (div_le_iff₀ hd).mp hsum)
      ((le_div_iff₀ (Real.sqrt_pos.mpr hd)).mp hg')

private theorem tanner_at_infty (p : ℕ → ℝ≥0) (ell k : ℕ → ℕ) (D : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1)
    (hD : Tendsto D atTop atTop) {L : ℝ} (hL : 0 < L)
    (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n)) atTop (𝓝 L))
    (hK : Tendsto (fun n => (k n : ℝ) / D n) atTop atTop) :
    Tendsto (fun n => D n * (normalizer (stepWeights (rowPMF (p n))) (ell n) (k n) : ℝ))
      atTop (𝓝 0) := by
  have hx : Tendsto (fun n => ((k n : ℝ) / D n) * Real.sqrt ((k n : ℝ) / D n)) atTop atTop :=
    hK.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hK)
  apply squeeze_zero' ?_ ?_ (hEll.div_atTop hx)
  · filter_upwards [hD.eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [hD.eventually_gt_atTop 0, hp, hEll.eventually_const_lt hL,
      hK.eventually_gt_atTop 0] with n hd hp' hl hk
    have hEll' : 0 < ell n := by
      by_contra! hh
      have hz : ell n = 0 := by omega
      simp [hz] at hl
    have hkR : 0 < (k n : ℝ) := (div_pos_iff_of_pos_right hd).mp hk
    have hk' : k n ≠ 0 := by exact_mod_cast hkR.ne'
    have h := tanner_sqrt_bound hp'.1 hp'.2 (k := k n) hEll'
    dsimp only at h
    rw [ite_eq_right hk'] at h
    calc
      _ ≤ D n * ((ell n : ℝ) / (((ell n : ℝ) + k n) * Real.sqrt (k n)) *
          Real.exp (-(((p n : ℝ) * ((ell n : ℝ) + k n) - k n) ^ 2 / (4 * ((ell n : ℝ) + k n))))) :=
        mul_le_mul_of_nonneg_left h hd.le
      _ ≤ D n * ((ell n : ℝ) / ((k n : ℝ) * Real.sqrt (k n)) * 1) := by
        gcongr
        · linarith [Nat.cast_nonneg (α := ℝ) (ell n)]
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      _ = _ := by
        change _ = ((ell n : ℝ) / Real.sqrt (D n)) /
          (((k n : ℝ) / D n) * Real.sqrt ((k n : ℝ) / D n))
        rw [Real.sqrt_div hkR.le]
        field_simp [hd.ne', hkR.ne', (Real.sqrt_pos.mpr hd).ne', (Real.sqrt_pos.mpr hkR).ne']

private noncomputable def tannerDensity (L A x : ℝ) : ℝ :=
  if 0 < x then L / (x * Real.sqrt (2 * x) * Real.sqrt Real.pi) *
      Real.exp (-((L - A * x) ^ 2 / x) / 2) else 0

private theorem tannerDensity_nonneg {L A x : ℝ} (hL : 0 ≤ L) :
    0 ≤ tannerDensity L A x := by
  unfold tannerDensity
  split_ifs <;> positivity

private theorem tannerDensity_at_infty {L A : ℝ} (hL : 0 ≤ L) :
    Tendsto (tannerDensity L A) atTop (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ => x * Real.sqrt (2 * x) * Real.sqrt Real.pi) atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp
      (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)))).atTop_mul_const
        (Real.sqrt_pos.mpr Real.pi_pos)
  apply squeeze_zero' (Eventually.of_forall fun _ => tannerDensity_nonneg hL) ?_
    ((tendsto_const_nhds (x := L)).div_atTop htop)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [tannerDensity, ite_eq_left hx]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))

private theorem tannerDensity_continuousAt {L A x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) :
    ContinuousAt (tannerDensity L A) x := by
  rcases hx.eq_or_lt with rfl | hx
  · have hpos : Tendsto (tannerDensity L A) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      let C := L / (Real.sqrt 2 * Real.sqrt Real.pi)
      have hdom : Tendsto (fun y : ℝ => y⁻¹ ^ 2 * Real.exp (-(L ^ 2 / 8) * y⁻¹))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.rpow_ofNat, Function.comp_def] using
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (L ^ 2 / 8)
            (by positivity)).comp tendsto_inv_nhdsGT_zero
      have hdom' := hdom.const_mul C
      rw [mul_zero] at hdom'
      apply squeeze_zero' (Eventually.of_forall fun _ => tannerDensity_nonneg hL.le) ?_ hdom'
      have hneigh : ∀ᶠ y : ℝ in 𝓝[>] 0, L / 2 ≤ L - A * y := by
        have h : Tendsto (fun y : ℝ => L - A * y) (𝓝[>] 0) (𝓝 L) := by
          simpa using (show ContinuousAt (fun y : ℝ => L - A * y) 0 by fun_prop).tendsto.mono_left
            nhdsWithin_le_nhds
        exact h.eventually_const_le (half_lt_self hL)
      filter_upwards [self_mem_nhdsWithin, hneigh,
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num) : Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ)) |> mem_nhdsWithin_of_mem_nhds]
        with y hy hnear hsmall
      have hy' : 0 < y := hy
      have hsq := pow_le_pow_left₀ (half_pos hL).le hnear 2
      have he : -((L - A * y) ^ 2 / y) / 2 ≤ -(L ^ 2 / 8) * y⁻¹ := by
        have hh := div_le_div_of_nonneg_right hsq hy'.le
        rw [div_pow] at hh
        linarith only [hh, show L ^ 2 / (2 : ℝ) ^ 2 / y = 2 * (L ^ 2 / 8) * y⁻¹ by ring]
      have hden : y ≤ Real.sqrt y := by
        have hss := Real.sq_sqrt hy'.le
        nlinarith [mul_nonneg (Real.sqrt_nonneg y) (show 0 ≤ 1 - Real.sqrt y from
          sub_nonneg.mpr (by simpa using Real.sqrt_le_sqrt (le_of_lt (show y < 1 from hsmall))))]
      have hpref : L / (y * Real.sqrt (2 * y) * Real.sqrt Real.pi) ≤ C * y⁻¹ ^ 2 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hh : C * y⁻¹ ^ 2 = L / (y * (Real.sqrt 2 * y) * Real.sqrt Real.pi) := by
          dsimp [C]
          ring
        rw [hh]
        gcongr
      rw [tannerDensity, ite_eq_left hy']
      calc
        _ ≤ (C * y⁻¹ ^ 2) * Real.exp (-(L ^ 2 / 8) * y⁻¹) :=
          mul_le_mul hpref (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hneg : Tendsto (tannerDensity L A) (𝓝[≤] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ite_eq_right (not_lt.mpr hy)).symm
    rw [ContinuousAt, show tannerDensity L A 0 = 0 by simp [tannerDensity]]
    nth_rewrite 1 [← nhdsLE_sup_nhdsGT (0 : ℝ)]
    rw [tendsto_sup]
    exact ⟨hneg, hpos⟩
  · have hh : ContinuousAt (fun y : ℝ => L / (y * Real.sqrt (2 * y) * Real.sqrt Real.pi) *
        Real.exp (-((L - A * y) ^ 2 / y) / 2)) x := by fun_prop (disch := positivity)
    apply hh.congr
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (ite_eq_left hy).symm

/-- Uniform Borel–Tanner approximation at diverging scales with a finite positive
scaled walk length. -/
private theorem tanner_uniform (p : ℕ → ℝ≥0) (ell : ℕ → ℕ) (D : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1)
    (hD : Tendsto D atTop atTop)
    (hp1 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 1)) {L A : ℝ} (hL : 0 < L)
    (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n)) atTop (𝓝 L))
    (hGap : Tendsto (fun n => (1 - (p n : ℝ)) * Real.sqrt (D n)) atTop (𝓝 A))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      |D n * (normalizer (stepWeights (rowPMF (p n))) (ell n) k : ℝ) -
        tannerDensity L A ((k : ℝ) / D n)| < ε := by
  classical
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  choose k hk using hbad
  let x n := (k n : ℝ) / D (f n)
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ x n := by
    filter_upwards [hf.tendsto_atTop.eventually (hD.eventually_gt_atTop 0)] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  let mass (g : ℕ → ℕ) n :=
    D (f (g n)) * (normalizer (stepWeights (rowPMF (p (f (g n)))))
      (ell (f (g n))) (k (g n)) : ℝ)
  have hcontra (g : ℕ → ℕ) (z : ℝ)
      (hmass : Tendsto (mass g) atTop (𝓝 z))
      (hdens : Tendsto (fun n => tannerDensity L A (x (g n))) atTop (𝓝 z)) : False := by
    have hh := (hmass.sub hdens).abs
    simp only [sub_self, abs_zero] at hh
    obtain ⟨n, hn⟩ := (hh.eventually_lt_const hε).exists
    exact (not_lt_of_ge (hk (g n))) hn
  by_cases hx : Tendsto x atTop atTop
  · refine hcontra id 0 ?_ ?_
    · exact tanner_at_infty (p ∘ f) (ell ∘ f) k (D ∘ f)
        (hf.tendsto_atTop.eventually hp) (hD.comp hf.tendsto_atTop)
        hL (hEll.comp hf.tendsto_atTop) hx
    · exact (tannerDensity_at_infty hL.le).comp hx
  · rw [tendsto_atTop] at hx
    push Not at hx
    obtain ⟨B, hB⟩ := hx
    have hsub : ∃ᶠ n in atTop, x n ∈ Icc 0 B :=
      (hB.and_eventually hnonneg).mono fun _ h => ⟨h.2, h.1.le⟩
    obtain ⟨g, hg, hgmem⟩ := extraction_of_frequently_atTop hsub
    obtain ⟨y, hy, j, hj, hjlim⟩ := isCompact_Icc.tendsto_subseq hgmem
    let r := g ∘ j
    have hf' : Tendsto (f ∘ r) atTop atTop := (hf.comp (hg.comp hj)).tendsto_atTop
    have hxr : Tendsto (x ∘ r) atTop (𝓝 y) := hjlim
    refine hcontra r (tannerDensity L A y) ?_ ?_
    · rcases hy.1.eq_or_lt with rfl | hy'
      · simp only [tannerDensity, lt_irrefl, ite_false]
        exact tanner_at_zero (p ∘ f ∘ r) (ell ∘ f ∘ r) (k ∘ r) (D ∘ f ∘ r)
          (hf'.eventually hp) (hD.comp hf') (hp1.comp hf') hL
          (hEll.comp hf') (hGap.comp hf') hxr
      · rw [tannerDensity, ite_eq_left hy']
        exact tanner_interior (p ∘ f ∘ r) (ell ∘ f ∘ r) (k ∘ r) (D ∘ f ∘ r)
          (hf'.eventually hp) (hD.comp hf') (hp1.comp hf') hL hy'
          (hEll.comp hf') (hGap.comp hf') hxr
    · exact (tannerDensity_continuousAt hL hy.1).tendsto.comp hxr

/-- Substituting the critical-regime parameters gives the density of Lemma 3.10. -/
private theorem tannerDensity_critical {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (x : ℝ) :
    tannerDensity (u * c * Real.sqrt c) (Real.sqrt c) x = paperIGDensity c u x := by
  have he : x - c * u + c * u = x := by ring
  unfold tannerDensity paperIGDensity igDensity
  rw [he]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, ite_eq_left hx]
    congr 1
    · have hpos : 0 ≤ u * c * Real.sqrt c / (x * Real.sqrt (2 * x) * Real.sqrt Real.pi) :=
        by positivity
      rw [← Real.sqrt_sq hpos, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * x),
        Real.sq_sqrt Real.pi_pos.le]
      congr 1
      ring
    · congr 1
      rw [show u * c * Real.sqrt c - Real.sqrt c * x = -(Real.sqrt c * (x - c * u)) by ring,
        neg_sq, mul_pow, Real.sq_sqrt hc.le]
      ring
  · simp [hx]

/-- The white Borel–Tanner atoms converge uniformly to the density of Lemma 3.10
when the walk length divided by the square root of the scale tends to `u c^(3/2)`. -/
theorem whiteCriticalUniform (p : ℕ → ℝ≥0) (ell : ℕ → ℕ) (D : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1)
    (hD : Tendsto D atTop atTop)
    (hp1 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 1)) {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D n))
      atTop (𝓝 (u * c * Real.sqrt c)))
    (hGap : Tendsto (fun n => (1 - (p n : ℝ)) * Real.sqrt (D n)) atTop (𝓝 (Real.sqrt c)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      |D n * (normalizer (stepWeights (rowPMF (p n))) (ell n) k : ℝ) -
        paperIGDensity c u ((k : ℝ) / D n)| < ε := by
  simpa only [tannerDensity_critical hc hu] using
    tanner_uniform p ell D hp hD hp1 (by positivity) hEll hGap hε

end MinimalFactorizationsLongCycle.Proofs.N6
