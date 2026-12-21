/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.LocalLimitsAux

import MinimalFactorizationsLongCycle.Proofs.LocalLimitsAuxCritical
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local limit theorems (Lemmas 3.9, 3.10, 3.17, 4.11)

Proofs of the local limit estimates, using the Borel-row and triangular Gaussian interfaces.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Multitype.TwoType BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators

namespace MinimalFactorizationsLongCycle.Proofs

namespace N6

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

private theorem sumMeasureZ_row_atom (p : ℝ≥0) (n : ℕ) (z : ℤ) :
    (sumMeasureZ (LongCycleFactorization.rowPMF p) n {z}).toReal =
      if z < 0 then 0 else
        (normalizer (stepWeights (LongCycleFactorization.rowPMF p)) n z.toNat : ℝ) := by
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  by_cases hz : z < 0
  · have hempty : (fun (x : Fin n → ℕ) => ∑ i, (x i : ℤ)) ⁻¹' {z} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      have hnonneg : 0 ≤ ∑ i, (x i : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      omega
    simp [hz, hempty]
  · have hs : (fun x : Fin n → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {z} =
        sumEvent n z.toNat := by
      ext x
      simp [sumEvent, ← Nat.cast_sum]
      omega
    rw [hs, JointBridgeLimitAux.iid_sumEvent]
    simp [hz, ENNReal.coe_toReal]


private theorem countRatios (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ}
    (hr : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    Tendsto (fun n => (((m n - K n : ℕ) : ℝ) / m n)) atTop (𝓝 (1 - γ)) ∧
    Tendsto (fun n => (((K n + 1 : ℕ) : ℝ) / m n)) atTop (𝓝 γ) := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  refine ⟨(tendsto_const_nhds.sub hr).congr fun n => ?_, ?_⟩
  · have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne'
    rw [Nat.cast_sub (hKm n).le, sub_div, div_self hm0]
  · simp only [Nat.cast_succ, add_div]
    simpa using hr.add (tendsto_const_nhds.div_atTop hmR :
      Tendsto (fun n => (1 : ℝ) / m n) atTop (𝓝 0))

private theorem count_top_of_ratio {Q m : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (hm : Tendsto m atTop atTop)
    (hQ : Tendsto (fun n => (Q n : ℝ) / m n) atTop (𝓝 q)) : Tendsto Q atTop atTop := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hlow : ∀ᶠ n in atTop, q / 2 ≤ (Q n : ℝ) / m n :=
    hQ.eventually_const_le (by linarith)
  apply tendsto_atTop.2
  intro k
  have htop := hmR.const_mul_atTop (half_pos hq)
  filter_upwards [hlow, htop.eventually_ge_atTop (k : ℝ), hmR.eventually_gt_atTop 0]
    with n hn hn' hmn
  exact_mod_cast hn'.trans ((le_div_iff₀ hmn).mp hn)

private theorem count_ratio_zero (N A m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hNm : Tendsto (fun n => (N n : ℝ) / m n) atTop (𝓝 1))
    (hAm : Tendsto (fun n => (A n : ℝ) / m n) atTop (𝓝 0)) :
    Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0) := by
  have h := hAm.div hNm one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.comp hm |>.eventually_gt_atTop (0 : ℝ)]
    with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

private theorem zeroDensity_K_top (K : ℕ → ℕ)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop) :
    Tendsto K atTop atTop := by
  have hsqrtN : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  apply (hsqrt.atTop_mul_atTop₀ hsqrtN).congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hn
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn).ne'

private theorem window_error (K : ℕ → ℕ) (hKtop : Tendsto K atTop atTop) :
    Tendsto (fun n => (1 + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ)) atTop (𝓝 0) := by
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr hKtop
  have hp := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 4) (by norm_num)).comp hKR
  have hi := tendsto_inv_atTop_zero.comp hKR
  have h := hi.add hp
  have he : (fun n => (K n : ℝ)⁻¹ + (K n : ℝ) ^ (-(1 / 4 : ℝ))) =ᶠ[atTop]
      (fun n => (1 + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ)) := by
    filter_upwards [hKR.eventually_gt_atTop 0] with n hn
    have hpow : (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) =
        (K n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc
        (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) =
            (K n : ℝ) ^ (3 / 4 : ℝ) / (K n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (K n : ℝ) ^ (3 / 4 - 1 : ℝ) := (Real.rpow_sub hn _ _).symm
        _ = (K n : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
    rw [← hpow]
    simp only [div_eq_mul_inv, one_mul, add_mul]
  simpa only [zero_add] using h.congr' he

private theorem window_abs_length (u : ℝ) (K : ℕ) (j : ℤ)
    (hj : |(j : ℝ)| ≤ (K : ℝ) ^ (3 / 4 : ℝ)) :
    |(((⌊u * (K : ℝ)⌋ + j : ℤ) : ℝ) - u * (K : ℝ))| ≤
      1 + (K : ℝ) ^ (3 / 4 : ℝ) := by
  have hfloor := Int.floor_le (u * (K : ℝ))
  have hfloor' := Int.sub_one_lt_floor (u * (K : ℝ))
  have hj' := abs_le.mp hj
  push_cast
  rw [abs_le]
  constructor <;> linarith [hj'.1, hj'.2]

private theorem limitingParameter_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (c : VertexType) : limitingParameter γ c < 1 := by
  change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
  cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith


private theorem limitingParameter_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (c : VertexType) : 0 < limitingParameter γ c := by
  cases c <;> apply Real.toNNReal_pos.mpr <;> linarith

private theorem eventually_unshift {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P (n + 2)) : ∀ᶠ n in atTop, P n := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨b + 2, fun n hn => ?_⟩
  have he := hb (n - 2) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at he

private theorem blackLengthWindow_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKinf : Tendsto K atTop atTop)
    (hzero : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, u * (n : ℝ) ≤ (N : ℝ) → N ≤ n → ∀ k : ℤ,
      |paperBlackScale n (K n) N * (paperWalkSumLaw n (K n) .even N {k}).toReal -
        normalDensity 1 (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .even) /
          paperBlackScale n (K n) N)| < ε := by
  let m : ℕ → ℕ := fun n => n + 2
  let L : ℕ → ℕ := fun n => K (n + 2)
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  have hKm : ∀ n, L n < m n := by
    intro n
    have h := (hK (n + 2) (by omega)).2
    dsimp [L, m]
    omega
  have hm : Tendsto m atTop atTop := hshift
  have hzero' : Tendsto (fun n => (L n : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
    hzero.comp hshift
  intro ε hε
  obtain ⟨hNr, hAr⟩ := countRatios m L hKm hm hzero'
  rw [sub_zero] at hNr
  have hNtop := count_top_of_ratio one_pos hm hNr
  have hAtop : Tendsto (fun n => L n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hKinf.comp hshift)
  have hAN := count_ratio_zero (fun n => m n - L n) (fun n => L n + 1) m hm hNr hAr
  have hbase := N6.blackLLT_zero (fun n => m n - L n) (fun n => L n + 1)
    (fun n => Nat.sub_pos_of_lt (hKm n)) (fun n => Nat.succ_pos _) hNtop hAtop hAN
  have h := N6.blackWindow_zero m L hKm hm hNr (by simpa only [Dbullet] using hbase)
    hu hu1 ε hε
  apply eventually_unshift
  filter_upwards [h] with n hn
  intro N hlo hhi k
  have he := hn N hlo (by exact_mod_cast hhi) k
  simpa only [m, L, paperBlackScale, paperOffspringVariance, paperOffspringMean,
    paperOffspring, paperWalkSumLaw, sumMeasureZ_row_atom, Nat.cast_add, Nat.cast_one] using he


private theorem whiteWindow_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hzero : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ (K n : ℝ) ^ (3 / 4 : ℝ) →
      let N := paperWhiteWindowLength (K n) u j
      ∀ k : ℤ, |paperWhiteScale n (K n) * (paperWalkSumLaw n (K n) .odd N {k}).toReal -
        normalDensity u (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .odd) /
          paperWhiteScale n (K n))| < ε := by
  let m : ℕ → ℕ := fun n => n + 2
  let L : ℕ → ℕ := fun n => K (n + 2)
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  have hKm : ∀ n, L n < m n := by
    intro n
    have h := (hK (n + 2) (by omega)).2
    dsimp [L, m]
    omega
  have hm : Tendsto m atTop atTop := hshift
  have hsqrt' : Tendsto (fun n => (L n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop :=
    hsqrt.comp hshift
  have hzero' : Tendsto (fun n => (L n : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
    hzero.comp hshift
  intro ε hε
  have hbase := LongCycleFactorization.borelZeroDensity_whiteLLT m L hKm hm hsqrt' hzero'
  have h := N6.whiteWindow m L ((zeroDensity_K_top K hsqrt).comp hshift) (by simpa only [Dcirc] using hbase)
    hu hu1 ε hε
  have hKtop := zeroDensity_K_top K hsqrt
  have hη := window_error K hKtop
  apply eventually_unshift
  filter_upwards [h, hshift.eventually (hη.eventually (gt_mem_nhds hu)),
    hshift.eventually ((tendsto_natCast_atTop_atTop.comp hKtop).eventually_gt_atTop (0 : ℝ))]
    with n hn hηn hKn
  intro j hj
  dsimp only
  intro k
  have he := hn j hj k
  dsimp only at he ⊢
  let ell : ℤ := ⌊u * (L n : ℝ)⌋ + j
  have herr := window_abs_length u (L n) j hj
  have hell : 0 < ell := by
    by_contra hnot
    have hell0 : (ell : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnot
    have huK : 0 ≤ u * (L n : ℝ) := mul_nonneg hu.le hKn.le
    have hlow : u * (L n : ℝ) ≤ |(ell : ℝ) - u * (L n : ℝ)| := by
      rw [abs_of_nonpos (by linarith : (ell : ℝ) - u * (L n : ℝ) ≤ 0)]
      linarith
    have hratio : u ≤ (1 + (L n : ℝ) ^ (3 / 4 : ℝ)) / (L n : ℝ) := by
      apply (le_div_iff₀ hKn).mpr
      exact hlow.trans herr
    exact (not_lt_of_ge hratio) hηn
  rw [show (if 0 < ell ∧ 0 ≤ k then
      (normalizer (stepWeights (rowPMF (parameter (m n - L n) (L n + 1) .odd)))
        ell.toNat k.toNat : ℝ) else 0) = (if k < 0 then 0 else
      (normalizer (stepWeights (rowPMF (parameter (m n - L n) (L n + 1) .odd)))
        ell.toNat k.toNat : ℝ)) by
      by_cases hk : k < 0
      · simp [hell, hk, not_le_of_gt hk]
      · simp [hell, hk, le_of_not_gt hk]] at he
  have hcast : ((ell.toNat : ℕ) : ℝ) = (ell : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hell.le
  dsimp only [ell, L] at hcast
  simpa only [hcast, ell, m, L, paperWhiteScale, paperOffspringVariance, paperOffspringMean,
    paperOffspring, paperWalkSumLaw, paperWhiteWindowLength, sumMeasureZ_row_atom, Dcirc,
    Nat.cast_add, Nat.cast_one] using he


private theorem blackLengthWindow_positive (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
        {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, u * (n : ℝ) ≤ (N : ℝ) → N ≤ n → ∀ k : ℤ,
      |paperBlackScale n (K n) N * (paperWalkSumLaw n (K n) .even N {k}).toReal -
        normalDensity 1 (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .even) /
          paperBlackScale n (K n) N)| < ε := by
  let m : ℕ → ℕ := fun n => n + 2
  let L : ℕ → ℕ := fun n => K (n + 2)
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  have hKm : ∀ n, L n < m n := by
    intro n
    have h := (hK (n + 2) (by omega)).2
    dsimp [L, m]
    omega
  have hm : Tendsto m atTop atTop := hshift
  have hratio' : Tendsto (fun n => (L n : ℝ) / (m n : ℝ)) atTop (𝓝 γ) :=
    hratio.comp hshift
  intro ε hε
  let p : ℕ → ℝ≥0 := fun n => parameter (m n - L n) (L n + 1) .even
  let q : ℝ≥0 := limitingParameter γ .even
  have hp0 : ∀ n, 0 < p n := fun n =>
    parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even
  have hp1 : ∀ n, p n < 1 := fun n =>
    parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even
  have hq0 : 0 < q := limitingParameter_pos hγ0 hγ1 .even
  have hq1 : q < 1 := N6.limitingParameter_lt_one hγ0 hγ1 .even
  have hp : Tendsto p atTop (𝓝 q) := N6.parameter_tendsto m L hKm hm hγ0 hγ1 hratio' .even
  have hM : ∀ n, stepMean (rowPMF (p n)) =
      ((L n + 1 : ℕ) : ℝ) / ((m n - L n : ℕ) : ℝ) := fun n =>
    N6.parameter_mean (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hJL : Tendsto (fun n => (m n : ℝ) / (m n : ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmR.eventually_gt_atTop (0 : ℝ)] with n hn
    exact (div_self hn.ne').symm
  have hbase := N6.rowLLT p p q hp0 hp1 hp0 hp1 hq0 hq1 hp hp m m
    (fun n => ((L n + 1 : ℕ) : ℝ) / ((m n - L n : ℕ) : ℝ)) hM hm hm hJL
  have h := N6.blackWindow_unit m L hKm hm (by simpa only [p] using hbase)
    hu hu1 ε hε
  apply eventually_unshift
  filter_upwards [h] with n hn
  intro N hlo hhi k
  have he := hn N hlo (by exact_mod_cast hhi) k
  simpa only [m, L, paperBlackScale, paperOffspringVariance, paperOffspringMean,
    paperOffspring, paperWalkSumLaw, sumMeasureZ_row_atom, Nat.cast_add, Nat.cast_one] using he


private theorem whiteWindow_positive (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ (K n : ℝ) ^ (3 / 4 : ℝ) →
      let N := paperWhiteWindowLength (K n) u j
      ∀ k : ℤ, |paperWhiteScale n (K n) * (paperWalkSumLaw n (K n) .odd N {k}).toReal -
        normalDensity u (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .odd) /
          paperWhiteScale n (K n))| < ε := by
  let m : ℕ → ℕ := fun n => n + 2
  let L : ℕ → ℕ := fun n => K (n + 2)
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  have hKm : ∀ n, L n < m n := by
    intro n
    have h := (hK (n + 2) (by omega)).2
    dsimp [L, m]
    omega
  have hm : Tendsto m atTop atTop := hshift
  have hratio' : Tendsto (fun n => (L n : ℝ) / (m n : ℝ)) atTop (𝓝 γ) :=
    hratio.comp hshift
  intro ε hε
  let p : ℕ → ℝ≥0 := fun n => parameter (m n - L n) (L n + 1) .odd
  let q : ℝ≥0 := limitingParameter γ .odd
  have hp0 : ∀ n, 0 < p n := fun n =>
    parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd
  have hp1 : ∀ n, p n < 1 := fun n =>
    parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd
  have hq0 : 0 < q := limitingParameter_pos hγ0 hγ1 .odd
  have hq1 : q < 1 := N6.limitingParameter_lt_one hγ0 hγ1 .odd
  have hp : Tendsto p atTop (𝓝 q) := N6.parameter_tendsto m L hKm hm hγ0 hγ1 hratio' .odd
  have hM : ∀ n, stepMean (rowPMF (p n)) =
      ((m n - L n : ℕ) : ℝ) / ((L n + 1 : ℕ) : ℝ) := fun n =>
    N6.parameter_mean (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd
  have hKtop' : Tendsto L atTop atTop := (zeroDensity_K_top K hsqrt).comp hshift
  have hLR : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hKtop'
  have hratioKA : Tendsto (fun n => ((L n + 1 : ℕ) : ℝ) / (L n : ℝ)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hLR)
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [hLR.eventually_gt_atTop (0 : ℝ)] with n hn
    push_cast
    rw [add_div, div_self hn.ne']
  have hJL : Tendsto (fun n => (L n : ℝ) / ((L n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratioKA.inv₀ one_ne_zero
  have hbase := N6.rowLLT p p q hp0 hp1 hp0 hp1 hq0 hq1 hp hp
    (fun n => L n + 1) L
    (fun n => ((m n - L n : ℕ) : ℝ) / ((L n + 1 : ℕ) : ℝ)) hM
    ((tendsto_add_atTop_nat 1).comp hKtop') hKtop' hJL
  have h := N6.whiteWindow m L hKtop' (by simpa only [p, Dcirc] using hbase)
    hu hu1 ε hε
  have hKtop := zeroDensity_K_top K hsqrt
  have hη := window_error K hKtop
  apply eventually_unshift
  filter_upwards [h, hshift.eventually (hη.eventually (gt_mem_nhds hu)),
    hshift.eventually ((tendsto_natCast_atTop_atTop.comp hKtop).eventually_gt_atTop (0 : ℝ))]
    with n hn hηn hKn
  intro j hj
  dsimp only
  intro k
  have he := hn j hj k
  dsimp only at he ⊢
  let ell : ℤ := ⌊u * (L n : ℝ)⌋ + j
  have herr := window_abs_length u (L n) j hj
  have hell : 0 < ell := by
    by_contra hnot
    have hell0 : (ell : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnot
    have huK : 0 ≤ u * (L n : ℝ) := mul_nonneg hu.le hKn.le
    have hlow : u * (L n : ℝ) ≤ |(ell : ℝ) - u * (L n : ℝ)| := by
      rw [abs_of_nonpos (by linarith : (ell : ℝ) - u * (L n : ℝ) ≤ 0)]
      linarith
    have hratio : u ≤ (1 + (L n : ℝ) ^ (3 / 4 : ℝ)) / (L n : ℝ) := by
      apply (le_div_iff₀ hKn).mpr
      exact hlow.trans herr
    exact (not_lt_of_ge hratio) hηn
  rw [show (if 0 < ell ∧ 0 ≤ k then
      (normalizer (stepWeights (rowPMF (parameter (m n - L n) (L n + 1) .odd)))
        ell.toNat k.toNat : ℝ) else 0) = (if k < 0 then 0 else
      (normalizer (stepWeights (rowPMF (parameter (m n - L n) (L n + 1) .odd)))
        ell.toNat k.toNat : ℝ)) by
      by_cases hk : k < 0
      · simp [hell, hk, not_le_of_gt hk]
      · simp [hell, hk, le_of_not_gt hk]] at he
  have hcast : ((ell.toNat : ℕ) : ℝ) = (ell : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hell.le
  dsimp only [ell, L] at hcast
  simpa only [hcast, ell, m, L, paperWhiteScale, paperOffspringVariance, paperOffspringMean,
    paperOffspring, paperWalkSumLaw, paperWhiteWindowLength, sumMeasureZ_row_atom, Dcirc,
    Nat.cast_add, Nat.cast_one] using he



private noncomputable def whiteParameter (n K : ℕ) : ℝ≥0 := parameter (n - K) (K + 1) .odd

private theorem whiteParameter_eq {n K : ℕ} (h : K < n) :
    (whiteParameter n K : ℝ) = ((n - K : ℕ) : ℝ) / (n + 1 : ℝ) := by
  simp only [whiteParameter, parameter, NNReal.coe_div, NNReal.coe_natCast]
  rw [show n - K + (K + 1) = n + 1 by omega, Nat.cast_add, Nat.cast_one]

private theorem whiteParameter_gap {n K : ℕ} (h : K < n) :
    1 - (whiteParameter n K : ℝ) = (K + 1 : ℝ) / (n + 1 : ℝ) := by
  rw [whiteParameter_eq h, Nat.cast_sub h.le]
  have hn : (0 : ℝ) < n + 1 := by positivity
  field_simp
  ring

private theorem critical_white_limits (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperWhiteScale n (K n) / (n / c)) atTop (𝓝 1) ∧
    Tendsto (fun n => ((whiteParameter n (K n) : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n => (1 - (whiteParameter n (K n) : ℝ)) ^ 2 *
      paperWhiteScale n (K n)) atTop (𝓝 c) := by
  let D n := paperWhiteScale n (K n)
  let p n := whiteParameter n (K n)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnR
  have hKtop : Tendsto (fun n => (K n : ℝ)) atTop atTop := by
    apply (hsqrt.atTop_mul_pos hc hscale).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hh : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne'
  have hK0 : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0) := by
    apply (hscale.div_atTop hsqrt).congr fun n => ?_
    rw [div_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs : Tendsto (fun n => ((K n : ℝ) + 1) / Real.sqrt n) atTop (𝓝 c) := by
    simpa only [add_div, add_zero] using
      hscale.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt)
  have hn1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    rw [add_div, div_self hn.ne']
  have hKtop1 : Tendsto (fun n => (K n : ℝ) + 1) atTop atTop :=
    hKtop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hK1 : Tendsto (fun n => (K n : ℝ) / ((K n : ℝ) + 1)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hKtop1)
    rw [sub_zero] at hh
    apply hh.congr fun n => ?_
    have : (0 : ℝ) < (K n : ℝ) + 1 := by positivity
    field_simp
    ring
  have hvalid : ∀ᶠ n in atTop, 0 < K n ∧ K n < n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have := hK n hn
    omega
  have hp0 (n) (hn : K n < n) : 0 < p n :=
    parameter_pos (Nat.sub_pos_of_lt hn) (Nat.succ_pos _) .odd
  have hp1 (n) (hn : K n < n) : p n < 1 :=
    parameter_lt_one (Nat.sub_pos_of_lt hn) (Nat.succ_pos _) .odd
  have hDsq : Tendsto (fun n => (D n / (n / c)) ^ 2) atTop (𝓝 1) := by
    have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub hK0).mul
      (hn1.pow 2)).mul (hK1.mul (((tendsto_const_nhds (x := c)).div hs hc.ne').pow 2))
    simp only [sub_zero, div_self hc.ne', one_pow, mul_one] at hh
    apply hh.congr'
    filter_upwards [hvalid] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn.2)
    have hKp : (0 : ℝ) < (K n : ℝ) + 1 := by positivity
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hvar := variance_pos (hp0 n hn.2) (hp1 n hn.2)
    change (1 - (K n : ℝ) / n) * (((n : ℝ) + 1) / n) ^ 2 *
      (((K n : ℝ) / ((K n : ℝ) + 1)) * (c / (((K n : ℝ) + 1) / Real.sqrt n)) ^ 2) =
      (Real.sqrt (LongCycleFactorization.variance (p n) * (K n : ℝ)) / (n / c)) ^ 2
    have hv : 0 ≤ LongCycleFactorization.variance (p n) * (K n : ℝ) :=
      mul_nonneg hvar.le (Nat.cast_nonneg _)
    simp only [div_pow, Real.sq_sqrt hv, Real.sq_sqrt hnr.le]
    rw [variance_eq (hp1 n hn.2)]
    dsimp only [p]
    rw [whiteParameter_eq hn.2, Nat.cast_sub hn.2.le]
    have he : 1 - (((n : ℝ) - K n) / (n + 1)) = (K n + 1 : ℝ) / (n + 1) := by
      field_simp
      ring
    rw [he, div_pow]
    field_simp [hnr.ne', hKp.ne', hnp.ne', hc.ne']
  have hD : Tendsto (fun n => D n / (n / c)) atTop (𝓝 1) := by
    have hh := hDsq.sqrt
    rw [Real.sqrt_one] at hh
    apply hh.congr fun n => ?_
    exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  refine ⟨hD, ?_, ?_⟩
  · have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub hK0).div hn1 one_ne_zero
    simp only [sub_zero, div_one] at hh
    apply hh.congr'
    filter_upwards [hvalid] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn.2)
    change (1 - (K n : ℝ) / n) / (((n : ℝ) + 1) / n) = _
    rw [whiteParameter_eq hn.2, Nat.cast_sub hn.2.le]
    field_simp
  · have hh := ((hs.div hn1 one_ne_zero).pow 2).mul (hD.div_const c)
    simp only [div_one] at hh
    have he : c ^ 2 * (1 / c) = c := by field_simp
    rw [he] at hh
    apply hh.congr'
    filter_upwards [hvalid] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn.2)
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change ((((K n : ℝ) + 1) / Real.sqrt n) / (((n : ℝ) + 1) / n)) ^ 2 *
      (D n / (n / c) / c) = (1 - (p n : ℝ)) ^ 2 * D n
    rw [whiteParameter_gap hn.2]
    simp only [div_pow, Real.sq_sqrt hnr.le]
    field_simp [hnr.ne', hnp.ne', hc.ne']

private theorem summable_pmf_toReal (ν : PMF ℕ) : Summable (fun k => (ν k).toReal) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem tsum_pmf_toReal (ν : PMF ℕ) : ∑' j : ℕ, (ν j).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), PMF.tsum_coe,
    ENNReal.toReal_one]

private theorem charFun_defect (ν : PMF ℕ) (t : ℝ) (s : Finset ℕ) :
    ‖stepCharFun ν t‖ ^ 2 ≤ 1 - 2 * (ν 0).toReal *
      ∑ k ∈ s, (ν k).toReal * (1 - Real.cos (t * k)) := by
  let a := (ν 0).toReal
  let f : ℕ → ℂ := fun j => (ν j).toReal * Complex.exp (t * (j : ℝ) * Complex.I)
  let R : ℕ → ℂ := fun j => if j = 0 then 0 else f j
  let g : ℕ → ℝ := fun j => if j = 0 then 0 else (ν j).toReal
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_pmf_toReal ν).congr
    intro j
    simp [f, Complex.norm_exp, Complex.mul_re]
  have hR : Summable R := by
    apply (hf.update 0 0).congr
    intro j
    by_cases hj : j = 0 <;> simp [R, Function.update, hj]
  have hg : Summable g := by
    apply ((summable_pmf_toReal ν).update 0 0).congr
    intro j
    by_cases hj : j = 0 <;> simp [g, Function.update, hj]
  have hmass : (∑' j, g j) = 1 - a := by
    have hh := (summable_pmf_toReal ν).tsum_eq_add_tsum_ite 0
    rw [tsum_pmf_toReal] at hh
    change 1 = a + ∑' j, g j at hh
    linarith
  let z : ℂ := ∑' j, R j
  have hsplit : stepCharFun ν t = (a : ℂ) + z := by
    rw [stepCharFun_apply_tsum, hf.tsum_eq_add_tsum_ite 0]
    simp [f, a, z, R]
  have hz : ‖z‖ ≤ 1 - a := by
    calc
      ‖z‖ ≤ ∑' j, ‖R j‖ := norm_tsum_le_tsum_norm hR.norm
      _ = ∑' j, g j := by
        apply tsum_congr
        intro j
        by_cases h : j = 0 <;> simp [R, f, g, h, Complex.norm_exp, Complex.mul_re]
      _ = 1 - a := hmass
  have hre : Summable (fun j => (R j).re) := Complex.reCLM.summable hR
  have hgsum : Summable (fun j => g j - (R j).re) := hg.sub hre
  have hgs (j : ℕ) : g j - (R j).re = (ν j).toReal * (1 - Real.cos (t * j)) := by
    by_cases h : j = 0
    · simp [R, g, h]
    · simp [R, f, g, h, Complex.mul_re, Complex.exp_re]
      ring
  have hd : (∑ j ∈ s, (ν j).toReal * (1 - Real.cos (t * j))) ≤ 1 - a - z.re := by
    rw [← hmass, show z.re = ∑' j, (R j).re from Complex.re_tsum hR, ← hg.tsum_sub hre]
    simp_rw [← hgs]
    exact hgsum.sum_le_tsum _ (fun j _ => by
      rw [hgs]
      exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (Real.cos_le_one _)))
  have hsq : ‖(a : ℂ) + z‖ ^ 2 = a ^ 2 + 2 * a * z.re + ‖z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    ring
  rw [hsplit, hsq]
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hsqz := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hp := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * a by positivity)
  change _ ≤ 1 - 2 * a * _
  linarith [show (1 - a) ^ 2 = 1 - 2 * a + a ^ 2 by ring]

private theorem row_lower {p : ℝ≥0} (hp : p < 1) (hp₂ : (1 / 2 : ℝ) ≤ p)
    (k : ℕ) :
    Real.exp (-(2 * (1 - (p : ℝ)) ^ 2 * k)) /
      (((k : ℝ) + 1) * Real.sqrt (2 * ((k : ℝ) + 1)) * Stirling.stirlingSeq 1) ≤
      (rowPMF p k).toReal := by
  let m : ℝ := (k : ℝ) + 1
  let v : ℝ := p
  have hm : 0 < m := by dsimp [m]; positivity
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hp₂
  have hv₁ : v < 1 := by exact_mod_cast hp
  have hs : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hst : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have he : (rowPMF p k).toReal =
      Real.exp ((k : ℝ) * (Real.log v + 1 - v) + (1 - v)) /
        (m * Real.sqrt (2 * m) * Stirling.stirlingSeq (k + 1)) := by
    rw [rowPMF_apply p hp, ENNReal.coe_toReal, coe_row, Stirling.stirlingSeq]
    simp only [Nat.cast_add, Nat.cast_one]
    change Real.exp (-v) * (v * Real.exp (-v)) ^ k * (m ^ k / ((k + 1).factorial : ℝ)) =
      Real.exp ((k : ℝ) * (Real.log v + 1 - v) + (1 - v)) /
        (m * Real.sqrt (2 * m) *
          (((k + 1).factorial : ℝ) / (Real.sqrt (2 * m) * (m / Real.exp 1) ^ (k + 1))))
    rw [show (k : ℝ) * (Real.log v + 1 - v) + (1 - v) =
      -(v : ℝ) + (k : ℝ) * (Real.log v - v) + ((k : ℝ) + 1) by ring,
      Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_sub, Real.exp_log hv,
      Real.exp_neg v]
    rw [show Real.exp ((k : ℝ) + 1) = Real.exp 1 ^ (k + 1) by
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_one]]
    simp only [div_pow, pow_succ m]
    field_simp [hm.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * m)).ne',
      Real.exp_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    rw [← mul_pow, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at hlog
  have hb : -(2 * (1 - v) ^ 2) ≤ Real.log v + 1 - v := by
    have hh : -(1 - v) ^ 2 / v = -(v⁻¹ - 1) + 1 - v := by
      field_simp
      ring
    have hh₂ : (1 - v) ^ 2 / v ≤ 2 * (1 - v) ^ 2 := by
      apply (div_le_iff₀ hv).2
      nlinarith [mul_nonneg (sq_nonneg (1 - v)) (show 0 ≤ 2 * v - 1 by linarith)]
    calc
      _ ≤ -((1 - v) ^ 2 / v) := neg_le_neg hh₂
      _ = -(v⁻¹ - 1) + 1 - v := by rw [← neg_div, hh]
      _ ≤ _ := by linarith
  rw [he]
  change Real.exp (-(2 * (1 - v) ^ 2 * k)) / (m * Real.sqrt (2 * m) * _) ≤ _
  gcongr
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)]

private theorem frequency_decay {p : ℝ≥0} (hp : p < 1) (hp₂ : (1 / 2 : ℝ) ≤ p)
    {t : ℝ} (ht : 0 < |t|) (ht₂ : |t| < 1 / 2)
    (hgap : (1 - (p : ℝ)) ^ 2 ≤ |t|) :
    let κ := Real.exp (-1) * (1 - Real.cos (1 / 2)) *
      (Real.exp (-4) / (4 * Stirling.stirlingSeq 1))
    ‖stepCharFun (rowPMF p) t‖ ≤ Real.exp (-κ * Real.sqrt |t|) := by
  let w := |t|
  let M := ⌊1 / w⌋₊
  let s := Finset.Ico M (2 * M)
  let C := Real.exp (-4) / (4 * Stirling.stirlingSeq 1)
  let d := 1 - Real.cos (1 / 2)
  have hs : 0 < Stirling.stirlingSeq 1 := Stirling.stirlingSeq'_pos 0
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 < d := by
    dsimp [d]
    have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩) (show (1 / 2 : ℝ) ∈ Icc 0 Real.pi from
      ⟨by norm_num, by linarith [Real.one_le_pi_div_two]⟩) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.cos_zero] at h
    linarith
  have hMle : (M : ℝ) ≤ 1 / w := Nat.floor_le (by positivity)
  have hMlo : 1 / 2 ≤ w * M := by
    have hl := Nat.lt_floor_add_one (1 / w)
    have hmul := (div_lt_iff₀ ht).mp hl
    dsimp [w] at hmul ⊢
    linarith
  have hMpos : 0 < (M : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ht.le h
    linarith
  have hmw : (M : ℝ) * w ≤ 1 := (le_div_iff₀ ht).mp hMle
  have hcos (k : ℕ) (hk : k ∈ s) : d ≤ 1 - Real.cos (t * k) := by
    have hk' : M ≤ k ∧ k < 2 * M := Finset.mem_Ico.mp hk
    have hlo : (M : ℝ) ≤ k := by exact_mod_cast hk'.1
    have hhi : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk'.2.le
    have hb : w * (k : ℝ) ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_left hhi ht.le
      linarith
    have he : Real.cos (t * k) = Real.cos (w * k) := by
      rw [← Real.cos_abs (t * k), abs_mul, abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
    rw [he]
    apply sub_le_sub_left
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.one_le_pi_div_two])
      (hMlo.trans (mul_le_mul_of_nonneg_left hlo ht.le))
  have hprob (k : ℕ) (hk : k ∈ s) : C / ((M : ℝ) * Real.sqrt M) ≤ (rowPMF p k).toReal := by
    have hk' : k + 1 ≤ 2 * M := (Finset.mem_Ico.mp hk).2
    have hhi : (k : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast hk'
    have hhi' : (k : ℝ) ≤ 2 * (M : ℝ) := by linarith
    have hterm : 2 * (1 - (p : ℝ)) ^ 2 * k ≤ 4 := by
      calc
        _ ≤ 2 * w * k := by gcongr
        _ ≤ 2 * w * (2 * M) := by gcongr
        _ ≤ 4 := by linarith
    apply le_trans ?_ (row_lower hp hp₂ k)
    have he : C / ((M : ℝ) * Real.sqrt M) =
        Real.exp (-4) / ((2 * (M : ℝ)) * Real.sqrt (2 * (2 * (M : ℝ))) *
          Stirling.stirlingSeq 1) := by
      dsimp [C]
      rw [show 2 * (2 * (M : ℝ)) = 4 * (M : ℝ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [he]
    gcongr
  have hsum : d * C * Real.sqrt w ≤ ∑ k ∈ s, (rowPMF p k).toReal * (1 - Real.cos (t * k)) := by
    calc
      _ ≤ C * d / Real.sqrt M := by
        have hsq : Real.sqrt w * Real.sqrt M ≤ 1 := by
          rw [← Real.sqrt_mul ht.le]
          simpa using Real.sqrt_le_sqrt (by linarith : w * M ≤ 1)
        apply (le_div_iff₀ (Real.sqrt_pos.mpr hMpos)).2
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ d * C by positivity)]
      _ = ∑ _ ∈ s, (C / ((M : ℝ) * Real.sqrt M)) * d := by
        simp only [Finset.sum_const, nsmul_eq_mul, s, Nat.card_Ico]
        rw [show 2 * M - M = M by omega]
        field_simp [hMpos.ne', (Real.sqrt_pos.mpr hMpos).ne']
      _ ≤ _ := Finset.sum_le_sum fun k hk =>
        mul_le_mul (hprob k hk) (hcos k hk) hd.le ENNReal.toReal_nonneg
  have hp₁R : (p : ℝ) < 1 := by exact_mod_cast hp
  have ha : Real.exp (-1) ≤ (rowPMF p 0).toReal := by
    rw [rowPMF_apply p hp, ENNReal.coe_toReal, coe_row]
    simpa using Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ -(p : ℝ) by linarith)
  have hsum₀ := mul_nonneg (mul_nonneg hd.le hC.le) (Real.sqrt_nonneg w)
  have h := charFun_defect (rowPMF p) t s
  have hh := mul_le_mul ha hsum hsum₀ ENNReal.toReal_nonneg
  have hsq : ‖stepCharFun (rowPMF p) t‖ ^ 2 ≤ Real.exp (-(2 * (Real.exp (-1) * d * C) * Real.sqrt w)) := by
    have he := Real.add_one_le_exp (-(2 * (Real.exp (-1) * d * C) * Real.sqrt w))
    linarith only [h, he, hh, show (2 * (Real.exp (-1) * d * C) * Real.sqrt w) =
        2 * (Real.exp (-1) * (d * C * Real.sqrt w)) by ring]
  dsimp only
  apply le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  convert hsq using 2
  push_cast
  ring

private theorem white_window_length_limit (K m : ℕ → ℕ) {c u : ℝ} (hu : 0 < u)
    (hm : Tendsto m atTop atTop)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (j : ℕ → ℤ) (hj : ∀ᶠ n in atTop, |(j n : ℝ)| ≤ (m n : ℝ) ^ (3 / 8 : ℝ)) :
    Tendsto (fun n => (paperWhiteWindowLength (K (m n)) u (j n) : ℝ) /
      Real.sqrt (m n)) atTop (𝓝 (u * c)) := by
  let y n := u * (K (m n) : ℝ)
  let a n : ℤ := ⌊y n⌋ + j n
  let L n := paperWhiteWindowLength (K (m n)) u (j n)
  have hmr : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hbound : Tendsto (fun n => (1 + (m n : ℝ) ^ (3 / 8 : ℝ)) / Real.sqrt (m n))
      atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp hmr)).add
      ((tendsto_rpow_neg_atTop (y := 1 / 8) (by norm_num)).comp hmr)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [hmr.eventually_gt_atTop 0] with n hn
    change 1 / Real.sqrt (m n) + (m n : ℝ) ^ (-(1 / 8 : ℝ)) = _
    rw [add_div, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
    norm_num
  have habs : Tendsto (fun n => |((L n : ℝ) - y n) / Real.sqrt (m n)|)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hbound
    filter_upwards [hj] with n hn
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hfloor := Int.floor_le (y n)
    have hfloor' := Int.sub_one_lt_floor (y n)
    have hj' := abs_le.mp hn
    have herr : |(a n : ℝ) - y n| ≤ 1 + (m n : ℝ) ^ (3 / 8 : ℝ) := by
      dsimp only [a]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have hy : 0 ≤ y n := by dsimp [y]; positivity
    by_cases h : 0 ≤ a n
    · have hcast : ((L n : ℕ) : ℝ) = (a n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      simpa only [hcast] using herr
    · have hcast : L n = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge h)
      have ha' : (a n : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      rw [hcast, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hy]
      exact (show y n ≤ |(a n : ℝ) - y n| by
        rw [abs_of_nonpos (sub_nonpos.mpr (ha'.trans hy))]
        linarith).trans herr
  have he := (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have hh := he.add ((hscale.comp hm).const_mul u)
  rw [zero_add] at hh
  apply hh.congr fun n => ?_
  change ((L n : ℝ) - y n) / Real.sqrt (m n) + u * ((K (m n) : ℝ) / Real.sqrt (m n)) = _
  dsimp only [y]
  ring

end N6

/-- Lemma 3.9 (`lem:ll1`). -/
theorem lemma3_9 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) (hKinf : Tendsto K atTop atTop)
    (hzero : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, u * (n : ℝ) ≤ (N : ℝ) → N ≤ n → ∀ k : ℤ,
      |paperBlackScale n (K n) N * (paperWalkSumLaw n (K n) .even N {k}).toReal -
        normalDensity 1 (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .even) /
          paperBlackScale n (K n) N)| < ε :=
  N6.blackLengthWindow_zero K hK hKinf hzero hu hu1

/-- Lemma 4.11 (`eq:ext1`, `eq:ext2`). -/
theorem lemma4_11 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, u * (n : ℝ) ≤ (N : ℝ) → N ≤ n → ∀ k : ℤ,
      |paperBlackScale n (K n) N * (paperWalkSumLaw n (K n) .even N {k}).toReal -
        normalDensity 1 (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .even) /
          paperBlackScale n (K n) N)| < ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ (K n : ℝ) ^ (3 / 4 : ℝ) →
      let N := paperWhiteWindowLength (K n) u j
      ∀ k : ℤ, |paperWhiteScale n (K n) * (paperWalkSumLaw n (K n) .odd N {k}).toReal -
        normalDensity u (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .odd) /
          paperWhiteScale n (K n))| < ε) := by
  rcases hγ0.eq_or_lt with rfl | hγ
  · exact ⟨N6.blackLengthWindow_zero K hK (N6.zeroDensity_K_top K hsqrt) hratio hu hu1,
      N6.whiteWindow_zero K hK hsqrt hratio hu hu1⟩
  · exact ⟨N6.blackLengthWindow_positive K hK hγ hγ1 hratio hu hu1,
      N6.whiteWindow_positive K hK hsqrt hγ hγ1 hratio hu hu1⟩

/-- Lemma 3.10 (`lem:ll2`). -/
theorem lemma3_10 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperWhiteScale n (K n) / (n / c)) atTop (𝓝 1) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ (n : ℝ) ^ (3 / 8 : ℝ) →
      ∀ k : ℤ, |paperWhiteScale n (K n) *
        (paperWalkSumLaw n (K n) .odd (paperWhiteWindowLength (K n) u j) {k}).toReal -
        paperIGDensity c u ((k : ℝ) / paperWhiteScale n (K n))| < ε := by
  classical
  let p n := N6.whiteParameter n (K n)
  let D n := paperWhiteScale n (K n)
  obtain ⟨hscaleD, hp1, hGapSq⟩ := N6.critical_white_limits K hK hc hscale
  refine ⟨hscaleD, ?_⟩
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hD : Tendsto D atTop atTop := by
    apply ((hnR.atTop_div_const hc).atTop_mul_pos one_pos hscaleD).congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ (div_pos hn hc).ne'
  have hDn : Tendsto (fun n => D n / (n : ℝ)) atTop (𝓝 (1 / c)) := by
    apply (hscaleD.div_const c).congr fun n => ?_
    change D n / ((n : ℝ) / c) / c = _
    rw [div_div, div_mul_cancel₀ _ hc.ne']
  have hp : ∀ᶠ n in atTop, 0 < p n ∧ p n < 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have h := (hK n hn).2
    have hN : 0 < n - K n := by omega
    exact ⟨parameter_pos hN (Nat.succ_pos _) .odd, parameter_lt_one hN (Nat.succ_pos _) .odd⟩
  have hGap : Tendsto (fun n => (1 - (p n : ℝ)) * Real.sqrt (D n))
      atTop (𝓝 (Real.sqrt c)) := by
    apply hGapSq.sqrt.congr'
    filter_upwards [hp, hD.eventually_gt_atTop 0] with n hn hd
    have hpn : (p n : ℝ) ≤ 1 := by exact_mod_cast hn.2.le
    change Real.sqrt ((1 - (p n : ℝ)) ^ 2 * D n) = _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hpn)]
  intro ε hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  choose j hj k hk using hbad
  let ell n := paperWhiteWindowLength (K (f n)) u (j n)
  have hfR : Tendsto (fun n => (f n : ℝ)) atTop atTop := hnR.comp hf.tendsto_atTop
  have hEll : Tendsto (fun n => (ell n : ℝ) / Real.sqrt (D (f n))) atTop
      (𝓝 (u * c * Real.sqrt c)) := by
    have ht := N6.white_window_length_limit K f hu hf.tendsto_atTop hscale j
      (Eventually.of_forall hj)
    have hs := (hDn.comp hf.tendsto_atTop).sqrt
    have hs0 : Real.sqrt (1 / c) ≠ 0 := by positivity
    have hl : u * c / Real.sqrt (1 / c) = u * c * Real.sqrt c := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, div_inv_eq_mul]
    have h := ht.div hs hs0
    rw [hl] at h
    apply h.congr'
    filter_upwards [hfR.eventually_gt_atTop 0, hf.tendsto_atTop.eventually (hD.eventually_gt_atTop 0)]
      with n hn hd
    change (ell n : ℝ) / Real.sqrt (f n) / Real.sqrt (D (f n) / f n) = _
    rw [Real.sqrt_div hd.le, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hn).ne']
  have hllt := N6.whiteCriticalUniform (p ∘ f) ell (D ∘ f) (hf.tendsto_atTop.eventually hp)
    (hD.comp hf.tendsto_atTop) (hp1.comp hf.tendsto_atTop) hc hu
    hEll (hGap.comp hf.tendsto_atTop) hε
  obtain ⟨n, hn, hd⟩ := (hllt.and (hf.tendsto_atTop.eventually (hD.eventually_gt_atTop 0))).exists
  have hbad := hk n
  change ε ≤ |D (f n) * (sumMeasureZ (rowPMF (p (f n))) (ell n) {k n}).toReal -
    paperIGDensity c u ((k n : ℝ) / D (f n))| at hbad
  rw [N6.sumMeasureZ_row_atom] at hbad
  by_cases hkneg : k n < 0
  · have hnonpos : (k n : ℝ) / D (f n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hkneg.le) hd.le
    have hzero : paperIGDensity c u ((k n : ℝ) / D (f n)) = 0 := by
      simp only [paperIGDensity, igDensity, sub_add_cancel, ite_eq_right (not_lt.mpr hnonpos)]
    simp [hkneg, hzero, hε.not_ge] at hbad
  · have hcast : (k n).toNat = (k n).toNat := rfl
    have hreal : ((k n).toNat : ℝ) = (k n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hkneg)
    have he := hn (k n).toNat
    simp only [Function.comp_apply, hreal] at he
    rw [ite_eq_right hkneg] at hbad
    exact (not_lt_of_ge hbad) he

/-- Lemma 3.17 (`lem:technique`). -/
theorem lemma3_17 {c : ℝ} (hc : 0 < c) :
    ∃ A₀ ε κ : ℝ, 0 < A₀ ∧ 0 < ε ∧ 0 < κ ∧
      ∀ (K : ℕ → ℕ), (∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) →
        Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c) →
        ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, A₀ / paperWhiteScale n (K n) < |t| → |t| < ε →
          ‖stepCharFun (paperOffspring n (K n) .odd) t‖ ≤ Real.exp (-κ * Real.sqrt |t|) := by
  let κ := Real.exp (-1) * (1 - Real.cos (1 / 2)) *
    (Real.exp (-4) / (4 * Stirling.stirlingSeq 1))
  have hs : 0 < Stirling.stirlingSeq 1 := Stirling.stirlingSeq'_pos 0
  have hd : 0 < 1 - Real.cos (1 / 2) := by
    have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩) (show (1 / 2 : ℝ) ∈ Icc 0 Real.pi from
      ⟨by norm_num, by linarith [Real.one_le_pi_div_two]⟩) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.cos_zero] at h
    linarith
  refine ⟨2 * c, 1 / 2, κ, by positivity, by norm_num, by dsimp [κ]; positivity, ?_⟩
  intro K hK hscale
  obtain ⟨-, hp, hgap⟩ := N6.critical_white_limits K hK hc hscale
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hp.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num),
    hgap.eventually_lt_const (show c < 2 * c by linarith)] with n hn hp' hgap'
  intro t hlo hhi
  have h₀ := hK n hn
  have hKn : K n < n := by omega
  have hN : 0 < n - K n := Nat.sub_pos_of_lt hKn
  have hp0 : 0 < N6.whiteParameter n (K n) :=
    parameter_pos hN (Nat.succ_pos _) .odd
  have hp1 : N6.whiteParameter n (K n) < 1 :=
    parameter_lt_one hN (Nat.succ_pos _) .odd
  have hD : 0 < paperWhiteScale n (K n) := by
    unfold paperWhiteScale paperOffspringVariance
    exact Real.sqrt_pos.mpr (mul_pos (variance_pos hp0 hp1)
      (by exact_mod_cast (show 0 < K n by omega)))
  have ht : 0 < |t| := (div_pos (by positivity) hD).trans hlo
  have hgt : (1 - (N6.whiteParameter n (K n) : ℝ)) ^ 2 ≤ |t| :=
    ((lt_div_iff₀ hD).mpr hgap').le.trans hlo.le
  exact N6.frequency_decay hp1 hp' ht hhi hgt

end MinimalFactorizationsLongCycle.Proofs
