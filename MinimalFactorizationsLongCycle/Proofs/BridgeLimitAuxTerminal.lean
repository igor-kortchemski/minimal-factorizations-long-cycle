/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees
import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

open Filter MeasureTheory Set BGW BGW.Skorokhod BGW.Multitype.TwoType
open BGW.Probability.BridgeConvergence BGW.Probability.RealWalk
open scoped ENNReal NNReal Topology BGW.Multitype.TwoType

namespace MinimalFactorizationsLongCycle.Proofs.N7

noncomputable section

private def permuteBridge {N A B : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (TwoCoordinateBridge N A B) where
  toFun p := ⟨p.val ∘ σ, by
    constructor
    · exact (Equiv.sum_comp σ (fun i => (p.val i).1)).trans p.property.1
    · exact (Equiv.sum_comp σ (fun i => (p.val i).2)).trans p.property.2⟩
  invFun p := ⟨p.val ∘ σ.symm, by
    constructor
    · exact (Equiv.sum_comp σ.symm (fun i => (p.val i).1)).trans p.property.1
    · exact (Equiv.sum_comp σ.symm (fun i => (p.val i).2)).trans p.property.2⟩
  left_inv p := Subtype.ext (funext fun i => by simp)
  right_inv p := Subtype.ext (funext fun i => by simp)

private theorem permuteBridge_atom (w : VertexType → ℕ → ℝ≥0)
    {N A B : ℕ} (h : 0 < twoCoordinateNormalizer w N A B)
    (σ : Equiv.Perm (Fin N)) (p : TwoCoordinateBridge N A B) :
    twoCoordinateLaw w N A B h (permuteBridge σ p) = twoCoordinateLaw w N A B h p := by
  rw [twoCoordinateLaw_apply, twoCoordinateLaw_apply]
  congr 2
  exact Equiv.prod_comp σ (fun i => twoCoordinateStepWeight w (p.val i))

private theorem white_count_mean (w : VertexType → ℕ → ℝ≥0)
    {N A B : ℕ} (hN : 0 < N) (h : 0 < twoCoordinateNormalizer w N A B) (i : Fin N) :
    let _ : MeasurableSpace (TwoCoordinateBridge N A B) := ⊤
    ∫ p : TwoCoordinateBridge N A B, ((p.val i).2 : ℝ) ∂(twoCoordinateLaw w N A B h).toMeasure =
      (B : ℝ) / N := by
  let _ : MeasurableSpace (TwoCoordinateBridge N A B) := ⊤
  let P := twoCoordinateLaw w N A B h
  have hi (j : Fin N) : Integrable (fun p : TwoCoordinateBridge N A B => ((p.val j).2 : ℝ))
      P.toMeasure := Integrable.of_finite
  have he (j : Fin N) : (∫ p : TwoCoordinateBridge N A B, ((p.val j).2 : ℝ) ∂P.toMeasure) =
      ∫ p : TwoCoordinateBridge N A B, ((p.val i).2 : ℝ) ∂P.toMeasure := by
    rw [PMF.integral_eq_tsum _ _ (hi j), PMF.integral_eq_tsum _ _ (hi i),
      tsum_fintype, tsum_fintype]
    let σ := Equiv.swap i j
    rw [← Equiv.sum_comp (permuteBridge σ)]
    congr 1
    funext p
    have hσ : σ j = i := Equiv.swap_apply_right i j
    change (P (permuteBridge σ p)).toReal • ((p.val (σ j)).2 : ℝ) =
      (P p).toReal • ((p.val i).2 : ℝ)
    rw [hσ, permuteBridge_atom]
  have hsum : (∫ p : TwoCoordinateBridge N A B, (∑ j : Fin N, ((p.val j).2 : ℝ)) ∂P.toMeasure) =
      (N : ℝ) * (∫ p : TwoCoordinateBridge N A B, ((p.val i).2 : ℝ) ∂P.toMeasure) := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [he]
    simp
  have ht (p : TwoCoordinateBridge N A B) :
      ∑ j : Fin N, ((p.val j).2 : ℝ) = B := by exact_mod_cast p.property.2
  simp only [ht, integral_const, probReal_univ, one_smul] at hsum
  exact (eq_div_iff (Nat.cast_pos.mpr hN).ne').mpr (by linarith)

private theorem terminal_pointwise {N A : ℕ} {scale δ : ℝ} (hN : 0 < N) (hD : 0 < scale)
    (p : TwoCoordinateBridge N A (N - 1))
    (t : Icc (0 : ℝ) 1) (ht : 1 - δ ≤ (t : ℝ)) :
    let m := ⌊(N : ℝ) * (1 - δ)⌋₊
    let x (i : ℕ) := (extendIncrements (fun j => (p.val j).1) i,
      extendIncrements (fun j => (p.val j).2) i)
    |ordinaryResidualPath N scale x t| ≤
      ((N - m : ℕ) + 1 + ∑ j : Fin (N - m), ((p.val
        ⟨m + j.val, by have := j.isLt; omega⟩).2 : ℝ)) / scale := by
  let m := ⌊(N : ℝ) * (1 - δ)⌋₊
  let k := ⌊(N : ℝ) * (t : ℝ)⌋₊
  let X := extendIncrements (fun j => (p.val j).2)
  have hk : k ≤ N := by
    apply Nat.floor_le_of_le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hm : m ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hs : ∑ i ∈ Finset.range N, (X i : ℝ) = (N - 1 : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [X, extendIncrements, dite_eq_left, Fin.isLt] using
      (show ∑ i : Fin N, ((p.val i).2 : ℝ) = (N - 1 : ℕ) by exact_mod_cast p.property.2)
  have ht1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hsum (a b : ℕ) (h : a ≤ b) :
      ∑ j ∈ Finset.range b, (X j : ℝ) =
        (∑ j ∈ Finset.range a, (X j : ℝ)) +
        ∑ j ∈ Finset.range (b - a), (X (a + j) : ℝ) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le h]
  have htail : (∑ j ∈ Finset.range k, (X j : ℝ)) ≤ ∑ j ∈ Finset.range N, (X j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => Nat.cast_nonneg _)
  have hprefix : (∑ j ∈ Finset.range m, (X j : ℝ)) ≤ ∑ j ∈ Finset.range k, (X j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => Nat.cast_nonneg _)
  have harr : ∑ j : Fin (N - m), ((p.val ⟨m + j.val, by have := j.isLt; omega⟩).2 : ℝ) =
      ∑ j ∈ Finset.range (N - m), (X (m + j) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [X, extendIncrements, dite_eq_left (show m + j.val < N by have := j.isLt; omega)]
  simp only [ordinaryResidualPath, realStepPath_apply, partialSum, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [harr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [abs_le]
  have hdecomp := hsum m N (hm.trans hk)
  rw [hs] at hdecomp htail
  change -(↑(N - m) + 1 + ∑ j ∈ Finset.range (N - m), (X (m + j) : ℝ)) ≤
      (∑ j ∈ Finset.range k, (X j : ℝ)) - k ∧
      (∑ j ∈ Finset.range k, (X j : ℝ)) - k ≤
        ↑(N - m) + 1 + ∑ j ∈ Finset.range (N - m), (X (m + j) : ℝ)
  rw [Nat.cast_sub (hm.trans hk)]
  have hmkr : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hknr : (k : ℝ) ≤ N := by exact_mod_cast hk
  have htail0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range (N - m), (X (m + j) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  constructor <;> linarith

/-- A terminal-window bound from exchangeability of the conditioned increments. -/
theorem measure_bridge_terminal_window_le (w : VertexType → ℕ → ℝ≥0) (n : ℕ)
    {N A : ℕ} (hN : 0 < N) (hpos : 0 < twoCoordinateNormalizer w N A (N - 1))
    {scale δ ε : ℝ} (hD : 0 < scale) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    (ordinaryResidualLaw (fun _ => w) (fun _ => N) (fun _ => A) (fun _ => scale)
      n hN hpos : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) ≤
        ENNReal.ofReal ((2 * (N : ℝ) * δ + 3) / (ε * scale)) := by
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  let P := (twoCoordinateLaw w N A (N - 1) hpos).toMeasure
  let m := ⌊(N : ℝ) * (1 - δ)⌋₊
  let F (p : TwoCoordinateBridge N A (N - 1)) :=
    ordinaryResidualPath N scale (fun i => (extendIncrements (fun j => (p.val j).1) i,
      extendIncrements (fun j => (p.val j).2) i))
  have hF : Measurable F := measurable_of_countable F
  let G (p : TwoCoordinateBridge N A (N - 1)) : ℝ :=
    (N - m : ℕ) + 1 + ∑ j : Fin (N - m), ((p.val
      ⟨m + j.val, by have := j.isLt; omega⟩).2 : ℝ)
  rw [ordinaryResidualLaw_eq_map, Measure.map_apply hF
    (measurableSet_windowExceed (sub_nonneg.mpr hδ1) (sub_le_self 1 hδ))]
  change P (F ⁻¹' _) ≤ _
  have hsub : F ⁻¹' windowExceed (1 - δ) ε ⊆ {p | ε * scale ≤ G p} := by
    rintro p ⟨t, ht, he⟩
    exact ((lt_div_iff₀ hD).mp (he.trans_le (terminal_pointwise hN hD p t ht))).le
  have hμ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hgi : Integrable G P := Integrable.of_finite
  have hGn : 0 ≤ᵐ[P] G := Eventually.of_forall fun p => by dsimp [G]; positivity
  have htail := mul_meas_ge_le_integral_of_nonneg hGn hgi (ε * scale)
  have hm : m ≤ N := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg N) (sub_le_self 1 hδ)
  have hGn' : (∫ p, G p ∂P) ≤ 2 * (N : ℝ) * δ + 3 := by
    have hrow (j : Fin (N - m)) : (∫ p : TwoCoordinateBridge N A (N - 1),
        ((p.val ⟨m + j.val, by have := j.isLt; omega⟩).2 : ℝ) ∂P) ≤ 1 := by
      rw [white_count_mean w hN hpos]
      exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast Nat.sub_le N 1)
    have hsum : (∫ p : TwoCoordinateBridge N A (N - 1), ∑ j : Fin (N - m),
        ((p.val ⟨m + j.val, by have := j.isLt; omega⟩).2 : ℝ) ∂P) ≤ (N - m : ℕ) := by
      rw [integral_finsetSum _ (fun j _ => Integrable.of_finite)]
      exact (Finset.sum_le_sum (fun j _ => hrow j)).trans_eq (by simp)
    have hcount : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) * δ + 1 := by
      rw [Nat.cast_sub hm]
      have h := Nat.sub_one_lt_floor ((N : ℝ) * (1 - δ))
      change _ < (m : ℝ) at h
      linarith
    have hg : (∫ p, G p ∂P) = ((N - m : ℕ) : ℝ) + 1 +
        ∫ p : TwoCoordinateBridge N A (N - 1), ∑ j : Fin (N - m),
          ((p.val ⟨m + j.val, by have := j.isLt; omega⟩).2 : ℝ) ∂P := by
      unfold G
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul]
    rw [hg]
    linarith
  apply (measure_mono hsub).trans
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (mul_pos hε hD)).mpr
  rw [mul_comm]
  exact htail.trans hGn'

/-- With the normalization in Proposition 3.7 the discrete bridge has
arbitrarily small terminal window exceedance probabilities. -/
theorem paperBridge_terminal_window
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (paperBridgePathLaw n (K n) (n / c) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let δ := min (1 / 2) (ε * η / (8 * c))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, ⟨hd, hd1⟩, ?_⟩
  have hb : 2 * c * δ / ε ≤ η / 4 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (ε * η / (8 * c)))
      (show 0 ≤ 2 * c from by positivity)
    apply (div_le_iff₀ hε).mpr
    calc
      _ ≤ 2 * c * (ε * η / (8 * c)) := hh
      _ = η / 4 * ε := by field_simp; ring
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hnR).const_mul (c / ε)
  rw [mul_zero] at hsmall
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall.eventually
    (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with n hn hs
  have hk : K n < n := by have := (hK n hn).2; omega
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN := Nat.sub_pos_of_lt hk
  have hpos := twoCoordinateNormalizer_pos_of_countNormalizer_pos _
    (LongCycleFactorization.borelCountNormalizer_pos hk)
  have hEq : paperBridgePathLaw n (K n) (n / c) =
      ordinaryResidualLaw (fun _ => paperOffspringWeights n (K n)) (fun _ => n - K n)
        (fun _ => K n + 1) (fun _ => (n : ℝ) / c) n hN hpos := by
    unfold paperBridgePathLaw
    exact dite_eq_left hk
  rw [hEq]
  have hw := measure_bridge_terminal_window_le (paperOffspringWeights n (K n)) n
    hN hpos (div_pos hnpos hc) hd.le hd1.le hε
  refine hw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr ?_)
  have hratio : (2 * ((n - K n : ℕ) : ℝ) * δ + 3) / (ε * ((n : ℝ) / c)) ≤
      2 * c * δ / ε + (c / ε) * (3 / (n : ℝ)) := by
    calc
      _ ≤ (2 * (n : ℝ) * δ + 3) / (ε * ((n : ℝ) / c)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hcast : ((n - K n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (K n)
        gcongr
      _ = _ := by field_simp
  change c / ε * (3 / (n : ℝ)) < η / 2 at hs
  linarith

end

end MinimalFactorizationsLongCycle.Proofs.N7
