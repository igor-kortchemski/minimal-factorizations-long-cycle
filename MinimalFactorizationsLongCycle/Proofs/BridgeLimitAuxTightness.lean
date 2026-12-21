/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalkExitCount

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tightness for changing step laws

Short blocks with small maximal probability control the initial and terminal
windows, and also the gaps between consecutive exits.
-/

@[expose] public section

open Filter MeasureTheory Set BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees
open scoped ENNReal Topology

namespace MinimalFactorizationsLongCycle.Proofs.N7

/-- The expected absolute total variation bounds the maximal tail of a real walk. -/
theorem maxTail_le_firstMoment (ν : ProbabilityMeasure ℝ)
    (hν : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ)) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    maxTail ν m r ≤ (m : ℝ) * (∫ x, |x| ∂(ν : Measure ℝ)) / r := by
  let μ : Measure (ℕ → ℝ) := iidLaw ν
  let S (ω : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range m, |ω i|
  have hcoord (i : ℕ) : Integrable (fun ω : ℕ → ℝ => |ω i|) μ := by
    have h := hν
    rw [← map_coord ν i] at h
    exact h.comp_measurable (measurable_pi_apply i)
  have hSi : Integrable S μ := integrable_finsetSum _ (fun i _ => hcoord i)
  have hsub : maxExceed m r ⊆ {ω | r ≤ S ω} := by
    rintro ω ⟨k, hk, hrk⟩
    refine hrk.le.trans ?_
    change |∑ i ∈ Finset.range k, ω i| ≤ _
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (by simp))
  have hi : ∫ ω, S ω ∂μ = (m : ℝ) * ∫ x, |x| ∂(ν : Measure ℝ) := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => hcoord i)]
    have hi (i : ℕ) : (∫ ω : ℕ → ℝ, |ω i| ∂μ) = ∫ x, |x| ∂(ν : Measure ℝ) := by
      rw [← map_coord ν i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    simp_rw [hi]
    simp
  rw [← hi, le_div_iff₀ hr]
  refine ((mul_le_mul_of_nonneg_right
    (measureReal_mono hsub (measure_ne_top μ _)) hr.le).trans ?_)
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _) hSi r

/-- Uniform short-block maximal tails and compact containment give tightness of a
triangular family of scalar step paths. -/
theorem isTight_stepRows {T : ℝ} (hT : 0 < T)
    (ν : ℕ → ProbabilityMeasure ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hshort : ∀ r > 0, ∀ q > 0, ∃ a > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      (k : ℝ) ≤ a * (N n : ℝ) + 2 → maxTail (ν n) k r ≤ q)
    (hbound : ∀ η > 0, ∃ K : ℝ, ∀ᶠ n in atTop, maxTail (ν n) ⌊(N n : ℝ) * T⌋₊ K ≤ η) :
    IsTightMeasureSet (range fun n => (stepPathLaw (ν n) T (fun _ => 1) (N n) :
      Measure (D T ℝ))) := by
  let P (n : ℕ) : Measure (D T ℝ) := stepPathLaw (ν n) T (fun _ => 1) (N n)
  apply isTightMeasureSet_of_cadlagModulus_eventually P
    (fun n => isTightMeasureSet_stepPathLaw_singleton (ν n) T _ (N n))
  · intro η hη
    obtain ⟨K, hK⟩ := hbound η hη
    refine ⟨Icc (-K) K, Metric.isBounded_Icc _ _, eventually_atTop.mp ?_⟩
    filter_upwards [hK] with n hn
    exact (stepPathLaw_not_mem_Icc_le (ν n) hT (fun _ => 1) (N n) one_pos K).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using hn))
  intro ε hε η hη
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨a, ha, hsafe⟩ := hshort r hr (1 / 2) (by norm_num)
  let C := 2 * (2 * T / a + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let q := η / (C + 2)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨b, hb, hshort'⟩ := hshort r hr q hq
  let δ := min (b / 4) (T / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδb : δ ≤ b / 4 := min_le_left _ _
  have hδT : 4 * δ < T := by linarith [min_le_right (b / 4) (T / 8)]
  refine ⟨δ, hδ, by linarith, eventually_atTop.mp ?_⟩
  have hNR : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hsafe, hshort', hN.eventually (eventually_ge_atTop 1),
    (hNR.const_mul_atTop ha).eventually_ge_atTop 2,
    (hNR.const_mul_atTop hb).eventually_ge_atTop 2] with n hnSafe hnShort hn haN hbN
  let M := ⌊(N n : ℝ) * T⌋₊
  let L := ⌊a * (N n : ℝ)⌋₊
  let l := ⌈2 * (N n : ℝ) * δ + 2⌉₊
  have hL : 1 ≤ L := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [Nat.cast_one]
    linarith)
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLup : (L : ℝ) ≤ a * (N n : ℝ) := Nat.floor_le (by positivity)
  have hLdn : a * (N n : ℝ) / 2 ≤ (L : ℝ) := by
    linarith [Nat.sub_one_lt_floor (a * (N n : ℝ))]
  have hM : (M : ℝ) ≤ (N n : ℝ) * T := Nat.floor_le (by positivity)
  have hML : (M : ℝ) / L ≤ 2 * T / a := by
    apply (div_le_iff₀ hLp).mpr
    calc
      (M : ℝ) ≤ (N n : ℝ) * T := hM
      _ = (2 * T / a) * (a * (N n : ℝ) / 2) := by field_simp [ha.ne']
      _ ≤ (2 * T / a) * L := mul_le_mul_of_nonneg_left hLdn (by positivity)
  have hsafeN := hnSafe L (hLup.trans (by linarith))
  have hln : (l : ℝ) ≤ b * (N n : ℝ) + 2 := by
    have hl := Nat.ceil_lt_add_one (a := 2 * (N n : ℝ) * δ + 2) (by positivity)
    have ht := mul_le_mul_of_nonneg_left hδb (show 0 ≤ (N n : ℝ) by positivity)
    change 2 ≤ b * (N n : ℝ) at hbN
    linarith
  have hclose := (measure_closeExit_le_of_safe (ν n) hr hL hsafeN l).trans
    (mul_le_mul (show 2 * ((M : ℝ) / L + 1) ≤ C by dsimp [C]; linarith)
      (hnShort l hln) (maxTail_nonneg _ _ _) hC.le)
  have hini := measureReal_initialBad_le (ν n) T (N n) one_pos (ε := r) (δ := δ)
  have hter := measureReal_terminalBad_le (ν n) (T := T) (N n) one_pos hδ.le
    (show 2 * δ ≤ T by linarith) (ε := r)
  simp only [mul_one] at hini hter
  have hIniLen : (⌊2 * (N n : ℝ) * δ⌋₊ : ℝ) ≤ b * (N n : ℝ) + 2 := by
    have hh := Nat.floor_le (show 0 ≤ 2 * (N n : ℝ) * δ by positivity)
    have ht := mul_le_mul_of_nonneg_left hδb (show 0 ≤ (N n : ℝ) by positivity)
    linarith
  have hTerLen :
      ((⌊(N n : ℝ) * T⌋₊ - ⌊(N n : ℝ) * (T - 2 * δ)⌋₊ : ℕ) : ℝ) ≤
        b * (N n : ℝ) + 2 := by
    have hh := floor_sub_floor_le (N n) hδ.le (show 2 * δ ≤ T by linarith)
    have ht := mul_le_mul_of_nonneg_left hδb (show 0 ≤ (N n : ℝ) by positivity)
    linarith
  have hsum : C * q + q + q = η := by
    dsimp [q]
    field_simp [show C + 2 ≠ 0 by positivity]
    ring
  have hmod := stepPathLaw_modulus_le (ν n) hT (fun _ => 1) hn one_pos hr hδ hδT
  rw [show 4 * r = ε by dsimp [r]; ring] at hmod
  simp only [mul_one] at hmod
  exact hmod.trans (ENNReal.ofReal_le_ofReal
    ((add_le_add (add_le_add hclose (hini.trans (hnShort _ hIniLen)))
      (hter.trans (hnShort _ hTerLen))).trans_eq hsum))

end MinimalFactorizationsLongCycle.Proofs.N7
