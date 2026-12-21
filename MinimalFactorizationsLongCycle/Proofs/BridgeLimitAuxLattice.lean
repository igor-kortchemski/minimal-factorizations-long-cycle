/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lattice endpoint laws

A local limit on a rectangular lattice implies weak convergence by spreading each
atom uniformly over its half-open mesh cell and applying Fatou's lemma.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MinimalFactorizationsLongCycle.Proofs.N7

/-- The lower corner of a rectangular lattice cell, indexed by its signed sites. -/
def latticePoint (d e a b : ℝ) (z : ℤ × ℤ) : ℝ × ℝ :=
  (((z.1 : ℝ) - a) / d, ((z.2 : ℝ) - b) / e)

/-- The signed indices of the rectangular cell containing a point. -/
def latticeIndex (d e a b : ℝ) (x : ℝ × ℝ) : ℤ × ℤ :=
  (⌊x.1 * d + a⌋, ⌊x.2 * e + b⌋)

private theorem measurable_latticeIndex (d e a b : ℝ) :
    Measurable (latticeIndex d e a b) :=
  (Int.measurable_floor.comp (by fun_prop)).prodMk
    (Int.measurable_floor.comp (by fun_prop))

private theorem floorCell {d : ℝ} (hd : 0 < d) (a x : ℝ) (z : ℤ) :
    ⌊x * d + a⌋ = z ↔ x ∈ Ico (((z : ℝ) - a) / d) (((z : ℝ) + 1 - a) / d) := by
  rw [Int.floor_eq_iff, mem_Ico, div_le_iff₀ hd, lt_div_iff₀ hd]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

private theorem map_volume_latticeIndex {d e : ℝ} (hd : 0 < d) (he : 0 < e) (a b : ℝ) :
    Measure.map (latticeIndex d e a b) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (1 / (d * e)) • Measure.count := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_latticeIndex ..) (measurableSet_singleton _),
    Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  rw [show (latticeIndex d e a b) ⁻¹' {z} =
      Ico (((z.1 : ℝ) - a) / d) (((z.1 : ℝ) + 1 - a) / d) ×ˢ
        Ico (((z.2 : ℝ) - b) / e) (((z.2 : ℝ) + 1 - b) / e) by
    rcases z with ⟨i, j⟩
    ext x
    simp only [mem_preimage, mem_singleton_iff, latticeIndex, Prod.mk.injEq,
      mem_prod, floorCell hd, floorCell he]]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  rw [show ((z.1 : ℝ) + 1 - a) / d - ((z.1 : ℝ) - a) / d = 1 / d by ring,
    show ((z.2 : ℝ) + 1 - b) / e - ((z.2 : ℝ) - b) / e = 1 / e by ring,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private theorem abs_latticePoint_sub_le {d : ℝ} (hd : 0 < d) (a x : ℝ) :
    |((⌊x * d + a⌋ : ℤ) - a) / d - x| ≤ 1 / d := by
  have h := (floorCell hd a x ⌊x * d + a⌋).mp rfl
  rw [abs_of_nonpos (sub_nonpos.mpr h.1)]
  have he : (((⌊x * d + a⌋ : ℤ) : ℝ) + 1 - a) / d =
      (((⌊x * d + a⌋ : ℤ) : ℝ) - a) / d + 1 / d := by ring
  have hlt : x < (((⌊x * d + a⌋ : ℤ) : ℝ) - a) / d + 1 / d := he ▸ h.2
  linarith

/-- The lower corner of the cell containing a fixed point converges to that point. -/
theorem tendsto_latticePoint_latticeIndex (d e a b : ℕ → ℝ)
    (hd : ∀ n, 0 < d n) (he : ∀ n, 0 < e n)
    (hdt : Tendsto d atTop atTop) (het : Tendsto e atTop atTop) (x : ℝ × ℝ) :
    Tendsto (fun n => latticePoint (d n) (e n) (a n) (b n)
      (latticeIndex (d n) (e n) (a n) (b n) x)) atTop (𝓝 x) := by
  rw [nhds_prod_eq (x := x.1) (y := x.2)]
  apply Tendsto.prodMk
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hdt)
    simpa only [Real.dist_eq, latticePoint, latticeIndex] using
        abs_latticePoint_sub_le (hd n) (a n) x.1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop het)
    simpa only [Real.dist_eq, latticePoint, latticeIndex] using
      abs_latticePoint_sub_le (he n) (b n) x.2

private theorem measure_map
    {P : Measure (ℤ × ℤ)} {d e a b : ℝ} (hd : 0 < d) (he : 0 < e)
    (G : Set (ℝ × ℝ)) [DecidablePred (· ∈ G)] (hG : MeasurableSet G) :
    (P.map (latticePoint d e a b)) G =
      ∫⁻ x, if latticePoint d e a b (latticeIndex d e a b x) ∈ G then
        ENNReal.ofReal (d * e) * P {latticeIndex d e a b x} else 0 := by
  let F (z : ℤ × ℤ) := if latticePoint d e a b z ∈ G then
    ENNReal.ofReal (d * e) * P {z} else 0
  change _ = ∫⁻ x, F (latticeIndex d e a b x)
  rw [← lintegral_map (measurable_of_countable F) (measurable_latticeIndex ..),
    map_volume_latticeIndex hd he, lintegral_smul_measure, lintegral_count,
    smul_eq_mul, ← ENNReal.tsum_mul_left,
    Measure.map_apply (measurable_of_countable _) hG, ← lintegral_indicator_one
      ((measurable_of_countable (latticePoint d e a b)) hG), lintegral_countable']
  congr 1
  ext z
  dsimp only [F]
  by_cases hz : latticePoint d e a b z ∈ G
  · rw [indicator_of_mem (show z ∈ latticePoint d e a b ⁻¹' G from hz), Pi.one_apply, one_mul, ite_eq_left hz, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (mul_ne_zero hd.ne' he.ne'),
      ENNReal.ofReal_one, one_mul]
  · rw [indicator_of_notMem (show z ∉ latticePoint d e a b ⁻¹' G from hz), zero_mul, ite_eq_right hz, mul_zero]

/-- Pointwise convergence of the rescaled mesh masses to a probability density
implies weak convergence of their images on the rectangular lattice. -/
theorem tendsto_latticeLaw (P : ℕ → ProbabilityMeasure (ℤ × ℤ))
    (d e a b : ℕ → ℝ) (hd : ∀ n, 0 < d n) (he : ∀ n, 0 < e n)
    (hdt : Tendsto d atTop atTop) (het : Tendsto e atTop atTop)
    (Q : ProbabilityMeasure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ≥0∞)
    (hQ : (Q : Measure (ℝ × ℝ)) = volume.withDensity f)
    (h : ∀ x, Tendsto (fun n => ENNReal.ofReal (d n * e n) *
        (P n : Measure (ℤ × ℤ)) {latticeIndex (d n) (e n) (a n) (b n) x})
      atTop (𝓝 (f x))) :
    Tendsto (fun n => (P n).map (latticePoint (d n) (e n) (a n) (b n))) atTop (𝓝 Q) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let F (n : ℕ) (z : ℤ × ℤ) :=
    if latticePoint (d n) (e n) (a n) (b n) z ∈ G then
      ENNReal.ofReal (d n * e n) * (P n : Measure (ℤ × ℤ)) {z} else 0
  let V (n : ℕ) (x : ℝ × ℝ) := F n (latticeIndex (d n) (e n) (a n) (b n) x)
  rw [hQ, withDensity_apply _ hG.measurableSet,
    ← lintegral_indicator hG.measurableSet]
  calc
    ∫⁻ x, G.indicator f x ≤ ∫⁻ x, liminf (fun n => V n x) atTop := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx, ← (h x).liminf_eq]
        apply le_of_eq
        apply liminf_congr
        filter_upwards [(tendsto_latticePoint_latticeIndex d e a b hd he hdt het x).eventually
          (hG.mem_nhds hx)] with n hn
        exact (ite_eq_left hn).symm
      · simp [hx]
    _ ≤ liminf (fun n => ∫⁻ x, V n x) atTop :=
      lintegral_liminf_le fun n =>
        (measurable_of_countable (F n)).comp (measurable_latticeIndex ..)
    _ = _ := by
      congr 1
      funext n
      rw [ProbabilityMeasure.toMeasure_map (P n) (f := latticePoint (d n) (e n) (a n) (b n))]
      exact (measure_map (hd n) (he n) G hG.measurableSet).symm

end MinimalFactorizationsLongCycle.Proofs.N7
