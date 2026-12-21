/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Levy
import BGW.Probability.LaplaceUniqueness
import BGW.Skorokhod.MeasurableLaws
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The inverse-Gaussian Lévy process

-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MinimalFactorizationsLongCycle.Proofs

noncomputable section

private def gaussian (z : ℝ) : ℝ := Real.exp (-(z ^ 2) / 2)

private def positiveRoot (k z : ℝ) : ℝ := (z + Real.sqrt (z ^ 2 + 4 * k)) / 2

private theorem positiveRoot_pos {k : ℝ} (hk : 0 < k) (z : ℝ) :
    0 < positiveRoot k z := by
  have hs := Real.sq_sqrt (show 0 ≤ z ^ 2 + 4 * k by positivity)
  have hn := Real.sqrt_nonneg (z ^ 2 + 4 * k)
  unfold positiveRoot
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ -z - Real.sqrt (z ^ 2 + 4 * k) by linarith)
    (show 0 ≤ -z + Real.sqrt (z ^ 2 + 4 * k) by linarith)]

private theorem positiveRoot_sq {k : ℝ} (hk : 0 < k) (z : ℝ) :
    positiveRoot k z ^ 2 - z * positiveRoot k z = k := by
  unfold positiveRoot
  nlinarith [Real.sq_sqrt (show 0 ≤ z ^ 2 + 4 * k by positivity)]

private theorem positiveRoot_image {k : ℝ} (hk : 0 < k) :
    positiveRoot k '' (univ : Set ℝ) = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨z, -, rfl⟩
    exact positiveRoot_pos hk z
  · intro hr
    have hr' : 0 < r := hr
    let z := r - k / r
    have hz : r ^ 2 - z * r = k := by
      dsimp [z]
      field_simp
      ring
    let v := positiveRoot k z
    have hv : 0 < v := positiveRoot_pos hk z
    have he : (v - r) * (v + r - z) = 0 := by
      nlinarith [positiveRoot_sq hk z]
    have hpos : 0 < v + r - z := by
      dsimp [z]
      linarith [div_pos hk hr']
    exact ⟨z, mem_univ _, (mul_eq_zero.mp he).resolve_right hpos.ne' |> sub_eq_zero.mp⟩

private def rootDeriv (k z : ℝ) : ℝ := (1 + z / Real.sqrt (z ^ 2 + 4 * k)) / 2

private theorem hasDerivAt_positiveRoot {k : ℝ} (hk : 0 < k) (z : ℝ) :
    HasDerivAt (positiveRoot k) (rootDeriv k z) z := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 + 4 * k) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).add_const (4 * k)
  convert ((hasDerivAt_id z).add
    (hq.sqrt (show z ^ 2 + 4 * k ≠ 0 by positivity))).div_const 2 using 1
  · rfl
  · unfold rootDeriv
    field_simp

private theorem rootDeriv_nonneg {k : ℝ} (hk : 0 < k) (z : ℝ) :
    0 ≤ rootDeriv k z := by
  have hs : 0 < Real.sqrt (z ^ 2 + 4 * k) := by positivity
  have hv := positiveRoot_pos hk z
  unfold positiveRoot at hv
  unfold rootDeriv
  apply div_nonneg _ (by norm_num)
  calc
    0 ≤ (Real.sqrt (z ^ 2 + 4 * k) + z) / Real.sqrt (z ^ 2 + 4 * k) :=
      div_nonneg (by linarith) hs.le
    _ = _ := by rw [add_div, div_self hs.ne']

private def radialGaussian (k r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2) / 2 - k ^ 2 / (2 * r ^ 2))

private theorem radialGaussian_integral {k : ℝ} (hk : 0 < k) :
    (∫ r in Ioi (0 : ℝ), radialGaussian k r) =
      Real.exp (-k) * (Real.sqrt (2 * Real.pi) / 2) := by
  have hder (z : ℝ) (_ : z ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (positiveRoot k) (rootDeriv k z) univ z :=
    (hasDerivAt_positiveRoot hk z).hasDerivWithinAt
  have hmono : MonotoneOn (positiveRoot k) univ := by
    apply monotoneOn_of_deriv_nonneg convex_univ
    · exact continuousOn_univ.mpr (continuous_iff_continuousAt.mpr
        fun z => (hasDerivAt_positiveRoot hk z).continuousAt)
    · exact fun z _ => (hasDerivAt_positiveRoot hk z).differentiableAt.differentiableWithinAt
    · intro z _
      rw [(hasDerivAt_positiveRoot hk z).deriv]
      exact rootDeriv_nonneg hk z
  have hcomp (z : ℝ) :
      radialGaussian k (positiveRoot k z) = Real.exp (-k) * gaussian z := by
    let r := positiveRoot k z
    have hr : r ≠ 0 := (positiveRoot_pos hk z).ne'
    have hz : r - k / r = z := by
      have h := (eq_div_iff hr).mpr (show (r - z) * r = k by
        nlinarith [positiveRoot_sq hk z])
      linarith
    unfold radialGaussian gaussian
    rw [← Real.exp_add]
    congr 1
    calc
      _ = -k - (r - k / r) ^ 2 / 2 := by change -(r ^ 2) / 2 - k ^ 2 / (2 * r ^ 2) = _; field_simp; ring
      _ = _ := by rw [hz]; ring
  have hg : Integrable gaussian := by
    have he : gaussian = fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2) := by
      funext z
      unfold gaussian
      congr 1
      ring
    rw [he]
    exact integrable_exp_neg_mul_sq (by norm_num)
  let f := fun z => rootDeriv k z * gaussian z
  have hsym (z : ℝ) : f z + f (-z) = gaussian z := by
    simp only [f, rootDeriv, gaussian, neg_sq, neg_div]
    ring
  have hf : Integrable f := by
    refine hg.mono' (by dsimp [f, rootDeriv, gaussian]; fun_prop) ?_
    exact Eventually.of_forall fun z => by
      have hp (w : ℝ) : 0 ≤ f w :=
        mul_nonneg (rootDeriv_nonneg hk w) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (hp z), ← hsym z]
      exact le_add_of_nonneg_right (hp (-z))
  have hsum : (∫ z, gaussian z) = 2 * ∫ z, f z := by
    calc
      _ = ∫ z, (f z + f (-z)) := integral_congr_ae (Eventually.of_forall fun z => (hsym z).symm)
      _ = _ := by
        rw [integral_add hf (hf.comp_neg),
          (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
            (MeasurableEquiv.neg ℝ).measurableEmbedding f, two_mul]
  have hgint : (∫ z, gaussian z) = Real.sqrt (2 * Real.pi) := by
    convert integral_gaussian (1 / 2) using 1
    · congr 1
      funext z
      unfold gaussian
      congr 1
      ring
    · congr 1
      ring
  rw [← positiveRoot_image hk,
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ hder hmono,
    Measure.restrict_univ]
  simp only [smul_eq_mul, hcomp]
  simp_rw [mul_left_comm (rootDeriv k _) (Real.exp (-k))]
  rw [integral_const_mul]
  congr 1
  linarith

namespace LevyLaw

/-- The density is nonnegative, including off its support. -/
theorem density_nonneg (c t x : ℝ) : 0 ≤ igDensity c t x := by
  unfold igDensity
  split <;> positivity

/-- The density is Borel measurable. -/
theorem measurable_density (c t : ℝ) : Measurable (igDensity c t) := by
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

private def scale (c t : ℝ) := c * Real.sqrt c * t

private def radialPoint (c t r : ℝ) := scale c t ^ 2 / r ^ 2 - c * t

private def normalizer := Real.sqrt (2 * Real.pi)

private theorem normalizer_pos : 0 < normalizer := by
  unfold normalizer
  positivity

private theorem scale_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : 0 < scale c t := by
  unfold scale
  positivity

private theorem scale_sq {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    scale c t ^ 2 = c ^ 3 * t ^ 2 := by
  unfold scale
  linear_combination c ^ 2 * t ^ 2 * Real.sq_sqrt hc

private theorem radialPoint_image {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    radialPoint c t '' Ioi 0 = Ioi (-(c * t)) := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : 0 < r := hr
    have h := div_pos (sq_pos_of_pos (scale_pos hc ht)) (sq_pos_of_pos hr')
    change -(c * t) < scale c t ^ 2 / r ^ 2 - c * t
    linarith
  · intro hx
    have hx' : 0 < x + c * t := by
      change -(c * t) < x at hx
      linarith
    have hs : 0 < Real.sqrt (x + c * t) := by positivity
    refine ⟨scale c t / Real.sqrt (x + c * t), div_pos (scale_pos hc ht) hs, ?_⟩
    unfold radialPoint
    rw [div_pow, div_div_eq_mul_div, Real.sq_sqrt hx'.le]
    field_simp [(scale_pos hc ht).ne']
    ring

private theorem radialPoint_deriv (c t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPoint c t) (-(2 * scale c t ^ 2 / r ^ 3)) r := by
  have h := (hasDerivAt_const r (scale c t ^ 2)).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne')
  convert h.sub_const (c * t) using 1
  · rfl
  · change -(2 * scale c t ^ 2 / r ^ 3) = (0 * r ^ 2 - scale c t ^ 2 * (2 * r ^ 1 * 1)) / (r ^ 2) ^ 2
    field_simp
    ring

private theorem radialPoint_antitone (c t : ℝ) : AntitoneOn (radialPoint c t) (Ioi 0) := by
  intro r hr s hs hrs
  have hr' : 0 < r := hr
  have hs' : 0 < s := hs
  unfold radialPoint
  gcongr

private theorem radialDensity {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) (hr : 0 < r) :
    (2 * scale c t ^ 2 / r ^ 3) * igDensity c t (radialPoint c t r) =
      (2 / normalizer) * Real.exp (t * c ^ 2) *
        radialGaussian (scale c t * Real.sqrt c) r := by
  let a := scale c t
  have ha : 0 < a := scale_pos hc ht
  have hpoint : radialPoint c t r + c * t = a ^ 2 / r ^ 2 := by
    unfold radialPoint a
    ring
  have hrad : 0 < a ^ 2 / r ^ 2 := by positivity
  have hs :
      Real.sqrt (a ^ 2 / (2 * Real.pi * (a ^ 2 / r ^ 2) ^ 3)) =
        r ^ 3 / (a ^ 2 * normalizer) := by
    have hn := normalizer_pos
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hn2 : normalizer ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    rw [div_pow, div_pow, mul_pow, hn2]
    field_simp
  have he : -(c * radialPoint c t r ^ 2 / (2 * (a ^ 2 / r ^ 2))) =
      t * c ^ 2 + (-(r ^ 2) / 2 - (a * Real.sqrt c) ^ 2 / (2 * r ^ 2)) := by
    unfold radialPoint
    change -(c * (a ^ 2 / r ^ 2 - c * t) ^ 2 / (2 * (a ^ 2 / r ^ 2))) = _
    rw [mul_pow, Real.sq_sqrt hc.le]
    field_simp
    have ha2 : a ^ 2 = c ^ 3 * t ^ 2 := scale_sq hc.le t
    linear_combination r ^ 4 * ha2
  unfold igDensity
  rw [hpoint, ite_eq_left hrad, ← scale_sq hc.le, hs, he, Real.exp_add, radialGaussian]
  change 2 * a ^ 2 / r ^ 3 * (r ^ 3 / (a ^ 2 * normalizer) * _) =
    2 / normalizer * Real.exp (t * c ^ 2) * Real.exp (-(r ^ 2) / 2 - (a * Real.sqrt c) ^ 2 / (2 * r ^ 2))
  field_simp

private def densityPrefactor (c t : ℝ) :=
  Real.exp (t * c ^ 2) / (scale c t ^ 2 * normalizer)

private theorem density_radial_form {c t x : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hx : 0 < x + c * t) :
    let r := scale c t / Real.sqrt (x + c * t)
    igDensity c t x =
      densityPrefactor c t * (r ^ 3 * radialGaussian (scale c t * Real.sqrt c) r) := by
  let r := scale c t / Real.sqrt (x + c * t)
  have ha := scale_pos hc ht
  have hn := normalizer_pos
  have hs : 0 < Real.sqrt (x + c * t) := by positivity
  have hr : 0 < r := div_pos ha hs
  have he : radialPoint c t r = x := by
    unfold radialPoint r
    rw [div_pow, div_div_eq_mul_div, Real.sq_sqrt hx.le]
    field_simp [ha.ne']
    ring
  have hd := radialDensity hc ht hr
  rw [he] at hd
  change igDensity c t x = _
  apply (mul_left_cancel₀ (show 2 * scale c t ^ 2 / r ^ 3 ≠ 0 by positivity))
  rw [hd]
  unfold densityPrefactor
  change _ = 2 * scale c t ^ 2 / r ^ 3 *
    (Real.exp (t * c ^ 2) / (scale c t ^ 2 * normalizer) * (r ^ 3 * radialGaussian _ r))
  field_simp [hr.ne', ha.ne', hn.ne']

private theorem radialGaussian_le (k r : ℝ) : radialGaussian k r ≤ gaussian r :=
  Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

private theorem radialGaussian_cube_le {k r : ℝ} (hr : 0 < r) :
    r ^ 3 * radialGaussian k r ≤ 8 / r := by
  have h := Real.pow_div_factorial_le_exp (x := r ^ 2 / 2) (by positivity) 2
  norm_num [Nat.factorial] at h
  have h' : r ^ 4 / 8 ≤ Real.exp (r ^ 2 / 2) := by nlinarith
  calc
    _ ≤ r ^ 3 * gaussian r := by gcongr; exact radialGaussian_le k r
    _ ≤ _ := by
      unfold gaussian
      rw [show -(r ^ 2) / 2 = -(r ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (Real.exp_pos _) hr).mpr
      nlinarith

private theorem densityPrefactor_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < densityPrefactor c t :=
  div_pos (Real.exp_pos _) (mul_pos (sq_pos_of_pos (scale_pos hc ht)) normalizer_pos)

/-- The density vanishes at and to the left of the support boundary. -/
theorem density_eq_zero {c t x : ℝ} (h : x + c * t ≤ 0) : igDensity c t x = 0 := by
  rw [igDensity, ite_eq_right (not_lt.mpr h)]

/-- The density at the endpoint used for bridge normalization is positive. -/
theorem density_one_zero_pos {c : ℝ} (hc : 0 < c) : 0 < igDensity c 1 0 := by
  rw [igDensity, ite_eq_left (by simpa using hc)]
  positivity

private theorem density_le_boundary {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : ℝ) :
    igDensity c t x ≤ densityPrefactor c t * (8 * Real.sqrt (x + c * t) / scale c t) := by
  by_cases hx : 0 < x + c * t
  · rw [density_radial_form hc ht hx]
    have hr := div_pos (scale_pos hc ht) (Real.sqrt_pos.mpr hx)
    apply mul_le_mul_of_nonneg_left _ (densityPrefactor_pos hc ht).le
    simpa only [div_div_eq_mul_div] using radialGaussian_cube_le (k := scale c t * Real.sqrt c) hr
  · rw [density_eq_zero (le_of_not_gt hx)]
    exact mul_nonneg (densityPrefactor_pos hc ht).le
      (div_nonneg (by positivity) (scale_pos hc ht).le)

/-- Positive-time inverse-Gaussian densities are continuous, including at the support boundary. -/
theorem continuous_density {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Continuous (igDensity c t) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < x + c * t
  · let f : ℝ → ℝ := fun y => Real.sqrt (c ^ 3 * t ^ 2 / (2 * Real.pi * (y + c * t) ^ 3)) *
          Real.exp (-(c * y ^ 2 / (2 * (y + c * t))))
    have hpos : ∀ᶠ y : ℝ in 𝓝 x, 0 < y + c * t :=
      (continuous_id.add continuous_const).continuousAt.eventually (eventually_gt_nhds hx)
    have hEq : igDensity c t =ᶠ[𝓝 x] f := by
      filter_upwards [hpos] with y hy
      exact ite_eq_left hy
    have hfx : igDensity c t x = f x := ite_eq_left hx
    rw [ContinuousAt, hfx, tendsto_congr' hEq]
    have hden : 2 * Real.pi * (x + c * t) ^ 3 ≠ 0 := by positivity
    have hd : 2 * (x + c * t) ≠ 0 := by positivity
    have hf : ContinuousAt f x := by dsimp [f]; fun_prop
    exact hf
  · have hx' := le_of_not_gt hx
    rw [ContinuousAt, density_eq_zero hx']
    let g : ℝ → ℝ := fun y =>
      densityPrefactor c t * (8 * Real.sqrt (y + c * t) / scale c t)
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgx : g x = 0 := by simp [g, Real.sqrt_eq_zero_of_nonpos hx']
    exact tendsto_const_nhds.squeeze (hgx ▸ hg.tendsto x)
      (density_nonneg c t) (density_le_boundary hc ht)

private theorem density_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : ℝ) :
    igDensity c t x ≤ 8 * densityPrefactor c t := by
  by_cases hx : 0 < x + c * t
  · rw [density_radial_form hc ht hx, mul_comm 8]
    apply mul_le_mul_of_nonneg_left _ (densityPrefactor_pos hc ht).le
    let r := scale c t / Real.sqrt (x + c * t)
    have hr : 0 < r := div_pos (scale_pos hc ht) (Real.sqrt_pos.mpr hx)
    change r ^ 3 * radialGaussian (scale c t * Real.sqrt c) r ≤ 8
    rcases le_or_gt 1 r with h | h
    · exact (radialGaussian_cube_le hr).trans (div_le_self (by norm_num) h)
    · have hgauss : radialGaussian (scale c t * Real.sqrt c) r ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          exact (sub_le_self _ (by positivity)).trans (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
      calc
        _ ≤ 1 * 1 := mul_le_mul (by nlinarith [pow_le_pow_left₀ hr.le h.le 3])
          hgauss (Real.exp_pos _).le zero_le_one
        _ ≤ 8 := by norm_num
  · rw [density_eq_zero (le_of_not_gt hx)]
    exact mul_nonneg (by norm_num) (densityPrefactor_pos hc ht).le

/-- The density is bounded uniformly in space on any compact positive time interval. -/
theorem exists_uniform_density_bound {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x, igDensity c t x ≤ C := by
  refine ⟨8 * Real.exp (b * c ^ 2) / (scale c a ^ 2 * normalizer),
    div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) normalizer_pos.le), ?_⟩
  intro t ht x
  have ht' := ha.trans_le ht.1
  apply (density_le hc ht' x).trans
  unfold densityPrefactor
  rw [← mul_div_assoc]
  have hs : scale c a ≤ scale c t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
  have hsa := scale_pos hc ha
  have hn := normalizer_pos
  gcongr
  exact ht.2


private theorem integral_density_change {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (F : ℝ → ℝ) :
    (∫ x, igDensity c t x * F x) =
      ∫ r in Ioi (0 : ℝ), (2 / normalizer) * Real.exp (t * c ^ 2) *
        radialGaussian (scale c t * Real.sqrt c) r * F (radialPoint c t r) := by
  have hder (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :=
    (radialPoint_deriv c t hr).hasDerivWithinAt (s := Ioi (0 : ℝ))
  have he : (fun x => igDensity c t x * F x) =
      (Ioi (-(c * t))).indicator (fun x => igDensity c t x * F x) := by
    funext x
    by_cases hx : x ∈ Ioi (-(c * t))
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      rw [igDensity, ite_eq_right (by change ¬ (-(c * t) < x) at hx; exact fun h => hx (by linarith)),
        zero_mul]
  conv_lhs => rw [he]
  rw [integral_indicator measurableSet_Ioi, ← radialPoint_image hc ht,
    integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hder
      (radialPoint_antitone c t)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [neg_neg, smul_eq_mul, ← mul_assoc, radialDensity hc ht hr]

private theorem integral_density_laplace {c t l : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hl : 0 ≤ l) :
    (∫ x, igDensity c t x * Real.exp (-l * x)) =
      Real.exp (-t * igLaplaceExponent c l) := by
  let k := scale c t * Real.sqrt (c + 2 * l)
  have hk : 0 < k := mul_pos (scale_pos hc ht) (by positivity)
  have hroot : Real.sqrt (c + 2 * l) = Real.sqrt c * Real.sqrt (1 + 2 * l / c) := by
    rw [← Real.sqrt_mul hc.le]
    congr 1
    field_simp
  have hk' : k = t * c ^ 2 * Real.sqrt (1 + 2 * l / c) := by
    rw [show k = scale c t * Real.sqrt (c + 2 * l) from rfl, hroot, scale]
    calc
      _ = t * c * (Real.sqrt c ^ 2) * Real.sqrt (1 + 2 * l / c) := by ring
      _ = _ := by rw [Real.sq_sqrt hc.le]; ring
  have hrw (r : ℝ) (hr : 0 < r) :
      2 / normalizer * Real.exp (t * c ^ 2) *
          radialGaussian (scale c t * Real.sqrt c) r * Real.exp (-l * radialPoint c t r) =
        (2 / normalizer * Real.exp (t * c ^ 2 + l * (c * t))) * radialGaussian k r := by
    unfold radialGaussian
    simp only [mul_assoc, ← Real.exp_add, k, radialPoint, mul_pow,
      Real.sq_sqrt hc.le, Real.sq_sqrt (show 0 ≤ c + 2 * l by positivity)]
    congr 2
    field_simp
    ring
  rw [integral_density_change hc ht]
  calc
    _ = ∫ r in Ioi (0 : ℝ),
        (2 / normalizer * Real.exp (t * c ^ 2 + l * (c * t))) * radialGaussian k r :=
      setIntegral_congr_fun measurableSet_Ioi hrw
    _ = _ := by
      rw [integral_const_mul, radialGaussian_integral hk]
      change _ * (Real.exp (-k) * (normalizer / 2)) = _
      rw [mul_assoc, ← mul_assoc (Real.exp _) (Real.exp _) (normalizer / 2),
        ← Real.exp_add, hk']
      unfold igLaplaceExponent
      have hn := normalizer_pos.ne'
      field_simp
      congr 2
      ring

private theorem density_mass {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (∫ x, igDensity c t x) = 1 := by
  simpa [igLaplaceExponent] using integral_density_laplace hc ht (l := 0) le_rfl

private theorem integrable_density {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Integrable (igDensity c t) := by
  by_contra h
  have hi := density_mass hc ht
  rw [integral_undef h] at hi
  exact zero_ne_one hi

/-- The probability marginal of duration t, with the atom at zero at duration zero. -/
def marginal (c : ℝ) (hc : 0 < c) (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  if ht : t = 0 then ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  else ⟨volume.withDensity (fun x => ENNReal.ofReal (igDensity c t x)), ⟨by
    have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_density hc ht')
        (Eventually.of_forall (density_nonneg c t)), density_mass hc ht', ENNReal.ofReal_one]⟩⟩

/-- At time zero the marginal is the point mass at zero. -/
theorem marginal_zero {c : ℝ} (hc : 0 < c) :
    (marginal c hc 0 : Measure ℝ) = Measure.dirac 0 := by
  simp [marginal]

/-- At positive times the marginal has the stated inverse-Gaussian density. -/
theorem marginal_density {c : ℝ} (hc : 0 < c) {t : ℝ≥0} (ht : 0 < t) :
    (marginal c hc t : Measure ℝ) =
      volume.withDensity (fun x => ENNReal.ofReal (igDensity c t x)) := by
  simp [marginal, ht.ne']

/-- The Laplace transform of every time marginal. -/
theorem marginal_laplace {c : ℝ} (hc : 0 < c) (t : ℝ≥0) {l : ℝ} (hl : 0 ≤ l) :
    (∫ x, Real.exp (-l * x) ∂(marginal c hc t : Measure ℝ)) =
      Real.exp (-(t : ℝ) * igLaplaceExponent c l) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · rw [marginal_zero hc]
    simp
  rw [marginal_density hc ht, integral_withDensity_eq_integral_toReal_smul
    (measurable_density c t).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (density_nonneg c t _)]
  exact integral_density_laplace hc (NNReal.coe_pos.mpr ht) hl

private theorem integrable_of_laplace {μ : Measure ℝ} {a l : ℝ}
    (h : (∫ x, Real.exp (-l * x) ∂μ) = Real.exp a) :
    Integrable (fun x => Real.exp (-l * x)) μ := by
  by_contra hi
  rw [integral_undef hi] at h
  exact (Real.exp_ne_zero a) h.symm

/-- The marginal measures form a convolution semigroup. -/
theorem marginal_add {c : ℝ} (hc : 0 < c) (s t : ℝ≥0) :
    (marginal c hc (s + t) : Measure ℝ) =
      ((marginal c hc s : Measure ℝ).prod (marginal c hc t : Measure ℝ)).map
        (fun p => p.1 + p.2) := by
  let μ := (marginal c hc s : Measure ℝ).prod (marginal c hc t : Measure ℝ)
  let add : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hm : Measurable add := by fun_prop
  have : IsProbabilityMeasure (μ.map add) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h (l : ℝ) (hl : 0 < l) :
      (∫ x, Real.exp (-l * x) ∂μ.map add) =
        Real.exp (-((s + t : ℝ≥0) : ℝ) * igLaplaceExponent c l) := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    change (∫ p, Real.exp (-l * (p.1 + p.2)) ∂μ) = _
    simp_rw [mul_add, Real.exp_add]
    dsimp only [μ]
    rw [integral_prod_mul (fun x : ℝ => Real.exp (-l * x)) (fun x : ℝ => Real.exp (-l * x)), marginal_laplace hc s hl.le, marginal_laplace hc t hl.le,
      ← Real.exp_add, NNReal.coe_add]
    congr 1
    ring
  exact BGW.Probability.measure_eq_of_laplace_eq_Ioi
    (fun l hl => integrable_of_laplace (marginal_laplace hc (s + t) hl.le))
    (fun l hl => integrable_of_laplace (h l hl))
    (fun l hl => (marginal_laplace hc (s + t) hl.le).trans (h l hl).symm)

/-- Convolution with a positive-time density gives the density at the sum of the durations. -/
theorem density_convolution {c : ℝ} (hc : 0 < c) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t)
    (z : ℝ) :
    (∫ x, igDensity c t (z - x) ∂(marginal c hc s : Measure ℝ)) =
      igDensity c (s + t : ℝ≥0) z := by
  let μ : Measure ℝ := marginal c hc s
  let g (z : ℝ) := ∫ x, igDensity c t (z - x) ∂μ
  let d (x : ℝ) := ENNReal.ofReal (igDensity c t x)
  have hd : Measurable d := (measurable_density c t).ennreal_ofReal
  let B := 8 * densityPrefactor c t
  have hb (z x : ℝ) : ‖igDensity c t (z - x)‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _ _)]
    exact density_le hc (NNReal.coe_pos.mpr ht) _
  have hmeas (z : ℝ) : Measurable (fun x : ℝ => igDensity c t (z - x)) :=
    (measurable_density c t).comp (by fun_prop)
  have hi (z : ℝ) : Integrable (fun x => igDensity c t (z - x)) μ :=
    (integrable_const B).mono' (hmeas z).aestronglyMeasurable (Eventually.of_forall (hb z))
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun y => (hmeas y).aestronglyMeasurable
    · exact Eventually.of_forall fun y => Eventually.of_forall (hb y)
    · exact integrable_const B
    · exact Eventually.of_forall fun x =>
        ((continuous_density hc (NNReal.coe_pos.mpr ht)).comp
          (continuous_id.sub continuous_const)).continuousAt
  have hof (z : ℝ) : ENNReal.ofReal (g z) = ∫⁻ x, d (z - x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hi z) (Eventually.of_forall fun x => density_nonneg _ _ _)
  let add : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hm : Measurable add := by fun_prop
  have hpush : (μ.prod (volume.withDensity d)).map add =
      volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    ext S hS
    let j : ℝ → ℝ≥0∞ := S.indicator 1
    have hj : Measurable j := measurable_const.indicator hS
    have htest (ρ : Measure ℝ) : (∫⁻ z, j z ∂ρ) = ρ S := by
      simp [j, lintegral_indicator hS]
    rw [← htest, lintegral_map hj hm, withDensity_apply _ hS,
      ← lintegral_indicator hS, lintegral_prod _ (by fun_prop)]
    calc
      _ = ∫⁻ x, ∫⁻ z, d (z - x) * j z ∂volume ∂μ := by
        apply lintegral_congr
        intro x
        have hjx : Measurable (fun y : ℝ => j (add (x, y))) :=
          hj.comp (hm.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_withDensity_eq_lintegral_mul _ hd hjx]
        let F := fun z : ℝ => d (z - x) * j z
        have htrans := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) F x
        convert htrans using 1
        congr 1
        funext y
        change d y * j (x + y) = d (y + x - x) * j (y + x)
        rw [add_sub_cancel_right, add_comm x y]
      _ = ∫⁻ z, ∫⁻ x, d (z - x) * j z ∂μ ∂volume :=
        lintegral_lintegral_swap (show AEMeasurable (fun p : ℝ × ℝ => d (p.2 - p.1) * j p.2)
          (μ.prod volume) from (hd.comp (by fun_prop) |>.mul (hj.comp measurable_snd)).aemeasurable)
      _ = _ := by
        apply lintegral_congr
        intro y
        have hdy : Measurable (fun x : ℝ => d (y - x)) := hd.comp (by fun_prop)
        rw [lintegral_mul_const _ hdy, ← hof]
        by_cases hy : y ∈ S
        · simp [j, indicator_of_mem hy]
        · simp [j, indicator_of_notMem hy]
  have hwd : volume.withDensity (fun y => ENNReal.ofReal (g y)) =
      volume.withDensity (fun y => ENNReal.ofReal (igDensity c (s + t : ℝ≥0) y)) := by
    rw [← hpush, ← marginal_density hc ht, ← marginal_add hc s t,
      marginal_density hc (by positivity : 0 < s + t)]
  have hae := (withDensity_eq_iff_of_sigmaFinite hg.measurable.ennreal_ofReal.aemeasurable
    (measurable_density c (s + t : ℝ≥0)).ennreal_ofReal.aemeasurable).mp hwd
  have hae' : g =ᵐ[(volume : Measure ℝ)] igDensity c (s + t : ℝ≥0) := by
    filter_upwards [hae] with y hy
    have hgn : 0 ≤ g y := integral_nonneg fun x => density_nonneg _ _ _
    simpa only [ENNReal.toReal_ofReal hgn, ENNReal.toReal_ofReal (density_nonneg _ _ _)]
      using congrArg ENNReal.toReal hy
  exact congrFun (Measure.eq_of_ae_eq hae' hg
    (continuous_density hc (NNReal.coe_pos.mpr (by positivity)))) z


private theorem integral_gaussian_half :
    (∫ r in Ioi (0 : ℝ), gaussian r) = normalizer / 2 := by
  convert integral_gaussian_Ioi (1 / 2) using 1
  · congr 1
    funext r
    unfold gaussian
    congr 1
    ring
  · unfold normalizer
    congr 2
    ring

private theorem integral_marginal_change {c : ℝ} (hc : 0 < c) (t : ℝ≥0)
    (F : ℝ →ᵇ ℝ) :
    (∫ x, F x ∂(marginal c hc t : Measure ℝ)) =
      ∫ r in Ioi (0 : ℝ), (2 / normalizer) * Real.exp ((t : ℝ) * c ^ 2) *
        radialGaussian (scale c t * Real.sqrt c) r * F (radialPoint c t r) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · rw [marginal_zero hc, integral_dirac]
    simp only [NNReal.coe_zero, zero_mul, Real.exp_zero, mul_one, scale, mul_zero,
      radialPoint, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, radialGaussian]
    change F 0 = ∫ r in Ioi (0 : ℝ), 2 / normalizer * gaussian r * F 0
    simp_rw [mul_right_comm _ (gaussian _) (F 0)]
    rw [integral_const_mul, integral_gaussian_half]
    field_simp [normalizer_pos.ne']
  · rw [marginal_density hc ht, integral_withDensity_eq_integral_toReal_smul
      (measurable_density c t).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (density_nonneg c t _)]
    exact integral_density_change hc (NNReal.coe_pos.mpr ht) F

/-- The probability marginals depend weakly continuously on time. -/
theorem continuous_marginal {c : ℝ} (hc : 0 < c) : Continuous (marginal c hc) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro F
  simp_rw [integral_marginal_change hc]
  rw [continuous_iff_continuousAt]
  intro t
  let C := (2 / normalizer) * Real.exp (((t : ℝ) + 1) * c ^ 2) * ‖F‖
  apply tendsto_integral_filter_of_dominated_convergence (fun r => C * gaussian r)
  · exact Eventually.of_forall fun s => by
      unfold radialGaussian radialPoint scale
      have hF := F.continuous.measurable
      fun_prop
  · have hb : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) < (t : ℝ) + 1 :=
      (continuous_subtype_val.tendsto t) (Iio_mem_nhds (lt_add_of_pos_right _ one_pos))
    filter_upwards [hb] with s hs
    refine Eventually.of_forall fun r => ?_
    have hrad : radialGaussian (scale c s * Real.sqrt c) r ≤ gaussian r := by
      apply Real.exp_le_exp.mpr
      exact sub_le_self _ (by positivity)
    have hpos : 0 ≤ 2 / normalizer := div_nonneg (by norm_num) normalizer_pos.le
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (2 / normalizer), abs_of_nonneg hpos,
      Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs (radialGaussian _ r), abs_of_pos (show 0 < radialGaussian (scale c s * Real.sqrt c) r from Real.exp_pos _)]
    unfold C
    rw [mul_right_comm _ ‖F‖ (gaussian r)]
    have hbound := F.norm_coe_le_norm (radialPoint c s r)
    have hp : 0 ≤ radialGaussian (scale c s * Real.sqrt c) r := (Real.exp_pos _).le
    have hG : 0 ≤ gaussian r := (Real.exp_pos _).le
    gcongr
  · have hg : Integrable gaussian := by
      refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr ?_
      filter_upwards [] with r
      change Real.exp (-(1 / 2) * r ^ 2) = Real.exp (-(r ^ 2) / 2)
      congr 1
      ring
    exact (hg.const_mul C).integrableOn
  · exact Eventually.of_forall fun r => by
      apply Continuous.continuousAt
      unfold radialGaussian radialPoint scale
      have hF := F.continuous
      fun_prop

/-- Every law satisfying the frozen Lévy characterization has the same time marginals. -/
theorem map_eval_eq_marginal {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) (t : ℝ≥0) :
    μ.toMeasure.map (DLoc.eval t) = (marginal c hμ.1 t : Measure ℝ) := by
  have hm := DLoc.measurable_eval t
  have : IsProbabilityMeasure (μ.toMeasure.map (DLoc.eval t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h (l : ℝ) (hl : 0 < l) :
      (∫ x, Real.exp (-l * x) ∂μ.toMeasure.map (DLoc.eval t)) =
        Real.exp (-(t : ℝ) * igLaplaceExponent c l) := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    exact hμ.2.2.2.2 t l hl.le
  exact BGW.Probability.measure_eq_of_laplace_eq_Ioi
    (fun l hl => integrable_of_laplace (h l hl))
    (fun l hl => integrable_of_laplace (marginal_laplace hμ.1 t hl.le))
    (fun l hl => (h l hl).trans (marginal_laplace hμ.1 t hl.le).symm)

private theorem ae_start {μ : ProbabilityMeasure DLoc}
    (h : μ.toMeasure.map (DLoc.eval 0) = Measure.dirac 0) :
    ∀ᵐ f ∂μ.toMeasure, DLoc.eval 0 f = 0 := by
  have hs : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton _
  rw [← ae_map_iff (DLoc.measurable_eval 0).aemeasurable hs, h, ae_dirac_iff hs]

private theorem law_exists {c : ℝ} (hc : 0 < c) : ∃ μ, IsIGLevyLaw c μ := by
  obtain ⟨μ, hzero, hind, hinc⟩ :=
    BGW.Probability.Levy.exists_cadlag_convolution_law (marginal c hc)
      (marginal_zero hc) (marginal_add hc) (continuous_marginal hc)
  have heval (t : ℝ≥0) : μ.toMeasure.map (DLoc.eval t) = (marginal c hc t : Measure ℝ) := by
    have h := hinc 0 t (zero_le : 0 ≤ t)
    rw [tsub_zero] at h
    refine (Measure.map_congr ?_).trans h
    filter_upwards [ae_start hzero] with f hf
    change DLoc.eval t f = DLoc.eval t f - DLoc.eval 0 f
    rw [hf, sub_zero]
  refine ⟨μ, hc, hzero, hind, fun s t hst => (hinc s t hst).trans (heval _).symm, ?_⟩
  intro t l hl
  have hm := DLoc.measurable_eval t
  have hm' : AEStronglyMeasurable (fun x : ℝ => Real.exp (-l * x))
      (μ.toMeasure.map (DLoc.eval t)) := by fun_prop
  rw [← integral_map hm.aemeasurable hm', heval]
  exact marginal_laplace hc t hl

private theorem law_unique {c : ℝ} {μ ν : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) (hν : IsIGLevyLaw c ν) : μ = ν := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply DLoc.measure_ext_of_restrict
  intro n
  let T : ℝ≥0 := n
  change μ.toMeasure.map (DLoc.restrict T) = ν.toMeasure.map (DLoc.restrict T)
  have heq : μ.map (DLoc.restrict T) =
      ν.map (DLoc.restrict T) := by
    apply BGW.Skorokhod.ext_of_finiteDimensional (S := univ) dense_univ T.2 (mem_univ _)
    intro s _
    let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.2⟩
    let r := insert z s
    let k := r.card - 1
    have hr : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
    have hk : r.card = k + 1 := by dsimp only [k]; omega
    let e : Fin (k + 1) ≃o r := r.orderIsoOfFin hk
    let tm (j : Fin (k + 1)) : ℝ≥0 := ⟨(e j).1.1, (e j).1.2.1⟩
    have ht : Monotone tm := e.monotone
    have ht0 : tm 0 = 0 := by
      let iz : r := ⟨z, Finset.mem_insert_self _ _⟩
      have h := ht (Fin.zero_le (e.symm iz))
      have he : tm (e.symm iz) = 0 := by
        apply Subtype.ext
        exact congrArg (fun q : r => q.1.1) (e.apply_symm_apply iz)
      rw [he] at h
      exact le_antisymm h zero_le
    let inc (f : DLoc) (i : Fin k) := DLoc.eval (tm i.succ) f - DLoc.eval (tm i.castSucc) f
    let ev (f : DLoc) (q : s) := DLoc.eval ⟨q.1.1, q.1.2.1⟩ f
    let idx (q : s) := e.symm ⟨q, Finset.mem_insert_of_mem q.2⟩
    let extend (x : Fin k → ℝ) (j : ℕ) := if hj : j < k then x ⟨j, hj⟩ else 0
    let recon (x : Fin k → ℝ) (q : s) :=
      ∑ j ∈ Finset.range (idx q).val, extend x j
    have hi (i : Fin k) : Measurable (fun f => inc f i) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    have hrec : Measurable recon := Measurable.of_eval fun q => by
      apply Finset.measurable_sum
      intro j _
      dsimp only [extend]
      split <;> fun_prop
    have hmap (P : ProbabilityMeasure DLoc) (hP : IsIGLevyLaw c P) :
        P.toMeasure.map ev =
          (Measure.pi fun i : Fin k =>
            (marginal c hP.1 (tm i.succ - tm i.castSucc) : Measure ℝ)).map recon := by
      have hae : ev =ᵐ[P.toMeasure] recon ∘ inc := by
        filter_upwards [ae_start hP.2.1] with f hf
        funext q
        let g (j : ℕ) := DLoc.eval (tm ⟨min j k, by omega⟩) f
        have hg (j : ℕ) (hj : j ≤ k) : g j = DLoc.eval (tm ⟨j, by omega⟩) f := by
          exact congrArg (fun i => DLoc.eval (tm i) f) (Fin.ext (min_eq_left hj))
        have hidx : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
        have hend : tm (idx q) = ⟨q.1.1, q.1.2.1⟩ := by
          apply Subtype.ext
          exact congrArg (fun v : r => v.1.1) (e.apply_symm_apply ⟨q, Finset.mem_insert_of_mem q.2⟩)
        have hsum : recon (inc f) q = ∑ j ∈ Finset.range (idx q).val, (g (j + 1) - g j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [hg (j + 1) (by omega), hg j (by omega)]
          simp only [extend, dite_eq_left (show j < k by omega)]
          rfl
        change ev f q = recon (inc f) q
        rw [hsum, Finset.sum_range_sub, hg _ hidx, hg 0 (Nat.zero_le k), hend]
        change ev f q = ev f q - DLoc.eval (tm 0) f
        rw [ht0, hf, sub_zero]
      rw [Measure.map_congr hae, ← Measure.map_map hrec (Measurable.of_eval hi),
        (hP.2.2.1 k tm ht).map_fun_eq_pi_map (fun i => (hi i).aemeasurable)]
      congr 1
      apply congrArg (fun m : Fin k → Measure ℝ => Measure.pi m)
      funext i
      exact (hP.2.2.2.1 _ _ (ht (Fin.castSucc_le_succ i))).trans (map_eval_eq_marginal hP _)
    have hev : Measurable (fun (f : D (T : ℝ) ℝ) (q : s) => f q.1) :=
      Measurable.of_eval fun q => BGW.Skorokhod.measurable_eval q.1
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.toMeasure.map (DLoc.restrict T)).map (fun f (q : s) => f q.1) =
      (ν.toMeasure.map (DLoc.restrict T)).map (fun f (q : s) => f q.1)
    rw [Measure.map_map hev (DLoc.measurable_restrict T),
      Measure.map_map hev (DLoc.measurable_restrict T)]
    change μ.toMeasure.map ev = ν.toMeasure.map ev
    exact (hmap μ hμ).trans (hmap ν hν).symm
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- The selected inverse-Gaussian Lévy path law. -/
def law (c : ℝ) (hc : 0 < c) : ProbabilityMeasure DLoc := (law_exists hc).choose

/-- The selected path law satisfies the Lévy characterization. -/
theorem isLaw {c : ℝ} (hc : 0 < c) : IsIGLevyLaw c (law c hc) :=
  (law_exists hc).choose_spec

/-- Restriction of the Lévy law to a compact time interval. -/
def restriction (c : ℝ) (hc : 0 < c) (T : ℝ≥0) : ProbabilityMeasure (D (T : ℝ) ℝ) :=
  (law c hc).map (DLoc.restrict T)

end LevyLaw

/-- Existence and uniqueness of the inverse-Gaussian Lévy law of Section 3.1. -/
theorem exists_unique_igLevyLaw (c : ℝ) (hc : 0 < c) :
    ∃! μ : ProbabilityMeasure DLoc, IsIGLevyLaw c μ :=
  ⟨LevyLaw.law c hc, LevyLaw.isLaw hc, fun _ h => LevyLaw.law_unique h (LevyLaw.isLaw hc)⟩

end

end MinimalFactorizationsLongCycle.Proofs
