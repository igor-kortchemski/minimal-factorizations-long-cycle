/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.RegularityAuxMinima
import BGW.Skorokhod.JumpEnumeration
import BGW.Skorokhod.Prefix
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Path regularity before the Vervaat rotation
-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MinimalFactorizationsLongCycle.Proofs.N4

noncomputable section

private def bridgeWeight (c : ℝ) (a : ℝ≥0) (f : DLoc) : ℝ :=
  igDensity c (1 - (a : ℝ)) (-DLoc.eval a f) / igDensity c 1 0

private theorem bridgeWeight_measurable (c : ℝ) (a : ℝ≥0) :
    Measurable (bridgeWeight c a) :=
  ((LevyLaw.measurable_density c (1 - a)).comp (DLoc.measurable_eval a).neg).div_const _

private theorem bridgeWeight_nonneg {c : ℝ} (hc : 0 < c) (a : ℝ≥0) (f : DLoc) :
    0 ≤ bridgeWeight c a f :=
  div_nonneg (LevyLaw.density_nonneg _ _ _) (LevyLaw.density_one_zero_pos hc).le

/-- A bridge prefix is absolutely continuous with respect to the corresponding Lévy prefix. -/
theorem prefix_absolutelyContinuous {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {a : ℝ≥0} (ha : 0 < a) (ha1 : a < 1) :
    ν.toMeasure.map (restrict (show (a : ℝ) ≤ 1 from ha1.le)) ≪
      (LevyLaw.law c hν.1).toMeasure.map (DLoc.restrict a) := by
  let μ := (LevyLaw.law c hν.1).toMeasure
  let w := fun f => ENNReal.ofReal (bridgeWeight c a f)
  let Q := μ.withDensity w
  have hw : Measurable w := (bridgeWeight_measurable c a).ennreal_ofReal
  have hdom (F : D (a : ℝ) ℝ →ᵇ ℝ) :
      ∫ x, F x ∂Q.map (DLoc.restrict a) =
        ∫ f, F (DLoc.restrict a f) * bridgeWeight c a f ∂μ := by
    rw [integral_map (DLoc.measurable_restrict a).aemeasurable
      F.continuous.measurable.aestronglyMeasurable]
    change ∫ f, F (DLoc.restrict a f) ∂μ.withDensity w = _
    rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [w, ENNReal.toReal_ofReal (bridgeWeight_nonneg hν.1 a _), smul_eq_mul, mul_comm]
  have haEq : (⟨(a : ℝ), ha.le⟩ : ℝ≥0) = a := Subtype.ext rfl
  have hprob : IsProbabilityMeasure Q := by
    constructor
    have h := hν.2.2 (LevyLaw.law c hν.1) (LevyLaw.isLaw hν.1) a ha ha1
      (fun _ => 1) continuous_const ⟨1, fun _ => by norm_num⟩
    have hval : ∫ f, bridgeWeight c a f ∂μ = 1 := by
      simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, μ, bridgeWeight, haEq]
        using h.symm
    rw [show Q = μ.withDensity w from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall
        (bridgeWeight_nonneg hν.1 a)), hval, ENNReal.ofReal_one]
    obtain ⟨C, hC, hbound⟩ := LevyLaw.exists_uniform_density_bound (b := 1 - (a : ℝ))
      hν.1 (sub_pos.mpr ha1)
    refine (integrable_const (C / igDensity c 1 0)).mono'
      (bridgeWeight_measurable c a).aestronglyMeasurable ?_
    exact Eventually.of_forall fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bridgeWeight_nonneg hν.1 a f), bridgeWeight]
      exact div_le_div_of_nonneg_right (hbound _ ⟨le_rfl, le_rfl⟩ _)
        (LevyLaw.density_one_zero_pos hν.1).le
  have heq : ν.toMeasure.map (restrict (show (a : ℝ) ≤ 1 from ha1.le)) =
      Q.map (DLoc.restrict a) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map (BGW.Skorokhod.measurable_restrict _).aemeasurable
      F.continuous.measurable.aestronglyMeasurable, hdom F]
    have hF : ∃ C : ℝ, ∀ g, |F g| ≤ C :=
      ⟨‖F‖, fun g => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm g⟩
    have h := hν.2.2 (LevyLaw.law c hν.1) (LevyLaw.isLaw hν.1) a ha ha1 F F.continuous hF
    simp only [bridgeWeight, mul_div_assoc, μ, haEq] at h ⊢
    exact h
  rw [heq]
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  have hm := DLoc.measurable_restrict a
  rw [Measure.map_apply hm hS] at hz ⊢
  exact (withDensity_absolutelyContinuous μ w) hz

private def shiftedIncrement (c : ℝ) (a b : ℝ≥0) (f : DLoc) : ℝ :=
  pathIncrement a b f + c * (b - a : ℝ≥0)

private theorem measurable_shiftedIncrement (c : ℝ) (a b : ℝ≥0) :
    Measurable (shiftedIncrement c a b) :=
  (measurable_pathIncrement a b).add_const _

private theorem ae_shiftedIncrement_pos {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ f ∂μ.toMeasure, 0 < shiftedIncrement c a b f := by
  let d := b - a
  have hs : MeasurableSet {x : ℝ | 0 < x + c * (d : ℝ)} :=
    measurableSet_lt measurable_const (measurable_id.add_const _)
  apply (ae_map_iff (measurable_pathIncrement a b).aemeasurable hs).1
  rw [map_increment_density hμ hab, ae_iff]
  change (volume.withDensity (fun x => ENNReal.ofReal (igDensity c d x)))
    {x | 0 < x + c * (d : ℝ)}ᶜ = 0
  rw [withDensity_apply _ hs.compl]
  apply setLIntegral_eq_zero hs.compl
  intro x hx
  have hx' : x + c * (d : ℝ) ≤ 0 := le_of_not_gt hx
  change ENNReal.ofReal (igDensity c d x) = 0
  rw [LevyLaw.density_eq_zero hx', ENNReal.ofReal_zero]

private def incrementTest (c : ℝ) (a b : ℝ≥0) (kappa : ℝ) (f : DLoc) : ℝ :=
  1 - Real.exp (-kappa * shiftedIncrement c a b f)

private theorem measurable_incrementTest (c : ℝ) (a b : ℝ≥0) (kappa : ℝ) :
    Measurable (incrementTest c a b kappa) :=
  measurable_const.sub (((measurable_shiftedIncrement c a b).const_mul _).exp)

private theorem incrementTest_nonneg {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    0 ≤ᵐ[μ.toMeasure] incrementTest c a b kappa := by
  filter_upwards [ae_shiftedIncrement_pos hμ hab] with f hf
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hkappa) hf.le))

private theorem integrable_incrementTest {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    Integrable (incrementTest c a b kappa) μ.toMeasure := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_incrementTest c a b kappa).aestronglyMeasurable
  filter_upwards [incrementTest_nonneg hμ hab hkappa] with f hf
  rw [Real.norm_eq_abs, abs_of_nonneg hf]
  exact sub_le_self _ (Real.exp_pos _).le

private theorem integral_incrementTest_le {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    (∫ f, incrementTest c a b kappa f ∂μ.toMeasure) ≤
      c ^ 2 * (b - a : ℝ≥0) * Real.sqrt (2 * kappa / c) := by
  let d := b - a
  have hex : (∫ f, Real.exp (-kappa * pathIncrement a b f) ∂μ.toMeasure) =
      Real.exp (-(d : ℝ) * igLaplaceExponent c kappa) := by
    have hg : Measurable (fun x : ℝ => Real.exp (-kappa * x)) :=
      (measurable_id.const_mul _).exp
    rw [← integral_map (measurable_pathIncrement a b).aemeasurable hg.aestronglyMeasurable]
    unfold pathIncrement
    rw [hμ.2.2.2.1 a b hab.le, integral_map (DLoc.measurable_eval d).aemeasurable
      hg.aestronglyMeasurable]
    exact hμ.2.2.2.2 d kappa hkappa
  have hex2 : (∫ f, Real.exp (-kappa * shiftedIncrement c a b f) ∂μ.toMeasure) =
      Real.exp (-(c ^ 2 * (d : ℝ) * (Real.sqrt (1 + 2 * kappa / c) - 1))) := by
    have hexp (f : DLoc) :
        Real.exp (-kappa * shiftedIncrement c a b f) =
          Real.exp (-kappa * pathIncrement a b f) * Real.exp (-kappa * (c * (d : ℝ))) := by
      unfold shiftedIncrement
      rw [mul_add, Real.exp_add]
    simp_rw [hexp]
    rw [integral_mul_const, hex, ← Real.exp_add]
    congr 1
    unfold igLaplaceExponent
    ring
  have htest := integrable_incrementTest hμ hab hkappa
  have hExp : Integrable (fun f => Real.exp (-kappa * shiftedIncrement c a b f)) μ.toMeasure := by
    convert (integrable_const (1 : ℝ)).sub htest using 1
    funext f
    simp only [Pi.sub_apply, incrementTest]
    ring
  unfold incrementTest
  rw [integral_sub (integrable_const _) hExp, integral_const, probReal_univ, smul_eq_mul, one_mul, hex2]
  have hx : 0 ≤ 2 * kappa / c := by positivity [hμ.1]
  have hs : Real.sqrt (1 + 2 * kappa / c) ≤ 1 + Real.sqrt (2 * kappa / c) := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg (2 * kappa / c)]
  have hnonneg : 0 ≤ c ^ 2 * (d : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hs) hnonneg
  linarith [Real.add_one_le_exp (-(c ^ 2 * (d : ℝ) * (Real.sqrt (1 + 2 * kappa / c) - 1)))]

private theorem measureReal_nonneg_time_le {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {t : ℝ≥0} (ht : 0 < t) :
    (1 - Real.exp (-c)) * μ.toMeasure.real {f | 0 ≤ DLoc.eval t f} ≤
      c ^ 2 * Real.sqrt (2 / c) * Real.sqrt (t : ℝ) := by
  let kappa : ℝ := 1 / t
  have ht' : 0 < (t : ℝ) := ht
  have hkappa : 0 ≤ kappa := by positivity
  have hk : 0 ≤ 1 - Real.exp (-c) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ.1.le))
  have hsub : {f | 0 ≤ DLoc.eval t f} ∩ {f | DLoc.eval 0 f = 0} ⊆
      {f | 1 - Real.exp (-c) ≤ incrementTest c 0 t kappa f} := by
    intro f hf
    change 1 - Real.exp (-c) ≤ 1 - Real.exp (-kappa * shiftedIncrement c 0 t f)
    have h₀ : DLoc.eval 0 f = 0 := hf.2
    have ht₀ : 0 ≤ DLoc.eval t f := hf.1
    simp only [shiftedIncrement, pathIncrement, h₀, sub_zero, tsub_zero]
    have hmul : kappa * (c * (t : ℝ)) = c := by dsimp [kappa]; field_simp
    apply sub_le_sub_left (Real.exp_le_exp.mpr _) _
    nlinarith [mul_nonneg hkappa ht₀]
  have heq : μ.toMeasure.real ({f | 0 ≤ DLoc.eval t f} ∩ {f | DLoc.eval 0 f = 0}) =
      μ.toMeasure.real {f | 0 ≤ DLoc.eval t f} := by
    apply measureReal_congr
    filter_upwards [ae_levy_start hμ] with f hf
    simp [hf]
  calc
    _ ≤ (1 - Real.exp (-c)) * μ.toMeasure.real {f | 1 - Real.exp (-c) ≤ incrementTest c 0 t kappa f} :=
      mul_le_mul_of_nonneg_left (heq ▸ measureReal_mono hsub) hk
    _ ≤ ∫ f, incrementTest c 0 t kappa f ∂μ.toMeasure :=
      mul_meas_ge_le_integral_of_nonneg (incrementTest_nonneg hμ ht hkappa)
        (integrable_incrementTest hμ ht hkappa) _
    _ ≤ c ^ 2 * (t : ℝ) * Real.sqrt (2 * kappa / c) := by
      simpa only [tsub_zero] using integral_incrementTest_le hμ ht hkappa
    _ = _ := by
      have hh : 2 * kappa / c = (2 / c) / (t : ℝ) := by dsimp [kappa]; ring
      rw [hh, Real.sqrt_div (by positivity [hμ.1])]
      have hsq := Real.sq_sqrt ht'.le
      have hs := Real.sqrt_pos.2 ht'
      field_simp
      rw [hsq]
      ring

private theorem ae_bridge_negative_before {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {T : ℝ≥0} (hT : 0 < T) (hT1 : T < 1) :
    ∀ᵐ f ∂ν.toMeasure, ∃ t : unitInterval, 0 < t ∧ (t : ℝ) ≤ T ∧ f t < 0 := by
  let t (n : ℕ) : ℝ≥0 := ⟨(T : ℝ) * (1 / (n + 1 : ℝ)), by positivity⟩
  have ht (n : ℕ) : 0 < t n := show 0 < ((T : ℝ) * (1 / (n + 1 : ℝ))) by positivity
  have htT (n : ℕ) : (t n : ℝ) ≤ (T : ℝ) := by
    change (T : ℝ) * (1 / (n + 1 : ℝ)) ≤ T
    have h : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (mul_le_mul_of_nonneg_left h T.2).trans_eq (mul_one _)
  let q (n : ℕ) : Icc (0 : ℝ) (T : ℝ) := ⟨t n, (t n).2, htT n⟩
  let P (f : D (T : ℝ) ℝ) : Prop := ∃ n, f (q n) < 0
  have hs : MeasurableSet {f | P f} := by
    simp only [P, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt (measurable_eval _) measurable_const
  let μ := (LevyLaw.law c hν.1).toMeasure
  have hL : ∀ᵐ f ∂μ, P (DLoc.restrict T f) := by
    rw [ae_iff]
    let S : Set DLoc := {f | ¬ P (DLoc.restrict T f)}
    change μ S = 0
    rw [← measureReal_eq_zero_iff]
    have htlim : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => (T : ℝ) * (1 / (n + 1 : ℝ))) atTop (𝓝 0)
      simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
    have hlim : Tendsto (fun n => c ^ 2 * Real.sqrt (2 / c) * Real.sqrt (t n : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using (htlim.sqrt.const_mul (c ^ 2 * Real.sqrt (2 / c)))
    have hbound (n : ℕ) : (1 - Real.exp (-c)) * μ.real S ≤
        c ^ 2 * Real.sqrt (2 / c) * Real.sqrt (t n : ℝ) := by
      have hincl : S ⊆ {f | 0 ≤ DLoc.eval (t n) f} := by
        intro f hf
        exact le_of_not_gt (fun hn => hf ⟨n, hn⟩)
      have hk : 0 ≤ 1 - Real.exp (-c) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hν.1.le))
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hincl) hk).trans
        (measureReal_nonneg_time_le (LevyLaw.isLaw hν.1) (ht n))
    have hb := ge_of_tendsto' hlim hbound
    have hk : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hν.1))
    exact le_antisymm (nonpos_of_mul_nonpos_right hb hk) measureReal_nonneg
  have hP := (ae_map_iff (DLoc.measurable_restrict T).aemeasurable hs).2 hL
  have hQ := (prefix_absolutelyContinuous hν hT hT1).ae_le hP
  filter_upwards [(ae_map_iff (BGW.Skorokhod.measurable_restrict hT1.le).aemeasurable hs).1 hQ]
    with f hf
  obtain ⟨n, hn⟩ := hf
  exact ⟨⟨t n, (t n).2, (htT n).trans hT1.le⟩, ht n, htT n, hn⟩



/-- The inverse-Gaussian bridge has strictly negative values arbitrarily close to zero. -/
theorem ae_bridge_negative_near_zero {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ f ∂ν.toMeasure, ∀ ε : ℝ, 0 < ε →
      ∃ t : unitInterval, 0 < t ∧ (t : ℝ) < ε ∧ f t < 0 := by
  let A := {q : ℚ // 0 < q ∧ q < 1}
  have hh (q : A) := ae_bridge_negative_before hν
    (T := ⟨q.1, by exact_mod_cast q.2.1.le⟩)
    (show (0 : ℝ) < q.1 by exact_mod_cast q.2.1)
    (show (q.1 : ℝ) < 1 by exact_mod_cast q.2.2)
  filter_upwards [ae_all_iff.mpr hh] with f hf ε hε
  obtain ⟨q, hq₀, hq⟩ := exists_rat_btwn (lt_min hε (by norm_num : (0 : ℝ) < 1))
  let q' : A := ⟨q, by exact_mod_cast hq₀, by exact_mod_cast hq.trans_le (min_le_right ε 1)⟩
  obtain ⟨t, ht, htq, htn⟩ := hf q'
  exact ⟨t, ht, htq.trans_lt (hq.trans_le (min_le_left ε 1)), htn⟩

/-- The inverse-Gaussian bridge has a strictly negative infimum. -/
theorem ae_bridge_inf_neg {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ f ∂ν.toMeasure, (⨅ t, f t) < 0 := by
  filter_upwards [ae_bridge_negative_near_zero hν] with f hf
  obtain ⟨t, _, _, ht⟩ := hf 1 zero_lt_one
  exact (ciInf_le (isBounded_range f).bddBelow t).trans_lt ht

private theorem ae_bridge_shifted_eval_lt {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) (s t : unitInterval) (hst : s < t) (ht : t < 1) :
    ∀ᵐ f ∂ν.toMeasure, f s + c * (s : ℝ) < f t + c * (t : ℝ) := by
  let T : ℝ≥0 := ⟨t, t.2.1⟩
  let S : ℝ≥0 := ⟨s, s.2.1⟩
  let s' : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.2.1, hst.le⟩
  let t' : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.2.1, le_rfl⟩
  have hm : MeasurableSet {f : D (T : ℝ) ℝ | f s' + c * (s : ℝ) < f t' + c * (t : ℝ)} :=
    measurableSet_lt ((measurable_eval s').add_const _) ((measurable_eval t').add_const _)
  have hL : ∀ᵐ f ∂(LevyLaw.law c hν.1).toMeasure,
      DLoc.restrict T f s' + c * (s : ℝ) < DLoc.restrict T f t' + c * (t : ℝ) := by
    filter_upwards [ae_shiftedIncrement_pos (LevyLaw.isLaw hν.1) (show S < T from hst)] with f hf
    change DLoc.eval S f + c * (s : ℝ) < DLoc.eval T f + c * (t : ℝ)
    rw [shiftedIncrement, pathIncrement, NNReal.coe_sub (show S ≤ T from hst.le)] at hf
    change 0 < DLoc.eval T f - DLoc.eval S f + c * ((t : ℝ) - (s : ℝ)) at hf
    linarith
  have hP := (ae_map_iff (DLoc.measurable_restrict T).aemeasurable hm).2 hL
  have hT : 0 < T := s.2.1.trans_lt hst
  have hQ := (prefix_absolutelyContinuous hν hT ht).ae_le hP
  exact (ae_map_iff (BGW.Skorokhod.measurable_restrict (show (T : ℝ) ≤ 1 from ht.le)).aemeasurable hm).1 hQ

/-- The inverse-Gaussian bridge has no negative jumps. -/
theorem ae_bridge_no_negativeJump {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ f : D 1 ℝ ∂ν.toMeasure, ∀ t : unitInterval, Function.leftLim f t ≤ f t := by
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let : Countable A := hAc
  have hae (x y : A) : ∀ᵐ f ∂ν.toMeasure,
      ∀ (hx : (x : ℝ) ∈ Icc 0 1) (hy : (y : ℝ) ∈ Icc 0 1),
        (x : ℝ) ≤ y → (y : ℝ) < 1 →
          f ⟨x, hx⟩ + c * (x : ℝ) ≤ f ⟨y, hy⟩ + c * (y : ℝ) := by
    by_cases h : (x : ℝ) ∈ Icc 0 1 ∧ (y : ℝ) ∈ Icc 0 1 ∧ (x : ℝ) ≤ y ∧ (y : ℝ) < 1
    · rcases h.2.2.1.eq_or_lt with he | hlt
      · exact Eventually.of_forall fun f hx hy _ _ => by
          have he' : (⟨x, hx⟩ : unitInterval) = ⟨y, hy⟩ := Subtype.ext he
          rw [he', he]
      · exact (ae_bridge_shifted_eval_lt hν ⟨x, h.1⟩ ⟨y, h.2.1⟩ hlt h.2.2.2).mono
          fun _ hf _ _ _ _ => hf.le
    · exact Eventually.of_forall fun _ hx hy hxy hy1 => (h ⟨hx, hy, hxy, hy1⟩).elim
  have hAll := ae_all_iff.mpr fun x => ae_all_iff.mpr (hae x)
  filter_upwards [hAll, hν.2.1] with f hf hend
  have hfmono (u v : unitInterval) (huv : u < v) (hv : v < 1) :
      f u + c * (u : ℝ) ≤ f v + c * (v : ℝ) := by
    obtain ⟨x, _, hx, hxl⟩ := hAd.exists_seq_strictAnti_tendsto_of_lt (show (u : ℝ) < v from huv)
    obtain ⟨y, _, hy, hyl⟩ := hAd.exists_seq_strictAnti_tendsto_of_lt (show (v : ℝ) < 1 from hv)
    let u' (n : ℕ) : unitInterval := ⟨x n, u.2.1.trans (hx n).1.1.le, (hx n).1.2.le.trans v.2.2⟩
    let v' (n : ℕ) : unitInterval := ⟨y n, v.2.1.trans (hy n).1.1.le, (hy n).1.2.le⟩
    have hu' : Tendsto u' atTop (𝓝[>] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr hxl,
        Eventually.of_forall fun n => (hx n).1.1⟩
    have hv' : Tendsto v' atTop (𝓝[>] v) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr hyl,
        Eventually.of_forall fun n => (hy n).1.1⟩
    have hlim (w : unitInterval) :
        Tendsto (fun z : unitInterval => f z + c * (z : ℝ)) (𝓝[>] w) (𝓝 (f w + c * (w : ℝ))) :=
      ((isCadlag f).isRightContinuous w).add (continuous_subtype_val.continuousAt.tendsto.const_mul c
        |>.mono_left nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto ((hlim u).comp hu') ((hlim v).comp hv')
    exact Eventually.of_forall fun n => hf ⟨x n, (hx n).2⟩ ⟨y n, (hy n).2⟩
      (u' n).2 (v' n).2 ((hx n).1.2.le.trans (hy n).1.1.le) (hy n).1.2
  intro t
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [leftLim_eq_of_isBot (fun u : unitInterval => u.2.1)]
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [hend.2.1, hend.2.2]
  have htpos : 0 < t := lt_of_le_of_ne t.2.1 ht0.symm
  have htlt : t < 1 := lt_of_le_of_ne t.2.2 ht1
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  have hlim : Tendsto (fun z : unitInterval => f z + c * (z : ℝ)) (𝓝[<] t)
      (𝓝 (Function.leftLim f t + c * (t : ℝ))) :=
    ((isCadlag f).tendsto_nhdsLT_leftLim t).add
      ((continuous_subtype_val.continuousAt.tendsto.const_mul c).mono_left nhdsWithin_le_nhds)
  have hnear : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  have hle := le_of_tendsto hlim (hnear.mono fun u hu => hfmono u t hu htlt)
  exact le_of_add_le_add_right hle


private def gridTime (a b : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  a + (b - a) * (j / (n + 1 : ℝ≥0))

private theorem gridTime_lt {a b : ℝ≥0} (hab : a < b) (n j : ℕ) :
    gridTime a b n j < gridTime a b n (j + 1) := by
  unfold gridTime
  gcongr
  · exact tsub_pos_of_lt hab
  · exact_mod_cast Nat.lt_succ_self j

private theorem gridTime_endpoints {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    gridTime a b n 0 = a ∧ gridTime a b n (n + 1) = b := by
  constructor
  · simp [gridTime]
  · have hn : (n : ℝ≥0) + 1 ≠ 0 := by positivity
    simp [gridTime, hn, add_comm a, tsub_add_cancel_of_le hab]

private theorem gridTime_mem {a b : ℝ≥0} (hab : a < b) (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    gridTime a b n j ∈ Icc a b := by
  have hm : Monotone (gridTime a b n) := (strictMono_nat_of_lt_succ (gridTime_lt hab n)).monotone
  obtain ⟨hl, hr⟩ := gridTime_endpoints hab.le n
  exact ⟨hl.symm.le.trans (hm (Nat.zero_le j)), (hm hj).trans hr.le⟩

private theorem gridTime_diff {a b : ℝ≥0} (hab : a ≤ b) (n j : ℕ) :
    (gridTime a b n (j + 1) : ℝ) - (gridTime a b n j : ℝ) = ((b : ℝ) - a) / (n + 1 : ℝ) := by
  simp only [gridTime, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hab,
    NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
  ring

private def gridTest (c : ℝ) (a b : ℝ≥0) (kappa : ℝ) (n : ℕ) (f : DLoc) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), incrementTest c (gridTime a b n j) (gridTime a b n (j + 1)) kappa f

private theorem gridTest_integrable {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {kappa : ℝ} (hk : 0 ≤ kappa) (n : ℕ) :
    Integrable (gridTest c a b kappa n) μ.toMeasure :=
  integrable_finsetSum _ (fun j _ => integrable_incrementTest hμ (gridTime_lt hab n j) hk)

private theorem gridTest_nonneg {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {kappa : ℝ} (hk : 0 ≤ kappa) (n : ℕ) :
    0 ≤ᵐ[μ.toMeasure] gridTest c a b kappa n := by
  have h := ae_all_iff.mpr (fun j : ℕ => incrementTest_nonneg hμ (gridTime_lt hab n j) hk)
  exact h.mono fun f hf => Finset.sum_nonneg fun j _ => hf j

private theorem integral_gridTest_le {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {kappa : ℝ} (hk : 0 ≤ kappa) (n : ℕ) :
    (∫ f, gridTest c a b kappa n f ∂μ.toMeasure) ≤
      c ^ 2 * ((b : ℝ) - a) * Real.sqrt (2 * kappa / c) := by
  unfold gridTest
  rw [integral_finsetSum _ (fun j _ => integrable_incrementTest hμ (gridTime_lt hab n j) hk)]
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          c ^ 2 * (((b : ℝ) - a) / (n + 1 : ℝ)) * Real.sqrt (2 * kappa / c) := by
      apply Finset.sum_le_sum
      intro j _
      have h := integral_incrementTest_le hμ (gridTime_lt hab n j) hk
      rwa [NNReal.coe_sub (gridTime_lt hab n j).le, gridTime_diff hab.le] at h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have h : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp

private theorem gridTest_eventually_ge {c : ℝ} {a b : ℝ≥0} (hab : a < b)
    {kappa : ℝ} (hk : 0 < kappa) (f : DLoc)
    (hc : ContinuousOn (fun s : ℝ≥0 => DLoc.eval s f) (Icc a b))
    (hf : ∀ n j : ℕ, j < n + 1 → 0 ≤ shiftedIncrement c (gridTime a b n j) (gridTime a b n (j + 1)) f) :
    ∀ᶠ n in atTop, kappa * shiftedIncrement c a b f / 2 ≤ gridTest c a b kappa n f := by
  let Y (x : ℝ≥0) := DLoc.eval x f + c * (x : ℝ)
  have hc' : ContinuousOn Y (Icc a b) :=
    hc.add (continuous_const.mul NNReal.continuous_coe).continuousOn
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc')
  obtain ⟨δ, hδ, hclose⟩ := huc (1 / kappa) (by positivity)
  have hlim : Tendsto (fun n : ℕ => ((b : ℝ) - a) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((b : ℝ) - a)
  have hnear := hlim.eventually (eventually_lt_nhds hδ)
  filter_upwards [hnear] with n hn
  have htel (j : ℕ) : shiftedIncrement c (gridTime a b n j) (gridTime a b n (j + 1)) f =
      Y (gridTime a b n (j + 1)) - Y (gridTime a b n j) := by
    rw [shiftedIncrement, NNReal.coe_sub (gridTime_lt hab n j).le, pathIncrement]
    unfold Y
    ring
  have hsum : (∑ j ∈ Finset.range (n + 1),
      shiftedIncrement c (gridTime a b n j) (gridTime a b n (j + 1)) f) =
      shiftedIncrement c a b f := by
    simp_rw [htel]
    rw [Finset.sum_range_sub (fun j => Y (gridTime a b n j)),
      (gridTime_endpoints hab.le n).1, (gridTime_endpoints hab.le n).2,
      shiftedIncrement, NNReal.coe_sub hab.le, pathIncrement]
    unfold Y
    ring
  rw [← hsum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  let x := gridTime a b n j
  let y := gridTime a b n (j + 1)
  have hxy : dist y x < δ := by
    change dist (y : ℝ) (x : ℝ) < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ y from
      (gridTime_lt hab n j).le)), gridTime_diff hab.le]
    exact hn
  have hj' := Finset.mem_range.mp hj
  have hY := hclose y (gridTime_mem hab n (by omega)) x (gridTime_mem hab n hj'.le) hxy
  rw [Real.dist_eq, abs_of_nonneg ((htel j) ▸ hf n j hj')] at hY
  let z := kappa * shiftedIncrement c x y f
  have hz0 : 0 ≤ z := mul_nonneg hk.le (hf n j hj')
  have hz1 : z ≤ 1 := by
    apply le_of_lt
    rw [← htel j] at hY
    have hh := mul_lt_mul_of_pos_left hY hk
    rwa [mul_one_div_cancel hk.ne'] at hh
  have h1 : Real.exp (-z) ≤ 1 / (1 + z) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])
  have h2 : z / 2 ≤ 1 - 1 / (1 + z) := by
    have hp : 0 < 1 + z := by linarith
    rw [show 1 - 1 / (1 + z) = z / (1 + z) by field_simp; ring]
    exact div_le_div_of_nonneg_left hz0 hp (by linarith)
  change z / 2 ≤ 1 - Real.exp (-kappa * shiftedIncrement c x y f)
  rw [neg_mul]
  exact h2.trans (sub_le_sub_left h1 _)

private theorem measureReal_gridTest_bound {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {ε kappa : ℝ}
    (hε : 0 < ε) (hk : 0 < kappa) :
    μ.toMeasure.real {f | ∀ᶠ n in atTop, kappa * ε / 2 ≤ gridTest c a b kappa n f} ≤
      (c ^ 2 * ((b : ℝ) - a) * Real.sqrt (2 * kappa / c)) / (kappa * ε / 2) := by
  let K := kappa * ε / 2
  let C := c ^ 2 * ((b : ℝ) - a) * Real.sqrt (2 * kappa / c)
  let S : Set DLoc := {f | ∀ᶠ n in atTop, K ≤ gridTest c a b kappa n f}
  let E (n : ℕ) : Set DLoc := {f | K ≤ gridTest c a b kappa n f}
  let U (N : ℕ) : Set DLoc := ⋂ n ≥ N, E n
  have hUm : Monotone U := fun _ _ h _ hx => mem_iInter₂.mpr fun _ hn =>
    mem_iInter₂.mp hx _ (h.trans hn)
  have hK : 0 < K := by dsimp [K]; positivity
  have hcontain : S ⊆ ⋃ n, U n := by
    intro f hf
    obtain ⟨N, hN⟩ := eventually_atTop.mp hf
    exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
  have hme (n : ℕ) : μ.toMeasure.real (E n) ≤ C / K := by
    apply (le_div_iff₀ hK).2
    rw [mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (gridTest_nonneg hμ hab hk.le n)
      (gridTest_integrable hμ hab hk.le n) K).trans (integral_gridTest_le hμ hab hk.le n)
  have hC : 0 ≤ C / K := div_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hab.le)) (Real.sqrt_nonneg _)) hK.le
  have hUnion : μ.toMeasure (⋃ n, U n) ≤ ENNReal.ofReal (C / K) := by
    rw [hUm.measure_iUnion]
    apply iSup_le
    intro n
    exact (measure_mono (fun _ hx => mem_iInter₂.mp hx n le_rfl)).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ.toMeasure _) hC).2 (hme n))
  have hle : μ.toMeasure S ≤ ENNReal.ofReal (C / K) :=
    (measure_mono hcontain).trans hUnion
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ.toMeasure _) hC).1 hle


private def gridTestCertificate (c : ℝ) (a b : ℝ≥0) (f : DLoc) : Prop :=
  ∃ e : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
    ((k + 1 : ℝ) ^ 2 * (1 / (e + 1 : ℝ))) / 2 ≤ gridTest c a b ((k + 1 : ℝ) ^ 2) n f

private theorem measurableSet_gridTestCertificate (c : ℝ) (a b : ℝ≥0) :
    MeasurableSet {f | gridTestCertificate c a b f} := by
  simp only [gridTestCertificate, eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (Finset.measurable_sum _ fun _ _ =>
    measurable_incrementTest c _ _ _)

private theorem ae_not_gridTestCertificate {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ f ∂μ.toMeasure, ¬ gridTestCertificate c a b f := by
  simp only [gridTestCertificate, not_exists, ae_all_iff]
  intro e
  rw [ae_iff]
  simp only [not_not]
  let ε : ℝ := 1 / (e + 1 : ℝ)
  let S : Set DLoc := {f | ∀ k : ℕ, ∀ᶠ n in atTop,
    (k + 1 : ℝ) ^ 2 * ε / 2 ≤ gridTest c a b ((k + 1 : ℝ) ^ 2) n f}
  change μ.toMeasure S = 0
  rw [← measureReal_eq_zero_iff]
  let C := 2 * (c ^ 2 * ((b : ℝ) - a) * Real.sqrt (2 / c)) / ε
  have hb (k : ℕ) : μ.toMeasure.real S ≤ C * (1 / (k + 1 : ℝ)) := by
    have hk : 0 < (k + 1 : ℝ) := by positivity
    have hε : 0 < ε := by dsimp [ε]; positivity
    have h := (measureReal_mono (show S ⊆ {f | ∀ᶠ n in atTop,
        (k + 1 : ℝ) ^ 2 * ε / 2 ≤ gridTest c a b ((k + 1 : ℝ) ^ 2) n f}
      from fun f hf => hf k)).trans (measureReal_gridTest_bound hμ hab hε (sq_pos_of_pos hk))
    refine h.trans_eq ?_
    have he : 2 * (k + 1 : ℝ) ^ 2 / c = (2 / c) * (k + 1 : ℝ) ^ 2 := by ring
    rw [he, Real.sqrt_mul (by positivity [hμ.1]), Real.sqrt_sq hk.le]
    dsimp [C]
    field_simp
  have hlim : Tendsto (fun k : ℕ => C * (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  exact le_antisymm (ge_of_tendsto' hlim hb) measureReal_nonneg

private theorem shiftedIncrement_congr {f g : DLoc} {T a b : ℝ≥0} {c : ℝ}
    (h : ∀ t ≤ T, DLoc.eval t f = DLoc.eval t g) (ha : a ≤ T) (hb : b ≤ T) :
    shiftedIncrement c a b f = shiftedIncrement c a b g := by
  rw [shiftedIncrement, shiftedIncrement, pathIncrement, pathIncrement, h a ha, h b hb]

private theorem gridTestCertificate_congr {f g : DLoc} {T a b : ℝ≥0} {c : ℝ} (hab : a < b)
    (h : ∀ t ≤ T, DLoc.eval t f = DLoc.eval t g) (hb : b ≤ T) :
    gridTestCertificate c a b f ↔ gridTestCertificate c a b g := by
  have he (kappa : ℝ) (n : ℕ) : gridTest c a b kappa n f = gridTest c a b kappa n g := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    unfold incrementTest
    rw [shiftedIncrement_congr h ((gridTime_mem hab n hj'.le).2.trans hb)
      ((gridTime_mem hab n (by omega)).2.trans hb)]
  simp only [gridTestCertificate, he]

private theorem extend_eval {T : ℝ≥0} (f : D (T : ℝ) ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    DLoc.eval t (extendToDLoc T f) = f ⟨t, t.2, ht⟩ := by
  change DLoc.restrict T (extendToDLoc T f) ⟨t, t.2, ht⟩ = _
  rw [restrict_extendToDLoc]

private theorem ae_no_bridge_gridTestCertificate {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {a b : ℝ≥0} (hab : a < b) (hb : b < 1) :
    ∀ᵐ f ∂ν.toMeasure, ¬ gridTestCertificate c a b (extendToDLoc 1 f) := by
  let P (f : D (b : ℝ) ℝ) : Prop := ¬ gridTestCertificate c a b (extendToDLoc b f)
  have hs : MeasurableSet {f | P f} :=
    (measurableSet_gridTestCertificate c a b).compl.preimage (measurable_extendToDLoc b)
  have hP : ∀ᵐ f ∂(LevyLaw.law c hν.1).toMeasure, P (DLoc.restrict b f) := by
    filter_upwards [ae_not_gridTestCertificate (LevyLaw.isLaw hν.1) hab] with f hf
    exact fun h => hf ((gridTestCertificate_congr hab (fun t ht => extend_eval _ ht) le_rfl).mp h)
  have hpre := (ae_map_iff (DLoc.measurable_restrict b).aemeasurable hs).2 hP
  have hQ := (prefix_absolutelyContinuous hν (zero_le.trans_lt hab) hb).ae_le hpre
  filter_upwards [(ae_map_iff (BGW.Skorokhod.measurable_restrict
    (show (b : ℝ) ≤ 1 from hb.le)).aemeasurable hs).1 hQ] with f hf
  exact fun h => hf ((gridTestCertificate_congr hab (fun t ht => by
    rw [extend_eval _ ht, extend_eval _ (ht.trans hb.le)]
    rfl) le_rfl).mpr h)

private theorem continuousOn_if_noJump {f : DLoc} {a b : ℝ≥0}
    (h : ∀ t ∈ Ioc a b, Function.leftLim f.1 t = f.1 t) :
    ContinuousOn (fun t => DLoc.eval t f) (Icc a b) := by
  intro t ht
  apply continuousWithinAt_iff_continuous_left'_right'.mpr
  refine ⟨?_, (f.2.isRightContinuous t).mono inter_subset_right⟩
  rcases ht.1.eq_or_lt with he | hlt
  · subst t
    have hempty : Icc a b ∩ Iio a = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ ht => (not_lt_of_ge ht.1.1) ht.2
    simp [hempty, ContinuousWithinAt]
  · exact ((h t ⟨hlt, ht.2⟩) ▸ f.2.tendsto_nhdsLT_leftLim t).mono_left
      (nhdsWithin_mono _ inter_subset_right)

private theorem leftLim_extend_at {T t : ℝ≥0} (f : D (T : ℝ) ℝ) (ht : t ≤ T) (ht0 : 0 < t) :
    Function.leftLim (extendToDLoc T f).1 t =
      Function.leftLim f (⟨t, t.2, ht⟩ : Icc (0 : ℝ) (T : ℝ)) := by
  let p (u : ℝ≥0) := projIcc 0 (T : ℝ) T.2 (u : ℝ)
  have hp : p t = ⟨t, t.2, ht⟩ := projIcc_of_mem _ ⟨t.2, ht⟩
  have hc : Continuous p := continuous_projIcc.comp NNReal.continuous_coe
  have hpt : Tendsto p (𝓝[<] t) (𝓝[<] p t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u < t := hu
    rw [hp, show p u = ⟨u, u.2, hu'.le.trans ht⟩ from projIcc_of_mem _ ⟨u.2, hu'.le.trans ht⟩]
    exact hu'
  have he : (extendToDLoc T f).1 =ᶠ[𝓝[<] t] f ∘ p := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≤ T := (show u < t from hu).le.trans ht
    rw [Function.comp_apply, show p u = ⟨u, u.2, hu'⟩ from projIcc_of_mem _ ⟨u.2, hu'⟩]
    exact extend_eval f hu'
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  apply leftLim_eq_of_tendsto
  rw [tendsto_congr' he, ← hp]
  exact ((isCadlag f).tendsto_nhdsLT_leftLim (p t)).comp hpt

private theorem ae_bridge_jumps_in_window {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {a b : ℝ≥0} (hab : a < b) (hb : b < 1) :
    ∀ᵐ f : D 1 ℝ ∂ν.toMeasure, ∃ t : unitInterval, (a : ℝ) < t ∧ (t : ℝ) ≤ b ∧
      Function.leftLim f t < f t := by
  have signed (s t : ℝ≥0) (hst : s < t) (ht : t ≤ b) :
      ∀ᵐ f ∂ν.toMeasure, 0 < shiftedIncrement c s t (extendToDLoc 1 f) := by
    let s' : unitInterval := ⟨s, s.2, (hst.le.trans ht).trans hb.le⟩
    let t' : unitInterval := ⟨t, t.2, ht.trans hb.le⟩
    filter_upwards [ae_bridge_shifted_eval_lt hν s' t' hst (ht.trans_lt hb)] with f hf
    rw [shiftedIncrement, pathIncrement, extend_eval _ (ht.trans hb.le),
      extend_eval _ ((hst.le.trans ht).trans hb.le), NNReal.coe_sub hst.le]
    change f s' + c * (s : ℝ) < f t' + c * (t : ℝ) at hf
    change 0 < f t' - f s' + c * ((t : ℝ) - s)
    linarith
  have hgrid : ∀ᵐ f ∂ν.toMeasure, ∀ n j : ℕ, j < n + 1 →
      0 ≤ shiftedIncrement c (gridTime a b n j) (gridTime a b n (j + 1)) (extendToDLoc 1 f) := by
    have hg (n j : ℕ) : ∀ᵐ f ∂ν.toMeasure, j < n + 1 →
        0 ≤ shiftedIncrement c (gridTime a b n j) (gridTime a b n (j + 1)) (extendToDLoc 1 f) := by
      by_cases hj : j < n + 1
      · exact (signed _ _ (gridTime_lt hab n j) (gridTime_mem hab n (by omega)).2).mono
          fun _ h _ => h.le
      · exact Eventually.of_forall fun _ h => (hj h).elim
    exact ae_all_iff.mpr fun n => ae_all_iff.mpr (hg n)
  filter_upwards [ae_no_bridge_gridTestCertificate hν hab hb, ae_bridge_no_negativeJump hν,
    signed a b hab le_rfl, hgrid] with f hf hnoj hpos hgrid'
  by_contra! hno
  have hc : ContinuousOn (fun t => DLoc.eval t (extendToDLoc 1 f)) (Icc a b) := by
    apply continuousOn_if_noJump
    intro t ht
    have ht1 : t ≤ 1 := ht.2.trans hb.le
    have ht0 : 0 < t := zero_le.trans_lt ht.1
    rw [leftLim_extend_at (T := 1) f ht1 ht0]
    change Function.leftLim f (⟨t, t.2, ht1⟩ : unitInterval) = _
    rw [show (extendToDLoc 1 f).1 t = f ⟨t, t.2, ht1⟩ from extend_eval (T := 1) f ht1]
    exact le_antisymm (hnoj _) (hno _ ht.1 ht.2)
  obtain ⟨e, he⟩ := exists_nat_one_div_lt
    (show 0 < shiftedIncrement c a b (extendToDLoc 1 f) from hpos)
  apply hf
  refine ⟨e, fun k => ?_⟩
  have hk : 0 < (k + 1 : ℝ) ^ 2 := by positivity
  filter_upwards [gridTest_eventually_ge hab hk (extendToDLoc 1 f) hc hgrid'] with n hn
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he.le hk.le) (by norm_num)).trans hn


/-- A positive jump occurs in every rational time window of the open bridge. -/
@[expose] def rationalBridgeJumps (f : D 1 ℝ) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → b < 1 → ∃ t : unitInterval,
    (a : ℝ) < t ∧ (t : ℝ) ≤ b ∧ Function.leftLim f t < f t

/-- Almost surely the inverse-Gaussian bridge has positive jumps in all rational windows. -/
theorem ae_rationalBridgeJumps {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ f ∂ν.toMeasure, rationalBridgeJumps f := by
  unfold rationalBridgeJumps
  simp only [ae_all_iff]
  intro a b ha hab hb
  let a' : ℝ≥0 := ⟨a, by exact_mod_cast ha⟩
  let b' : ℝ≥0 := ⟨b, by exact_mod_cast ha.trans hab.le⟩
  exact ae_bridge_jumps_in_window hν (a := a') (b := b')
    (show (a : ℝ) < b by exact_mod_cast hab) (show (b : ℝ) < 1 by exact_mod_cast hb)

private theorem measureReal_shiftedIncrement_ge {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) {ε kappa : ℝ}
    (hε : 0 < ε) (hk : 0 < kappa) :
    μ.toMeasure.real {f | ε ≤ shiftedIncrement c a b f} ≤
      c ^ 2 * (b - a : ℝ≥0) * Real.sqrt (2 * kappa / c) / (1 - Real.exp (-kappa * ε)) := by
  let K := 1 - Real.exp (-kappa * ε)
  have hK : 0 < K := sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hε))
  refine (le_div_iff₀ hK).2 ?_
  rw [mul_comm]
  have hsub : {f | ε ≤ shiftedIncrement c a b f} ⊆ {f | K ≤ incrementTest c a b kappa f} := by
    intro f hf
    exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hf (neg_nonpos.mpr hk.le))) _
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hK.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (incrementTest_nonneg hμ hab hk.le)
      (integrable_incrementTest hμ hab hk.le) K).trans (integral_incrementTest_le hμ hab hk.le))

private def jumpMeshEvent (c : ℝ) (T : ℝ≥0) (ε : ℝ) (h : ℝ≥0) (n : ℕ) : Set DLoc :=
  ⋃ j ∈ Finset.range (n + 1),
    {f | ε ≤ shiftedIncrement c (gridTime 0 T n j) (gridTime 0 T n (j + 1)) f} ∩
    {f | c * (h : ℝ) / 2 ≤ shiftedIncrement c (gridTime 0 T n (j + 1))
      (gridTime 0 T n (j + 1) + h) f}

private theorem measurableSet_jumpMeshEvent (c : ℝ) (T : ℝ≥0) (ε : ℝ) (h : ℝ≥0) (n : ℕ) :
    MeasurableSet (jumpMeshEvent c T ε h n) := by
  unfold jumpMeshEvent
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (measurableSet_le measurable_const (measurable_shiftedIncrement _ _ _)).inter
      (measurableSet_le measurable_const (measurable_shiftedIncrement _ _ _))

private def jumpBound (c : ℝ) (T : ℝ≥0) (ε : ℝ) :=
  (c ^ 2 * (T : ℝ) * Real.sqrt (2 / c) / (1 - Real.exp (-ε))) *
  (c ^ 2 * Real.sqrt (2 / c) / (1 - Real.exp (-(c / 2))))

private theorem measureReal_jumpMeshEvent_le {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {T h : ℝ≥0} (hT : 0 < T) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    μ.toMeasure.real (jumpMeshEvent c T ε h n) ≤ jumpBound c T ε * Real.sqrt (h : ℝ) := by
  let A := c ^ 2 * Real.sqrt (2 / c) / (1 - Real.exp (-ε))
  let B := c ^ 2 * Real.sqrt (2 / c) / (1 - Real.exp (-(c / 2)))
  have hA : 0 ≤ A := div_nonneg (by positivity)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε.le)))
  have hB : 0 ≤ B := div_nonneg (by positivity)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hμ.1])))
  have h1 {x y : ℝ≥0} (hxy : x < y) : μ.toMeasure.real {f | ε ≤ shiftedIncrement c x y f} ≤
      A * ((y : ℝ) - x) := by
    refine (measureReal_shiftedIncrement_ge hμ hxy hε (by norm_num : (0 : ℝ) < 1)).trans_eq ?_
    simp only [mul_one, neg_one_mul, NNReal.coe_sub hxy.le]
    dsimp [A]
    ring
  have h2 (y : ℝ≥0) :
      μ.toMeasure.real {f | c * (h : ℝ) / 2 ≤ shiftedIncrement c y (y + h) f} ≤
        B * Real.sqrt (h : ℝ) := by
    have hc := hμ.1
    have hhp : (0 : ℝ) < h := hh
    have hk : (0 : ℝ) < 1 / h := by positivity
    refine (measureReal_shiftedIncrement_ge hμ (lt_add_of_pos_right y hh) (by positivity) hk).trans_eq ?_
    have he : -(1 / (h : ℝ)) * (c * (h : ℝ) / 2) = -(c / 2) := by field_simp
    have he' : (2 * (1 / (h : ℝ)) / c) = (2 / c) / (h : ℝ) := by ring
    rw [add_tsub_cancel_left, he, he', Real.sqrt_div (by positivity)]
    dsimp [B]
    have hs := Real.sq_sqrt hhp.le
    have hp := Real.sqrt_pos.2 hhp
    field_simp
    rw [hs]
  unfold jumpMeshEvent
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), A * ((T : ℝ) / (n + 1 : ℝ)) * (B * Real.sqrt (h : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      let x := gridTime 0 T n j
      let y := gridTime 0 T n (j + 1)
      have hxy : x < y := gridTime_lt hT n j
      have hyh : y < y + h := lt_add_of_pos_right y hh
      have hI : IndepFun (pathIncrement x y) (pathIncrement y (y + h)) μ.toMeasure :=
        hμ.2.2.1.indepFun_sub_sub hxy.le hyh.le
      have hS : IndepFun (shiftedIncrement c x y) (shiftedIncrement c y (y + h)) μ.toMeasure :=
        hI.comp (measurable_id.add_const _) (measurable_id.add_const _)
      have hE := hS.measure_inter_preimage_eq_mul (Ici ε) (Ici (c * (h : ℝ) / 2)) measurableSet_Ici measurableSet_Ici
      change μ.toMeasure ({f | ε ≤ shiftedIncrement c x y f} ∩
          {f | c * (h : ℝ) / 2 ≤ shiftedIncrement c y (y + h) f}) =
        μ.toMeasure {f | ε ≤ shiftedIncrement c x y f} *
          μ.toMeasure {f | c * (h : ℝ) / 2 ≤ shiftedIncrement c y (y + h) f} at hE
      have hEr := congrArg ENNReal.toReal hE
      rw [ENNReal.toReal_mul] at hEr
      change μ.toMeasure.real (_ ∩ _) = μ.toMeasure.real _ * μ.toMeasure.real _ at hEr
      change μ.toMeasure.real ({f | ε ≤ shiftedIncrement c x y f} ∩
        {f | c * (h : ℝ) / 2 ≤ shiftedIncrement c y (y + h) f}) ≤ _
      rw [hEr]
      have hxy' : (y : ℝ) - x = (T : ℝ) / (n + 1 : ℝ) := by
        simpa only [NNReal.coe_zero, sub_zero] using gridTime_diff hT.le n j
      rw [← hxy']
      exact mul_le_mul (h1 hxy) (h2 y) measureReal_nonneg (mul_nonneg hA (sub_nonneg.mpr hxy.le))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [show (n + 1 : ℝ) * (A * ((T : ℝ) / (n + 1 : ℝ)) * (B * Real.sqrt (h : ℝ))) =
          A * (T : ℝ) * (B * Real.sqrt (h : ℝ)) by field_simp]
      unfold A B jumpBound
      ring

private theorem measureReal_eventually_mem_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : ℕ → Set α} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, μ.real (E n) ≤ C) :
    μ.real {x | ∀ᶠ n in atTop, x ∈ E n} ≤ C := by
  let U (N : ℕ) : Set α := ⋂ n ≥ N, E n
  have hUm : Monotone U := fun _ _ hle _ hx => mem_iInter₂.mpr fun _ hn =>
    mem_iInter₂.mp hx _ (hle.trans hn)
  have heq : {x | ∀ᶠ n in atTop, x ∈ E n} = ⋃ n, U n := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, U, mem_iInter₂, eventually_atTop]
  rw [heq, measureReal_def,
    ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hC, hUm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (fun _ hx => mem_iInter₂.mp hx n le_rfl)).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hC).2 (h n))


private def decreasingLag (R T : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (R - T) / (k + 1 : ℝ≥0)

private theorem decreasingLag_pos {R T : ℝ≥0} (hT : T < R) (k : ℕ) : 0 < decreasingLag R T k :=
  div_pos (tsub_pos_of_lt hT) (by positivity)

private theorem decreasingLag_le (R T : ℝ≥0) (k : ℕ) : decreasingLag R T k ≤ R - T :=
  div_le_self zero_le (by exact_mod_cast (show (1 : ℕ) ≤ k + 1 by omega))

private theorem decreasingLag_tendsto (R T : ℝ≥0) :
    Tendsto (decreasingLag R T) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun k : ℕ => (((R - T) / (k + 1 : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 (0 : ℝ))
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((R - T : ℝ≥0) : ℝ)

private def badJumpMesh (c : ℝ) (T R : ℝ≥0) (f : DLoc) : Prop :=
  ∃ e k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n in atTop,
    f ∈ jumpMeshEvent c T (1 / (e + 1 : ℝ)) (decreasingLag R T k) n

private theorem measurableSet_badJumpMesh (c : ℝ) (T R : ℝ≥0) :
    MeasurableSet {f | badJumpMesh c T R f} := by
  simp only [badJumpMesh, eventually_atTop, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_jumpMeshEvent _ _ _ _ _

private theorem ae_not_badJumpMesh {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {T R : ℝ≥0} (hT : 0 < T) (hTR : T < R) :
    ∀ᵐ f ∂μ.toMeasure, ¬ badJumpMesh c T R f := by
  simp only [badJumpMesh, not_exists, ae_all_iff]
  intro e k₀
  rw [ae_iff]
  simp only [not_not]
  rw [← measureReal_eq_zero_iff]
  let S : Set DLoc := {f | ∀ k ≥ k₀, ∀ᶠ n in atTop,
    f ∈ jumpMeshEvent c T (1 / (e + 1 : ℝ)) (decreasingLag R T k) n}
  let C := jumpBound c T (1 / (e + 1 : ℝ))
  have hC : 0 ≤ C := by
    unfold C jumpBound
    exact mul_nonneg
      (div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
      (div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hμ.1]))))
  have hlim : Tendsto (fun k : ℕ => C * Real.sqrt (decreasingLag R T k : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero, Real.sqrt_zero, mul_zero] using
      ((NNReal.tendsto_coe.mpr (decreasingLag_tendsto R T)).sqrt.const_mul C)
  have he : ∀ᶠ k in atTop, μ.toMeasure.real S ≤ C * Real.sqrt (decreasingLag R T k : ℝ) := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hsub : S ⊆ {f | ∀ᶠ n in atTop,
        f ∈ jumpMeshEvent c T (1 / (e + 1 : ℝ)) (decreasingLag R T k) n} := fun f hf => hf k hk
    exact (measureReal_mono hsub).trans (measureReal_eventually_mem_le
      (mul_nonneg hC (Real.sqrt_nonneg _))
      (measureReal_jumpMeshEvent_le hμ hT (decreasingLag_pos hTR k) (by positivity)))
  exact le_antisymm (ge_of_tendsto hlim he) measureReal_nonneg

private theorem badJumpMesh_congr {f g : DLoc} {c : ℝ} {T R : ℝ≥0} (hT : 0 < T) (hTR : T < R)
    (h : ∀ t ≤ R, DLoc.eval t f = DLoc.eval t g) :
    badJumpMesh c T R f ↔ badJumpMesh c T R g := by
  have he (e k n : ℕ) : f ∈ jumpMeshEvent c T (1 / (e + 1 : ℝ)) (decreasingLag R T k) n ↔
      g ∈ jumpMeshEvent c T (1 / (e + 1 : ℝ)) (decreasingLag R T k) n := by
    simp only [jumpMeshEvent, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine exists_congr fun j => exists_congr fun hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hx : gridTime 0 T n j ≤ T := (gridTime_mem hT n hj'.le).2
    have hy : gridTime 0 T n (j + 1) ≤ T := (gridTime_mem hT n (by omega)).2
    have hy' : gridTime 0 T n (j + 1) + decreasingLag R T k ≤ R :=
      (add_le_add hy (decreasingLag_le R T k)).trans_eq (add_comm _ _ |>.trans (tsub_add_cancel_of_le hTR.le))
    rw [shiftedIncrement_congr h (hx.trans hTR.le) (hy.trans hTR.le),
      shiftedIncrement_congr h (hy.trans hTR.le) hy']
  exact exists_congr fun e => exists_congr fun k₀ => forall_congr' fun k =>
    forall_congr' fun _ => eventually_congr (Eventually.of_forall (he e k))

private theorem ae_bridge_not_badJumpMesh {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {T R : ℝ≥0} (hT : 0 < T) (hTR : T < R) (hR : R < 1) :
    ∀ᵐ f ∂ν.toMeasure, ¬ badJumpMesh c T R (extendToDLoc 1 f) := by
  let P (f : D (R : ℝ) ℝ) : Prop := ¬ badJumpMesh c T R (extendToDLoc R f)
  have hs : MeasurableSet {f | P f} :=
    (measurableSet_badJumpMesh c T R).compl.preimage (measurable_extendToDLoc R)
  have hP : ∀ᵐ f ∂(LevyLaw.law c hν.1).toMeasure, P (DLoc.restrict R f) := by
    filter_upwards [ae_not_badJumpMesh (LevyLaw.isLaw hν.1) hT hTR] with f hf
    exact fun h => hf ((badJumpMesh_congr hT hTR (fun t ht => extend_eval _ ht)).mp h)
  have hpre := (ae_map_iff (DLoc.measurable_restrict R).aemeasurable hs).2 hP
  have hQ := (prefix_absolutelyContinuous hν (hT.trans hTR) hR).ae_le hpre
  filter_upwards [(ae_map_iff (BGW.Skorokhod.measurable_restrict
    (show (R : ℝ) ≤ 1 from hR.le)).aemeasurable hs).1 hQ] with f hf
  exact fun h => hf ((badJumpMesh_congr hT hTR (fun t ht => by
    rw [extend_eval _ ht, extend_eval _ (ht.trans hR.le)]
    rfl)).mpr h)

private theorem jumpMeshEvent_of_no_right_drop (f : DLoc) {c : ℝ} (hc : 0 < c)
    {T r h : ℝ≥0} (hT : 0 < T) (hr : 0 < r) (hrT : r ≤ T) (hh : 0 < h)
    {ε : ℝ} (hε : ε < DLoc.eval r f - Function.leftLim f.1 r)
    (hnext : DLoc.eval r f ≤ DLoc.eval (r + h) f) :
    ∀ᶠ n in atTop, f ∈ jumpMeshEvent c T ε h n := by
  have hex (n : ℕ) : ∃ j, r ≤ gridTime 0 T n j :=
    ⟨n + 1, (gridTime_endpoints hT.le n).2.symm ▸ hrT⟩
  let j (n : ℕ) := Nat.find (hex n) - 1
  have hjpos (n : ℕ) : 0 < Nat.find (hex n) := by
    by_contra! h
    have he : Nat.find (hex n) = 0 := by omega
    have hs := Nat.find_spec (hex n)
    rw [he, (gridTime_endpoints hT.le n).1] at hs
    exact (not_le_of_gt hr) hs
  have hj (n : ℕ) : j n + 1 = Nat.find (hex n) := by dsimp [j]; have := hjpos n; omega
  have hjn (n : ℕ) : j n < n + 1 := by
    have he : Nat.find (hex n) ≤ n + 1 :=
      Nat.find_min' (hex n) ((gridTime_endpoints hT.le n).2.symm ▸ hrT)
    have hhj := hj n
    omega
  let x (n : ℕ) := gridTime 0 T n (j n)
  let y (n : ℕ) := gridTime 0 T n (j n + 1)
  have hx (n : ℕ) : x n < r := lt_of_not_ge (Nat.find_min (hex n) (by have := hj n; omega))
  have hy (n : ℕ) : r ≤ y n := by
    change r ≤ gridTime 0 T n (j n + 1)
    rw [hj n]
    exact Nat.find_spec (hex n)
  have hdiff (n : ℕ) : (y n : ℝ) - (x n : ℝ) = (T : ℝ) / (n + 1 : ℝ) := by
    simpa only [NNReal.coe_zero, sub_zero] using gridTime_diff hT.le n (j n)
  have hsmall : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  have hxl : Tendsto x atTop (𝓝 r) := by
    apply NNReal.tendsto_coe.mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hsmall) tendsto_const_nhds
    · intro n
      linarith [hdiff n, show (r : ℝ) ≤ y n from hy n]
    · exact fun n => (hx n).le
  have hyl : Tendsto y atTop (𝓝 r) := by
    apply NNReal.tendsto_coe.mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hsmall)
    · exact fun n => hy n
    · intro n
      linarith [hdiff n, show (x n : ℝ) < r from hx n]
  have hxleft : Tendsto (fun n => DLoc.eval (x n) f) atTop (𝓝 (Function.leftLim f.1 r)) :=
    (f.2.tendsto_nhdsLT_leftLim r).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxl, Eventually.of_forall hx⟩)
  have hyright : Tendsto (fun n => DLoc.eval (y n) f) atTop (𝓝 (DLoc.eval r f)) :=
    (continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous r)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hyl, Eventually.of_forall hy⟩)
  have hyh : Tendsto (fun n => DLoc.eval (y n + h) f) atTop (𝓝 (DLoc.eval (r + h) f)) :=
    (continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous (r + h))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hyl.add tendsto_const_nhds, Eventually.of_forall fun n =>
        add_le_add_left (hy n) h⟩)
  have hd0 : Tendsto (fun n => (y n : ℝ) - (x n : ℝ)) atTop (𝓝 0) := by simp_rw [hdiff]; exact hsmall
  have hfirst : Tendsto (fun n => shiftedIncrement c (x n) (y n) f) atTop
      (𝓝 (DLoc.eval r f - Function.leftLim f.1 r)) := by
    have hsub (n : ℕ) : ((y n - x n : ℝ≥0) : ℝ) = (y n : ℝ) - (x n : ℝ) :=
      NNReal.coe_sub (gridTime_lt hT n (j n)).le
    simp only [shiftedIncrement, pathIncrement, hsub]
    simpa only [mul_zero, add_zero] using (hyright.sub hxleft).add (hd0.const_mul c)
  have hsecond : Tendsto (fun n => shiftedIncrement c (y n) (y n + h) f) atTop
      (𝓝 (DLoc.eval (r + h) f - DLoc.eval r f + c * (h : ℝ))) := by
    simp only [shiftedIncrement, pathIncrement, add_tsub_cancel_left]
    exact (hyh.sub hyright).add_const _
  have hthreshold : c * (h : ℝ) / 2 < DLoc.eval (r + h) f - DLoc.eval r f + c * (h : ℝ) :=
    by linarith [mul_pos hc (show (0 : ℝ) < h from hh)]
  filter_upwards [hfirst.eventually (eventually_gt_nhds hε),
    hsecond.eventually (eventually_gt_nhds hthreshold)] with n h₁ h₂
  exact mem_iUnion₂.mpr ⟨j n, Finset.mem_range.mpr (hjn n), h₁.le, h₂.le⟩


/-- A bridge path takes lower values immediately after each positive interior jump. -/
@[expose] def bridgeRightDrop (f : D 1 ℝ) : Prop :=
  ∀ r : unitInterval, 0 < r → r < 1 → Function.leftLim f r < f r →
    ∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, r < t ∧ (t : ℝ) < (r : ℝ) + ε ∧ f t < f r

/-- Positive bridge jumps are almost surely followed immediately by lower values. -/
theorem ae_bridge_rightDrop {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ f ∂ν.toMeasure, bridgeRightDrop f := by
  let A := {q : ℚ // 0 < q ∧ q < 1}
  let toTime (q : A) : ℝ≥0 := ⟨q.1, by exact_mod_cast q.2.1.le⟩
  have hh (T R : A) : ∀ᵐ f ∂ν.toMeasure, (T.1 : ℝ) < R.1 →
      ¬ badJumpMesh c (toTime T) (toTime R) (extendToDLoc 1 f) := by
    by_cases hTR : (T.1 : ℝ) < R.1
    · exact (ae_bridge_not_badJumpMesh hν
        (T := toTime T) (R := toTime R)
        (show (0 : ℝ) < T.1 by exact_mod_cast T.2.1) hTR
        (show (R.1 : ℝ) < 1 by exact_mod_cast R.2.2)).mono fun _ hf _ => hf
    · exact Eventually.of_forall fun _ h => (hTR h).elim
  have hAll := ae_all_iff.mpr fun T => ae_all_iff.mpr (hh T)
  filter_upwards [hAll] with f hf
  intro r hr hr' hj ε hε
  by_contra! hno
  obtain ⟨T, hrT, hT1⟩ := exists_rat_btwn (show (r : ℝ) < 1 from hr')
  obtain ⟨R, hTR, hR1⟩ := exists_rat_btwn hT1
  let T' : A := ⟨T, by exact_mod_cast r.2.1.trans_lt hrT, by exact_mod_cast hT1⟩
  let R' : A := ⟨R, by exact_mod_cast r.2.1.trans_lt (hrT.trans hTR), by exact_mod_cast hR1⟩
  let u : ℝ≥0 := ⟨r, r.2.1⟩
  let g := extendToDLoc 1 f
  have hT : 0 < toTime T' := r.2.1.trans_lt hrT
  have hTR' : toTime T' < toTime R' := hTR
  have hR : toTime R' < 1 := hR1
  have hu₀ : 0 < u := hr
  have hu₁ : u ≤ 1 := hr'.le
  have hju : 0 < DLoc.eval u g - Function.leftLim g.1 u := by
    rw [extend_eval (T := 1) f hu₁, leftLim_extend_at (T := 1) f hu₁ hu₀]
    exact sub_pos.mpr hj
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hju
  have hlim : Tendsto (fun k => (decreasingLag (toTime R') (toTime T') k : ℝ)) atTop (𝓝 0) := by
    exact NNReal.tendsto_coe.mpr (decreasingLag_tendsto _ _)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hε))
  apply hf T' R' hTR
  refine ⟨e, k₀, fun k hk => ?_⟩
  let h := decreasingLag (toTime R') (toTime T') k
  have hh0 : 0 < h := decreasingLag_pos hTR' k
  have huT : u ≤ toTime T' := hrT.le
  have huh : u + h ≤ 1 := ((add_le_add huT (decreasingLag_le (toTime R') (toTime T') k)).trans_eq
    ((add_comm _ _).trans (tsub_add_cancel_of_le hTR'.le))).trans hR.le
  refine jumpMeshEvent_of_no_right_drop g hν.1 hT hu₀ huT hh0 he ?_
  rw [extend_eval (T := 1) f hu₁, extend_eval (T := 1) f huh]
  exact hno ⟨u + h, (u + h).2, huh⟩ (lt_add_of_pos_right u hh0) (by
    change (r : ℝ) + (h : ℝ) < (r : ℝ) + ε
    exact add_lt_add_right (hk₀ k hk) _)

private def strip (a b δ : ℝ) : Set ℝ :=
  Icc a (min b (a + δ)) ∪ Icc (max a (b - δ)) b

private theorem mem_strip {a b δ x : ℝ} :
    x ∈ strip a b δ ↔ a ≤ x ∧ x ≤ b ∧ (x - a ≤ δ ∨ b - x ≤ δ) := by
  simp only [strip, mem_union, mem_Icc, le_min_iff, max_le_iff, sub_le_iff_le_add]
  constructor <;> intro h
  · rcases h with ⟨ha, hb, hd⟩ | ⟨⟨ha, hd⟩, hb⟩
    · exact ⟨ha, hb, Or.inl (by linarith)⟩
    · exact ⟨ha, hb, Or.inr (by linarith)⟩
  · rcases h with ⟨ha, hb, hd | hd⟩
    · exact Or.inl ⟨ha, hb, by linarith⟩
    · exact Or.inr ⟨⟨ha, by linarith⟩, hb⟩

private theorem volume_strip_le {a b δ : ℝ} (hδ : 0 < δ) :
    volume (strip a b δ) ≤ ENNReal.ofReal
      (4 * δ * (1 - Real.exp (-(max 0 (b - a) / δ)))) := by
  have h₀ : 0 ≤ max 0 (b - a) := le_max_left _ _
  let Y := max 0 (b - a)
  have he : min δ Y ≤ 2 * δ * (1 - Real.exp (-(Y / δ))) := by
    let x := Y / δ
    have hx : 0 ≤ x := div_nonneg h₀ hδ.le
    have hpos : 0 < 1 + x := by linarith
    have hb : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp x])
    have hd : min 1 x / 2 ≤ 1 - 1 / (1 + x) := by
      rw [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp; ring]
      by_cases h : x ≤ 1
      · rw [min_eq_right h]
        exact div_le_div_of_nonneg_left hx hpos (by linarith)
      · rw [min_eq_left (le_of_not_ge h)]
        exact (div_le_div_iff₀ (by norm_num) hpos).mpr (by linarith)
    have hle := hd.trans (sub_le_sub_left hb 1)
    have HM : δ * min 1 x = min δ Y := by
      rw [mul_min_of_nonneg _ _ hδ.le, mul_one, show δ * x = Y by dsimp [x]; field_simp]
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * δ by positivity)]
  have hmin₁ : min b (a + δ) - a ≤ min δ Y := by
    exact le_min (by linarith [min_le_right b (a + δ)]) (by linarith [min_le_left b (a + δ), le_max_right 0 (b-a)])
  have hmin₂ : b - max a (b - δ) ≤ min δ Y := by
    exact le_min (by linarith [le_max_right a (b - δ)]) (by linarith [le_max_left a (b - δ), le_max_right 0 (b-a)])
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hmin₁) (ENNReal.ofReal_le_ofReal hmin₂)).trans ?_
  rw [← ENNReal.ofReal_add (le_min hδ.le h₀) (le_min hδ.le h₀)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem measureReal_strip_of_separatingIncrement {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b x y : ℝ≥0} (hab : a < b) (hxy : x < y)
    {δ : ℝ} (hδ : 0 < δ)
    {A B : DLoc → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hind : IndepFun (pathIncrement a b) (fun f => (A f, B f)) μ.toMeasure)
    (hBA : ∀ f, B f - A f = pathIncrement x y f) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ z, igDensity c (b - a : ℝ≥0) z ≤ K) :
    μ.toMeasure.real {f | pathIncrement a b f ∈ strip (A f) (B f) δ} ≤
      K * 4 * δ * (c ^ 2 * (y - x : ℝ≥0) * Real.sqrt (2 * (1 / δ) / c)) := by
  let X := pathIncrement a b
  let J (f : DLoc) := (A f, B f)
  let E : Set (ℝ × (ℝ × ℝ)) := {p | p.1 ∈ strip p.2.1 p.2.2 δ}
  let ρ := μ.toMeasure.map X
  have hmX := measurable_pathIncrement a b
  have hmJ := hA.prodMk hB
  have hE : MeasurableSet E := by
    unfold E strip
    simp only [mem_union, mem_Icc, Set.ofPred_or, Set.ofPred_and]
    have h₁ : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
    have h₂ : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.2) := measurable_snd.comp measurable_snd
    exact ((measurableSet_le h₁ measurable_fst).inter
      (measurableSet_le measurable_fst (h₂.min (h₁.add_const δ)))).union
        ((measurableSet_le (h₁.max (h₂.sub_const δ)) measurable_fst).inter
          (measurableSet_le measurable_fst h₂))
  have hρ' : ρ = volume.withDensity (fun z => ENNReal.ofReal (igDensity c (b - a : ℝ≥0) z)) :=
    map_increment_density hμ hab
  have hρ (z : ℝ × ℝ) : ρ (strip z.1 z.2 δ) ≤ ENNReal.ofReal K * volume (strip z.1 z.2 δ) := by
    have hs : MeasurableSet (strip z.1 z.2 δ) := measurableSet_Icc.union measurableSet_Icc
    rw [hρ', withDensity_apply _ hs]
    exact (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hd u)).trans_eq (by simp)
  have hmeasure : μ.toMeasure {f | X f ∈ strip (A f) (B f) δ} =
      ∫⁻ z, ρ (strip z.1 z.2 δ) ∂μ.toMeasure.map J := by
    calc
      _ = μ.toMeasure.map (fun f => (X f, J f)) E :=
        (Measure.map_apply (hmX.prodMk hmJ) hE).symm
      _ = ρ.prod (μ.toMeasure.map J) E :=
        congrArg (fun m : Measure (ℝ × (ℝ × ℝ)) => m E)
          (hind.map_prod_eq_prod_map_map hmX.aemeasurable hmJ.aemeasurable)
      _ = _ := Measure.prod_apply_symm hE
  have hfun : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (1 - Real.exp (-(max 0 (z.2 - z.1) / δ)))) :=
    (measurable_const.sub (((measurable_const.max (measurable_snd.sub measurable_fst)).div_const δ).neg.exp)).ennreal_ofReal
  have hmono : (∫⁻ f, ENNReal.ofReal (1 - Real.exp (-(max 0 (B f - A f) / δ))) ∂μ.toMeasure) ≤
      ENNReal.ofReal (∫ f, incrementTest c x y (1 / δ) f ∂μ.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_incrementTest hμ hxy (by positivity))
      (incrementTest_nonneg hμ hxy (by positivity))]
    apply lintegral_mono_ae
    filter_upwards [ae_shiftedIncrement_pos hμ hxy] with f hf
    apply ENNReal.ofReal_le_ofReal
    unfold incrementTest
    apply sub_le_sub_left (Real.exp_le_exp.mpr _) _
    rw [hBA, neg_mul, ← neg_div]
    have hbound : max 0 (pathIncrement x y f) ≤ shiftedIncrement c x y f := by
      refine max_le hf.le ?_
      exact le_add_of_nonneg_right (by positivity [hμ.1])
    rw [neg_div, one_div, mul_comm (δ⁻¹), ← div_eq_mul_inv]
    linarith [div_le_div_of_nonneg_right hbound hδ.le]
  have hfinal : μ.toMeasure {f | X f ∈ strip (A f) (B f) δ} ≤
      ENNReal.ofReal (K * 4 * δ * (c ^ 2 * (y - x : ℝ≥0) * Real.sqrt (2 * (1 / δ) / c))) := by
    rw [hmeasure]
    calc
      _ ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (K * 4 * δ) *
          ENNReal.ofReal (1 - Real.exp (-(max 0 (z.2 - z.1) / δ))) ∂μ.toMeasure.map J := by
        apply lintegral_mono
        intro z
        refine (hρ z).trans ((mul_le_mul_right (volume_strip_le hδ) _).trans_eq ?_)
        rw [show K * 4 * δ = K * (4 * δ) by ring, ENNReal.ofReal_mul hK,
          ENNReal.ofReal_mul (show 0 ≤ 4 * δ by positivity)]
        exact (mul_assoc _ _ _).symm
      _ ≤ _ := by
        rw [lintegral_const_mul _ hfun, lintegral_map hfun hmJ,
          ENNReal.ofReal_mul (show 0 ≤ K * 4 * δ by positivity)]
        exact mul_le_mul_right (hmono.trans (ENNReal.ofReal_le_ofReal
          (integral_incrementTest_le hμ hxy (by positivity)))) _
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ.toMeasure _) (by positivity)).1 hfinal


private def stripPlacement (a b : ℝ≥0) :=
  {u : ℝ≥0 // u ≤ a ∨ b ≤ u}

private theorem windowMinimum_from_deleted {R a b : ℝ≥0} {l u : ℝ}
    (hab : a < b) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ R)
    {right : Bool} (h : if right then (b : ℝ) ≤ l else u ≤ a) :
    ∃ H : (stripPlacement a b → ℝ) → ℝ, Measurable H ∧
      ∀ f : DLoc, windowMinimum l u (DLoc.restrict R f) =
        H (fun t => deletedIncrement a b t.1 f) + (if right then pathIncrement a b f else 0) := by
  let W := timeWindow (R : ℝ) l u
  have hn : W.Nonempty := ⟨⟨l, hl, hlu.trans hu⟩, le_rfl, hlu⟩
  have hord : W.OrdConnected := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    change l ≤ (z : ℝ) ∧ (z : ℝ) ≤ u
    exact ⟨(show l ≤ (x : ℝ) from hx.1).trans (show (x : ℝ) ≤ z from hz.1),
      (show (z : ℝ) ≤ y from hz.2).trans (show (y : ℝ) ≤ u from hy.2)⟩
  obtain ⟨S, hSc, hSne, hS⟩ := iInf_eval_eq_countable hord hn
  let : Countable S := hSc
  let : Nonempty S := hSne.to_subtype
  let K (s : S) : stripPlacement a b := ⟨⟨s.1.1.1, s.1.1.2.1⟩, by
    cases right
    · exact Or.inl (s.1.2.2.trans h)
    · exact Or.inr (h.trans s.1.2.1)⟩
  let F (z : stripPlacement a b → ℝ) := ⨅ s : S, z (K s)
  refine ⟨F, Measurable.iInf fun s : S => measurable_pi_apply (K s), fun f => ?_⟩
  unfold windowMinimum
  rw [hS]
  have hs : ∀ s : S, DLoc.restrict R f s.1.1 =
      deletedIncrement a b (K s).1 f + (if right then pathIncrement a b f else 0) := by
    intro s
    cases right
    · have hnot : ¬ b ≤ (K s).1 := fun hle =>
        (not_le_of_gt hab) (hle.trans (s.1.2.2.trans h))
      simp only [deletedIncrement, ite_eq_right hnot, Bool.false_eq_true, ite_false, add_zero]
      rfl
    · have hle : b ≤ (K s).1 := h.trans s.1.2.1
      simp only [deletedIncrement, ite_eq_left hle, ite_true, sub_add_cancel]
      rfl
  have hbdd : BddBelow (range fun s : S => DLoc.restrict R f s.1.1) :=
    (isBounded_range (DLoc.restrict R f)).bddBelow.mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.1.1, rfl⟩)
  let x := if right then pathIncrement a b f else 0
  have hsub (s : S) : deletedIncrement a b (K s).1 f = DLoc.restrict R f s.1.1 - x := by
    rw [hs s]
    change _ = _ + x - x
    ring
  change _ = (⨅ s : S, deletedIncrement a b (K s).1 f) + x
  simp_rw [hsub]
  rw [show (⨅ s : S, DLoc.restrict R f s.1.1 - x) = (⨅ s : S, DLoc.restrict R f s.1.1) - x
    from ((OrderIso.addRight (-x)).map_ciInf hbdd).symm, sub_add_cancel]

private theorem measureReal_level_strip_le {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {R a b x y : ℝ≥0} (hab : a < b) (hxy : x < y)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ R) {right : Bool}
    (hW : if right then (b : ℝ) ≤ l else u ≤ a)
    (hX : if right then y ≤ a else b ≤ x) {δ : ℝ} (hδ : 0 < δ)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ z, igDensity c (b - a : ℝ≥0) z ≤ K) :
    μ.toMeasure.real {f | windowMinimum l u (DLoc.restrict R f) ∈
      strip (DLoc.eval x f) (DLoc.eval y f) δ} ≤
      K * 4 * δ * (c ^ 2 * (y - x : ℝ≥0) * Real.sqrt (2 * (1 / δ) / c)) := by
  obtain ⟨H, hm, hH⟩ := windowMinimum_from_deleted (a := a) (b := b) hab hl hlu hu hW
  let D (f : DLoc) (t : stripPlacement a b) := deletedIncrement a b t.1 f
  let X := pathIncrement a b
  let x' : stripPlacement a b := ⟨x, by cases right; exact Or.inr hX; exact Or.inl (hxy.le.trans hX)⟩
  let y' : stripPlacement a b := ⟨y, by cases right; exact Or.inr (hX.trans hxy.le); exact Or.inl hX⟩
  have hval (f : DLoc) : D f y' - D f x' = pathIncrement x y f := by
    cases right
    · have hx : b ≤ x := hX
      simp only [D, deletedIncrement, x', y', ite_eq_left hx, ite_eq_left (hx.trans hxy.le)]
      unfold pathIncrement
      ring
    · have hy : y ≤ a := hX
      have hyb : ¬ b ≤ y := fun h => (not_le_of_gt hab) (h.trans hy)
      have hxb : ¬ b ≤ x := fun h => hyb (h.trans hxy.le)
      simp only [D, deletedIncrement, y', x', ite_eq_right hxb, ite_eq_right hyb]
      rfl
  let A (z : stripPlacement a b → ℝ) := if right then z x' - H z else H z - z y'
  let B (z : stripPlacement a b → ℝ) := if right then z y' - H z else H z - z x'
  have hA : Measurable A := by
    unfold A
    split
    · exact (measurable_pi_apply _).sub hm
    · exact hm.sub (measurable_pi_apply _)
  have hB : Measurable B := by
    unfold B
    split
    · exact (measurable_pi_apply _).sub hm
    · exact hm.sub (measurable_pi_apply _)
  have hD : Measurable D := Measurable.of_eval fun _ => measurable_deletedIncrement _ _ _
  have hind : IndepFun X (fun f => (A (D f), B (D f))) μ.toMeasure :=
    (indep_deletedIncrement hμ hab).comp measurable_id (hA.prodMk hB)
  have hBA (f : DLoc) : B (D f) - A (D f) = pathIncrement x y f := by
    rw [← hval]
    cases right <;> simp only [A, B, Bool.false_eq_true, ite_false, ite_true] <;> ring
  have heq : {f | windowMinimum l u (DLoc.restrict R f) ∈ strip (DLoc.eval x f) (DLoc.eval y f) δ} =
      {f | X f ∈ strip (A (D f)) (B (D f)) δ} := by
    ext f
    simp only [mem_ofPred_eq, hH, mem_strip]
    cases right
    · have hx : b ≤ x := hX
      simp only [A, B, Bool.false_eq_true, ite_false, add_zero, D, x', y', deletedIncrement,
        ite_eq_left hx, ite_eq_left (hx.trans hxy.le)]
      constructor <;> rintro ⟨h₁, h₂, h₃ | h₃⟩ <;> refine ⟨by linarith [show X f = pathIncrement a b f from rfl],
        by linarith [show X f = pathIncrement a b f from rfl], ?_⟩
      all_goals first | exact Or.inl (by linarith [show X f = pathIncrement a b f from rfl]) |
        exact Or.inr (by linarith [show X f = pathIncrement a b f from rfl])
    · have hy : y ≤ a := hX
      have hyb : ¬ b ≤ y := fun h => (not_le_of_gt hab) (h.trans hy)
      have hxb : ¬ b ≤ x := fun h => hyb (h.trans hxy.le)
      simp only [A, B, ite_true, D, x', y', deletedIncrement, ite_eq_right hxb, ite_eq_right hyb]
      constructor <;> rintro ⟨h₁, h₂, h₃ | h₃⟩ <;> refine ⟨by linarith [show X f = pathIncrement a b f from rfl],
        by linarith [show X f = pathIncrement a b f from rfl], ?_⟩
      all_goals first | exact Or.inl (by linarith [show X f = pathIncrement a b f from rfl]) |
        exact Or.inr (by linarith [show X f = pathIncrement a b f from rfl])
  rw [heq]
  exact measureReal_strip_of_separatingIncrement hμ hab hxy hδ (hA.comp hD) (hB.comp hD) hind hBA hK hd


private def levelMeshEvent (R : ℝ≥0) (l u : ℝ) (A B : ℝ≥0) (δ : ℝ) (n : ℕ) : Set DLoc :=
  ⋃ j ∈ Finset.range (n + 1), {f | windowMinimum l u (DLoc.restrict R f) ∈
    strip (DLoc.eval (gridTime A B n j) f) (DLoc.eval (gridTime A B n (j + 1)) f) δ}

private theorem measurableSet_levelMeshEvent (R : ℝ≥0) (l u : ℝ) (A B : ℝ≥0) (δ : ℝ) (n : ℕ) :
    MeasurableSet (levelMeshEvent R l u A B δ n) := by
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  have hL := (measurable_windowMinimum l u).comp (DLoc.measurable_restrict R)
  have hx := DLoc.measurable_eval (gridTime A B n j)
  have hy := DLoc.measurable_eval (gridTime A B n (j + 1))
  simp only [strip, mem_union, mem_Icc, Set.ofPred_or, Set.ofPred_and]
  exact ((measurableSet_le hx hL).inter (measurableSet_le hL (hy.min (hx.add_const δ)))).union
    ((measurableSet_le (hx.max (hy.sub_const δ)) hL).inter (measurableSet_le hL hy))

private theorem measureReal_levelMeshEvent_le {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {R a b A B : ℝ≥0} (hab : a < b) (hAB : A < B)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ R)
    {right : Bool} (hW : if right then (b : ℝ) ≤ l else u ≤ a)
    (hX : if right then B ≤ a else b ≤ A)
    {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K) (hd : ∀ z, igDensity c (b - a : ℝ≥0) z ≤ K)
    (n : ℕ) :
    μ.toMeasure.real (levelMeshEvent R l u A B δ n) ≤
      K * 4 * (c ^ 2 * ((B : ℝ) - A) * Real.sqrt (2 / c)) * Real.sqrt δ := by
  unfold levelMeshEvent
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          K * 4 * δ * (c ^ 2 * (((B : ℝ) - A) / (n + 1 : ℝ)) * Real.sqrt (2 * (1 / δ) / c)) := by
      apply Finset.sum_le_sum
      intro j hj
      let x := gridTime A B n j
      let y := gridTime A B n (j + 1)
      have hxy : x < y := gridTime_lt hAB n j
      have hj' := Finset.mem_range.mp hj
      have hX' : if right then y ≤ a else b ≤ x := by
        cases right
        · exact hX.trans (gridTime_mem hAB n hj'.le).1
        · exact (gridTime_mem hAB n (by omega)).2.trans hX
      have hh := measureReal_level_strip_le hμ hab hxy hl hlu hu hW hX' hδ hK hd
      rwa [NNReal.coe_sub hxy.le, gridTime_diff hAB.le] at hh
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have h := show (n + 1 : ℝ) ≠ 0 by positivity
      have hh : 2 * (1 / δ) / c = (2 / c) / δ := by ring
      rw [hh, Real.sqrt_div (by positivity [hμ.1])]
      have hs := Real.sq_sqrt hδ.le
      have hp := Real.sqrt_pos.2 hδ
      field_simp
      conv_lhs => rw [← hs]
      ring

private def badLevelMesh (R : ℝ≥0) (l u : ℝ) (A B : ℝ≥0) (f : DLoc) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, f ∈ levelMeshEvent R l u A B (1 / (k + 1 : ℝ)) n

private theorem measurableSet_badLevelMesh (R : ℝ≥0) (l u : ℝ) (A B : ℝ≥0) :
    MeasurableSet {f | badLevelMesh R l u A B f} := by
  simp only [badLevelMesh, eventually_atTop, Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_levelMeshEvent R l u A B (1 / (k + 1 : ℝ)) n

private theorem ae_not_badLevelMesh {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {R a b A B : ℝ≥0} (hab : a < b) (hAB : A < B)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ R)
    {right : Bool} (hW : if right then (b : ℝ) ≤ l else u ≤ a)
    (hX : if right then B ≤ a else b ≤ A) :
    ∀ᵐ f ∂μ.toMeasure, ¬ badLevelMesh R l u A B f := by
  have hh : 0 < ((b - a : ℝ≥0) : ℝ) := tsub_pos_of_lt hab
  obtain ⟨K, hK, hd⟩ := LevyLaw.exists_uniform_density_bound
    (b := ((b - a : ℝ≥0) : ℝ)) hμ.1 hh
  have hd' (x : ℝ) := hd _ ⟨le_rfl, le_rfl⟩ x
  let C := K * 4 * (c ^ 2 * ((B : ℝ) - A) * Real.sqrt (2 / c))
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hK (by norm_num))
    (mul_nonneg (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hAB.le)) (Real.sqrt_nonneg _))
  rw [ae_iff]
  simp only [not_not]
  rw [← measureReal_eq_zero_iff]
  have hbound (k : ℕ) : μ.toMeasure.real {f | badLevelMesh R l u A B f} ≤
      C * Real.sqrt (1 / (k + 1 : ℝ)) :=
    (measureReal_mono (show {f | badLevelMesh R l u A B f} ⊆
      {f | ∀ᶠ n in atTop, f ∈ levelMeshEvent R l u A B (1 / (k + 1 : ℝ)) n}
      from fun f hf => hf k)).trans (measureReal_eventually_mem_le
      (mul_nonneg hC (Real.sqrt_nonneg _))
      (measureReal_levelMeshEvent_le hμ hab hAB hl hlu hu hW hX (by positivity) hK hd'))
  have hlim : Tendsto (fun k : ℕ => C * Real.sqrt (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.const_mul C
  exact le_antisymm (ge_of_tendsto' hlim hbound) measureReal_nonneg

private theorem badLevelMesh_congr {f g : DLoc} {R A B : ℝ≥0} {l u : ℝ}
    (hAB : A < B) (hB : B ≤ R) (h : ∀ t ≤ R, DLoc.eval t f = DLoc.eval t g) :
    badLevelMesh R l u A B f ↔ badLevelMesh R l u A B g := by
  have hrestrict : DLoc.restrict R f = DLoc.restrict R g := by
    ext t
    exact h ⟨t, t.2.1⟩ t.2.2
  have he (k n : ℕ) :
      f ∈ levelMeshEvent R l u A B (1 / (k + 1 : ℝ)) n ↔
      g ∈ levelMeshEvent R l u A B (1 / (k + 1 : ℝ)) n := by
    simp only [levelMeshEvent, mem_iUnion, mem_ofPred_eq, hrestrict]
    refine exists_congr fun j => exists_congr fun hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [h _ ((gridTime_mem hAB n hj'.le).2.trans hB),
      h _ ((gridTime_mem hAB n (by omega)).2.trans hB)]
  exact forall_congr' fun k => eventually_congr (Eventually.of_forall (he k))

private theorem ae_bridge_not_badLevelMesh {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {R a b A B : ℝ≥0} (hab : a < b) (hAB : A < B)
    (hBR : B ≤ R) (hR : R < 1)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ R)
    {right : Bool} (hW : if right then (b : ℝ) ≤ l else u ≤ a)
    (hX : if right then B ≤ a else b ≤ A) :
    ∀ᵐ f ∂ν.toMeasure, ¬ badLevelMesh R l u A B (extendToDLoc 1 f) := by
  let P (f : D (R : ℝ) ℝ) : Prop := ¬ badLevelMesh R l u A B (extendToDLoc R f)
  have hs : MeasurableSet {f | P f} :=
    (measurableSet_badLevelMesh R l u A B).compl.preimage (measurable_extendToDLoc R)
  have hP : ∀ᵐ f ∂(LevyLaw.law c hν.1).toMeasure, P (DLoc.restrict R f) := by
    filter_upwards [ae_not_badLevelMesh (LevyLaw.isLaw hν.1) hab hAB hl hlu hu hW hX] with f hf
    exact fun h => hf ((badLevelMesh_congr hAB hBR (fun t ht => extend_eval _ ht)).mp h)
  have hpre := (ae_map_iff (DLoc.measurable_restrict R).aemeasurable hs).2 hP
  have hQ := (prefix_absolutelyContinuous hν ((zero_le.trans_lt hAB).trans_le hBR) hR).ae_le hpre
  filter_upwards [(ae_map_iff (BGW.Skorokhod.measurable_restrict
    (show (R : ℝ) ≤ 1 from hR.le)).aemeasurable hs).1 hQ] with f hf
  exact fun h => hf ((badLevelMesh_congr hAB hBR (fun t ht => by
    rw [extend_eval _ ht, extend_eval _ (ht.trans hR.le)]
    rfl)).mpr h)


private theorem grid_ceiling {A B r : ℝ≥0} (hAB : A < B) (hAr : A < r) (hrB : r ≤ B) (n : ℕ) :
    ∃ j ≤ n + 1, r ≤ gridTime A B n j ∧
      (gridTime A B n j : ℝ) - r ≤ ((B : ℝ) - A) / (n + 1 : ℝ) := by
  have hex : ∃ j, r ≤ gridTime A B n j :=
    ⟨n + 1, (gridTime_endpoints hAB.le n).2.symm ▸ hrB⟩
  let j := Nat.find hex
  have hj : r ≤ gridTime A B n j := Nat.find_spec hex
  have hjn : j ≤ n + 1 := Nat.find_min' hex ((gridTime_endpoints hAB.le n).2.symm ▸ hrB)
  have hj0 : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he, (gridTime_endpoints hAB.le n).1] at hj
    exact (not_le_of_gt hAr) hj
  refine ⟨j, hjn, hj, ?_⟩
  have hj' : j - 1 + 1 = j := by omega
  have hleft : gridTime A B n (j - 1) < r :=
    lt_of_not_ge (Nat.find_min hex (show j - 1 < j by omega))
  have hd := gridTime_diff hAB.le n (j - 1)
  rw [hj'] at hd
  linarith [show (gridTime A B n (j - 1) : ℝ) < r from hleft]

private theorem grid_close_crossing (f : DLoc) {A B s : ℝ≥0} (hAs : A < s) (hsB : s < B) {L : ℝ}
    (hA : DLoc.eval A f < L) (hs : L ≤ DLoc.eval s f)
    (hB : ∀ t ∈ Ioc s B, L ≤ DLoc.eval t f)
    (hclose : ∀ v < s, ∃ t ∈ Ioo v s, DLoc.eval t f < L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ j < n + 1,
      let x := gridTime A B n j
      let y := gridTime A B n (j + 1)
      x < s ∧ (s : ℝ) - η < x ∧ (y : ℝ) < (s : ℝ) + η ∧
        DLoc.eval x f < L ∧ L ≤ DLoc.eval y f := by
  let v : ℝ≥0 := ⟨max (A : ℝ) ((s : ℝ) - η), le_trans A.2 (le_max_left _ _)⟩
  have hvs : v < s := max_lt hAs (sub_lt_self (s : ℝ) hη)
  obtain ⟨t, ht, htL⟩ := hclose v hvs
  have hAt : A < t := (show A ≤ v from le_max_left _ _).trans_lt ht.1
  have htB : t < B := ht.2.trans hsB
  have hnear : ∀ᶠ u in 𝓝[≥] t, DLoc.eval u f < L :=
    (continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous t)).tendsto.eventually
      (eventually_lt_nhds htL)
  obtain ⟨δ, hδ, hcont⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hlim : Tendsto (fun n : ℕ => ((B : ℝ) - A) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((B : ℝ) - A)
  filter_upwards [hlim.eventually (eventually_lt_nhds (lt_min hδ hη))] with n hn
  obtain ⟨k, hk, htk, hdist⟩ := grid_ceiling (hAs.trans hsB) hAt htB.le n
  have hKL : DLoc.eval (gridTime A B n k) f < L := by
    apply hcont
    refine ⟨?_, htk⟩
    change dist (gridTime A B n k : ℝ) (t : ℝ) < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ gridTime A B n k from htk))]
    exact hdist.trans_lt (hn.trans_le (min_le_left _ _))
  classical
  let F := (Finset.range (n + 2)).filter (fun j => DLoc.eval (gridTime A B n j) f < L)
  have hF : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, by
    rwa [(gridTime_endpoints (hAs.trans hsB).le n).1]⟩⟩
  let j := F.max' hF
  have hjf : j ∈ F := Finset.max'_mem _ _
  have hxL := (Finset.mem_filter.mp hjf).2
  have hj' : j < n + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hjf).1
  have hB' : L ≤ DLoc.eval B f := hB B ⟨hsB, le_rfl⟩
  have hj : j < n + 1 := by
    by_contra! hh
    have he : j = n + 1 := by omega
    rw [he, (gridTime_endpoints (hAs.trans hsB).le n).2] at hxL
    exact (not_lt_of_ge hB') hxL
  have hyL : L ≤ DLoc.eval (gridTime A B n (j + 1)) f := by
    by_contra! hh
    have hj₁ : j + 1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh⟩
    have := F.le_max' (j + 1) hj₁
    omega
  have hx : gridTime A B n j < s := by
    refine lt_of_not_ge (fun hh => (not_lt_of_ge ?_) hxL)
    rcases hh.eq_or_lt with he | hlt
    · rwa [← he]
    · exact hB _ ⟨hlt, (gridTime_mem (hAs.trans hsB) n hj.le).2⟩
  have hkj : k ≤ j := F.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hKL⟩)
  have hm : Monotone (gridTime A B n) :=
    (strictMono_nat_of_lt_succ (gridTime_lt (hAs.trans hsB) n)).monotone
  have hnear₁ : (s : ℝ) - η < (gridTime A B n j : ℝ) :=
    (le_max_right (A : ℝ) ((s : ℝ) - η)).trans_lt (ht.1.trans_le (htk.trans (hm hkj)))
  have hnear₂ : (gridTime A B n (j + 1) : ℝ) < (s : ℝ) + η := by
    linarith [gridTime_diff (hAs.trans hsB).le n j, show (gridTime A B n j : ℝ) < s from hx,
      hn.trans_le (min_le_right δ η)]
  exact ⟨j, hj, hx, hnear₁, hnear₂, hxL, hyL⟩

private theorem badLevelMesh_of_weakCrossing (f : DLoc) {R A B s : ℝ≥0} {l u : ℝ}
    (hAs : A < s) (hsB : s < B) :
    let L := windowMinimum l u (DLoc.restrict R f)
    DLoc.eval A f < L → L ≤ DLoc.eval s f → (∀ t ∈ Ioc s B, L ≤ DLoc.eval t f) →
    (∀ v < s, ∃ t ∈ Ioo v s, DLoc.eval t f < L) →
    (Function.leftLim f.1 s = L ∨ DLoc.eval s f = L) →
    badLevelMesh R l u A B f := by
  intro L hA hs hB hbelow hEq k
  let δ : ℝ := 1 / (k + 1 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hleft (p : ℝ) (hp : Function.leftLim f.1 s < p) :
      ∃ η > 0, ∀ t : ℝ≥0, t < s → (s : ℝ) - η < t → DLoc.eval t f < p := by
    obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
      ((f.2.tendsto_nhdsLT_leftLim s).eventually (eventually_lt_nhds hp))
    refine ⟨η, hη, fun t ht hnear' => hnear ⟨?_, ht⟩⟩
    change dist (t : ℝ) (s : ℝ) < η
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (show (t : ℝ) < s from ht))]
    linarith
  have hright (p : ℝ) (hp : DLoc.eval s f < p) :
      ∃ η > 0, ∀ t : ℝ≥0, s ≤ t → (t : ℝ) < (s : ℝ) + η → DLoc.eval t f < p := by
    obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
      ((continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous s)).tendsto.eventually
        (eventually_lt_nhds hp))
    refine ⟨η, hη, fun t ht hnear' => hnear ⟨?_, ht⟩⟩
    change dist (t : ℝ) (s : ℝ) < η
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from ht))]
    linarith
  rcases hEq with h|h
  · have hlower : L - δ < Function.leftLim f.1 s := by linarith
    obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
      ((f.2.tendsto_nhdsLT_leftLim s).eventually (eventually_gt_nhds hlower))
    filter_upwards [grid_close_crossing f hAs hsB hA hs hB hbelow hη] with n hn
    obtain ⟨j, hj, hxs, hxη, _, hxL, hyL⟩ := hn
    let x := gridTime A B n j
    have hxl : L - δ < DLoc.eval x f := hnear ⟨by
      change dist (x : ℝ) (s : ℝ) < η
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (show (x : ℝ) < s from hxs))]
      linarith, hxs⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
      mem_strip.mpr ⟨hxL.le, hyL, Or.inl (by linarith)⟩⟩
  · have hlam : Function.leftLim f.1 s ≤ L := by
      by_contra! h
      obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
        ((f.2.tendsto_nhdsLT_leftLim s).eventually (eventually_gt_nhds h))
      let v : ℝ≥0 := ⟨max 0 ((s : ℝ) - η), le_max_left (0 : ℝ) _⟩
      have hv : v < s := max_lt (A.2.trans_lt (show (A : ℝ) < s from hAs)) (sub_lt_self (s : ℝ) hη)
      obtain ⟨t, ht, htL⟩ := hbelow v hv
      have ht' : L < DLoc.eval t f := hnear ⟨by
        change dist (t : ℝ) (s : ℝ) < η
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (show (t : ℝ) < s from ht.2))]
        linarith [show max 0 ((s : ℝ) - η) < (t : ℝ) from ht.1, le_max_right 0 ((s : ℝ) - η)], ht.2⟩
      exact (not_lt_of_ge htL.le) ht'
    obtain ⟨η₁, hη₁, hnear₁⟩ := hleft (L + δ) (by linarith)
    obtain ⟨η₂, hη₂, hnear₂⟩ := hright (L + δ) (by linarith)
    filter_upwards [grid_close_crossing f hAs hsB hA hs hB hbelow (lt_min hη₁ hη₂)] with n hn
    obtain ⟨j, hj, hx, hxη, hyη, hxL, hyL⟩ := hn
    let y := gridTime A B n (j + 1)
    have hy' : DLoc.eval y f < L + δ := by
      rcases lt_or_ge y s with hys | hys
      · exact hnear₁ _ hys (by linarith [show (gridTime A B n j : ℝ) ≤ y from
          (gridTime_lt (hAs.trans hsB) n j).le, min_le_left η₁ η₂])
      · exact hnear₂ _ hys (by linarith [min_le_right η₁ η₂])
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
      mem_strip.mpr ⟨hxL.le, hyL, Or.inr (by linarith)⟩⟩


/-- Last-passage conditions at a level inside a compact window. The level is approached
from below on the left and is a lower bound for all path values on the right. -/
@[expose] def localUpcrossing (f : D 1 ℝ) (s : unitInterval) (A B L : ℝ) : Prop :=
  A < (s : ℝ) ∧ (s : ℝ) < B ∧
  (∀ t : unitInterval, s ≤ t → (t : ℝ) ≤ B → L ≤ f t) ∧
  ∀ v : ℝ, v < (s : ℝ) → ∃ t : unitInterval, v < (t : ℝ) ∧ t < s ∧ f t < L

/-- The strict-straddling condition for rational crossing windows separated from a window
whose infimum supplies the level. -/
@[expose] def strictRationalCrossings (f : D 1 ℝ) : Prop :=
  ∀ A B l u : ℚ, 0 ≤ A → A < B → B < 1 → 0 ≤ l → l ≤ u → u < 1 →
    (B < l ∨ u < A) →
    ∀ s : unitInterval, f (projIcc 0 1 zero_le_one (A : ℝ)) < windowMinimum l u f →
      localUpcrossing f s A B (windowMinimum l u f) →
        Function.leftLim f s < windowMinimum l u f ∧ windowMinimum l u f < f s

private theorem windowMinimum_extend {R : ℝ≥0} {l u : ℝ} (f : D 1 ℝ) (hR : R ≤ 1)
    (hu : u ≤ R) :
    windowMinimum l u (DLoc.restrict R (extendToDLoc 1 f)) = windowMinimum l u f := by
  let J := timeWindow (R : ℝ) l u
  let K := timeWindow 1 l u
  let e : J ≃ K :=
    { toFun := fun t => ⟨⟨t.1, t.1.2.1, t.1.2.2.trans hR⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1, t.1.2.1, t.2.2.trans hu⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (t : J) : DLoc.restrict R (extendToDLoc 1 f) t.1 = f (e t).1 :=
    extend_eval (T := 1) f (t.1.2.2.trans hR)
  unfold windowMinimum
  simp_rw [he]
  rw [← sInf_range, ← sInf_range]
  exact congrArg sInf (e.surjective.range_comp (fun t : K => f t.1))

/-- The bridge almost surely has only strict crossings at the infimum of a separated window. -/
theorem ae_bridge_strictRationalCrossings {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ f ∂ν.toMeasure, strictRationalCrossings f := by
  unfold strictRationalCrossings
  simp only [ae_all_iff]
  intro A B l u hA hAB hB hl hlu hu hsep
  let a' : ℝ≥0 := ⟨A, by exact_mod_cast hA⟩
  let b' : ℝ≥0 := ⟨B, by exact_mod_cast hA.trans hAB.le⟩
  let l' : ℝ≥0 := ⟨l, by exact_mod_cast hl⟩
  let u' : ℝ≥0 := ⟨u, by exact_mod_cast hl.trans hlu⟩
  let R := max b' u'
  have hAB' : a' < b' := show (A : ℝ) < B by exact_mod_cast hAB
  have hb' : b' < 1 := show (B : ℝ) < 1 by exact_mod_cast hB
  have hu' : u' < 1 := show (u : ℝ) < 1 by exact_mod_cast hu
  have hR : R < 1 := max_lt hb' hu'
  have huR : (u : ℝ) ≤ R := le_max_right _ _
  have hlam : ∀ᵐ f ∂ν.toMeasure, ¬ badLevelMesh R l u a' b' (extendToDLoc 1 f) := by
    rcases hsep with hsep | hsep
    · exact ae_bridge_not_badLevelMesh hν (a := b') (b := l') (right := true)
        (show (B : ℝ) < l by exact_mod_cast hsep) hAB' (le_max_left _ _) hR
        (by exact_mod_cast hl) (by exact_mod_cast hlu) huR le_rfl le_rfl
    · exact ae_bridge_not_badLevelMesh hν (a := u') (b := a') (right := false)
        (show (u : ℝ) < A by exact_mod_cast hsep) hAB' (le_max_left _ _) hR
        (by exact_mod_cast hl) (by exact_mod_cast hlu) huR le_rfl le_rfl
  filter_upwards [hlam] with f hf s hfa hs
  obtain ⟨hAs, hsB, hright, hleft⟩ := hs
  let t : ℝ≥0 := ⟨s, s.2.1⟩
  let g := extendToDLoc 1 f
  let L := windowMinimum l u (DLoc.restrict R g)
  have he : L = windowMinimum l u f := windowMinimum_extend f hR.le huR
  have hAs' : a' < t := hAs
  have hsB' : t < b' := hsB
  have hlL : Function.leftLim f s ≤ L := by
    rw [he]
    by_contra! h
    obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
      ((isCadlag f).tendsto_nhdsLT_leftLim s |>.eventually (eventually_gt_nhds h))
    obtain ⟨w, hw, hws, hfw⟩ := hleft ((s : ℝ) - η) (sub_lt_self _ hη)
    have hmem : w ∈ Metric.ball s η ∩ Iio s := by
      refine ⟨?_, hws⟩
      change dist (w : ℝ) (s : ℝ) < η
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (show (w : ℝ) < s from hws))]
      linarith
    exact (not_lt_of_ge hfw.le) (hnear hmem)
  have hrL : L ≤ f s := he.symm ▸ hright s le_rfl hsB.le
  by_contra! hn
  apply hf
  refine badLevelMesh_of_weakCrossing g hAs' hsB' ?_ ?_ ?_ ?_ ?_
  · have hau : a' ≤ 1 := (hAB'.le.trans hb'.le)
    change DLoc.eval a' (extendToDLoc 1 f) < L
    rw [extend_eval (T := 1) f hau, he]
    have heq : projIcc 0 1 zero_le_one (A : ℝ) = (⟨a', a'.2, hau⟩ : unitInterval) :=
      projIcc_of_mem _ ⟨a'.2, hau⟩
    exact heq ▸ hfa
  · rw [extend_eval (T := 1) f (show t ≤ 1 from s.2.2)]
    exact hrL
  · intro j hj
    change L ≤ DLoc.eval j (extendToDLoc 1 f)
    rw [extend_eval (T := 1) f (hj.2.trans hb'.le), he]
    exact hright _ hj.1.le hj.2
  · intro v hv
    obtain ⟨w, hvw, hwt, hw⟩ := hleft v hv
    refine ⟨⟨w, w.2.1⟩, ⟨hvw, hwt⟩, ?_⟩
    change DLoc.eval ⟨w, w.2.1⟩ (extendToDLoc 1 f) < L
    rw [extend_eval (T := 1) f (t := ⟨(w : ℝ), w.2.1⟩) w.2.2, he]
    exact hw
  · rw [leftLim_extend_at (T := 1) f (show t ≤ 1 from s.2.2) (zero_le.trans_lt hAs'),
      extend_eval (T := 1) f (show t ≤ 1 from s.2.2)]
    change Function.leftLim f s = L ∨ f s = L
    rw [← he] at hn
    by_cases h : Function.leftLim f s < L
    · exact Or.inr (le_antisymm (hn h) hrL)
    · exact Or.inl (le_antisymm hlL (le_of_not_gt h))


end

end MinimalFactorizationsLongCycle.Proofs.N4
