/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
public import MinimalFactorizationsLongCycle.StatementDefs.Trees

import BGW.Laminations.FactorizationBrownianRegime
import MinimalFactorizationsLongCycle.Proofs.MainTheoremAuxExtension
import MinimalFactorizationsLongCycle.Proofs.MainTheoremAuxSparse
import BGW.Laminations.FactorizationBrownianReductionsAuxLaw
import BGW.Laminations.TreeDissectionBridgeAux
import BGW.Laminations.FactorizationBrownianReductionsAuxComplement

/-!
# Theorem 1.3: zero and Brownian regimes

Convergence of the forest and dotted partition in the zero and Brownian regimes.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs

noncomputable section

private theorem coe_coded_finite {R : Set (unitInterval × unitInterval)} (hR : R.Finite) :
    (codedCompactsOfRelation R : Set ClosedDisk) =
      insert (boundaryPoint 0) (finiteChordCompact R hR : Set ClosedDisk) := by
  change closure (codedSet R) = _
  rw [(isCompact_codedSet_of_isClosed hR.isClosed).isClosed.closure_eq]
  have hzero : chord (0 : unitInterval) 0 = {boundaryPoint 0} := by
    ext z
    simp [chord, Subtype.ext_iff]
  rw [codedSet, hzero, Set.singleton_union]
  unfold finiteChordCompact
  split_ifs with h
  · rfl
  · have hR0 := Set.not_nonempty_iff_eq_empty.mp h
    simp [hR0]

private theorem fact_finite (n k : ℕ) (g : MinimalFactorization (finRotate n)) :
    (factorizationChordRelation n k g).Finite :=
  (Set.finite_range fun q : Fin n × Fin n => (labelTime q.1, labelTime q.2)).subset
    (by rintro p ⟨a, b, _, _, rfl⟩; exact ⟨(a, b), rfl⟩)

private theorem dotted_finite {n : ℕ} (P : NonCrossingPartition n) :
    (dottedChordRelation P).Finite :=
  (Set.finite_range fun i : Fin n =>
    (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))).subset
      (by rintro p ⟨i, _, rfl⟩; exact ⟨i, rfl⟩)

private theorem dist_le_of_insert {A B : NonemptyCompacts ClosedDisk} {z : ClosedDisk}
    (hB : (B : Set ClosedDisk) = insert z (A : Set ClosedDisk))
    {e : ℝ} (he : 0 ≤ e)
    (h : ∃ w ∈ A, dist z w ≤ e) : dist A B ≤ e := by
  rw [NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist he
  · intro w hw
    exact ⟨w, hB.symm ▸ Set.mem_insert_of_mem _ hw, by simpa⟩
  · intro w hw
    rw [hB, Set.mem_insert_iff] at hw
    rcases hw with rfl | hw
    · exact h
    · exact ⟨w, hw, by simpa⟩

private theorem nearby_boundary {e : ℝ} (he : 0 < e) :
    ∃ t : unitInterval, 0 < dist (boundaryPoint 0) (boundaryPoint t) ∧
      dist (boundaryPoint 0) (boundaryPoint t) < e / 2 := by
  let r := min (1 / 2 : ℝ) (e / (8 * Real.pi))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hrle : r ≤ 1 / 2 := min_le_left _ _
  let t : unitInterval := ⟨r, hr.le, by linarith⟩
  refine ⟨t, dist_pos.mpr ?_, ?_⟩
  · intro h
    have h' := ConditionedDissection.boundaryPoint_injOn_lt_one
      (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
      (show (t : ℝ) < 1 by change r < 1; linarith) h
    have heq : (0 : ℝ) = r := congrArg Subtype.val h'
    linarith
  · have h := AuxComplement.dist_boundaryPoint_le (0 : unitInterval) t
    change dist (boundaryPoint 0) (boundaryPoint t) ≤ 2 * Real.pi * |0 - r| at h
    rw [zero_sub, abs_neg, abs_of_pos hr] at h
    have hle : r * (8 * Real.pi) ≤ e :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith [Real.pi_pos]

private theorem dist_le_of_near_point {A B : NonemptyCompacts ClosedDisk}
    (hB : (B : Set ClosedDisk) = insert (boundaryPoint 0) (A : Set ClosedDisk))
    {e : ℝ} (he : 0 < e) {t : unitInterval}
    (ht : dist (boundaryPoint 0) (boundaryPoint t) < e / 2)
    (hBnear : Metric.infDist (boundaryPoint t) (B : Set ClosedDisk) <
      dist (boundaryPoint 0) (boundaryPoint t)) : dist A B ≤ e := by
  obtain ⟨y, hy, hty⟩ := (Metric.infDist_lt_iff B.nonempty).mp hBnear
  have hyne : y ≠ boundaryPoint 0 := by
    rintro rfl
    exact (lt_irrefl _) (by rwa [dist_comm] at hty)
  have hyA := (Set.mem_insert_iff.mp (hB ▸ hy)).resolve_left hyne
  exact dist_le_of_insert hB he.le
    ⟨y, hyA, (dist_triangle (boundaryPoint 0) (boundaryPoint t) y).trans (by linarith)⟩

/-- Theorem 1.3(i) (thm:cvlam), at zero. -/
theorem theorem1_3_i_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (L0Law.map fun L => (L, L))) :=
  N11.tendsto_forestPartitionLaw_zero K hK hKinf hscale

/-- Theorem 1.3(ii) (thm:cvlam). -/
theorem theorem1_3_ii (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hleft : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop)
    (hright : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop atTop) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (LinftyLaw.map fun L => (L, L))) := by
  have hlt : ∀ᶠ n in atTop, K n < n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have := (hK n hn).2
    omega
  have hright' : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / Real.sqrt n) atTop atTop := by
    refine hright.congr' ?_
    filter_upwards [hlt] with n hn
    rw [Nat.cast_sub hn.le]
  refine AuxLaw.tendsto_pmfLaw_of_open_close uniformFactorizationPMF
    (fun n g => (factorizationCompacts n (K n) g, dottedCompacts (prefixPartition n (K n) g)))
    (fun n g => (forestCompact n (K n) g, partitionCompact (prefixPartition n (K n) g)))
    _ ?_ (tendsto_prefixChordsAndDottedPartitionLaw_brownianRegime K hlt hleft hright')
  intro e he
  obtain ⟨t, ht0, ht⟩ := nearby_boundary he
  let d := dist (boundaryPoint 0) (boundaryPoint t)
  let V : Set (NonemptyCompacts ClosedDisk) :=
    {B | Metric.infDist (boundaryPoint t) (B : Set ClosedDisk) < d}
  have hV : IsOpen V := isOpen_lt (NonemptyCompacts.lipschitz_infDist_const _).continuous continuous_const
  refine ⟨V ×ˢ V, hV.prod hV, ?_, ?_⟩
  · change ∀ᵐ L ∂(brownianTriangulationLaw : Measure _).map (fun L => (L, L)),
      L ∈ V ×ˢ V
    have hdiag : Measurable (fun L : NonemptyCompacts ClosedDisk => (L, L)) :=
      measurable_id.prodMk measurable_id
    refine (ae_map_iff (μ := (brownianTriangulationLaw : Measure _))
      (p := fun L => L ∈ V ×ˢ V) hdiag.aemeasurable (hV.prod hV).measurableSet).2 ?_
    exact ae_brownianTriangulationLaw_isCodingExcursion.mono fun L ⟨f, _, hL⟩ => by
      have hmem : L ∈ V := by
        change Metric.infDist _ _ < d
        rw [hL, Metric.infDist_zero_of_mem (boundaryPoint_mem_continuousCompacts f t)]
        exact ht0
      exact ⟨hmem, hmem⟩
  · intro n g hg
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨dist_le_of_near_point (coe_coded_finite (fact_finite _ _ _)) he ht hg.1,
      dist_le_of_near_point (coe_coded_finite (dotted_finite _)) he ht hg.2⟩

private theorem pmfLaw_fst {β X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF β) (g : β → X × Y) :
    (AuxLaw.pmfLaw p g).map Prod.fst = AuxLaw.pmfLaw p (Prod.fst ∘ g) := by
  apply Subtype.ext
  change Measure.map Prod.fst (p.map g).toMeasure = (p.map (Prod.fst ∘ g)).toMeasure
  rw [PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp]

private theorem map_diag_fst (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk)) :
    (μ.map fun L => (L, L)).map Prod.fst = μ := by
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map (fun L => (L, L)) μ.toMeasure) = μ.toMeasure
  have hdiag : Measurable (fun L : NonemptyCompacts ClosedDisk => (L, L)) :=
    measurable_id.prodMk measurable_id
  rw [Measure.map_map measurable_fst hdiag]
  exact Measure.map_id

private theorem midpoint_limits :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ))
      atTop atTop := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / 3) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hl : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hs
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := Real.sq_sqrt hn0.le
    have hh : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
    rw [le_div_iff₀ (Real.sqrt_pos.2 hn0)]
    calc Real.sqrt (n : ℝ) / 3 * Real.sqrt (n : ℝ) = (n : ℝ) / 3 := by nlinarith
      _ ≤ ((n / 2 : ℕ) : ℝ) := by linarith
  refine ⟨hl, tendsto_atTop_mono' _ (Eventually.of_forall fun n => ?_) hl⟩
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  linarith

private theorem forestLaw_eq_pmfLaw (n k : ℕ) :
    forestLaw n k = AuxLaw.pmfLaw (uniformFactorizationPMF n) (forestCompact n k) :=
  pmfLaw_fst _ (fun g => (forestCompact n k g, partitionCompact (prefixPartition n k g)))

private theorem midpoint_coded_limit :
    Tendsto (fun n : ℕ => AuxLaw.pmfLaw (uniformFactorizationPMF n)
      (factorizationCompacts n (n / 2))) atTop (𝓝 LinftyLaw) := by
  have hlt : ∀ᶠ n : ℕ in atTop, n / 2 < n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    omega
  have hr : Tendsto (fun n : ℕ => ((n - n / 2 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop atTop :=
    midpoint_limits.2.congr fun n => by rw [Nat.cast_sub (show n / 2 ≤ n by omega)]
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_prefixChordsAndDottedPartitionLaw_brownianRegime (fun n => n / 2)
      hlt midpoint_limits.1 hr) continuous_fst
  rw [map_diag_fst] at h
  exact h.congr fun n => pmfLaw_fst _
    (fun g => (factorizationCompacts n (n / 2) g, dottedCompacts (prefixPartition n (n / 2) g)))

-- The midpoint comparison only needs convergence to a finite complementary ratio.
set_option linter.unusedVariables false in
/-- Theorem 1.3(iii) (thm:cvlam), for the forest marginal. -/
theorem theorem1_3_iii_forest (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun n => forestLaw n (K n)) atTop (𝓝 LinftyLaw) := by
  have hmid : ∀ᶠ n in atTop, n / 2 ≤ K n := by
    filter_upwards [hscale.eventually (gt_mem_nhds (show c < c + 1 by linarith)),
      tendsto_atTop.1 midpoint_limits.2 (c + 1), eventually_ge_atTop (2 : ℕ)] with n h₁ h₂ hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    have hh := (div_lt_div_iff_of_pos_right hs).mp (h₁.trans_le h₂)
    exact_mod_cast (show ((n / 2 : ℕ) : ℝ) ≤ (K n : ℝ) by linarith)
  have hlarge : Tendsto (fun n : ℕ => AuxLaw.pmfLaw (uniformFactorizationPMF n)
      (factorizationCompacts n (K n))) atTop (𝓝 LinftyLaw) := by
    refine (AuxLaw.tendsto_pmfLaw_of_open_close uniformFactorizationPMF
      (fun n => factorizationCompacts n (n / 2))
      (fun n => factorizationCompacts n (max (n / 2) (K n))) LinftyLaw ?_
      midpoint_coded_limit).congr' ?_
    · intro e he
      obtain ⟨U, hU, hcontains, hclose⟩ := N11.exists_open_forest_extension he
      refine ⟨U, hU, ?_, fun n g hg => hclose n (n / 2) _ g (le_max_left _ _) hg⟩
      exact ae_brownianTriangulationLaw_isCodingExcursion.mono
        (fun L ⟨f, hf, hL⟩ => hL.symm ▸ hcontains f hf)
    · filter_upwards [hmid] with n hn
      rw [max_eq_right hn]
  have h := AuxLaw.tendsto_pmfLaw_of_open_close uniformFactorizationPMF
    (fun n => factorizationCompacts n (K n)) (fun n => forestCompact n (K n))
    LinftyLaw ?_ hlarge
  · exact h.congr fun n => (forestLaw_eq_pmfLaw n (K n)).symm
  · intro e he
    obtain ⟨t, ht0, ht⟩ := nearby_boundary he
    let V : Set (NonemptyCompacts ClosedDisk) :=
      {B | Metric.infDist (boundaryPoint t) (B : Set ClosedDisk) <
        dist (boundaryPoint 0) (boundaryPoint t)}
    refine ⟨V, isOpen_lt (NonemptyCompacts.lipschitz_infDist_const _).continuous continuous_const,
      ?_, fun n g hg => dist_le_of_near_point (coe_coded_finite (fact_finite _ _ _)) he ht hg⟩
    refine ae_brownianTriangulationLaw_isCodingExcursion.mono fun L ⟨f, _, hL⟩ => ?_
    change Metric.infDist _ _ < _
    rw [hL, Metric.infDist_zero_of_mem (boundaryPoint_mem_continuousCompacts f t)]
    exact ht0

end

end MinimalFactorizationsLongCycle.Proofs
