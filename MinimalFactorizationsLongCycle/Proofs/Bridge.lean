/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.LevyLaw
import BGW.StableTrees.BridgeProjective
import BGW.Skorokhod.Prefix

/-!
# The inverse-Gaussian bridge

-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MinimalFactorizationsLongCycle.Proofs

noncomputable section

namespace Bridge

private def time {a : ℝ} (q : Icc (0 : ℝ) a) : ℝ≥0 := ⟨q.1, q.2.1⟩

private def endpoint (a : ℝ≥0) : Icc (0 : ℝ) (a : ℝ) := ⟨a, a.2, le_rfl⟩

private def increment (a b : ℝ≥0) (f : DLoc) := DLoc.eval b f - DLoc.eval a f

private theorem measurable_increment (a b : ℝ≥0) : Measurable (increment a b) :=
  (DLoc.measurable_eval b).sub (DLoc.measurable_eval a)

private theorem ae_start {c : ℝ} {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ) :
    ∀ᵐ f ∂μ.toMeasure, DLoc.eval 0 f = 0 := by
  have hs : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton _
  rw [← ae_map_iff (DLoc.measurable_eval 0).aemeasurable hs, hμ.2.1, ae_dirac_iff hs]

private theorem indep_finite_prefix {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a ≤ b)
    (s : Finset (Icc (0 : ℝ) (a : ℝ))) :
    IndepFun (fun f : DLoc => fun q : s => DLoc.eval (time q.1) f)
      (increment a b) μ.toMeasure := by
  classical
  let z : Icc (0 : ℝ) (a : ℝ) := ⟨0, le_rfl, a.2⟩
  let r := insert z (insert (endpoint a) s)
  let k := r.card - 1
  have hr : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  have hk : r.card = k + 1 := by dsimp only [k]; omega
  let e : Fin (k + 1) ≃o r := r.orderIsoOfFin hk
  let v (j : Fin (k + 1)) := time (e j).1
  have hv : Monotone v := e.monotone
  have hv0 : v 0 = 0 := by
    let iz : r := ⟨z, Finset.mem_insert_self _ _⟩
    have h := hv (Fin.zero_le (e.symm iz))
    have he : v (e.symm iz) = 0 := congrArg (fun q : r => time q.1) (e.apply_symm_apply iz)
    exact le_antisymm (h.trans he.le) zero_le
  have hva : v (Fin.last k) = a := by
    let ia : r := ⟨endpoint a, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have h := hv (Fin.le_last (e.symm ia))
    have he : v (e.symm ia) = a := congrArg (fun q : r => time q.1) (e.apply_symm_apply ia)
    exact le_antisymm (e (Fin.last k)).1.2.2 (he.ge.trans h)
  let w : Fin (k + 2) → ℝ≥0 := Fin.snoc v b
  have hw : Monotone w := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      rw [show w (Fin.last (k + 1)) = b by simp [w]]
      induction i using Fin.lastCases with
      | last => simp [w]
      | cast i =>
        rw [show w i.castSucc = v i by simp [w]]
        exact ((e i).1.2.2 : v i ≤ a).trans hab
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
      | cast i =>
        simpa [w] using hv (Fin.castSucc_le_castSucc_iff.mp hij)
  let inc (i : Fin (k + 1)) (f : DLoc) := increment (w i.castSucc) (w i.succ) f
  have hind : iIndepFun inc μ.toMeasure := hμ.2.2.1 (k + 1) w hw
  let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
  let U : Finset (Fin (k + 1)) := {Fin.last k}
  have hdis : Disjoint S U := by simp [S, U]
  have h := hind.indepFun_finset S U hdis (fun i => measurable_increment _ _)
  let idx (q : s) := e.symm ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem q.2)⟩
  let extend (x : S → ℝ) (j : ℕ) :=
    if hj : j < k then x ⟨⟨j, by omega⟩, by simp [S, Fin.ext_iff, Nat.ne_of_lt hj]⟩ else 0
  let recon (x : S → ℝ) (q : s) :=
    ∑ j ∈ Finset.range (idx q).val, extend x j
  have hrec : Measurable recon := Measurable.of_eval fun _ => by
    apply Finset.measurable_sum
    intro j _
    dsimp only [extend]
    split <;> fun_prop
  let get (x : U → ℝ) := x ⟨Fin.last k, by simp [U]⟩
  have hget : Measurable get := measurable_pi_apply _
  have hleft : (recon ∘ fun f (i : S) => inc i f) =ᵐ[μ.toMeasure]
      (fun f (q : s) => DLoc.eval (time q.1) f) := by
    filter_upwards [ae_start hμ] with f hf
    funext q
    let g (j : ℕ) := DLoc.eval (v ⟨min j k, by omega⟩) f
    have hg (j : ℕ) (hj : j ≤ k) : g j = DLoc.eval (v ⟨j, by omega⟩) f :=
      congrArg (fun i => DLoc.eval (v i) f) (Fin.ext (min_eq_left hj))
    have hidx : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
    have hend : v (idx q) = time q.1 :=
      congrArg (fun u : r => time u.1) (e.apply_symm_apply _)
    change recon (fun i : S => inc i f) q = _
    have hs : recon (fun i : S => inc i f) q =
        ∑ j ∈ Finset.range (idx q).val, (g (j + 1) - g j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hg _ (by omega), hg _ (by omega)]
      simp only [extend, dite_eq_left (show j < k by omega), inc, increment]
      let u : Fin k := ⟨j, by omega⟩
      change DLoc.eval (w u.castSucc.succ) f - DLoc.eval (w u.castSucc.castSucc) f =
        DLoc.eval (v u.succ) f - DLoc.eval (v u.castSucc) f
      have he : u.castSucc.succ = u.succ.castSucc := Fin.ext rfl
      have h₁ : w u.castSucc.succ = v u.succ :=
        (congrArg w he).trans (@Fin.snoc_castSucc (k + 1) (fun _ => ℝ≥0) b v u.succ)
      have h₂ : w u.castSucc.castSucc = v u.castSucc := @Fin.snoc_castSucc (k + 1) (fun _ => ℝ≥0) b v u.castSucc
      rw [h₁, h₂]
    rw [hs, Finset.sum_range_sub, hg _ hidx, hg 0 (Nat.zero_le k), hend]
    change DLoc.eval (time q.1) f - DLoc.eval (v 0) f = _
    rw [hv0, hf, sub_zero]
  have hright : get ∘ (fun f (i : U) => inc i f) = increment a b := by
    funext f
    change increment (w (Fin.last k).castSucc) (w (Fin.last k).succ) f = _
    rw [Fin.succ_last, show w (Fin.last (k + 1)) = b by simp [w],
      show w (Fin.last k).castSucc = v (Fin.last k) by simp [w], hva]
  exact (h.comp hrec hget).congr hleft (Eventually.of_forall (congrFun hright))

private theorem indep_prefix_increment {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a ≤ b) :
    IndepFun (DLoc.restrict a) (increment a b) μ.toMeasure := by
  classical
  let A := Icc (0 : ℝ) (a : ℝ)
  let ev (s : Finset A) (f : DLoc) (q : s) := DLoc.eval (time q.1) f
  let m (s : Finset A) := MeasurableSpace.comap (ev s) inferInstance
  have hm (s : Finset A) : Measurable (ev s) :=
    Measurable.of_eval fun _ => DLoc.measurable_eval _
  have hmono : Monotone m := by
    intro s t hst
    change MeasurableSpace.comap (ev s) inferInstance ≤ MeasurableSpace.comap (ev t) inferInstance
    rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
    exact iSup_le fun q => le_iSup_of_le (⟨q.1, hst q.2⟩ : t) le_rfl
  have hsup : (inferInstance : MeasurableSpace (D (a : ℝ) ℝ)).comap (DLoc.restrict a) =
      ⨆ s : Finset A, m s := by
    rw [measurableSpace_eq_iSup_comap_eval (T := (a : ℝ)) (E := ℝ)
      (S := univ) dense_univ a.2 (mem_univ _)]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Set.mem_univ, iSup_true]
    apply le_antisymm
    · apply iSup_le
      intro q
      refine le_iSup_of_le {q} ?_
      change _ ≤ MeasurableSpace.comap (ev {q}) inferInstance
      rw [MeasurableSpace.comap_process_pi]
      exact le_iSup_of_le (⟨q, Finset.mem_singleton_self _⟩ : ({q} : Finset A)) le_rfl
    · apply iSup_le
      intro s
      change MeasurableSpace.comap (ev s) inferInstance ≤ _
      rw [MeasurableSpace.comap_process_pi]
      exact iSup_le fun q => le_iSup_of_le q.1 le_rfl
  apply (IndepFun_iff_Indep _ _ _).mpr
  change Indep ((inferInstance : MeasurableSpace (D (a : ℝ) ℝ)).comap (DLoc.restrict a))
    (MeasurableSpace.comap (increment a b) inferInstance) _
  rw [hsup]
  exact indep_iSup_of_directed_le
    (fun s => (IndepFun_iff_Indep _ _ _).mp (indep_finite_prefix hμ hab s))
    (fun s => (hm s).comap_le) (measurable_increment a b).comap_le hmono.directed_le

private def weight (c : ℝ) (a : ℝ≥0) (x : ℝ) :=
  igDensity c (1 - (a : ℝ)) (-x) / igDensity c 1 0

private theorem weight_nonneg {c : ℝ} (hc : 0 < c) (a : ℝ≥0) (x : ℝ) :
    0 ≤ weight c a x :=
  div_nonneg (LevyLaw.density_nonneg _ _ _) (LevyLaw.density_one_zero_pos hc).le

private theorem measurable_weight (c : ℝ) (a : ℝ≥0) : Measurable (weight c a) :=
  ((LevyLaw.measurable_density c (1 - a)).comp measurable_neg).div_const _

private theorem measurable_pathWeight (c : ℝ) (a : ℝ≥0) :
    Measurable (fun f => ENNReal.ofReal (weight c a (DLoc.eval a f))) :=
  ((measurable_weight c a).comp (DLoc.measurable_eval a)).ennreal_ofReal


private theorem weight_convolution {c : ℝ} (hc : 0 < c) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b < 1) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (weight c b (x + y)) ∂(LevyLaw.marginal c hc (b - a) : Measure ℝ)) =
      ENNReal.ofReal (weight c a x) := by
  let μ : Measure ℝ := LevyLaw.marginal c hc (b - a)
  have ht : 0 < (1 - b : ℝ≥0) := tsub_pos_of_lt hb
  have ht' : 0 < 1 - (b : ℝ) := sub_pos.mpr hb
  obtain ⟨C, hC, hbound⟩ := LevyLaw.exists_uniform_density_bound (b := 1 - (b : ℝ)) hc ht'
  have he (y : ℝ) : weight c b (x + y) =
      igDensity c (1 - b : ℝ≥0) (-x - y) / igDensity c 1 0 := by
    rw [weight, NNReal.coe_sub hb.le, NNReal.coe_one, neg_add_rev, add_comm (-y), sub_eq_add_neg (-x)]
  have hi : Integrable (fun y => weight c b (x + y)) μ := by
    refine (integrable_const (C / igDensity c 1 0)).mono'
      ((measurable_weight c b).comp (by fun_prop)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hc b _), he,
        NNReal.coe_sub hb.le, NNReal.coe_one]
      exact div_le_div_of_nonneg_right (hbound _ ⟨le_rfl, le_rfl⟩ _) (LevyLaw.density_one_zero_pos hc).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => weight_nonneg hc b _)]
  simp_rw [he]
  rw [integral_div, LevyLaw.density_convolution hc (b - a) ht (-x), weight]
  have ha : a ≤ 1 := hab.trans hb.le
  rw [NNReal.coe_add, NNReal.coe_sub hab, NNReal.coe_sub hb.le, NNReal.coe_one]
  congr 3
  ring

private def tilted (c : ℝ) (hc : 0 < c) (a : ℝ≥0) : Measure DLoc :=
  (LevyLaw.law c hc).toMeasure.withDensity
    (fun f => ENNReal.ofReal (weight c a (DLoc.eval a f)))

private theorem isProb_tilted {c : ℝ} (hc : 0 < c) {a : ℝ≥0} (ha : a < 1) :
    IsProbabilityMeasure (tilted c hc a) := by
  constructor
  unfold tilted
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← lintegral_map (measurable_weight c a).ennreal_ofReal (DLoc.measurable_eval a),
    LevyLaw.map_eval_eq_marginal (LevyLaw.isLaw hc)]
  have he := weight_convolution hc (zero_le : 0 ≤ a) ha 0
  simpa [weight, (LevyLaw.density_one_zero_pos hc).ne'] using he

private def prefixLaw (c : ℝ) (hc : 0 < c) (a : ℝ≥0) (ha : a < 1) :
    ProbabilityMeasure (D (a : ℝ) ℝ) :=
  letI : IsProbabilityMeasure (tilted c hc a) := isProb_tilted hc ha
  ⟨(tilted c hc a).map (DLoc.restrict a), inferInstance⟩

private theorem prefix_eval {c : ℝ} (hc : 0 < c) {a : ℝ≥0} (ha : a < 1)
    {F : D (a : ℝ) ℝ → ℝ} (hF : Measurable F) :
    (∫ f, F f ∂(prefixLaw c hc a ha : Measure (D (a : ℝ) ℝ))) =
      ∫ f, F (DLoc.restrict a f) * weight c a (DLoc.eval a f) ∂(LevyLaw.law c hc).toMeasure := by
  change (∫ f, F f ∂(tilted c hc a).map (DLoc.restrict a)) = _
  rw [integral_map (DLoc.measurable_restrict a).aemeasurable hF.aestronglyMeasurable, tilted,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_pathWeight c a)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_nonneg hc a _), smul_eq_mul, mul_comm]

private theorem prefix_compatible {c : ℝ} (hc : 0 < c) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b < 1) :
    (prefixLaw c hc b hb).map (restrict (show (a : ℝ) ≤ b from hab)) =
      prefixLaw c hc a (hab.trans_lt hb) := by
  let μ := (LevyLaw.law c hc).toMeasure
  let R := DLoc.restrict a
  let Y := increment a b
  let ν : Measure ℝ := LevyLaw.marginal c hc (b - a)
  have hR : Measurable R := DLoc.measurable_restrict a
  have hY : Measurable Y := measurable_increment a b
  have hμ := LevyLaw.isLaw hc
  have hind := (indep_prefix_increment hμ hab).map_prod_eq_prod_map_map
    hR.aemeasurable hY.aemeasurable
  have hYlaw : μ.map Y = ν :=
    (hμ.2.2.2.1 a b hab).trans (LevyLaw.map_eval_eq_marginal hμ _)
  rw [hYlaw] at hind
  apply ProbabilityMeasure.toMeasure_injective
  change ((tilted c hc b).map (DLoc.restrict b)).map (restrict (show (a : ℝ) ≤ b from hab)) =
    (tilted c hc a).map R
  rw [Measure.map_map (BGW.Skorokhod.measurable_restrict _) (DLoc.measurable_restrict b)]
  change (tilted c hc b).map R = (tilted c hc a).map R
  ext S hS
  let j : D (a : ℝ) ℝ → ℝ≥0∞ := S.indicator 1
  have hj : Measurable j := measurable_const.indicator hS
  have htest (ρ : Measure (D (a : ℝ) ℝ)) : (∫⁻ z, j z ∂ρ) = ρ S := by
    simp [j, lintegral_indicator hS]
  have hjR : Measurable (fun f => j (R f)) := hj.comp hR
  rw [← htest, ← htest, lintegral_map hj hR, lintegral_map hj hR, tilted, tilted,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pathWeight c b) hjR,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pathWeight c a) hjR]
  let F (p : D (a : ℝ) ℝ × ℝ) :=
    ENNReal.ofReal (weight c b (p.1 (endpoint a) + p.2)) * j p.1
  have hF : Measurable F :=
    (((measurable_weight c b).comp (((measurable_eval (endpoint a)).comp measurable_fst).add
      measurable_snd)).ennreal_ofReal).mul (hj.comp measurable_fst)
  have hEq (f : DLoc) : (R f) (endpoint a) + Y f = DLoc.eval b f := by
    change DLoc.eval a f + (DLoc.eval b f - DLoc.eval a f) = _
    ring
  calc
    _ = ∫⁻ f, F (R f, Y f) ∂μ := by simp only [F, hEq]; rfl
    _ = ∫⁻ p, F p ∂(μ.map R).prod ν := by rw [← hind, lintegral_map hF (hR.prodMk hY)]
    _ = ∫⁻ f, ENNReal.ofReal (weight c a (DLoc.eval a f)) * j (R f) ∂μ := by
      rw [lintegral_prod _ hF.aemeasurable]
      have hme : Measurable (fun p : D (a : ℝ) ℝ =>
           ENNReal.ofReal (weight c a (p (endpoint a))) * j p) :=
        (((measurable_weight c a).comp (measurable_eval (endpoint a))).ennreal_ofReal).mul hj
      change _ = ∫⁻ f, ENNReal.ofReal (weight c a ((R f) (endpoint a))) * j (R f) ∂μ
      rw [← lintegral_map hme hR]
      apply lintegral_congr
      intro p
      have hw : Measurable (fun y => ENNReal.ofReal (weight c b (p (endpoint a) + y))) :=
        ((measurable_weight c b).comp (measurable_const.add measurable_id)).ennreal_ofReal
      dsimp only [F]
      rw [lintegral_mul_const _ hw, weight_convolution hc hab hb]

open BGW.StableTrees

private def horizon (n : ℕ) : ℝ≥0 := ⟨bridgeHorizon n, (bridgeHorizon_pos n).le⟩

private theorem horizon_lt_one (n : ℕ) : horizon n < 1 := bridgeHorizon_lt_one n

private theorem horizon_tendsto : Tendsto bridgeHorizon atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1)
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.comp (tendsto_add_atTop_nat 1))

private theorem exists_openLaw {c : ℝ} (hc : 0 < c) : ∃ Q : ProbabilityMeasure BridgeOpen,
    ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure := by
  exact (exists_unique_compatiblePathLaw bridgeHorizon strictMono_bridgeHorizon bridgeHorizon_pos
    (fun n => prefixLaw c hc (horizon n) (horizon_lt_one n))
    (fun n => prefix_compatible hc (a := horizon n)
      (show horizon n ≤ horizon (n + 1) from strictMono_bridgeHorizon.monotone (Nat.le_succ n))
      (horizon_lt_one (n + 1)))).exists

private theorem ae_increment_nonneg {c : ℝ} (hc : 0 < c) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ f ∂(LevyLaw.law c hc).toMeasure,
      DLoc.eval s f + c * (s : ℝ) ≤ DLoc.eval t f + c * (t : ℝ) := by
  rcases hst.eq_or_lt with rfl | hst'
  · exact Eventually.of_forall fun _ => le_rfl
  have hμ := LevyLaw.isLaw hc
  let d := t - s
  have hd : 0 < d := tsub_pos_of_lt hst'
  have hs : MeasurableSet {x : ℝ | 0 ≤ x + c * (d : ℝ)} :=
    measurableSet_le measurable_const (by fun_prop)
  have hm : ∀ᵐ x ∂(LevyLaw.marginal c hc d : Measure ℝ), 0 ≤ x + c * (d : ℝ) := by
    rw [LevyLaw.marginal_density hc hd, ae_iff]
    change (volume.withDensity (fun x => ENNReal.ofReal (igDensity c d x)))
      {x | 0 ≤ x + c * (d : ℝ)}ᶜ = 0
    rw [withDensity_apply _ hs.compl]
    apply setLIntegral_eq_zero hs.compl
    intro x hx
    change ¬ (0 ≤ x + c * (d : ℝ)) at hx
    change ENNReal.ofReal (igDensity c d x) = 0
    rw [LevyLaw.density_eq_zero (lt_of_not_ge hx).le, ENNReal.ofReal_zero]
  have hae : ∀ᵐ x ∂(LevyLaw.law c hc).toMeasure.map (increment s t),
      0 ≤ x + c * (d : ℝ) := by
    change ∀ᵐ x ∂(LevyLaw.law c hc).toMeasure.map
      (fun f => DLoc.eval t f - DLoc.eval s f), 0 ≤ x + c * (d : ℝ)
    rw [hμ.2.2.2.1 s t hst, LevyLaw.map_eval_eq_marginal hμ]
    exact hm
  filter_upwards [(ae_map_iff (measurable_increment s t).aemeasurable hs).mp hae] with f hf
  dsimp only [increment, d] at hf
  rw [NNReal.coe_sub hst] at hf
  linarith

private theorem ae_tilted_upper {c : ℝ} (hc : 0 < c) (a : ℝ≥0) :
    ∀ᵐ f ∂tilted c hc a, DLoc.eval a f + c * (a : ℝ) ≤ c := by
  have hS : MeasurableSet {f : DLoc | DLoc.eval a f + c * (a : ℝ) ≤ c} :=
    measurableSet_le ((DLoc.measurable_eval a).add measurable_const) measurable_const
  rw [tilted, ae_iff]
  change ((LevyLaw.law c hc).toMeasure.withDensity
    (fun f => ENNReal.ofReal (weight c a (DLoc.eval a f))))
    {f | DLoc.eval a f + c * (a : ℝ) ≤ c}ᶜ = 0
  rw [withDensity_apply _ hS.compl]
  apply setLIntegral_eq_zero hS.compl
  intro f hf
  change ¬ (DLoc.eval a f + c * (a : ℝ) ≤ c) at hf
  change ENNReal.ofReal (igDensity c (1 - (a : ℝ)) (-DLoc.eval a f) / igDensity c 1 0) = 0
  have he : -DLoc.eval a f + c * (1 - (a : ℝ)) ≤ 0 := by nlinarith [lt_of_not_ge hf]
  rw [LevyLaw.density_eq_zero he, zero_div, ENNReal.ofReal_zero]

private theorem open_upper {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure) :
    ∀ᵐ f ∂Q.toMeasure, ∀ n, f.eval (bridgeHorizon n) + c * bridgeHorizon n ≤ c := by
  rw [ae_all_iff]
  intro n
  let a := horizon n
  let z := endpoint a
  have hs : MeasurableSet {f : D (a : ℝ) ℝ | f z + c * (a : ℝ) ≤ c} :=
    measurableSet_le ((measurable_eval z).add measurable_const) measurable_const
  have hpre : ∀ᵐ f ∂(prefixLaw c hc a (horizon_lt_one n)).toMeasure, f z + c * (a : ℝ) ≤ c :=
    (ae_map_iff (DLoc.measurable_restrict a).aemeasurable hs).mpr (ae_tilted_upper hc a)
  have hq : ∀ᵐ f ∂Q.toMeasure.map (CompatiblePaths.coord n), f z + c * (a : ℝ) ≤ c := by
    rw [hQ n]
    exact hpre
  filter_upwards [(ae_map_iff (CompatiblePaths.measurable_coord _ _ n).aemeasurable hs).mp hq]
    with f hf
  change f.eval (z : ℝ) + c * (a : ℝ) ≤ c
  rw [BridgeOpen.eval_eq_coord f n z]
  exact hf

private theorem open_order {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    ∀ᵐ f ∂Q.toMeasure, f.eval s + c * s ≤ f.eval t + c * t := by
  obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge ht
  let u : Icc (0 : ℝ) (bridgeHorizon n) := ⟨s, hs, hst.trans hn⟩
  let v : Icc (0 : ℝ) (bridgeHorizon n) := ⟨t, hs.trans hst, hn⟩
  have hm : MeasurableSet {f : D (bridgeHorizon n) ℝ | f u + c * s ≤ f v + c * t} :=
    measurableSet_le ((measurable_eval u).add measurable_const)
      ((measurable_eval v).add measurable_const)
  have hh : ∀ᵐ f ∂tilted c hc (horizon n),
      DLoc.eval (time u) f + c * s ≤ DLoc.eval (time v) f + c * t :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_increment_nonneg hc (s := time u)
      (t := time v) hst)
  have hp : ∀ᵐ f ∂Q.toMeasure.map (CompatiblePaths.coord n), f u + c * s ≤ f v + c * t := by
    rw [hQ n]
    exact (ae_map_iff (DLoc.measurable_restrict (horizon n)).aemeasurable hm).mpr hh
  filter_upwards [(ae_map_iff (CompatiblePaths.measurable_coord _ _ n).aemeasurable hm).mp hp]
    with f hf
  change f.eval (u : ℝ) + c * s ≤ f.eval (v : ℝ) + c * t
  rw [BridgeOpen.eval_eq_coord f n u, BridgeOpen.eval_eq_coord f n v]
  exact hf

private theorem open_right (f : BridgeOpen) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto f.eval (𝓝[>] t) (𝓝 (f.eval t)) := by
  obtain ⟨m, hm⟩ := exists_bridgeHorizon_ge ht.2
  let n := m + 1
  have hn : t < bridgeHorizon n := hm.trans_lt (strictMono_bridgeHorizon (Nat.lt_succ_self m))
  let p := projIcc 0 (bridgeHorizon n) (bridgeHorizon_pos n).le
  have hpt : p t = ⟨t, ht.1.le, hn.le⟩ := projIcc_of_mem (bridgeHorizon_pos n).le ⟨ht.1.le, hn.le⟩
  have hp : Tendsto p (𝓝[>] t) (𝓝[>] (p t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_projIcc.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hn] with s hs
    rw [hpt, show p s = ⟨s, ht.1.le.trans hs.1.le, hs.2.le⟩ from
      projIcc_of_mem (bridgeHorizon_pos n).le ⟨ht.1.le.trans hs.1.le, hs.2.le⟩]
    exact hs.1
  have hfun : f.eval =ᶠ[𝓝[>] t] fun s => f.1 n (p s) := by
    filter_upwards [Ioo_mem_nhdsGT hn] with s hs
    rw [show p s = ⟨s, ht.1.le.trans hs.1.le, hs.2.le⟩ from
      projIcc_of_mem (bridgeHorizon_pos n).le ⟨ht.1.le.trans hs.1.le, hs.2.le⟩]
    exact BridgeOpen.eval_eq_coord f n ⟨s, ht.1.le.trans hs.1.le, hs.2.le⟩
  rw [hpt] at hp
  rw [BridgeOpen.eval_eq_coord f n ⟨t, ht.1.le, hn.le⟩]
  have hr : Tendsto (f.1 n : Icc (0 : ℝ) (bridgeHorizon n) → ℝ)
      (𝓝[>] ⟨t, ht.1.le, hn.le⟩) (𝓝 (f.1 n ⟨t, ht.1.le, hn.le⟩)) :=
    (isCadlag (f.1 n)).isRightContinuous _
  exact (tendsto_congr' hfun).mpr (hr.comp hp)

private theorem open_mono {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure) :
    ∀ᵐ f ∂Q.toMeasure, MonotoneOn (fun s => f.eval s + c * s) (Ioo (0 : ℝ) 1) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let : Countable S := hSc
  have hae (s t : S) : ∀ᵐ f ∂Q.toMeasure,
      0 ≤ (s : ℝ) → (s : ℝ) ≤ (t : ℝ) → (t : ℝ) < 1 →
        f.eval s + c * (s : ℝ) ≤ f.eval t + c * (t : ℝ) := by
    by_cases h : 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 1
    · filter_upwards [open_order hc hQ h.1 h.2.1 h.2.2] with f hf
      exact fun _ _ _ => hf
    · exact Eventually.of_forall fun _ hs hst ht => (h ⟨hs, hst, ht⟩).elim
  have ha := ae_all_iff.mpr fun s => ae_all_iff.mpr (hae s)
  filter_upwards [ha] with f hf
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  obtain ⟨u, _, hu, hul⟩ := hSd.exists_seq_strictAnti_tendsto_of_lt hst
  obtain ⟨v, _, hv, hvl⟩ := hSd.exists_seq_strictAnti_tendsto_of_lt ht.2
  have hul' : Tendsto u atTop (𝓝[>] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hul, Eventually.of_forall fun n => (hu n).1.1⟩
  have hvl' : Tendsto v atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hvl, Eventually.of_forall fun n => (hv n).1.1⟩
  have hlim (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun y => f.eval y + c * y) (𝓝[>] x) (𝓝 (f.eval x + c * x)) :=
    (open_right f hx).add (tendsto_const_nhds.mul nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto ((hlim s hs).comp hul') ((hlim t ht).comp hvl')
  exact Eventually.of_forall fun n => hf ⟨u n, (hu n).2⟩ ⟨v n, (hv n).2⟩
    (hs.1.le.trans (hu n).1.1.le) ((hu n).1.2.le.trans (hv n).1.1.le) (hv n).1.2

private def terminalTest : ℝ →ᵇ ℝ where
  toFun x := min |x| 1
  continuous_toFun := continuous_abs.min continuous_const
  map_bounded' := ⟨1, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hn (z : ℝ) : 0 ≤ min |z| 1 := le_min (abs_nonneg _) zero_le_one
    have hu (z : ℝ) : min |z| 1 ≤ 1 := min_le_right _ _
    constructor <;> linarith [hn x, hn y, hu x, hu y]⟩

private theorem terminalTest_nonneg (x : ℝ) : 0 ≤ terminalTest x :=
  le_min (abs_nonneg _) zero_le_one

private theorem terminalTest_le (x : ℝ) : terminalTest x ≤ 1 := min_le_right _ _

private theorem terminalTest_eq_zero {x : ℝ} (h : terminalTest x = 0) : x = 0 := by
  change min |x| 1 = 0 at h
  rcases min_choice |x| (1 : ℝ) with h' | h'
  · exact abs_eq_zero.mp (h'.symm.trans h)
  · linarith

private theorem marginal_integral {c : ℝ} (hc : 0 < c) {a : ℝ≥0} (ha : 0 < a) (F : ℝ → ℝ) :
    (∫ x, F x ∂(LevyLaw.marginal c hc a : Measure ℝ)) =
      ∫ x, igDensity c a x * F x := by
  have hm : Measurable (fun x => ENNReal.ofReal (igDensity c a x)) :=
    (LevyLaw.measurable_density c a).ennreal_ofReal
  rw [LevyLaw.marginal_density hc ha, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (LevyLaw.density_nonneg c a _)]

private theorem open_test_symmetry {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure) (n : ℕ) :
    (∫ f, terminalTest (f.eval (bridgeHorizon n)) ∂Q.toMeasure) =
      ∫ x, terminalTest x * weight c (1 - horizon n) x
        ∂(LevyLaw.marginal c hc (1 - horizon n) : Measure ℝ) := by
  let a := horizon n
  let T (f : D (a : ℝ) ℝ) := terminalTest (f (endpoint a))
  have hT : Measurable T := terminalTest.continuous.measurable.comp (measurable_eval _)
  have heval : (fun f : BridgeOpen => terminalTest (f.eval (bridgeHorizon n))) =
      fun f => T (CompatiblePaths.coord n f) := by
    funext f
    exact congrArg terminalTest (BridgeOpen.eval_eq_coord f n (endpoint a))
  have hμ := LevyLaw.isLaw hc
  have hm := integral_map (μ := Q.toMeasure) (φ := CompatiblePaths.coord n)
    (f := T) (CompatiblePaths.measurable_coord _ _ n).aemeasurable hT.aestronglyMeasurable
  rw [heval, ← hm, hQ]
  change (∫ y, T y ∂(prefixLaw c hc a (horizon_lt_one n)).toMeasure) = _
  rw [prefix_eval hc (horizon_lt_one n) hT]
  have hw : Measurable (fun x : ℝ => terminalTest x * weight c a x) :=
    terminalTest.continuous.measurable.mul (measurable_weight c a)
  change (∫ f, terminalTest (DLoc.eval a f) * weight c a (DLoc.eval a f)
    ∂(LevyLaw.law c hc).toMeasure) = _
  rw [← integral_map (DLoc.measurable_eval a).aemeasurable hw.aestronglyMeasurable,
    LevyLaw.map_eval_eq_marginal hμ, marginal_integral hc (bridgeHorizon_pos n),
    marginal_integral hc (tsub_pos_of_lt (horizon_lt_one n))]
  let F (x : ℝ) :=
    igDensity c (1 - a : ℝ≥0) x * (terminalTest x * weight c (1 - a) x)
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding F]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have ha : a ≤ 1 := (horizon_lt_one n).le
  change igDensity c a x * (terminalTest x * weight c a x) = F (-x)
  have hterm : terminalTest (-x) = terminalTest x := by
    change min |-x| 1 = min |x| 1
    rw [abs_neg]
  simp only [F, weight, hterm, neg_neg, NNReal.coe_sub ha, NNReal.coe_one]
  rw [show 1 - (1 - (a : ℝ)) = a by ring]
  ring

private theorem terminalTest_expect_tendsto {c : ℝ} (hc : 0 < c)
    {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure) :
    Tendsto (fun n => ∫ f, terminalTest (f.eval (bridgeHorizon n)) ∂Q.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := LevyLaw.exists_uniform_density_bound (b := 1) hc
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let K := C / igDensity c 1 0
  have hsmall : Tendsto (fun n => (1 - horizon n : ℝ≥0)) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simp_rw [NNReal.coe_sub (horizon_lt_one _).le, NNReal.coe_one, NNReal.coe_zero]
    change Tendsto (fun n => (1 : ℝ) - bridgeHorizon n) atTop (𝓝 0)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub horizon_tendsto
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((LevyLaw.continuous_marginal hc).continuousAt.tendsto.comp hsmall) terminalTest
  have hzero : (∫ x, terminalTest x ∂(LevyLaw.marginal c hc 0 : Measure ℝ)) = 0 := by
    rw [LevyLaw.marginal_zero hc, integral_dirac]
    change min |(0 : ℝ)| 1 = 0
    simp
  rw [hzero] at htest
  refine tendsto_const_nhds.squeeze' (by simpa using (tendsto_const_nhds (x := K)).mul htest)
    (Eventually.of_forall fun n => integral_nonneg fun _ => terminalTest_nonneg _) ?_
  filter_upwards [horizon_tendsto.eventually (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with n hn
  rw [open_test_symmetry hc hQ n, ← integral_const_mul]
  have hti : Integrable terminalTest (LevyLaw.marginal c hc (1 - horizon n) : Measure ℝ) :=
    (integrable_const 1).mono' terminalTest.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (terminalTest_nonneg x)]
        exact terminalTest_le x)
  apply integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (terminalTest_nonneg x) (weight_nonneg hc _ _))
    (hti.const_mul K)
  refine Eventually.of_forall fun x => ?_
  change terminalTest x * weight c (1 - horizon n) x ≤ K * terminalTest x
  rw [mul_comm K]
  apply mul_le_mul_of_nonneg_left _ (terminalTest_nonneg x)
  unfold weight K
  rw [NNReal.coe_sub (horizon_lt_one n).le, NNReal.coe_one,
    show 1 - (1 - (horizon n : ℝ)) = horizon n by ring]
  exact div_le_div_of_nonneg_right (hbound _ ⟨hn.le, (bridgeHorizon_lt_one n).le⟩ _)
    (LevyLaw.density_one_zero_pos hc).le

private theorem open_terminal {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure) :
    ∀ᵐ f ∂Q.toMeasure, f ∈ BridgeOpen.terminalLimit := by
  let Y (f : BridgeOpen) (s : ℝ) := f.eval s + c * s
  let L (f : BridgeOpen) := sSup (Y f '' Ioo (0 : ℝ) 1) - c
  have hlt : Tendsto bridgeHorizon atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨horizon_tendsto,
      Eventually.of_forall bridgeHorizon_lt_one⟩
  have hl : ∀ᵐ f ∂Q.toMeasure, Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 (L f)) := by
    filter_upwards [open_mono hc hQ, open_upper hc hQ] with f hf hb
    have hbd : BddAbove (Y f '' Ioo (0 : ℝ) 1) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge hs.2
      exact (hf hs ⟨bridgeHorizon_pos n, bridgeHorizon_lt_one n⟩ hn).trans (hb n)
    have hY := MonotoneOn.tendsto_nhdsWithin_Ioo_left (show (Ioo (0 : ℝ) 1).Nonempty from ⟨1 / 2, by norm_num, by norm_num⟩) hf hbd
    have hlin : Tendsto (fun s : ℝ => c * s) (𝓝[<] (1 : ℝ)) (𝓝 c) := by
      have hid : Tendsto (fun s : ℝ => s) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        continuous_id.continuousAt.continuousWithinAt
      simpa using (tendsto_const_nhds (x := c)).mul hid
    simpa [Y, L] using hY.sub hlin
  let F (n : ℕ) (f : BridgeOpen) := terminalTest (f.eval (bridgeHorizon n))
  let G (f : BridgeOpen) := terminalTest (L f)
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) Q.toMeasure :=
    (terminalTest.continuous.measurable.comp (BridgeOpen.measurable_eval _)).aestronglyMeasurable
  have htend : ∀ᵐ f ∂Q.toMeasure, Tendsto (fun n => F n f) atTop (𝓝 (G f)) := by
    filter_upwards [hl] with f hf
    exact (terminalTest.continuous.tendsto _).comp (hf.comp hlt)
  have hGm := aestronglyMeasurable_of_tendsto_ae atTop hFm htend
  have hnorm (x : ℝ) : ‖terminalTest x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (terminalTest_nonneg x)]
    exact terminalTest_le x
  have hGi : Integrable G Q.toMeasure :=
    (integrable_const 1).mono' hGm (Eventually.of_forall fun f => hnorm (L f))
  have hint := tendsto_integral_filter_of_dominated_convergence (fun _ : BridgeOpen => (1 : ℝ))
    (Eventually.of_forall hFm) (Eventually.of_forall fun n => Eventually.of_forall fun f =>
      hnorm (f.eval (bridgeHorizon n))) (integrable_const 1) htend
  have hz : (∫ f, G f ∂Q.toMeasure) = 0 :=
    tendsto_nhds_unique hint (terminalTest_expect_tendsto hc hQ)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun f => terminalTest_nonneg (L f)) hGi).mp hz
  filter_upwards [hl, hzero] with f hf hz
  change Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 0)
  simpa only [terminalTest_eq_zero hz] using hf

private theorem open_start {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure) :
    ∀ᵐ f ∂Q.toMeasure, f.eval 0 = 0 := by
  let z : Icc (0 : ℝ) (bridgeHorizon 0) := ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩
  have hs : MeasurableSet {f : D (bridgeHorizon 0) ℝ | f z = 0} :=
    (measurable_eval z) (measurableSet_singleton _)
  have he : ∀ᵐ f ∂tilted c hc (horizon 0), DLoc.eval 0 f = 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_start (LevyLaw.isLaw hc))
  have hp : ∀ᵐ f ∂Q.toMeasure.map (CompatiblePaths.coord 0), f z = 0 := by
    rw [hQ 0]
    exact (ae_map_iff (DLoc.measurable_restrict (horizon 0)).aemeasurable hs).mpr he
  filter_upwards [(ae_map_iff (CompatiblePaths.measurable_coord _ _ 0).aemeasurable hs).mp hp]
    with f hf
  exact (BridgeOpen.eval_eq_coord f 0 z).trans hf

private theorem close_endpoints {Q : ProbabilityMeasure BridgeOpen}
    (hstart : ∀ᵐ f ∂Q.toMeasure, f.eval 0 = 0) :
    ∀ᵐ f : D 1 ℝ ∂(Q.map closeBridge).toMeasure,
      f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0 := by
  have hs : MeasurableSet {f : D 1 ℝ | f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0} :=
    ((measurable_eval _) (measurableSet_singleton 0)).inter
      (((measurable_leftLim_eval _) (measurableSet_singleton 0)).inter
        ((measurable_eval _) (measurableSet_singleton 0)))
  change ∀ᵐ f : D 1 ℝ ∂Q.toMeasure.map closeBridge, f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0
  rw [ae_map_iff measurable_closeBridge.aemeasurable hs]
  filter_upwards [hstart] with f hf
  refine ⟨?_, closeBridge_leftLim_one f, closeBridge_one f⟩
  classical
  by_cases h : f ∈ BridgeOpen.terminalLimit <;> simp [closeBridge, h, hf]

private theorem close_prefix {c : ℝ} (hc : 0 < c) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, Q.toMeasure.map (CompatiblePaths.coord n) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure)
    (hpin : ∀ᵐ f ∂Q.toMeasure, f ∈ BridgeOpen.terminalLimit)
    (a : ℝ≥0) (ha : a < 1) :
    (Q.map closeBridge).toMeasure.map (restrict (show (a : ℝ) ≤ 1 from ha.le)) =
      (prefixLaw c hc a ha).toMeasure := by
  obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge (show (a : ℝ) < 1 from ha)
  have hn' : a ≤ horizon n := hn
  have hmap : ((Q.map closeBridge).toMeasure.map (restrict (bridgeHorizon_lt_one n).le)) =
      (prefixLaw c hc (horizon n) (horizon_lt_one n)).toMeasure := by
    change (Q.toMeasure.map closeBridge).map _ = _
    rw [Measure.map_map (BGW.Skorokhod.measurable_restrict _) measurable_closeBridge]
    have heq : (restrict (bridgeHorizon_lt_one n).le ∘ closeBridge) =ᵐ[Q.toMeasure]
        CompatiblePaths.coord n := by
      filter_upwards [hpin] with f hf
      exact restrict_closeBridge hf n
    rw [Measure.map_congr heq, hQ]
  have hcomp : restrict hn ∘ restrict (E := ℝ) (bridgeHorizon_lt_one n).le =
      restrict (show (a : ℝ) ≤ 1 from ha.le) := by
    funext f
    ext t
    rfl
  rw [← hcomp, ← Measure.map_map (BGW.Skorokhod.measurable_restrict hn) (BGW.Skorokhod.measurable_restrict _), hmap]
  exact congrArg ProbabilityMeasure.toMeasure (prefix_compatible hc hn' (horizon_lt_one n))

private theorem exists_bridge {c : ℝ} (hc : 0 < c) : ∃ ν, IsIGBridgeLaw c ν := by
  obtain ⟨Q, hQ⟩ := exists_openLaw hc
  refine ⟨Q.map closeBridge, hc, close_endpoints (open_start hc hQ), ?_⟩
  intro μ hμ u hu hu1 F hF _
  let a : ℝ≥0 := ⟨u, hu.le⟩
  have hμeq : μ = LevyLaw.law c hc :=
    (exists_unique_igLevyLaw c hc).unique hμ (LevyLaw.isLaw hc)
  rw [hμeq, ← integral_map (BGW.Skorokhod.measurable_restrict hu1.le).aemeasurable
    hF.measurable.aestronglyMeasurable]
  change (∫ y : D (a : ℝ) ℝ, F y ∂(Q.map closeBridge).toMeasure.map
    (restrict (show (a : ℝ) ≤ 1 from hu1.le))) = _
  have ha : a < 1 := hu1
  rw [close_prefix hc hQ (open_terminal hc hQ) a ha]
  exact (prefix_eval hc ha (F := F) hF.measurable).trans (by
    simp only [weight, a, mul_div_assoc]
    rfl)

private theorem eq_prefix_of_isBridge {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) (a : ℝ≥0) (ha0 : 0 < a) (ha : a < 1) :
    ν.map (restrict (show (a : ℝ) ≤ 1 from ha.le)) = prefixLaw c hν.1 a ha := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hc := hν.1
  have hF : ∃ C : ℝ, ∀ g, |F g| ≤ C :=
    ⟨‖F‖, fun g => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm g⟩
  change (∫ x, F x ∂ν.toMeasure.map (restrict (show (a : ℝ) ≤ 1 from ha.le))) =
    ∫ x, F x ∂(prefixLaw c hc a ha).toMeasure
  rw [integral_map (BGW.Skorokhod.measurable_restrict _).aemeasurable F.continuous.measurable.aestronglyMeasurable,
    prefix_eval hc ha F.continuous.measurable]
  have h := hν.2.2 (LevyLaw.law c hc) (LevyLaw.isLaw hc) a
    (NNReal.coe_pos.mpr ha0) ha F F.continuous hF
  simp only [weight, mul_div_assoc] at h ⊢
  exact h

private theorem unique_bridge {c : ℝ} {P Q : ProbabilityMeasure (D 1 ℝ)}
    (hP : IsIGBridgeLaw c P) (hQ : IsIGBridgeLaw c Q) : P = Q := by
  have hend (f : D 1 ℝ) (h : Function.leftLim f 1 = f 1) :
      ContinuousAt f (1 : unitInterval) := by
    rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, (isCadlag f).isRightContinuous _⟩
    rw [ContinuousWithinAt, ← h]
    exact (isCadlag f).tendsto_nhdsLT_leftLim _
  apply ext_of_restrict zero_lt_one bridgeHorizon_lt_one horizon_tendsto
  · filter_upwards [hP.2.1] with f hf
    exact hend f (hf.2.1.trans hf.2.2.symm)
  · filter_upwards [hQ.2.1] with f hf
    exact hend f (hf.2.1.trans hf.2.2.symm)
  · intro n
    exact (eq_prefix_of_isBridge hP (horizon n) (bridgeHorizon_pos n) (horizon_lt_one n)).trans
      (eq_prefix_of_isBridge hQ (horizon n) (bridgeHorizon_pos n) (horizon_lt_one n)).symm

end Bridge

/-- Existence and uniqueness of the pinned inverse-Gaussian unit bridge of Section 3.1. -/
theorem exists_unique_igBridgeLaw (c : ℝ) (hc : 0 < c) :
    ∃! ν : ProbabilityMeasure (D 1 ℝ), IsIGBridgeLaw c ν := by
  obtain ⟨ν, hν⟩ := Bridge.exists_bridge hc
  exact ⟨ν, hν, fun _ h => Bridge.unique_bridge h hν⟩

end

end MinimalFactorizationsLongCycle.Proofs
