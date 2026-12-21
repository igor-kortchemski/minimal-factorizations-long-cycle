/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.LevyLaw
public import MinimalFactorizationsLongCycle.StatementDefs.Trees
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open BGW.Skorokhod BGW.ContinuumTrees.BrownianD BGW.Multitype.TwoType
open scoped ENNReal NNReal Topology

namespace MinimalFactorizationsLongCycle.Proofs.N7

private theorem map_pair_pi {l : ℕ} (P Q : Fin l → ProbabilityMeasure ℝ) :
    ((Measure.pi (fun i => (P i : Measure ℝ))).prod
      (Measure.pi (fun i => (Q i : Measure ℝ)))).map
        (fun p : (Fin l → ℝ) × (Fin l → ℝ) => fun i => (p.1 i, p.2 i)) =
      Measure.pi (fun i => (P i : Measure ℝ).prod (Q i : Measure ℝ)) := by
  let f (p : (Fin l → ℝ) × (Fin l → ℝ)) (i : Fin l) := (p.1 i, p.2 i)
  have hf : Measurable f := by unfold f; fun_prop
  let C : Set (Set (ℝ × ℝ)) :=
    image2 (· ×ˢ ·) {U : Set ℝ | MeasurableSet U} {V : Set ℝ | MeasurableSet V}
  have hC : generateFrom C = (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    generateFrom_prod (α := ℝ) (β := ℝ)
  have hpi : IsPiSystem C := isPiSystem_prod (α := ℝ) (β := ℝ)
  have hfin (i : Fin l) : ((P i : Measure ℝ).prod (Q i : Measure ℝ)).FiniteSpanningSetsIn C :=
    ⟨fun _ => univ, fun _ => ⟨univ, (show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ),
      univ, (show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ), univ_prod_univ⟩, fun _ => measure_lt_top _ _, iUnion_const _⟩
  apply (Measure.pi_eq_generateFrom (fun _ => hC) (fun _ => hpi) hfin ?_).symm
  intro s hs
  choose U hU V hV hEq using hs
  rw [← funext hEq]
  change ((Measure.pi (fun i => (P i : Measure ℝ))).prod
    (Measure.pi (fun i => (Q i : Measure ℝ)))).map f _ = _
  have hUV (i : Fin l) : MeasurableSet (U i ×ˢ V i) :=
    (show MeasurableSet (U i) from hU i).prod (show MeasurableSet (V i) from hV i)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hUV),
    show f ⁻¹' (univ.pi fun i => U i ×ˢ V i) = (univ.pi U) ×ˢ (univ.pi V) by
      ext p
      simp only [mem_preimage, mem_univ_pi, mem_prod, f, forall_and],
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp only [Measure.prod_prod]

private theorem map_wiener_increments {T : ℝ≥0} {l : ℕ}
    (t : Fin (l + 1) → Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    (wienerD 1 T : Measure (D (T : ℝ) ℝ)).map
      (fun p (i : Fin l) => p (t i.succ) - p (t i.castSucc)) =
      Measure.pi (fun i => gaussianReal 0 (Real.toNNReal ((t i.succ : ℝ) - t i.castSucc))) := by
  let k (i : Fin (l + 1)) : ℝ≥0 := ⟨(t i : ℝ), (t i).2.1⟩
  have hk : Monotone k := fun i j hij => ht hij
  let I (ω : ℝ≥0 → ℝ) (i : Fin l) := brownian (k i.succ) ω - brownian (k i.castSucc) ω
  have hI : ∀ i, Measurable (fun ω => I ω i) := fun i =>
    (measurable_brownian _).sub (measurable_brownian _)
  have hB := isBrownianReal_brownian.toIsPreBrownianReal
  have hind := hB.hasIndepIncrements l k hk
  let V (p : D (T : ℝ) ℝ) (i : Fin l) := p (t i.succ) - p (t i.castSucc)
  have hV : Measurable V := Measurable.of_eval fun i =>
    (measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))
  have hs : Measurable (fun ω => (1 : ℝ) • brownianPath (T : ℝ) ω) := by
    simpa only [one_smul] using measurable_brownianPath (T : ℝ)
  change Measure.map V _ = _
  rw [coe_wienerD, Measure.map_map hV BGW.Skorokhod.measurable_ofContinuous]
  change Measure.map (V ∘ ofContinuous)
    (Measure.map (fun ω => (1 : ℝ) • brownianPath (T : ℝ) ω) gaussianLimit) = _
  rw [Measure.map_map (hV.comp BGW.Skorokhod.measurable_ofContinuous) hs]
  have hVI : (V ∘ ofContinuous) ∘ (fun ω => (1 : ℝ) • brownianPath (T : ℝ) ω) = I := by
    funext ω i
    simp [V, I, k, brownianPath, ofContinuous]
  rw [hVI, hind.map_fun_eq_infinitePi_map hI, Measure.infinitePi_eq_pi]
  congr 1
  funext i
  have he := (hB.hasLaw_sub (k i.succ) (k i.castSucc)).map_eq
  change (Measure.map (fun ω => I ω i) gaussianLimit) = _
  refine he.trans ?_
  congr 1
  apply NNReal.coe_injective
  change dist (k i.succ : ℝ) (k i.castSucc : ℝ) = _
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (k i.castSucc : ℝ) ≤ k i.succ from hk i.castSucc_le_succ)),
    Real.coe_toNNReal _ (sub_nonneg.mpr (ht i.castSucc_le_succ))]
  rfl

private theorem map_ig_increments {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {T : ℝ≥0} {l : ℕ}
    (t : Fin (l + 1) → Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    ((μ.map (DLoc.restrict T)) : Measure (D (T : ℝ) ℝ)).map
      (fun p (i : Fin l) => p (t i.succ) - p (t i.castSucc)) =
      Measure.pi (fun i => (LevyLaw.marginal c hμ.1
        (Real.toNNReal ((t i.succ : ℝ) - t i.castSucc)) : Measure ℝ)) := by
  let k (i : Fin (l + 1)) : ℝ≥0 := ⟨(t i : ℝ), (t i).2.1⟩
  have hk : Monotone k := fun i j hij => ht hij
  let V (p : D (T : ℝ) ℝ) (i : Fin l) := p (t i.succ) - p (t i.castSucc)
  have hV : Measurable V := Measurable.of_eval fun i =>
    (measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))
  change Measure.map V (Measure.map (DLoc.restrict T) μ.toMeasure) = _
  rw [Measure.map_map hV (DLoc.measurable_restrict T)]
  change (Measure.map (fun p (i : Fin l) => DLoc.eval (k i.succ) p - DLoc.eval (k i.castSucc) p)
    μ.toMeasure) = _
  have hind := hμ.2.2.1 l k hk
  have hi (i : Fin l) : Measurable (fun p =>
      DLoc.eval (k i.succ) p - DLoc.eval (k i.castSucc) p) :=
    (DLoc.measurable_eval (k i.succ)).sub (DLoc.measurable_eval (k i.castSucc))
  have he := hind.map_fun_eq_infinitePi_map hi
  rw [he, Measure.infinitePi_eq_pi]
  congr 1
  funext i
  rw [hμ.2.2.2.1 _ _ (hk i.castSucc_le_succ), LevyLaw.map_eval_eq_marginal hμ]
  congr 1

/-- The Brownian and inverse-Gaussian limit has the indicated product law
for increments on an ordered finite grid. -/
theorem map_paired_limit_increments {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {T : ℝ≥0} {l : ℕ}
    (t : Fin (l + 1) → Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    let Q := (((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
      (fun p => pairedPath p.1 p.2))
    let u i := Real.toNNReal ((t i.succ : ℝ) - t i.castSucc)
    Q.map (fun p (i : Fin l) => p (t i.succ) - p (t i.castSucc)) =
      ProbabilityMeasure.pi fun i => ProbabilityMeasure.prod
        ⟨gaussianReal 0 (u i), inferInstance⟩ (LevyLaw.marginal c hμ.1 (u i)) := by
  let V (p : D (T : ℝ) ℝ) (i : Fin l) := p (t i.succ) - p (t i.castSucc)
  have hV : Measurable V := Measurable.of_eval fun i =>
    (measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))
  have hVs : Measurable (fun (p : D (T : ℝ) (ℝ × ℝ)) (i : Fin l) =>
      p (t i.succ) - p (t i.castSucc)) := Measurable.of_eval fun i =>
    (measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))
  let J (p : (Fin l → ℝ) × (Fin l → ℝ)) (i : Fin l) := (p.1 i, p.2 i)
  have hJ : Measurable J := by unfold J; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map hVs
    measurable_pairedPath, ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_pi]
  change Measure.map (J ∘ Prod.map V V) ((wienerD 1 T : Measure _).prod
    (μ.map (DLoc.restrict T) : Measure _)) = _
  rw [← Measure.map_map hJ (hV.prodMap hV), ← Measure.map_prod_map _ _ hV hV,
    map_wiener_increments t ht, map_ig_increments hμ t ht]
  exact map_pair_pi (fun i => ⟨gaussianReal 0 (Real.toNNReal ((t i.succ : ℝ) - t i.castSucc)),
    inferInstance⟩) (fun i => LevyLaw.marginal c hμ.1 (Real.toNNReal ((t i.succ : ℝ) - t i.castSucc)))


/-- Any finite set of observation times is included in a grid starting
at zero with gaps less than one. -/
theorem exists_refining_grid {T : ℝ≥0} (s : Finset (Icc (0 : ℝ) (T : ℝ))) :
    ∃ (l : ℕ) (t : Fin (l + 1) → Icc (0 : ℝ) (T : ℝ)),
      StrictMono t ∧ t 0 = ⟨0, le_rfl, T.coe_nonneg⟩ ∧
        (∀ i : Fin l, (t i.succ : ℝ) - t i.castSucc < 1) ∧ (↑s : Set _) ⊆ range t := by
  classical
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let H := ⌊2 * (T : ℝ)⌋₊
  let halfGrid : Fin (H + 1) → Icc (0 : ℝ) (T : ℝ) := fun j =>
    ⟨(j.val : ℝ) / 2, by positivity, by
      have hh := Nat.floor_le (show 0 ≤ 2 * (T : ℝ) by positivity)
      have hj : (j.val : ℝ) ≤ H := by exact_mod_cast (show j.val ≤ H by have := j.isLt; omega)
      linarith⟩
  let S := insert z (s ∪ Finset.univ.image halfGrid)
  have hz : z ∈ S := Finset.mem_insert_self _ _
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨z, hz⟩
  let l := S.card - 1
  have he : S.card = l + 1 := by dsimp [l]; omega
  let t := S.orderEmbOfFin he
  have ht := t.strictMono
  have htr : range t = S := Finset.range_orderEmbOfFin ..
  have hzero : t 0 = z := by
    have hz' : z ∈ range t := htr.symm ▸ (show z ∈ (S : Set _) from hz)
    obtain ⟨j, hj⟩ := hz'
    exact Subtype.ext (le_antisymm (ht.monotone (Fin.zero_le j) |>.trans_eq hj) (t 0).2.1)
  refine ⟨l, t, ht, hzero, ?_, ?_⟩
  · intro i
    by_contra! h
    let j := ⌊2 * (t i.castSucc : ℝ)⌋₊ + 1
    have hc : (t i.castSucc : ℝ) < (j : ℝ) / 2 ∧ (j : ℝ) / 2 < (t i.succ : ℝ) := by
      have hlo := Nat.lt_floor_add_one (2 * (t i.castSucc : ℝ))
      have hhi := Nat.floor_le (show 0 ≤ 2 * (t i.castSucc : ℝ) by
        exact mul_nonneg (by norm_num) (t i.castSucc).2.1)
      simp only [j, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    have hj : j ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by linarith [(t i.succ).2.2])
    let j' : Fin (H + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hjS : halfGrid j' ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hjS' : halfGrid j' ∈ range t := htr.symm ▸ (show halfGrid j' ∈ (S : Set _) from hjS)
    obtain ⟨b, hb⟩ := hjS'
    have h1 : t i.castSucc < t b := by rw [hb]; exact hc.1
    have h2 : t b < t i.succ := by rw [hb]; exact hc.2
    have h1' := ht.lt_iff_lt.mp h1
    have h2' := ht.lt_iff_lt.mp h2
    change i.val < b.val at h1'
    change b.val < i.val + 1 at h2'
    omega
  · rw [htr]
    exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

/-- Both coordinates of the candidate limit start at zero. -/
theorem paired_limit_start {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) (T : ℝ≥0) :
    let Q := (((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
      (fun p => pairedPath p.1 p.2))
    ∀ᵐ p ∂(Q : Measure (D (T : ℝ) (ℝ × ℝ))), p ⟨0, le_rfl, T.coe_nonneg⟩ = 0 := by
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let R := μ.map (DLoc.restrict T)
  have hW := ae_eval_zero_wienerD 1 T.coe_nonneg
  have hX : ∀ᵐ p ∂(R : Measure (D (T : ℝ) ℝ)), p z = 0 := by
    change ∀ᵐ p ∂Measure.map (DLoc.restrict T) μ.toMeasure, p z = 0
    have hm : MeasurableSet {p : D (T : ℝ) ℝ | p z = 0} :=
      (measurable_eval z) (measurableSet_singleton _)
    apply (ae_map_iff (DLoc.measurable_restrict T).aemeasurable hm).mpr
    change ∀ᵐ p ∂μ.toMeasure, DLoc.eval 0 p = 0
    have hm0 : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton _
    exact (ae_map_iff (DLoc.measurable_eval 0).aemeasurable hm0).mp
      (hμ.2.1.symm ▸ (ae_dirac_iff hm0).mpr rfl)
  change ∀ᵐ p ∂Measure.map (fun p => pairedPath p.1 p.2)
    ((wienerD 1 T : Measure (D (T : ℝ) ℝ)).prod (R : Measure (D (T : ℝ) ℝ))), p z = 0
  have hm : MeasurableSet {p : D (T : ℝ) (ℝ × ℝ) | p z = 0} :=
    (measurable_eval z) (measurableSet_singleton _)
  apply (ae_map_iff measurable_pairedPath.aemeasurable hm).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurable_pairedPath hm)).mpr
  filter_upwards [hW] with p hp
  filter_upwards [hX] with q hq
  rw [pairedPath_apply, hp, hq]
  rfl

/-- The discrete walk starts at zero in both coordinates. -/
theorem paperWalk_start (n k : ℕ) (T : ℝ≥0) :
    ∀ᵐ p ∂(paperFiniteHorizonWalkLaw n k T : Measure (D (T : ℝ) (ℝ × ℝ))),
      p ⟨0, le_rfl, T.coe_nonneg⟩ = 0 := by
  rw [paperFiniteHorizonWalkLaw, ProbabilityMeasure.toMeasure_map]
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  have hm : MeasurableSet {p : D (T : ℝ) (ℝ × ℝ) | p z = 0} :=
    (measurable_eval z) (measurableSet_singleton _)
  apply (ae_map_iff ?_ hm).mpr
  · exact Eventually.of_forall fun x => by
      dsimp only [z]
      simp only [pairedPath_apply, coe_mk, ofContinuous, ContinuousMap.coe_mk, zero_mul, mul_zero,
        zero_div, realStepPath_apply, BGW.Probability.RealWalk.partialSum, Nat.floor_zero,
        Finset.range_zero, Finset.sum_empty, sub_zero]
      rfl
  · apply Measurable.aemeasurable
    apply JointBridgeLimitPrefixAux.measurable_D_of_eval T.coe_nonneg
    intro t
    simp only [pairedPath_apply, realStepPath_apply, coe_mk,
      BGW.Probability.RealWalk.partialSum]
    fun_prop

end MinimalFactorizationsLongCycle.Proofs.N7
