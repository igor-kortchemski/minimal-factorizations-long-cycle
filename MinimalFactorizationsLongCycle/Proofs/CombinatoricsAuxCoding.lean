/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Combinatorics
public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding
public import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock
public import BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
public import BGW.Multitype.TwoType.OrdinaryVervaat
public import BGW.Tree.ForestCycle
public import Mathlib.Data.Fin.Tuple.Take

/-! # Grouped paths and finite alternating trees -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology BGW.Multitype.TwoType

namespace MinimalFactorizationsLongCycle.Proofs

open BGW BGW.Multitype.TwoType
open BGW.Laminations.LongCycleFactorization
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open BGW.Multitype.TwoType.JointBridgeLimitAux BGW.Multitype.TwoType.JointBridgeLimitPrefixAux

attribute [local instance] twoTypeTreeMeasurableSpace

private theorem sumMeasure_apply_normalizer (μ : PMF ℕ) (n k : ℕ) :
    (sumMeasure μ n) {k} = (normalizer (stepWeights μ) n k : ℝ≥0∞) := by
  rw [sumMeasure, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  exact iid_sumEvent μ n k

private theorem finiteAlternatingBGWMeasure_count (μBullet μCirc : PMF ℕ)
    (root : VertexType) (N A : ℕ) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent root N A) =
      (countNormalizer (offspringWeights μBullet μCirc) root N A : ℝ≥0∞) := by
  classical
  have hm : MeasurableSet (treeCountEvent root N A) := trivial
  rw [finiteAlternatingBGWMeasure, Measure.sum_apply _ hm]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  rw [countNormalizer, ENNReal.ofNNReal_finsetSum]
  let W (t : TwoTypeTree) := (twoTypeWeight (offspringWeights μBullet μCirc) t : ℝ≥0∞)
  rw [← tsum_fintype (L := .unconditional _) (fun t : CountCell root N A => W t.1)]
  change _ = ∑' t : treeCountEvent root N A, W t.1
  rw [tsum_subtype]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ treeCountEvent root N A <;> simp [ht, W]

private theorem countNormalizer_even_formula (w : VertexType → ℕ → ℝ≥0)
    {N : ℕ} (hN : 0 < N) (A : ℕ) :
    (countNormalizer w .even N A : ℝ≥0∞) =
      (N : ℝ≥0∞)⁻¹ * (normalizer (w .even) N A : ℝ≥0∞) *
        (normalizer (w .odd) A (N - 1) : ℝ≥0∞) := by
  have h := natCast_mul_countNormalizer_eq_twoCoordinateNormalizer w A hN
  rw [twoCoordinateNormalizer_eq_mul] at h
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hNt : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  calc
    (countNormalizer w .even N A : ℝ≥0∞) =
        (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * countNormalizer w .even N A) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
    _ = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0) * countNormalizer w .even N A : ℝ≥0) := by
      norm_cast
    _ = _ := by rw [h]; simp only [ENNReal.coe_mul]; ring

private def swapColours (w : VertexType → ℕ → ℝ≥0) : VertexType → ℕ → ℝ≥0
  | .even => w .odd
  | .odd => w .even

private def exchangeCell (N A : ℕ) : CountCell .odd N A ≃ CountCell .even A N where
  toFun t := by
    have ht : t.1 = ⟨t.1.tree, .odd⟩ := TwoTypeTree.ext rfl t.2.1
    refine ⟨⟨t.1.tree, .even⟩, rfl, ?_, ?_⟩
    · have h := t.2.2.2
      rw [ht] at h
      exact h
    · have h := t.2.2.1
      rw [ht] at h
      exact h
  invFun t := by
    have ht : t.1 = ⟨t.1.tree, .even⟩ := TwoTypeTree.ext rfl t.2.1
    refine ⟨⟨t.1.tree, .odd⟩, rfl, ?_, ?_⟩
    · have h := t.2.2.2
      rw [ht] at h
      exact h
    · have h := t.2.2.1
      rw [ht] at h
      exact h
  left_inv t := Subtype.ext (TwoTypeTree.ext rfl t.2.1.symm)
  right_inv t := Subtype.ext (TwoTypeTree.ext rfl t.2.1.symm)

private theorem exchangeNormalizer (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) :
    countNormalizer w .odd N A = countNormalizer (swapColours w) .even A N := by
  unfold countNormalizer
  apply Fintype.sum_equiv (exchangeCell N A)
  intro t
  have ht : t.1 = ⟨t.1.tree, .odd⟩ := TwoTypeTree.ext rfl t.2.1
  change twoTypeWeight w t.1 = twoTypeWeight (swapColours w) ⟨t.1.tree, .even⟩
  conv_lhs => rw [ht]
  change (parityWeights (w .even) (w .odd) t.1.tree).2 =
    (parityWeights (w .odd) (w .even) t.1.tree).1
  rw [parityWeights_snd_eq_prod_parityDegrees, parityWeights_fst_eq_prod_parityDegrees]

private theorem countNormalizer_odd_formula (w : VertexType → ℕ → ℝ≥0)
    (N : ℕ) {A : ℕ} (hA : 0 < A) :
    (countNormalizer w .odd N A : ℝ≥0∞) =
      (A : ℝ≥0∞)⁻¹ * (normalizer (w .even) N (A - 1) : ℝ≥0∞) *
        (normalizer (w .odd) A N : ℝ≥0∞) := by
  rw [exchangeNormalizer, countNormalizer_even_formula _ hA]
  dsimp only [swapColours]
  ac_rfl

/-- Corollary 3.4: finite count probability for an even root. -/
theorem corollary3_4_i (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A) =
      (N : ℝ≥0∞)⁻¹ * (sumMeasure μBullet N) {A} * (sumMeasure μCirc A) {N - 1} := by
  rw [finiteAlternatingBGWMeasure_count, countNormalizer_even_formula _ hN,
    sumMeasure_apply_normalizer, sumMeasure_apply_normalizer]
  rfl

-- The odd-root count formula also holds with zero even vertices.
set_option linter.unusedVariables false in
/-- Corollary 3.4: finite count probability for an odd root. -/
theorem corollary3_4_ii (μBullet μCirc : PMF ℕ) (N A : ℕ)
    (hN : 1 ≤ N) (hA : 1 ≤ A) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .odd N A) =
      (A : ℝ≥0∞)⁻¹ * (sumMeasure μBullet N) {A - 1} * (sumMeasure μCirc A) {N} := by
  rw [finiteAlternatingBGWMeasure_count, countNormalizer_odd_formula _ _ hA,
    sumMeasure_apply_normalizer, sumMeasure_apply_normalizer]
  rfl

private theorem pairSumEvent_mass (Q : ProbabilityMeasure (ℕ × ℕ))
    (w : VertexType → ℕ → ℝ≥0)
    (hQ : ∀ x, (Q : Measure (ℕ × ℕ)) {x} = (twoCoordinateStepWeight w x : ℝ≥0∞))
    (m A B : ℕ) :
    (Measure.pi (fun _ : Fin m => (Q : Measure (ℕ × ℕ)))) (pairSumEvent m A B) =
      (twoCoordinateNormalizer w m A B : ℝ≥0∞) := by
  classical
  let _ : Fintype (pairSumEvent m A B) := by
    change Fintype (TwoCoordinateBridge m A B)
    infer_instance
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
  simp_rw [Measure.pi_singleton, hQ]
  rw [← tsum_subtype (pairSumEvent m A B), tsum_fintype]
  simp only [twoCoordinateNormalizer, ENNReal.ofNNReal_finsetSum,
    twoCoordinateWeight, ENNReal.ofNNReal_finsetProd]
  rfl

private theorem pairPathLaw_endpoint (μBullet μCirc : PMF ℕ) (n₁ n₂ : ℕ) (n₃ : ℤ)
    (hn₃ : -(n₁ : ℤ) ≤ n₃) :
    (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
        (pairEndpointEvent n₁ n₂ n₃) =
      (twoCoordinateNormalizer (offspringWeights μBullet μCirc) n₁ n₂
        ((n₁ : ℤ) + n₃).toNat : ℝ≥0∞) := by
  let B := ((n₁ : ℤ) + n₃).toNat
  have hB : 0 ≤ (n₁ : ℤ) + n₃ := by omega
  have hset : pairEndpointEvent n₁ n₂ n₃ =
      prefixVector n₁ ⁻¹' pairSumEvent n₁ n₂ B := by
    ext p
    simp only [pairEndpointEvent, pairSumEvent, prefixVector, Set.mem_preimage,
      Set.mem_ofPred_eq, hiddenSum, centredBlackSum, blackSum, B]
    rw [Fin.sum_univ_eq_sum_range (fun i => (p i).1),
      Fin.sum_univ_eq_sum_range (fun i => (p i).2)]
    omega
  obtain ⟨Q, hQ, hlaw⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => μBullet) (fun _ => μCirc) 0
  have hQ' : ∀ x, (Q : Measure (ℕ × ℕ)) {x} =
      (twoCoordinateStepWeight (offspringWeights μBullet μCirc) x : ℝ≥0∞) := by
    have hw : (fun c : VertexType =>
        if c = .even then stepWeights μBullet else stepWeights μCirc) =
        offspringWeights μBullet μCirc := by
      funext c
      cases c <;> simp [offspringWeights]
    rw [← hw]
    exact hQ
  change (twoCoordinateWalkSequenceLaw (fun _ => μBullet) (fun _ => μCirc) 0 :
    Measure (ℕ → ℕ × ℕ)) (pairEndpointEvent n₁ n₂ n₃) = _
  rw [hset, ← Measure.map_apply (measurable_prefix n₁) (Set.to_countable _).measurableSet,
    hlaw, map_prefix, pairSumEvent_mass Q _ hQ']

/-- Lemma 3.3: the endpoint probability factors into convolution masses. -/
theorem lemma3_3 (μBullet μCirc : PMF ℕ) (n₁ n₂ : ℕ) (n₃ : ℤ)
    (hn₃ : -(n₁ : ℤ) ≤ n₃) :
    (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
        (pairEndpointEvent n₁ n₂ n₃) =
      (sumMeasure μBullet n₁) {n₂} *
        (sumMeasure μCirc n₂) {((n₁ : ℤ) + n₃).toNat} := by
  rw [pairPathLaw_endpoint μBullet μCirc n₁ n₂ n₃ hn₃,
    twoCoordinateNormalizer_eq_mul, ENNReal.coe_mul,
    sumMeasure_apply_normalizer, sumMeasure_apply_normalizer]
  rfl

section
open BGW.Skorokhod

private def blackIncrement (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - 1

private def endpointWords (N A : ℕ) : Set (List (ℕ × ℕ)) :=
  {w | w.length = N ∧ (w.map Prod.fst).sum = A ∧ (w.map blackIncrement).sum = -1}

private def excursionWords (N A : ℕ) : Set (List (ℕ × ℕ)) :=
  {w | w ∈ endpointWords N A ∧ IsForestCode 1 (w.map blackIncrement)}

private def pairPrefix (N : ℕ) (p : ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  List.ofFn (prefixVector N p)

local instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤

private theorem measurable_pairPrefix (N : ℕ) : Measurable (pairPrefix N) :=
  (measurable_of_countable List.ofFn).comp (measurable_prefix N)

private theorem blackIncrement_lower (p : ℕ × ℕ) : -1 ≤ blackIncrement p := by
  unfold blackIncrement
  omega

private theorem blackIncrement_sum (p : ℕ → ℕ × ℕ) (N i : ℕ) (hi : i ≤ N) :
    (((pairPrefix N p).map blackIncrement).take i).sum = centredBlackSum p i := by
  rw [← List.map_take]
  have htake : (pairPrefix N p).take i = pairPrefix i p :=
    (Fin.ofFn_take_eq_take_ofFn hi (prefixVector N p)).symm
  rw [htake, pairPrefix, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, prefixVector, blackIncrement, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((p j).2 : ℤ))]
  simp [centredBlackSum, blackSum]

private theorem pairEndpoint_preimage (N A : ℕ) :
    pairEndpointEvent N A (-1) = pairPrefix N ⁻¹' endpointWords N A := by
  ext p
  have hh : ((pairPrefix N p).map Prod.fst).sum = hiddenSum p N := by
    rw [pairPrefix, List.map_ofFn, List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun j => (p j).1) N
  have hlen : (pairPrefix N p).length = N := List.length_ofFn
  have hb : ((pairPrefix N p).map blackIncrement).sum = centredBlackSum p N := by
    have h := blackIncrement_sum p N N le_rfl
    rwa [List.take_of_length_le (by simp only [List.length_map, hlen]; exact le_rfl)] at h
  simp only [endpointWords, pairEndpointEvent, Set.mem_preimage, Set.mem_ofPred_eq,
    hlen, hh, hb, true_and]

private theorem pairExcursion_preimage (N A : ℕ) :
    pairExcursionEvent N A = pairPrefix N ⁻¹' excursionWords N A := by
  ext p
  change (p ∈ pairEndpointEvent N A (-1) ∧ _) ↔ _
  rw [pairEndpoint_preimage]
  change ((pairPrefix N p) ∈ endpointWords N A ∧ _) ↔
    ((pairPrefix N p) ∈ endpointWords N A ∧ IsForestCode 1 ((pairPrefix N p).map blackIncrement))
  apply and_congr_right
  intro hp
  constructor
  · intro hn
    refine ⟨?_, by simpa using hp.2.2, ?_⟩
    · intro a ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      exact blackIncrement_lower q
    · intro i hi
      have hiN : i < N := by simpa [hp.1] using hi
      rw [blackIncrement_sum p N i hiN.le]
      cases i with
      | zero => simp [centredBlackSum, blackSum]
      | succ i => exact hn _ (by omega) hiN
  · intro hn i _ hi
    rw [← blackIncrement_sum p N i hi.le]
    exact hn.2.2 i (by simpa [hp.1] using hi)

private theorem pairPrefix_mass (μBullet μCirc : PMF ℕ) (N : ℕ) (S : Set (List (ℕ × ℕ)))
    (hS : ∀ w ∈ S, w.length = N) :
    (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairPrefix N ⁻¹' S) =
      ∑' w, S.indicator
        (fun w => (w.map (fun p =>
          (twoCoordinateStepWeight (offspringWeights μBullet μCirc) p : ℝ≥0∞))).prod) w := by
  classical
  obtain ⟨Q, hQ, hlaw⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => μBullet) (fun _ => μCirc) 0
  have hw : (fun c : VertexType =>
      if c = .even then stepWeights μBullet else stepWeights μCirc) =
      offspringWeights μBullet μCirc := by
    funext c
    cases c <;> simp [offspringWeights]
  rw [hw] at hQ
  change (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
    (prefixVector N ⁻¹' (List.ofFn ⁻¹' S)) = _
  rw [← Measure.map_apply (measurable_prefix N) ((Set.to_countable _).measurableSet)]
  change ((twoCoordinateWalkSequenceLaw (fun _ => μBullet) (fun _ => μCirc) 0 :
    Measure (ℕ → ℕ × ℕ)).map (prefixVector N)) (List.ofFn ⁻¹' S) = _
  rw [hlaw, map_prefix, ← Measure.tsum_indicator_apply_singleton _ _
    ((Set.to_countable _).measurableSet)]
  simp_rw [Measure.pi_singleton, hQ]
  have hsupp : Function.support (S.indicator (fun w => (w.map (fun p =>
      (twoCoordinateStepWeight (offspringWeights μBullet μCirc) p : ℝ≥0∞))).prod)) ⊆
      Set.range (List.ofFn (n := N)) := by
    intro w h
    have hm : w ∈ S := by
      by_contra hn
      exact h (Set.indicator_of_notMem hn _)
    have hlen := hS w hm
    subst N
    exact ⟨fun i => w[i], List.ofFn_getElem⟩
  rw [← List.ofFn_injective.tsum_eq hsupp]
  apply tsum_congr
  intro p
  by_cases hp : List.ofFn p ∈ S
  · rw [Set.indicator_of_mem (show p ∈ List.ofFn ⁻¹' S from hp), Set.indicator_of_mem hp]
    simp [List.map_ofFn, List.prod_ofFn, Function.comp_def]
  · rw [Set.indicator_of_notMem (show p ∉ List.ofFn ⁻¹' S from hp), Set.indicator_of_notMem hp]

private theorem pk_tsum_indicator_const_ncard {S : Set ℕ} (hS : S.Finite) (c : ℝ≥0∞) :
    ∑' i, S.indicator (fun _ => c) i = (S.ncard : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := hS.toFinset) (fun i hi =>
      Set.indicator_of_notMem (fun h => hi (hS.mem_toFinset.mpr h)) _),
    Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (hS.mem_toFinset.mp hi) _),
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

private theorem pk_rotate_rotate_eq_self {α : Type*} (l : List α) {a b : ℕ}
    (h : (a + b) % l.length = 0) : (l.rotate a).rotate b = l := by
  rw [List.rotate_rotate, ← List.rotate_mod, h, List.rotate_zero]

private theorem pk_mod_complement_add {n i : ℕ} (hi : i < n) : ((n - i) % n + i) % n = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have h1 : (n - i) % n = n - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - i + i = n by omega, Nat.mod_self]

/-- **Cycle lemma, weighted form, for coded words.** On a rotation-invariant set of words of
length `n` whose codes have steps at least `-1` and sum `-ℓ`, the words whose code is a forest
code carry the fraction `ℓ / n` of any rotation-invariant weight. -/
private theorem pk_cycle {α : Type*} (code : α → ℤ) (hcode : ∀ a, -1 ≤ code a)
    (S : Set (List α)) (n ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hS : ∀ y ∈ S, y.length = n ∧ (y.map code).sum = -(ℓ : ℤ))
    (hrot : ∀ y ∈ S, ∀ i, y.rotate i ∈ S)
    (F : List α → ℝ≥0∞) (hF : ∀ y i, F (y.rotate i) = F y) :
    (n : ℝ≥0∞) * ∑' y, {y | y ∈ S ∧ IsForestCode ℓ (y.map code)}.indicator F y =
      ℓ * ∑' y, S.indicator F y := by
  set FC : Set (List α) := {y | y ∈ S ∧ IsForestCode ℓ (y.map code)} with hFC
  set Q : Set (List α × ℕ) :=
    {q | q.1 ∈ S ∧ q.2 < n ∧ IsForestCode ℓ ((q.1.map code).rotate q.2)} with hQ
  have ha : ∑' q, Q.indicator (fun q => F q.1) q = (ℓ : ℝ≥0∞) * ∑' y, S.indicator F y := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ S
    · have hlen : (y.map code).length = n := by rw [List.length_map]; exact (hS y hy).1
      have hpt : ∀ i, Q.indicator (fun q => F q.1) (y, i) =
          {i : ℕ | i < (y.map code).length ∧
            IsForestCode ℓ ((y.map code).rotate i)}.indicator (fun _ => F y) i := by
        intro i
        by_cases hi : i < (y.map code).length ∧ IsForestCode ℓ ((y.map code).rotate i)
        · rw [Set.indicator_of_mem (show (y, i) ∈ Q from ⟨hy, hlen ▸ hi.1, hi.2⟩),
            Set.indicator_of_mem (show i ∈ {i : ℕ | i < (y.map code).length ∧
              IsForestCode ℓ ((y.map code).rotate i)} from hi)]
        · rw [Set.indicator_of_notMem (show (y, i) ∉ Q from fun h =>
              hi ⟨hlen ▸ h.2.1, h.2.2⟩),
            Set.indicator_of_notMem (show i ∉ {i : ℕ | i < (y.map code).length ∧
              IsForestCode ℓ ((y.map code).rotate i)} from hi)]
      simp_rw [hpt]
      have hfin : {i : ℕ | i < (y.map code).length ∧
          IsForestCode ℓ ((y.map code).rotate i)}.Finite :=
        (Set.finite_Iio _).subset fun i hi => hi.1
      rw [pk_tsum_indicator_const_ncard hfin,
        ncard_rotate_isForestCode (fun a ha => by
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
          exact hcode x) hℓ (hS y hy).2,
        Set.indicator_of_mem hy]
    · have : ∀ i : ℕ, Q.indicator (fun q => F q.1) (y, i) = 0 := fun i =>
        Set.indicator_of_notMem (fun h => hy h.1) _
      simp [this, Set.indicator_of_notMem hy]
  have hb : ∑' q, Q.indicator (fun q => F q.1) q = (n : ℝ≥0∞) * ∑' z, FC.indicator F z := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have hfib : ∀ i : ℕ, ∑' y, Q.indicator (fun q => F q.1) (y, i) =
        if i < n then ∑' z, FC.indicator F z else 0 := by
      intro i
      by_cases hi : i < n
      · rw [ite_eq_left hi]
        have hg : Function.Injective (fun z : List α => z.rotate ((n - i) % n)) :=
          List.rotate_injective _
        have hrange : Function.support (fun y => Q.indicator (fun q => F q.1) (y, i)) ⊆
            Set.range (fun z : List α => z.rotate ((n - i) % n)) := by
          intro y hy
          by_contra hr
          apply hy
          refine Set.indicator_of_notMem (fun hq => hr ⟨y.rotate i, ?_⟩) _
          have hlen : y.length = n := (hS y hq.1).1
          exact pk_rotate_rotate_eq_self y
            (by rw [hlen, add_comm]; exact pk_mod_complement_add hi)
        rw [← hg.tsum_eq hrange]
        refine tsum_congr fun z => ?_
        by_cases hz : z ∈ FC
        · have hzlen : z.length = n := (hS z hz.1).1
          have hmem : (z.rotate ((n - i) % n), i) ∈ Q := by
            refine ⟨hrot z hz.1 _, hi, ?_⟩
            show IsForestCode ℓ (((z.rotate ((n - i) % n)).map code).rotate i)
            rw [← List.map_rotate, pk_rotate_rotate_eq_self z
              (by rw [hzlen]; exact pk_mod_complement_add hi)]
            exact hz.2
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
          exact hF z _
        · have hmem : (z.rotate ((n - i) % n), i) ∉ Q := by
            rintro ⟨hS', -, hfc⟩
            have hlen : z.length = n := by
              have := (hS _ hS').1
              rwa [List.length_rotate] at this
            have hzz : (z.rotate ((n - i) % n)).rotate i = z :=
              pk_rotate_rotate_eq_self z (by rw [hlen]; exact pk_mod_complement_add hi)
            apply hz
            refine ⟨?_, ?_⟩
            · have := hrot _ hS' i
              rwa [hzz] at this
            · rw [← List.map_rotate, hzz] at hfc
              exact hfc
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
      · rw [ite_eq_right hi]
        exact (tsum_congr fun y => Set.indicator_of_notMem (fun h => hi h.2.1) _).trans
          tsum_zero
    simp_rw [hfib]
    rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
        rw [ite_eq_right (by simpa using hi)]),
      Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [← hb, ha]

private theorem endpointWords_rotate {N A : ℕ} (w : List (ℕ × ℕ))
    (hw : w ∈ endpointWords N A) (i : ℕ) : w.rotate i ∈ endpointWords N A :=
  ⟨by simpa using hw.1,
    by rw [List.map_rotate, (List.rotate_perm _ _).sum_eq]; exact hw.2.1,
    by rw [List.map_rotate, (List.rotate_perm _ _).sum_eq]; exact hw.2.2⟩

private theorem excursion_mass_mul (μBullet μCirc : PMF ℕ) (N A : ℕ) :
    (N : ℝ≥0∞) * (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
        (pairExcursionEvent N A) =
      (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairEndpointEvent N A (-1)) := by
  rw [pairExcursion_preimage, pairEndpoint_preimage,
    pairPrefix_mass _ _ _ _ (fun _ h => h.1.1), pairPrefix_mass _ _ _ _ (fun _ h => h.1)]
  have h := pk_cycle blackIncrement blackIncrement_lower (endpointWords N A) N 1 le_rfl
    (fun _ hw => ⟨hw.1, by simpa using hw.2.2⟩) endpointWords_rotate
    (fun w => (w.map fun p =>
      (twoCoordinateStepWeight (offspringWeights μBullet μCirc) p : ℝ≥0∞)).prod)
    (fun w i => by rw [List.map_rotate, (List.rotate_perm _ _).prod_eq])
  simpa only [excursionWords, Nat.cast_one, one_mul] using h

/-- Lemma 3.2(i): the good rotation has one over the bridge length of the endpoint mass. -/
theorem lemma3_2_i (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairExcursionEvent N A) =
      (N : ℝ≥0∞)⁻¹ *
        (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairEndpointEvent N A (-1)) := by
  rw [← excursion_mass_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast (show N ≠ 0 by omega)) (ENNReal.natCast_ne_top N),
    one_mul]

-- The coding identity holds for all offspring PMFs.
set_option linter.unusedVariables false in
/-- Lemma 3.1(i): the count and coding excursion probabilities agree. -/
theorem lemma3_1_i (μBullet μCirc : PMF ℕ)
    (hμBullet : NondegenerateOffspring μBullet) (hμCirc : NondegenerateOffspring μCirc)
    {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A) =
      (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairExcursionEvent N A) := by
  rw [corollary3_4_i _ _ hN, lemma3_2_i _ _ hN,
    lemma3_3 _ _ _ _ _ (by omega), mul_assoc,
    show ((N : ℤ) + -1).toNat = N - 1 by omega]

private theorem partialBlackSums_get {N : ℕ} (p : Fin N → ℕ × ℕ) (i : Fin N) :
    (discretePartialBlackSums p)[i.1]'(by simp [discretePartialBlackSums]) =
      (((List.ofFn p).map blackIncrement).take (i.1 + 1)).sum := by
  rw [← List.map_take, ← Fin.ofFn_take_eq_take_ofFn (Nat.succ_le_of_lt i.2),
    List.map_ofFn, List.sum_ofFn]
  simp [discretePartialBlackSums, blackIncrement, Finset.sum_sub_distrib]

private theorem vervaatTime_eq {N : ℕ} (hN : 0 < N) (p : Fin N → ℕ × ℕ) :
    discreteVervaatTime p = vervaatIndex ((List.ofFn p).map blackIncrement) := by
  let s := discretePartialBlackSums p
  let x := (List.ofFn p).map blackIncrement
  have hs : s.length = N := List.length_ofFn
  have hx : x.length = N := by simp [x]
  obtain ⟨m, hm⟩ : ∃ m, s.min? = some m := by
    cases hm : s.min? with
    | none => have := List.min?_eq_none_iff.mp hm; simp [this] at hs; omega
    | some m => exact ⟨m, rfl⟩
  have hmin := List.min?_eq_some_iff.mp hm
  let k := s.idxOf m
  have hk : k < N := hs ▸ List.idxOf_lt_length_of_mem hmin.1
  have hkval : (x.take (k + 1)).sum = m :=
    (partialBlackSums_get p ⟨k, hk⟩).symm.trans (List.getElem_idxOf (show s.idxOf m < s.length by omega))
  let M : Set ℕ := {i | 1 ≤ i ∧ i ≤ x.length ∧
    ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum}
  have value (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ x.length) :
      ∃ (h : j - 1 < s.length), s[j - 1] = (x.take j).sum := by
    have hh : j - 1 < N := by omega
    refine ⟨by omega, ?_⟩
    simpa only [show j - 1 + 1 = j by omega] using partialBlackSums_get p ⟨j - 1, hh⟩
  have hkM : k + 1 ∈ M := by
    refine ⟨by omega, by omega, ?_⟩
    intro j hj hjn
    obtain ⟨h, hjv⟩ := value j hj hjn
    rw [hkval, ← hjv]
    exact hmin.2 _ (List.getElem_mem h)
  have heq : discreteVervaatTime p = k + 1 := by
    change s.idxOf (s.min?.getD 0) + 1 = _
    rw [hm]
    rfl
  rw [heq]
  change k + 1 = sInf M
  refine le_antisymm ?_ (Nat.sInf_le hkM)
  have hi := Nat.sInf_mem (Set.nonempty_of_mem hkM)
  change 1 ≤ sInf M ∧ sInf M ≤ x.length ∧ _ at hi
  obtain ⟨h, hv⟩ := value _ hi.1 hi.2.1
  have hm' : s[sInf M - 1] = m :=
    le_antisymm (hv.trans_le ((hi.2.2 _ hkM.1 hkM.2.1).trans_eq hkval))
      (hmin.2 _ (List.getElem_mem h))
  have hmem : m ∈ s.take (sInf M) := by
    have ht : sInf M - 1 < (s.take (sInf M)).length := by simp; omega
    have hmemb := List.getElem_mem ht
    rw [List.getElem_take, hm'] at hmemb
    exact hmemb
  have hidx := ((s.take_prefix (sInf M)).mem_iff_idxOf_lt_length _).mp hmem
  rw [List.length_take] at hidx
  omega

private noncomputable def vervaatWord (w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  w.rotate (vervaatIndex (w.map blackIncrement))

private theorem endpoint_blackBridge {N A : ℕ} (w : List (ℕ × ℕ)) (hw : w ∈ endpointWords N A) :
    w.map blackIncrement ∈ bridgeWords N := by
  refine ⟨by simpa using hw.1, ?_, hw.2.2⟩
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  exact blackIncrement_lower p

private theorem vervaatWord_rotate {N A : ℕ} (hN : 0 < N) {w : List (ℕ × ℕ)}
    (hw : w ∈ endpointWords N A) (i : ℕ) :
    vervaatWord (w.rotate i) = vervaatWord w := by
  have hx := endpoint_blackBridge w hw
  have hx' := endpoint_blackBridge _ (endpointWords_rotate w hw i)
  have hgood := isTreeExcursion_rotate_vervaatIndex hx'
  rw [List.map_rotate, List.rotate_rotate] at hgood
  have hlen : (w.map blackIncrement).length = N := hx.1
  have hmod : (i + vervaatIndex ((w.map blackIncrement).rotate i)) % N =
      vervaatIndex (w.map blackIncrement) % N := by
    apply (exists_unique_rotate_isTreeExcursion hx).unique
    · exact ⟨Nat.mod_lt _ hN, by simpa only [← hlen, List.rotate_mod] using hgood⟩
    · exact ⟨Nat.mod_lt _ hN, by
        simpa only [← hlen, List.rotate_mod] using isTreeExcursion_rotate_vervaatIndex hx⟩
  simp only [vervaatWord, List.map_rotate, List.rotate_rotate]
  conv_lhs => rw [← List.rotate_mod]
  conv_rhs => rw [← List.rotate_mod]
  rw [hw.1, hmod]

private theorem vervaatWord_eq {N A : ℕ} (hN : 0 < N) {w : List (ℕ × ℕ)}
    (hw : w ∈ excursionWords N A) : vervaatWord w = w := by
  have hx := endpoint_blackBridge w hw.1
  have hxexc : IsTreeExcursion (w.map blackIncrement) := by
    refine ⟨hx.2.1, hx.2.2, fun i hi => ?_⟩
    have h := hw.2.2.2 i hi
    norm_num at h
    omega
  have hv := (exists_unique_rotate_isTreeExcursion hx).unique
    (y₁ := vervaatIndex (w.map blackIncrement) % N) (y₂ := 0)
    ⟨Nat.mod_lt _ hN, by
      simpa only [← hx.1, List.rotate_mod] using isTreeExcursion_rotate_vervaatIndex hx⟩
    ⟨hN, by simpa only [List.rotate_zero]⟩
  rw [vervaatWord, ← List.rotate_mod, hw.1.1, hv, List.rotate_zero]

private def wordVector (N : ℕ) (w : List (ℕ × ℕ)) (i : Fin N) : ℕ × ℕ :=
  w.getD i.val (0, 0)

private theorem wordVector_prefix (N : ℕ) (p : ℕ → ℕ × ℕ) :
    wordVector N (pairPrefix N p) = prefixVector N p := by
  funext i
  simp [wordVector, pairPrefix]

private theorem vervaat_mass_mul (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 0 < N)
    (A : ℕ) (S : Set (Fin N → ℕ × ℕ)) :
    (N : ℝ≥0∞) * (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
      (pairExcursionEvent N A ∩ prefixVector N ⁻¹' S) =
      (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
        (pairEndpointEvent N A (-1) ∩
          (fun p => discreteVervaat (prefixVector N p)) ⁻¹' S) := by
  classical
  let W (w : List (ℕ × ℕ)) :=
    (w.map fun p => (twoCoordinateStepWeight (offspringWeights μBullet μCirc) p : ℝ≥0∞)).prod
  let T := wordVector N ⁻¹' S
  let Y := endpointWords N A
  let F := (Y ∩ vervaatWord ⁻¹' T).indicator W
  have hF (w : List (ℕ × ℕ)) (i : ℕ) : F (w.rotate i) = F w := by
    have hrot : w.rotate i ∈ Y ↔ w ∈ Y := by
      constructor
      · intro h
        have h' := endpointWords_rotate _ h (w.length - i % w.length)
        have hwlen : w.length = N := by simpa only [List.length_rotate] using h.1
        have hi : i % w.length + (w.length - i % w.length) = w.length := by
          have := Nat.mod_lt i (show 0 < w.length by omega)
          omega
        rwa [← List.rotate_mod w i, List.rotate_rotate, hi, List.rotate_length] at h'
      · exact fun h => endpointWords_rotate _ h i
    by_cases hw : w ∈ Y
    · have htest : w.rotate i ∈ Y ∩ vervaatWord ⁻¹' T ↔ w ∈ Y ∩ vervaatWord ⁻¹' T := by
        simp only [Set.mem_inter_iff, Set.mem_preimage, hrot, vervaatWord_rotate hN hw i]
      by_cases ht : w ∈ Y ∩ vervaatWord ⁻¹' T
      · rw [show F (w.rotate i) = W (w.rotate i) from Set.indicator_of_mem (htest.mpr ht) W,
          show F w = W w from Set.indicator_of_mem ht W]
        simp only [W, List.map_rotate, (List.rotate_perm _ _).prod_eq]
      · exact (Set.indicator_of_notMem (mt htest.mp ht) W).trans
          (Set.indicator_of_notMem ht W).symm
    · exact (Set.indicator_of_notMem (fun h => hw (hrot.mp h.1)) W).trans
        (Set.indicator_of_notMem (fun h => hw h.1) W).symm
  have h := pk_cycle blackIncrement blackIncrement_lower Y N 1 le_rfl
    (fun _ hw => ⟨hw.1, by simpa using hw.2.2⟩) endpointWords_rotate F hF
  rw [Nat.cast_one] at h
  change (N : ℝ≥0∞) * (∑' w, (excursionWords N A).indicator F w) =
    (1 : ℝ≥0∞) * ∑' w, Y.indicator F w at h
  have hleft : (excursionWords N A).indicator F =
      (excursionWords N A ∩ T).indicator W := by
    change (excursionWords N A).indicator ((Y ∩ vervaatWord ⁻¹' T).indicator W) = _
    rw [Set.indicator_indicator]
    apply congrArg (fun U : Set (List (ℕ × ℕ)) => U.indicator W)
    ext w
    change (w ∈ excursionWords N A ∧ (w ∈ Y ∧ vervaatWord w ∈ T)) ↔
      (w ∈ excursionWords N A ∧ w ∈ T)
    constructor
    · rintro ⟨hw, _, ht⟩
      exact ⟨hw, vervaatWord_eq hN hw ▸ ht⟩
    · rintro ⟨hw, ht⟩
      exact ⟨hw, hw.1, (vervaatWord_eq hN hw).symm ▸ ht⟩
  have hright : Y.indicator F = F := by
    change Y.indicator ((Y ∩ vervaatWord ⁻¹' T).indicator W) =
      (Y ∩ vervaatWord ⁻¹' T).indicator W
    rw [Set.indicator_indicator, ← Set.inter_assoc, Set.inter_self]
  rw [hleft, hright, one_mul] at h
  have hE : pairExcursionEvent N A ∩ prefixVector N ⁻¹' S =
      pairPrefix N ⁻¹' (excursionWords N A ∩ T) := by
    rw [pairExcursion_preimage]
    ext p
    simp [T, wordVector_prefix]
  have hB : pairEndpointEvent N A (-1) ∩ (fun p => discreteVervaat (prefixVector N p)) ⁻¹' S =
      pairPrefix N ⁻¹' (Y ∩ vervaatWord ⁻¹' T) := by
    rw [pairEndpoint_preimage]
    ext p
    have heq : wordVector N (vervaatWord (pairPrefix N p)) =
        discreteVervaat (prefixVector N p) := by
      unfold discreteVervaat
      rw [vervaatTime_eq hN]
      rfl
    simp [Y, T, heq]
  rw [hE, hB, pairPrefix_mass _ _ _ _ (fun _ hw => hw.1.1.1),
    pairPrefix_mass _ _ _ _ (fun _ hw => hw.1.1)]
  exact h

-- The same pushforward identity holds when the conditioning event has zero mass.
set_option linter.unusedVariables false in
/-- Lemma 3.2(ii): the Vervaat rotation sends the endpoint bridge law to the excursion law. -/
theorem lemma3_2_ii (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ)
    (hpos : 0 < (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
      (pairEndpointEvent N A (-1))) :
    ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairEndpointEvent N A (-1)]).map
        (fun p => discreteVervaat (fun i : Fin N => p i)) =
      ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairExcursionEvent N A]).map
        (fun p (i : Fin N) => p i) := by
  ext S hS
  have hm : Measurable (fun p => discreteVervaat (prefixVector N p)) :=
    (measurable_of_countable (discreteVervaat (N := N))).comp (measurable_prefix N)
  have hb : MeasurableSet (pairEndpointEvent N A (-1)) := by
    rw [pairEndpoint_preimage]
    exact measurable_pairPrefix N (by trivial)
  have he : MeasurableSet (pairExcursionEvent N A) := by
    rw [pairExcursion_preimage]
    exact measurable_pairPrefix N (by trivial)
  change ( _ : Measure (ℕ → ℕ × ℕ)).map (fun p => discreteVervaat (prefixVector N p)) S =
    ( _ : Measure (ℕ → ℕ × ℕ)).map (prefixVector N) S
  rw [Measure.map_apply hm hS, Measure.map_apply (measurable_prefix N) hS,
    ProbabilityTheory.cond_apply hb, ProbabilityTheory.cond_apply he,
    ← vervaat_mass_mul _ _ hN A S, ← excursion_mass_mul μBullet μCirc N A,
    ENNReal.mul_inv, mul_comm (N : ℝ≥0∞)⁻¹, mul_assoc,
    ← mul_assoc (N : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel
      (by exact_mod_cast (show N ≠ 0 by omega)) (ENNReal.natCast_ne_top N), one_mul]
  · exact Or.inl (by exact_mod_cast (show N ≠ 0 by omega))
  · exact Or.inl (ENNReal.natCast_ne_top N)


private theorem treeCount_inter_mass (μBullet μCirc : PMF ℕ) {N A : ℕ}
    (S : Set TwoTypeTree) (hS : MeasurableSet S) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A ∩ S) =
      ∑' t : CountCell .even N A, (Subtype.val ⁻¹' S).indicator
        (fun t => (twoTypeWeight (offspringWeights μBullet μCirc) t.1 : ℝ≥0∞)) t := by
  classical
  have hm : MeasurableSet (treeCountEvent .even N A) := trivial
  rw [finiteAlternatingBGWMeasure, Measure.sum_apply _ (hm.inter hS)]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (hm.inter hS), smul_eq_mul]
  let W (t : TwoTypeTree) := (twoTypeWeight (offspringWeights μBullet μCirc) t : ℝ≥0∞)
  change _ = ∑' t : CountCell .even N A, (Subtype.val ⁻¹' S).indicator (fun t => W t.1) t
  have hatom (t : CountCell .even N A) :
      (Subtype.val ⁻¹' S).indicator (fun t : CountCell .even N A => W t.1) t =
        S.indicator W t.1 := by
    by_cases ht : t.1 ∈ S <;> simp [ht]
  simp_rw [hatom]
  change _ = ∑' t : treeCountEvent .even N A, S.indicator W t.1
  rw [tsum_subtype]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ treeCountEvent .even N A <;>
    by_cases hs : t ∈ S <;> simp [ht, hs, W]

private theorem treeCount_cond_map (μBullet μCirc : PMF ℕ) {N A : ℕ}
    (hc : 0 < countNormalizer (offspringWeights μBullet μCirc) .even N A) :
    let _ : MeasurableSpace (CountCell .even N A) := ⊤
    ((finiteAlternatingBGWMeasure μBullet μCirc)[|treeCountEvent .even N A]).map
        (fun t (i : Fin N) => treePairCode t i) =
      (countPMF (offspringWeights μBullet μCirc) .even N A hc).toMeasure.map
        (fun (t : CountCell .even N A) (i : Fin N) => treePairCode t.1 i) := by
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  ext S hS
  have hm : MeasurableSet (treeCountEvent .even N A) := trivial
  rw [Measure.map_apply Measurable.of_discrete hS, Measure.map_apply Measurable.of_discrete hS,
    ProbabilityTheory.cond_apply hm, finiteAlternatingBGWMeasure_count,
    treeCount_inter_mass _ _ _ (by trivial), PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro t
  by_cases ht : (fun i : Fin N => treePairCode t.1 i) ∈ S <;>
    simp [ht, countPMF_apply, div_eq_mul_inv, mul_comm]

private theorem endpoint_cond_map (μBullet μCirc : PMF ℕ) {N A : ℕ} (hN : 0 < N)
    (hb : 0 < twoCoordinateNormalizer (offspringWeights μBullet μCirc) N A (N - 1)) :
    let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
    ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairEndpointEvent N A (-1)]).map
        (fun p => discreteVervaat (prefixVector N p)) =
      (twoCoordinateLaw (offspringWeights μBullet μCirc) N A (N - 1) hb).toMeasure.map
        (fun p => discreteVervaat p.1) := by
  classical
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  ext S hS
  have hm : Measurable (fun p => discreteVervaat (prefixVector N p)) :=
    (measurable_of_countable (discreteVervaat (N := N))).comp (measurable_prefix N)
  have he : pairEndpointEvent N A (-1) = prefixVector N ⁻¹' pairSumEvent N A (N - 1) := by
    ext p
    have hh := Fin.sum_univ_eq_sum_range (fun j => (p j).1) N
    have hh' := Fin.sum_univ_eq_sum_range (fun j => (p j).2) N
    simp only [pairEndpointEvent, Set.mem_ofPred_eq, Set.mem_preimage, pairSumEvent, prefixVector,
      hh, hh', hiddenSum, blackSum, centredBlackSum]
    omega
  have hme : MeasurableSet (pairEndpointEvent N A (-1)) :=
    he ▸ (measurable_prefix N (Set.to_countable _).measurableSet)
  rw [Measure.map_apply hm hS, Measure.map_apply Measurable.of_discrete hS,
    ProbabilityTheory.cond_apply hme,
    pairPathLaw_endpoint μBullet μCirc N A (-1) (by omega),
    show ((N : ℤ) + -1).toNat = N - 1 by omega, he]
  have hE : prefixVector N ⁻¹' pairSumEvent N A (N - 1) ∩
        (fun p => discreteVervaat (prefixVector N p)) ⁻¹' S =
      prefixVector N ⁻¹' (pairSumEvent N A (N - 1) ∩ discreteVervaat ⁻¹' S) := rfl
  rw [hE, ← Measure.map_apply (measurable_prefix N) ((Set.to_countable _).measurableSet)]
  obtain ⟨Q, hQ, hLaw⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => μBullet) (fun _ => μCirc) 0
  have hw : (fun c : VertexType =>
      if c = .even then stepWeights μBullet else stepWeights μCirc) =
      offspringWeights μBullet μCirc := by
    funext c
    cases c <;> simp [offspringWeights]
  rw [hw] at hQ
  change _ * ((twoCoordinateWalkSequenceLaw (fun _ => μBullet) (fun _ => μCirc) 0 :
    Measure (ℕ → ℕ × ℕ)).map (prefixVector N)) _ = _
  rw [hLaw, map_prefix, ← Measure.tsum_indicator_apply_singleton _ _
    ((Set.to_countable _).measurableSet)]
  simp_rw [Measure.pi_singleton, hQ]
  rw [← Set.indicator_indicator, ← tsum_subtype (pairSumEvent N A (N - 1)),
    PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_left]
  change (∑' t : TwoCoordinateBridge N A (N - 1), _ ) = _
  apply tsum_congr
  intro t
  by_cases ht : discreteVervaat t.1 ∈ S <;>
    simp [ht, twoCoordinateLaw_apply, twoCoordinateWeight, div_eq_mul_inv, mul_comm]

private noncomputable def codingPaths {N : ℕ} (A : ℕ) (f : Fin N → ℕ × ℕ) : D 1 (ℝ × ℝ) :=
  pairedPath (stepPath ((List.ofFn f).map blackIncrement) 1)
    (stepPath ((List.ofFn f).map fun p => (p.1 : ℤ)) A)

private theorem stepPath_word_eq {x y : List ℤ} {B : ℝ}
    (hB : B ≠ 0) (hlen : x.length = y.length) (h : stepPath x B = stepPath y B) : x = y := by
  open BGW.Laminations.SimplyGeneratedNoncrossingPartition in
  have hp (i : ℕ) (hi : i ≤ x.length) (hx : 0 < x.length) : (x.take i).sum = (y.take i).sum := by
    let a := gridTime x i hi
    let b := gridTime y i (by omega)
    have hab : a = b := by
      apply Subtype.ext
      change (i : ℝ) / x.length = (i : ℝ) / y.length
      rw [hlen]
    have he : ((x.take i).sum : ℝ) / B = ((y.take i).sum : ℝ) / B := by
      calc
        _ = stepPath x B a := (stepPath_gridTime _ _ hx _).symm
        _ = stepPath y B b := by rw [← hab, h]
        _ = _ := stepPath_gridTime _ _ (by omega) _
    field_simp [hB] at he
    exact_mod_cast he
  apply List.ext_getElem hlen
  intro i hi hj
  have hb := hp i hi.le (by omega)
  have ht := hp (i + 1) (by omega) (by omega)
  rw [List.sum_take_succ _ _ hi, List.sum_take_succ _ _ hj, hb] at ht
  exact add_left_cancel ht

private theorem codingPaths_injOn {N : ℕ} (A : ℕ) :
    Set.InjOn (codingPaths (N := N) A) {f | (∑ i, (f i).1) = A} := by
  intro f hf g hg h
  have h₁ := congrArg (fun p : D 1 (ℝ × ℝ) => pairFst p) h
  have h₂ := congrArg (fun p : D 1 (ℝ × ℝ) => pairSnd p) h
  change stepPath ((List.ofFn f).map blackIncrement) 1 =
    stepPath ((List.ofFn g).map blackIncrement) 1 at h₁
  change stepPath ((List.ofFn f).map fun p => (p.1 : ℤ)) A =
    stepPath ((List.ofFn g).map fun p => (p.1 : ℤ)) A at h₂
  have hb := stepPath_word_eq one_ne_zero (by simp) h₁
  funext i
  have ht := congrArg (fun x : List ℤ => x.getD (i : ℕ) 0) hb
  simp [List.getD_eq_getElem?_getD, i.2, blackIncrement] at ht
  apply Prod.ext ?_ (by omega)
  by_cases hA : A = 0
  · have hzero (x : Fin N → ℕ × ℕ) (hx : (∑ i, (x i).1) = A) : (x i).1 = 0 := by
      have hh := Finset.single_le_sum (f := fun i => (x i).1) (fun k _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    exact (hzero f hf).trans (hzero g hg).symm
  · have hw := stepPath_word_eq (by exact_mod_cast hA) (by simp) h₂
    have ht := congrArg (fun x : List ℤ => x.getD (i : ℕ) 0) hw
    simpa [List.getD_eq_getElem?_getD, i.2] using ht

private def countCode {N A : ℕ} (t : CountCell .even N A) (i : Fin N) : ℕ × ℕ :=
  treePairCode t.1 i

private theorem countCode_clock {N A : ℕ} (t : CountCell .even N A) :
    (List.ofFn (countCode t)).map Prod.fst = (parityDegrees t.1.tree).1 := by
  have hlen : (parityDegrees t.1.tree).1.length = N := by
    simpa only [count, t.2.1] using t.2.2.1
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  simp [countCode, treePairCode, List.getD_eq_getElem?_getD, hj]

private theorem countCode_residual {N A : ℕ} (t : CountCell .even N A) :
    (List.ofFn (countCode t)).map blackIncrement = blackIncrements t.1.tree := by
  apply List.ext_getElem (by simp [blackIncrements, length_evenDepthAddresses t])
  intro i hi hj
  have h : i < (evenDepthAddresses t.1.tree).length := by simpa [blackIncrements] using hj
  simp [countCode, treePairCode, blackIncrement, blackIncrements,
    List.getD_eq_getElem?_getD, h]

private theorem countCode_paths {N A : ℕ} (t : CountCell .even N A) :
    codingPaths A (countCode t) =
      pairedPath (blackResidualPath t.1.tree 1) (whiteChildPrefixClock t.1.tree A) := by
  unfold codingPaths blackResidualPath whiteChildPrefixClock
  rw [countCode_residual, AuxCoding.childDegrees_cast_eq_parityDegrees,
    ← countCode_clock t, List.map_map]
  rfl

private theorem bridgeCode_paths {N A : ℕ} (hN : 0 < N)
    (p : TwoCoordinateBridge N A (N - 1)) :
    codingPaths A (discreteVervaat p.1) = jointVervaatStep N 1 A (fun i =>
      (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)) := by
  let x : ℕ → ℕ × ℕ := fun i =>
    (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)
  have hx : List.ofFn p.1 = (List.range N).map x := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have h : i < N := by simpa using hi
    simp [x, extendIncrements, h]
  have hrot : List.ofFn (discreteVervaat p.1) = vervaatWord (List.ofFn p.1) := by
    apply List.ext_getElem (by simp [vervaatWord])
    intro i hi hj
    have hiN : i < N := by simpa using hi
    simp [vervaatWord, discreteVervaat, vervaatTime_eq hN, List.getD_eq_getElem?_getD,
      hiN]
  change _ = jointVervaatStep N 1 A x
  simp only [codingPaths, hrot, vervaatWord, hx, jointVervaatStep, ordinaryResidualIncrements,
    ordinaryClockIncrements, List.map_rotate, List.map_map]
  rfl

private theorem bridgeCode_sum {N A B : ℕ} (p : TwoCoordinateBridge N A B) :
    (∑ i, (discreteVervaat p.1 i).1) = A := by
  have he : List.ofFn (discreteVervaat p.1) = (List.ofFn p.1).rotate (discreteVervaatTime p.1) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hiN : i < N := by simpa using hi
    simp [discreteVervaat, List.getD_eq_getElem?_getD, hiN]
  change (∑ i, (Prod.fst ∘ discreteVervaat p.1) i) = A
  rw [← List.sum_ofFn, ← List.map_ofFn, he, List.map_rotate, (List.rotate_perm _ _).sum_eq,
    List.map_ofFn, List.sum_ofFn]
  exact p.2.1

-- The conditional coding identity holds for all offspring PMFs.
set_option linter.unusedVariables false in
/-- Lemma 3.1(ii): the finite tree code has the law of the walk conditioned to be an excursion. -/
theorem lemma3_1_ii (μBullet μCirc : PMF ℕ)
    (hμBullet : NondegenerateOffspring μBullet) (hμCirc : NondegenerateOffspring μCirc)
    {N : ℕ} (hN : 1 ≤ N) (A : ℕ)
    (hpos : 0 < finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A)) :
    ((finiteAlternatingBGWMeasure μBullet μCirc)[|treeCountEvent .even N A]).map
        (fun t (i : Fin N) => treePairCode t i.val) =
      ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairExcursionEvent N A]).map
        (fun p (i : Fin N) => p i) := by
  let w := offspringWeights μBullet μCirc
  rw [finiteAlternatingBGWMeasure_count] at hpos
  have hc : 0 < countNormalizer w .even N A := by exact_mod_cast hpos
  let hb := twoCoordinateNormalizer_pos_of_countNormalizer_pos w hc
  have hp : 0 < (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
      (pairEndpointEvent N A (-1)) := by
    rw [pairPathLaw_endpoint _ _ _ _ _ (by omega), show ((N : ℤ) + -1).toNat = N - 1 by omega]
    exact_mod_cast hb
  rw [← lemma3_2_ii _ _ hN A hp, treeCount_cond_map _ _ hc]
  change _ = ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairEndpointEvent N A (-1)]).map
    (fun p => discreteVervaat (prefixVector N p))
  rw [endpoint_cond_map _ _ hN hb]
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  ext S hS
  rw [Measure.map_apply Measurable.of_discrete hS, Measure.map_apply Measurable.of_discrete hS]
  let T := {f : Fin N → ℕ × ℕ | (∑ i, (f i).1) = A}
  let U := codingPaths A '' (S ∩ T)
  have hU : MeasurableSet U := ((Set.to_countable (S ∩ T)).image _).measurableSet
  have hinj := codingPaths_injOn (N := N) A
  have ht (t : CountCell .even N A) : countCode t ∈ T := by
    change (∑ i, (Prod.fst ∘ countCode t) i) = A
    rw [← List.sum_ofFn, ← List.map_ofFn, countCode_clock, (parityDegrees_sums _).1]
    simpa only [count, t.2.1] using t.2.2.2
  have hs {f : Fin N → ℕ × ℕ} (hf : f ∈ T) : codingPaths A f ∈ U ↔ f ∈ S := by
    constructor
    · rintro ⟨g, ⟨hgs, hgt⟩, hg⟩
      exact hinj hgt hf hg ▸ hgs
    · exact fun hg => ⟨f, ⟨hg, hf⟩, rfl⟩
  have hpaths := congrArg (fun m : Measure (D 1 (ℝ × ℝ)) => m U)
    (jointBridgeLaw_vervaat w N A hc 1)
  rw [Measure.map_apply Measurable.of_discrete hU, Measure.map_apply Measurable.of_discrete hU] at hpaths
  convert hpaths using 2
  · ext t
    exact (hs (ht t)).symm.trans (by simp only [Set.mem_preimage, countCode_paths])
  · ext p
    exact (hs (bridgeCode_sum p)).symm.trans (by simp only [Set.mem_preimage, bridgeCode_paths hN])


end

end MinimalFactorizationsLongCycle.Proofs
