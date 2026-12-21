/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.CombinatoricsAuxCoding
public import MinimalFactorizationsLongCycle.Proofs.CombinatoricsAuxFactorization
public import BGW.Multitype.TwoType.LongCycleFactorization

/-!
# Combinatorics of minimal factorizations and trees

Helper module of node N1 (Proposition 1.1, Corollary 1.2, Lemmas 2.1 to 2.4, Proposition 2.5,
Lemmas 3.1 to 3.5, Corollary 3.4).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology BGW.Multitype.TwoType

namespace MinimalFactorizationsLongCycle.Proofs

open MinimalFactorizationsLongCycle
open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization
open BGW.Multitype.TwoType
open BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge

/-- Proposition 1.1: the exact law of a prefix cycle partition. -/
theorem proposition1_1 {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n)
    (P : NonCrossingPartition n) :
    ((uniformFactorizationPMF n).map (prefixPartition n K)) P =
      if BGW.Combinatorics.NonCrossingPartition.blockCount P = n - K then
        (((((Nat.factorial K : ℝ≥0) * (Nat.factorial (n - K - 1) : ℝ≥0)) /
          (n : ℝ≥0) ^ (n - 2)) *
          BGW.Combinatorics.NonCrossingPartition.blockWeight factorizationWeight P *
          BGW.Combinatorics.NonCrossingPartition.blockWeight factorizationWeight
            (krewerasComplement P) : ℝ≥0) : ℝ≥0∞)
      else 0 := by
  let hF : Nonempty (MinimalFactorization (finRotate n)) := ⟨(uniformFactorizationPMF n).support_nonempty.some⟩
  rw [← prefixPartitionLaw_eq_map n K hF]
  exact prefixPartitionLaw_apply hK hKn hF P

/-- Lemma 2.1: the product formula for minimal transposition factorizations. -/
theorem lemma2_1 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fintype.card (MinimalFactorization σ) : ℝ≥0) =
      (Nat.factorial (n - (cyclePartition σ).parts.card) : ℝ≥0) *
        ∏ B ∈ (cyclePartition σ).parts, factorizationWeight B.card := by
  exact card_minimalFactorization σ

-- The library symmetry identity also covers the empty prefix.
set_option linter.unusedVariables false in
/-- Lemma 2.3: Kreweras complementation exchanges the two prefix laws. -/
theorem lemma2_3 {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n) :
    ((uniformFactorizationPMF n).map (prefixPartition n K)).map krewerasComplement =
      (uniformFactorizationPMF n).map (prefixPartition n (n - K - 1)) := by
  let hF : Nonempty (MinimalFactorization (finRotate n)) := ⟨(uniformFactorizationPMF n).support_nonempty.some⟩
  rw [← prefixPartitionLaw_eq_map n K hF, ← prefixPartitionLaw_eq_map n (n - K - 1) hF]
  exact prefixPartitionLaw_map_krewerasComplement hKn hF

/-- Lemma 2.4(i): the last black corner is determined by the fringe size. -/
theorem lemma2_4_i (t : PlaneTree) {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) (hv0 : v ≠ []) {s : PlaneTree}
    (hs : t.fringe? v = some s) :
    lastBlackCornerIndex t v + 1 =
      firstBlackCornerIndex t v + 1 + (s.size - 1) := by
  have h := lastBlackCornerIndex_eq t hv hv0 hs
  omega

/-- Lemma 2.4(ii): the first-corner and right-corner index identity. -/
theorem lemma2_4_ii (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) :
    firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 +
        blackCornersRightOf t (evenDepthAddresses t)[i] =
      i + (((parityDegrees t).1.take i).sum) := by
  exact firstBlackCornerIndex_add_right t hi0 hi

/-- Lemma 2.4(iii): bounds for the first and last black corners. -/
theorem lemma2_4_iii (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) {s : PlaneTree}
    (hs : t.fringe? (evenDepthAddresses t)[i] = some s) :
    (i ≤ firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ∧
      firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ≤
        i + whiteVertexCount t) ∧
    (i + (blackVertexCount s - 1) ≤
        lastBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ∧
      lastBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ≤
        i + (blackVertexCount s - 1) + 2 * whiteVertexCount t) := by
  exact ⟨firstBlackCornerIndex_bounds t hi0 hi, lastBlackCornerIndex_bounds t hi0 hi hs⟩

/-- Lemma 3.5(i): existence and uniqueness of the two normalized Borel rows. -/
theorem lemma3_5_i {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n) :
    ∃! ab : VertexType → ℝ × ℝ,
      (∀ c, 0 < (ab c).1 ∧ 0 < (ab c).2) ∧
      (∀ c, HasSum (fun k : ℕ => (ab c).1 * (ab c).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1) ∧
      (∀ c, Summable (fun k : ℕ => (k : ℝ) * ((ab c).1 * (ab c).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial)))) ∧
      (∑' k : ℕ, (k : ℝ) * ((ab .even).1 * (ab .even).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = ((K + 1 : ℕ) : ℝ) / (n - K : ℕ) ∧
      (∑' k : ℕ, (k : ℝ) * ((ab .odd).1 * (ab .odd).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (n - K : ℕ) / (K + 1 : ℕ) := by
  exact exists_unique_row_coefficients (by omega) (by omega)

private noncomputable def expWeight (p : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (-(p : ℝ)), (Real.exp_pos _).le⟩

private theorem expWeight_pos (p : ℝ≥0) : 0 < expWeight p := by
  change (0 : ℝ) < Real.exp (-(p : ℝ))
  exact Real.exp_pos _

private theorem row_eq_borelWeight (p : ℝ≥0) (k : ℕ) :
    row p k = borelWeight (expWeight p) (p * expWeight p) k := by
  apply NNReal.eq
  rw [coe_row]
  simp only [borelWeight, expWeight, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast]
  push_cast
  have hk : (((k : ℝ) + 1) ^ k / (k + 1).factorial) =
      (((k + 1 : ℕ) : ℝ) ^ (k - 1) / k.factorial) := by
    cases k with
    | zero => norm_num
    | succ k =>
        rw [Nat.factorial_succ]
        push_cast
        rw [div_eq_div_iff (by positivity) (by positivity)]
        rw [pow_succ]
        ring
  rw [hk]
  change _ = (↑(expWeight p * (p * expWeight p) ^ k) : ℝ) *
    (((k : ℝ) + 1) ^ (k - 1)) / k.factorial
  rw [show (↑(expWeight p * (p * expWeight p) ^ k) : ℝ) =
    Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k from rfl]
  push_cast
  ring

private theorem borelWeight_tilt (a b a₀ b₀ : ℝ≥0) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (k : ℕ) :
    borelWeight a b k = tilt (borelWeight a₀ b₀) (a / a₀) (b / b₀) k := by
  simp only [borelWeight, tilt]
  have ha₀' : a₀ ≠ 0 := ha₀.ne'
  have hb₀' : b₀ ≠ 0 := hb₀.ne'
  rw [div_pow]
  field_simp

private theorem rootTwoTypeWeight_tilt_even_root (rootW w : VertexType → ℕ → ℝ≥0)
    (cr c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .even) :
    rootTwoTypeWeight (twoTypeTilt rootW cr d) (twoTypeTilt w c d) t =
      (cr .even * c .even ^ (count t .even - 1) * c .odd ^ count t .odd *
        d .even ^ count t .odd * d .odd ^ (count t .even - 1)) *
      rootTwoTypeWeight rootW w t := by
  rcases t with ⟨tree, root⟩
  cases root with
  | odd => simp at ht
  | even =>
    rw [rootTwoTypeWeight_mk_even, rootTwoTypeWeight_mk_even]
    simp only [count, twoTypeTilt, tilt, prod_map_tilt]
    have h₁ := (parityDegrees_sums tree).1
    have h₂ := (parityDegrees_sums tree).2
    rw [parityDegrees_fst_eq_cons] at h₁ h₂ ⊢
    simp only [List.tail_cons, List.length_cons, List.sum_cons, Nat.add_sub_cancel] at h₁ h₂ ⊢
    have hsum : (parityDegrees tree).2.sum = (parityDegrees tree).1.tail.length := by
      omega
    rw [← h₁, hsum]
    simp only [pow_add]
    ac_rfl

private theorem rootCountNormalizer_tilt_even_root (rootW w : VertexType → ℕ → ℝ≥0)
    (cr c d : VertexType → ℝ≥0) (a b : ℕ) :
    rootCountNormalizer (twoTypeTilt rootW cr d) (twoTypeTilt w c d) .even a b =
      (cr .even * c .even ^ (a - 1) * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1)) *
        rootCountNormalizer rootW w .even a b := by
  unfold rootCountNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [rootTwoTypeWeight_tilt_even_root rootW w cr c d t.1 t.2.1, t.2.2.1, t.2.2.2]

private theorem coe_mul_div_coe_mul_left (k w n : ℝ≥0) (hk : k ≠ 0) :
    ((k * w : ℝ≥0) : ℝ≥0∞) / ((k * n : ℝ≥0) : ℝ≥0∞) =
      (w : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hk) ENNReal.coe_ne_top

private theorem rootCountPMF_tilt_even_root (rootW w : VertexType → ℕ → ℝ≥0)
    (cr c d : VertexType → ℝ≥0) (a b : ℕ)
    (h : 0 < rootCountNormalizer rootW w .even a b)
    (h' : 0 < rootCountNormalizer (twoTypeTilt rootW cr d) (twoTypeTilt w c d) .even a b) :
    rootCountPMF (twoTypeTilt rootW cr d) (twoTypeTilt w c d) .even a b h' =
      rootCountPMF rootW w .even a b h := by
  have hk : cr .even * c .even ^ (a - 1) * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1) ≠ 0 := by
    intro hk
    rw [rootCountNormalizer_tilt_even_root, hk] at h'
    simp at h'
  apply PMF.ext
  intro t
  rw [rootCountPMF_apply, rootCountPMF_apply,
    rootTwoTypeWeight_tilt_even_root rootW w cr c d t.1 t.2.1, t.2.2.1, t.2.2.2,
    rootCountNormalizer_tilt_even_root]
  exact coe_mul_div_coe_mul_left _ _ _ hk

-- The conditioned law depends on positivity of the weights alone.
set_option linter.unusedVariables false in
/-- Proposition 2.5: the dual tree has the shifted-root conditioned law. -/
theorem proposition2_5 {aBullet bBullet aCirc bCirc : ℝ≥0}
    (haBullet : 0 < aBullet) (hbBullet : 0 < bBullet)
    (haCirc : 0 < aCirc) (hbCirc : 0 < bCirc)
    (hμBullet : HasSum (fun i => (borelWeight aBullet bBullet i : ℝ)) 1)
    (hμCirc : HasSum (fun i => (borelWeight aCirc bCirc i : ℝ)) 1)
    {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n) :
    (uniformFactorizationPMF n).map (fun f =>
        (⟨(blackCornerDualTreeEquiv n (prefixPartition n K f)).1, .even⟩ : TwoTypeTree)) =
      (rootCountPMF
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
        (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn)).map
          (fun t : CountCell .even (n - K) (K + 1) => t.1) := by
  let p : VertexType → ℝ≥0 := parameter (n - K) (K + 1)
  let a₀ : VertexType → ℝ≥0 := fun c => expWeight (p c)
  let b₀ : VertexType → ℝ≥0 := fun c => p c * a₀ c
  let baseW : VertexType → ℕ → ℝ≥0 := borelWeights (a₀ .even) (b₀ .even) (a₀ .odd) (b₀ .odd)
  let baseRoot : VertexType → ℕ → ℝ≥0 :=
    Function.update baseW .even (degreeShift (baseW .even))
  let c : VertexType → ℝ≥0
    | .even => aBullet / a₀ .even
    | .odd => aCirc / a₀ .odd
  let d : VertexType → ℝ≥0
    | .even => bBullet / b₀ .even
    | .odd => bCirc / b₀ .odd
  let cr : VertexType → ℝ≥0
    | .even => c .even / d .even
    | .odd => c .odd
  have hN : 0 < n - K := by omega
  have hA : 0 < K + 1 := by omega
  have hp (col : VertexType) : 0 < p col := parameter_pos hN hA col
  have ha₀ (col : VertexType) : 0 < a₀ col := expWeight_pos _
  have hb₀ (col : VertexType) : 0 < b₀ col := mul_pos (hp col) (ha₀ col)
  have hrows : rows (n - K) (K + 1) = baseW := by
    funext col k
    cases col <;> exact row_eq_borelWeight _ _
  have hw : borelWeights aBullet bBullet aCirc bCirc = twoTypeTilt baseW c d := by
    funext col k
    cases col
    · exact borelWeight_tilt _ _ _ _ (ha₀ .even) (hb₀ .even) k
    · exact borelWeight_tilt _ _ _ _ (ha₀ .odd) (hb₀ .odd) k
  have hroot : Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
      (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)) =
      twoTypeTilt baseRoot cr d := by
    funext col k
    cases col
    · cases k with
      | zero => simp [baseRoot, twoTypeTilt, tilt]
      | succ k =>
          have hk := congrFun (congrFun hw .even) k
          simp only [baseRoot, Function.update_self, degreeShift_succ, twoTypeTilt, tilt,
            cr] at hk ⊢
          change _ = (c .even / d .even) * d .even ^ (k + 1) * baseW .even k
          rw [hk]
          have hd : d .even ≠ 0 := (div_pos hbBullet (hb₀ .even)).ne'
          field_simp
          ring
    · exact congrFun (congrFun hw .odd) k
  have hBase : 0 < rootCountNormalizer baseRoot baseW .even (n - K) (K + 1) := by
    exact borelRootCountNormalizer_pos (ha₀ .even) (hb₀ .even) (ha₀ .odd) (hb₀ .odd) hKn
  have hAr : 0 < rootCountNormalizer
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1) :=
    borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn
  have congrPMF {r₁ w₁ r₂ w₂ : VertexType → ℕ → ℝ≥0} (hr : r₁ = r₂)
      (hw' : w₁ = w₂) (h₁ : 0 < rootCountNormalizer r₁ w₁ .even (n - K) (K + 1))
      (h₂ : 0 < rootCountNormalizer r₂ w₂ .even (n - K) (K + 1)) :
      rootCountPMF r₁ w₁ .even (n - K) (K + 1) h₁ =
        rootCountPMF r₂ w₂ .even (n - K) (K + 1) h₂ := by
    subst r₂ w₂
    rfl
  have hTilt : 0 < rootCountNormalizer (twoTypeTilt baseRoot cr d) (twoTypeTilt baseW c d)
      .even (n - K) (K + 1) := hroot ▸ hw ▸ hAr
  have hLaw := (congrPMF hroot hw hAr hTilt).trans
    (rootCountPMF_tilt_even_root baseRoot baseW cr c d (n - K) (K + 1) hBase hTilt)
  let hF : Nonempty (MinimalFactorization (finRotate n)) :=
    ⟨(uniformFactorizationPMF n).support_nonempty.some⟩
  let dual (P : NonCrossingPartition n) : TwoTypeTree :=
    ⟨(blackCornerDualTreeEquiv n P).1, .even⟩
  change (uniformFactorizationPMF n).map (dual ∘ prefixPartition n K) = _
  rw [← PMF.map_comp, ← prefixPartitionLaw_eq_map n K hF,
    prefixPartitionLaw_map_dualTree_eq_shiftedRootCountLaw hK hKn hF]
  change _ = (rootCountPMF _ _ .even (n - K) (K + 1) hAr).map Subtype.val
  rw [hLaw]
  unfold LongCycleFactorization.shiftedRootCountLaw BGW.Multitype.TwoType.shiftedRootCountLaw
  exact congrArg (PMF.map Subtype.val)
    (congrPMF (congrArg (fun w => Function.update w .even (degreeShift (w .even))) hrows)
      hrows _ hBase)

private theorem variance_even_exact {m K : ℕ} (hKm : K < m) :
    variance (parameter (m - K) (K + 1) .even) = ((K + 1 : ℕ) : ℝ) *
      (((m - K : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2 / ((m - K : ℕ) : ℝ) ^ 3 := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  rw [variance_eq (parameter_lt_one hN hA .even)]
  simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add,
    Nat.cast_one]
  norm_num [Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne', ha.ne', (add_pos hn ha).ne'] ; ring

private theorem variance_odd_exact {m K : ℕ} (hKm : K < m) :
    variance (parameter (m - K) (K + 1) .odd) = ((m - K : ℕ) : ℝ) *
      (((m - K : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2 / ((K + 1 : ℕ) : ℝ) ^ 3 := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  rw [variance_eq (parameter_lt_one hN hA .odd)]
  simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add,
    Nat.cast_one]
  norm_num [Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne', ha.ne', (add_pos hn ha).ne'] ; ring

/-- Lemma 3.5(ii): the variance and tilt equivalents in the small-density regime. -/
theorem lemma3_5_ii (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKtop : Tendsto K atTop atTop)
    (hKn : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Asymptotics.IsEquivalent atTop
      (fun n => variance (parameter (n - K n) (K n + 1) .even))
      (fun n => (K n : ℝ) / n) ∧
    Asymptotics.IsEquivalent atTop
      (fun n => borelExponentialTilt (parameter (n - K n) (K n + 1) .even))
      (fun n => (K n : ℝ) / n) ∧
    Asymptotics.IsEquivalent atTop
      (fun n => variance (parameter (n - K n) (K n + 1) .odd))
      (fun n => ((n : ℝ) / K n) ^ 3) := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hKtop
  have hN : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hKn
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn'
    rw [Nat.cast_sub (by have := (hK n hn').2; omega), sub_div,
      div_self (by exact_mod_cast (show n ≠ 0 by omega))]
  have hA : Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := hKn.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with n
    push_cast
    ring
  have hm1 : Tendsto (fun n => (((n - K n : ℕ) : ℝ) + ((K n + 1 : ℕ) : ℝ)) /
      (n : ℝ)) atTop (𝓝 1) := by
    have h := hN.add hA
    rw [add_zero] at h
    simpa only [add_div] using h
  have hAK : Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) / (K n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hKR)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hKR.eventually_gt_atTop 0] with n hk
    have hk' : (0 : ℝ) < K n := hk
    push_cast
    field_simp
  have he : Asymptotics.IsEquivalent atTop
      (fun n => variance (parameter (n - K n) (K n + 1) .even))
      (fun n => (K n : ℝ) / n) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    rw [Pi.div_def]
    have hmN : Tendsto (fun n : ℕ => (n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hN.inv₀ one_ne_zero
    have h := hAK.mul ((hm1.pow 2).mul (hmN.pow 3))
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2, hKR.eventually_gt_atTop 0,
      hnR.eventually_gt_atTop 0] with n hn' hk hm
    have hKm : K n < n := by have := (hK n hn').2; omega
    have hN' : 0 < n - K n := by omega
    have hA' : 0 < K n + 1 := by omega
    have hk' : (0 : ℝ) < K n := hk
    have hn'' : (0 : ℝ) < ((n - K n : ℕ) : ℝ) := by exact_mod_cast hN'
    have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast hA'
    rw [variance_even_exact hKm]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hk'.ne', hm.ne', hn''.ne', ha.ne']
  refine ⟨he, ?_, ?_⟩
  · apply Asymptotics.isEquivalent_of_tendsto_one
    rw [Pi.div_def]
    have hp : Tendsto (fun n => (parameter (n - K n) (K n + 1) .even : ℝ)) atTop (𝓝 0) := by
      have h := hA.div hm1 (by norm_num)
      rw [zero_div] at h
      rw [Pi.div_def] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop 2, hnR.eventually_gt_atTop 0] with n hn' hm
      have hKm : K n < n := by have := (hK n hn').2; omega
      have hN' : 0 < n - K n := by omega
      have hn'' : (0 : ℝ) < ((n - K n : ℕ) : ℝ) := by exact_mod_cast hN'
      have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by positivity
      simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add,
        Nat.cast_one]
      field_simp [hm.ne', hn''.ne', ha.ne'] ; push_cast; ring
    have hpK : Tendsto (fun n => (parameter (n - K n) (K n + 1) .even : ℝ) /
        ((K n : ℝ) / n)) atTop (𝓝 1) := by
      have h := hAK.div hm1 one_ne_zero
      norm_num at h
      rw [Pi.div_def] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop 2, hKR.eventually_gt_atTop 0,
        hnR.eventually_gt_atTop 0] with n hn' hk hm
      have hKm : K n < n := by have := (hK n hn').2; omega
      have hN' : 0 < n - K n := by omega
      have hn'' : (0 : ℝ) < ((n - K n : ℕ) : ℝ) := by exact_mod_cast hN'
      have hk' : (0 : ℝ) < K n := hk
      simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add,
        Nat.cast_one]
      field_simp [hk'.ne', hm.ne', hn''.ne'] ; push_cast; ring
    have hexp : Tendsto (fun n => Real.exp (-(parameter (n - K n) (K n + 1) .even : ℝ)))
        atTop (𝓝 1) := by
      have hneg := hp.neg
      rw [neg_zero] at hneg
      have h := (Real.continuous_exp.tendsto 0).comp hneg
      rw [Real.exp_zero] at h
      exact h
    have h := hpK.mul hexp
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hKR.eventually_gt_atTop 0,
      hnR.eventually_gt_atTop 0] with n hk hm
    have hk' : (0 : ℝ) < K n := hk
    simp only [borelExponentialTilt]
    field_simp [hk'.ne', hm.ne']
  · apply Asymptotics.isEquivalent_of_tendsto_one
    rw [Pi.div_def]
    have hKA : Tendsto (fun n => (K n : ℝ) / ((K n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hAK.inv₀ one_ne_zero
    have h := hN.mul ((hm1.pow 2).mul (hKA.pow 3))
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2, hKR.eventually_gt_atTop 0,
      hnR.eventually_gt_atTop 0] with n hn' hk hm
    have hKm : K n < n := by have := (hK n hn').2; omega
    have hN' : 0 < n - K n := by omega
    have hA' : 0 < K n + 1 := by omega
    have hk' : (0 : ℝ) < K n := hk
    have hn'' : (0 : ℝ) < ((n - K n : ℕ) : ℝ) := by exact_mod_cast hN'
    have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast hA'
    rw [variance_odd_exact hKm]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hk'.ne', hm.ne', hn''.ne', ha.ne']

/-- Lemma 3.5(ii): the variance equivalents in the square-root regime. -/
theorem lemma3_5_ii_brownian (K : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKtop : Tendsto K atTop atTop)
    (hKn : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Asymptotics.IsEquivalent atTop
      (fun n => variance (parameter (n - K n) (K n + 1) .even))
      (fun n => c / Real.sqrt n) ∧
    Asymptotics.IsEquivalent atTop
      (fun n => variance (parameter (n - K n) (K n + 1) .odd))
      (fun n => (n : ℝ) ^ (3 / 2 : ℝ) / c ^ 3) := by
  obtain ⟨he, -, ho⟩ := lemma3_5_ii K hK hKtop hKn
  constructor
  · apply he.trans
    apply Asymptotics.isEquivalent_of_tendsto_one
    rw [Pi.div_def]
    have h := hsqrt.div_const c
    rw [div_self hc.ne'] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
    field_simp [hc.ne', hs.ne', hn'.ne']
    nlinarith [Real.sq_sqrt hn'.le]
  · apply ho.trans
    apply Asymptotics.isEquivalent_of_tendsto_one
    rw [Pi.div_def]
    have hi := (hsqrt.inv₀ hc.ne').const_mul c
    rw [mul_inv_cancel₀ hc.ne'] at hi
    have hi' : Tendsto (fun n : ℕ => c * Real.sqrt (n : ℝ) / K n) atTop (𝓝 1) := by
      apply hi.congr'
      filter_upwards [eventually_ge_atTop 2, hKtop.eventually_gt_atTop 0] with n hn hk
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
      have hk' : (0 : ℝ) < K n := by exact_mod_cast hk
      field_simp [hs.ne', hk'.ne', hc.ne']
    have h := hi'.pow 3
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2, hKtop.eventually_gt_atTop 0] with n hn hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
    have hk' : (0 : ℝ) < K n := by exact_mod_cast hk
    have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' hn'.le (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    field_simp [hs.ne', hk'.ne', hc.ne', hn'.ne']
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hn'.le]

end MinimalFactorizationsLongCycle.Proofs
