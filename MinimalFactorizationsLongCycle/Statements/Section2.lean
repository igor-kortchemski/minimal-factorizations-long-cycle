/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Combinatorics
public import BGW.Multitype.TwoType.LongCycleFactorization
public import MinimalFactorizationsLongCycle.Proofs.Combinatorics

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MinimalFactorizationsLongCycle

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization
open BGW.Multitype.TwoType
open BGW.Multitype.TwoType.LongCycleFactorization

/-- Lemma 2.1 (`lem:minfact`): if `σ` is a permutation of `Fin n` whose cycle partition has `k`
blocks, then it has `(n-k)!` times the product over its cycle blocks of
`|B|^(|B|-2)/(|B|-1)!` minimal transposition factorizations. -/
theorem lemma2_1 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fintype.card (MinimalFactorization σ) : ℝ≥0) =
      (Nat.factorial (n - (cyclePartition σ).parts.card) : ℝ≥0) *
        ∏ B ∈ (cyclePartition σ).parts, factorizationWeight B.card := by
  exact Proofs.lemma2_1 σ

/-- Lemma 2.2 (`lem:observation`): for the `K`-prefix of a minimal factorization of the long
cycle, two labels lie in the same block of the prefix cycle partition exactly when they lie in
the same connected component of the transposition forest. Consequently the factorization
chords and the dotted prefix partition have the same intersection with the unit circle. -/
theorem lemma2_2 {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n - 1)
    (f : MinimalFactorization (finRotate n)) :
    (∀ i j : Fin n, (transpositionForest (f.1.1.take K)).Reachable i j ↔
      Equiv.Perm.SameCycle (f.1.1.take K).reverse.prod i j) ∧
    ((dottedCompacts (prefixPartition n K f) : Set ClosedDisk) ∩ unitCircleInDisk) =
      ((factorizationCompacts n K f : Set ClosedDisk) ∩ unitCircleInDisk) := by
  exact Proofs.lemma2_2 hK hKn f

/-- Lemma 2.3 (`lem:symmetry`): for `1 ≤ K < n`, the Kreweras complement of the `K`-prefix
partition has the same law as the `(n-K-1)`-prefix partition under a uniform minimal
factorization.
Proved in `bgw` as `prefixPartitionLaw_map_krewerasComplement`. -/
theorem lemma2_3 {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n) :
    ((uniformFactorizationPMF n).map (prefixPartition n K)).map krewerasComplement =
      (uniformFactorizationPMF n).map (prefixPartition n (n - K - 1)) := by
  exact Proofs.lemma2_3 hK hKn

/-- Lemma 2.4(i) (`lem:OnBlockLabels`): for a nonroot black vertex `v`, if `s` is its fringe
subtree, the one-based last black corner index equals the one-based first index plus the number
`s.size - 1` of strict descendants of `v`.
Proved in `bgw` as `lastBlackCornerIndex_eq`. -/
theorem lemma2_4_i (t : PlaneTree) {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) (hv0 : v ≠ []) {s : PlaneTree}
    (hs : t.fringe? v = some s) :
    lastBlackCornerIndex t v + 1 =
      firstBlackCornerIndex t v + 1 + (s.size - 1) := by
  exact Proofs.lemma2_4_i t hv hv0 hs

/-- Lemma 2.4(ii) (`lem:OnBlockLabels`), for the nonroot black vertex of zero-based index `i`:
`x_i + ℓ_i = i + ∑_{j<i} k_j` after the paper's one-based translation
`x_i = firstBlackCornerIndex + 1`. The term `blackCornersRightOf` is exactly `ℓ_i`.
Proved in `bgw` as `firstBlackCornerIndex_add_right`. -/
theorem lemma2_4_ii (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) :
    firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 +
        blackCornersRightOf t (evenDepthAddresses t)[i] =
      i + (((parityDegrees t).1.take i).sum) := by
  exact Proofs.lemma2_4_ii t hi0 hi

/-- Lemma 2.4(iii) (`lem:OnBlockLabels`), in the paper's one-based corner convention: for the
nonroot black vertex of index `i`, with black-descendant count `blackVertexCount s - 1` and
whole-tree white count `W`, both `i ≤ x_i ≤ i+W` and
`i+n_i^bullet ≤ y_i ≤ i+n_i^bullet+2W` hold.
Proved in `bgw` as `firstBlackCornerIndex_bounds` and `lastBlackCornerIndex_bounds`. -/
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
  exact Proofs.lemma2_4_iii t hi0 hi hs

/-- Proposition 2.5 (`prop:bitype`): let the black and white offspring rows be
`a*b^i*(i+1)^(i-1)/i!` with positive normalized parameters. Give the black root the shifted
offspring row `μ̃_bullet(i)=μ_bullet(i-1)`. Then the dual tree of the uniform `K`-prefix
partition has the shifted-root alternating BGW law conditioned on `n-K` black and `K+1` white
vertices.

The two `HasSum` hypotheses retain the paper's normalization assumptions; `bgw`'s comparison
identity is valid more generally for arbitrary weights. The root shift is `degreeShift`.
The general finite comparison is implemented in `bgw` as `borel_prop_bitype`. -/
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
  exact Proofs.proposition2_5 haBullet hbBullet haCirc hbCirc hμBullet hμCirc hK hKn

end MinimalFactorizationsLongCycle
