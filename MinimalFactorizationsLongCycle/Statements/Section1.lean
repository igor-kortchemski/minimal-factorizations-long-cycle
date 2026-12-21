/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Combinatorics
public import MinimalFactorizationsLongCycle.Proofs.Combinatorics

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MinimalFactorizationsLongCycle

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization

local instance section1FactorizationMeasurableSpace {n : ℕ} :
    MeasurableSpace (MinimalFactorization (finRotate n)) := ⊤

/-- Proposition 1.1 (`prop:lawproduct`): for `1 ≤ K < n`, the cycle partition of the first
`K` factors of a uniform minimal factorization of the long cycle has the stated mass at every
noncrossing partition with `n - K` blocks. The two products are the block weights of the
partition and of its Kreweras complement; partitions with another block count have mass zero.

The factorization words are stored so that their reversed product is `finRotate n`, implementing
the paper's left-to-right multiplication convention.
Proved in `bgw` as `prefixPartitionLaw_apply`. -/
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
  exact Proofs.proposition1_1 hK hKn P

/-- Corollary 1.2(i) (`cor:marginals`): for `n ≥ 3`, deleting the last transposition from a
uniform minimal factorization and deleting its first transposition give the same distribution
on words of length `n - 2`. -/
theorem corollary1_2_i {n : ℕ} (hn : 3 ≤ n) :
    (uniformFactorizationPMF n).map (fun f => f.1.1.take (n - 2)) =
      (uniformFactorizationPMF n).map (fun f => f.1.1.drop 1) := by
  exact Proofs.corollary1_2_i hn

/-- Corollary 1.2(ii), exact first-transposition law (`eq:lawT1`): for `n ≥ 3`, `1 ≤ a`,
`1 ≤ i`, and `a + i ≤ n`, the probability that the first transposition is `(a,a+i)` (in
one-based labels) is the displayed factorial and block-weight formula. -/
theorem corollary1_2_ii_law {n a i : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hi : 1 ≤ i)
    (hai : a + i ≤ n) :
    ((uniformFactorizationPMF n).map firstTransposition)
        (Equiv.swap ⟨a - 1, by omega⟩ ⟨a + i - 1, by omega⟩) =
      (((((Nat.factorial (n - 2) : ℝ≥0) / (n : ℝ≥0) ^ (n - 2)) *
        factorizationWeight i * factorizationWeight (n - i) : ℝ≥0)) : ℝ≥0∞) := by
  exact Proofs.corollary1_2_ii_law hn ha hi hai

/-- Corollary 1.2(ii), gap limit (`eq:limit_length-first_transpo`): for each fixed positive
`i`, the probability that the endpoints of the first transposition differ by `i` converges to
`i^(i-2) / (i-1)! * exp(-i)`, the mass at `i` of the Borel distribution of parameter one. -/
theorem corollary1_2_ii_borel {i : ℕ} (hi : 1 ≤ i) :
    Tendsto
      (fun n => ((uniformFactorizationPMF n).toMeasure
        (firstTranspositionGapEvent i)).toReal)
      atTop
      (𝓝 (((i : ℝ) ^ (i - 2) / (Nat.factorial (i - 1) : ℝ)) *
        Real.exp (-(i : ℝ)))) := by
  exact Proofs.corollary1_2_ii_borel hi

/-- Corollary 1.2(ii), uniform endpoint limit (`cor:marginals`): if `a_n < b_n` are the
endpoints of the first transposition, then `a_n / n` converges in distribution to the uniform
law on `[0,1]`. The pushforward uses the smaller endpoint, and convergence is in the topology
of weak convergence on `ProbabilityMeasure ℝ`. -/
theorem corollary1_2_ii_uniform :
    Tendsto
      (fun n => (uniformFactorizationLaw n).map firstTranspositionLowerNormalized)
      atTop (𝓝 uniformUnitIntervalLaw) := by
  exact Proofs.corollary1_2_ii_uniform

end MinimalFactorizationsLongCycle
