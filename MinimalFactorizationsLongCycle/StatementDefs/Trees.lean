/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Levy
public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Multitype.TwoType.BorelZeroDensity
public import BGW.Multitype.TwoType.ExceptionalRootTransferForestAux
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxInversion
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

open BGW BGW.Skorokhod BGW.Multitype.TwoType
open BGW.Probability.BridgeConvergence
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace MinimalFactorizationsLongCycle

noncomputable section

/-- The probability rows `μ•_n` and `μ°_n` of `eq:mubn_mucn`, parametrized by
the size `n` and prefix length `K_n`. Even depth is black. -/
def paperOffspring (n K : ℕ) (color : VertexType) : PMF ℕ :=
  LongCycleFactorization.rowPMF (LongCycleFactorization.parameter (n - K) (K + 1) color)

/-- The weights of `μ•_n` and `μ°_n` in `eq:mubn_mucn` for the tree and bridge
normalizers. They agree with the PMF atoms when `K < n`. -/
def paperOffspringWeights (n K : ℕ) : VertexType → ℕ → ℝ≥0 :=
  LongCycleFactorization.rows (n - K) (K + 1)

/-- The offspring means `m•_n` and `m°_n` in Lemma 3.5. -/
def paperOffspringMean (n K : ℕ) : VertexType → ℝ
  | .even => ((K : ℝ) + 1) / ((n - K : ℕ) : ℝ)
  | .odd => ((n - K : ℕ) : ℝ) / ((K : ℝ) + 1)

/-- The offspring variances `(σ•_n)²` and `(σ°_n)²` in Lemma 3.5. -/
def paperOffspringVariance (n K : ℕ) (color : VertexType) : ℝ :=
  LongCycleFactorization.variance (LongCycleFactorization.parameter (n - K) (K + 1) color)

/-- The scale `D•_{n,N} = σ•_n √N` in Lemmas 3.9 and 4.11. At `N = n-K_n`
this is the black scale `Dbullet` used in the corrected joint limit. -/
def paperBlackScale (n K N : ℕ) : ℝ :=
  Real.sqrt (paperOffspringVariance n K .even * N)

/-- The white scale `D°_n = σ°_n √K_n` in Lemmas 3.10 and 4.11. -/
def paperWhiteScale (n K : ℕ) : ℝ :=
  Real.sqrt (paperOffspringVariance n K .odd * K)

/-- The full walk `S•` or `S°` of Section 3.2, formed by taking the cumulative
sums of the iid offspring sequence, including the zero at time zero. -/
def paperWalkLaw (n K : ℕ) (color : VertexType) : ProbabilityMeasure (ℕ → ℤ) :=
  (natIidLaw (paperOffspring n K color)).map fun steps N =>
    ∑ i ∈ Finset.range N, (steps i : ℤ)

/-- The marginal law of `S•_N` or `S°_N` in Section 3.2, on signed sites. -/
def paperWalkSumLaw (n K : ℕ) (color : VertexType) (N : ℕ) : Measure ℤ :=
  sumMeasureZ (paperOffspring n K color) N

/-- The iid `(H_i,B_i)` of `eq:HB`, with Lean index zero for the first pair. -/
def paperPairSequenceLaw (n K : ℕ) : ProbabilityMeasure (ℕ → ℕ × ℕ) :=
  twoCoordinateWalkSequenceLaw (fun _ => paperOffspring n K .even)
    (fun _ => paperOffspring n K .odd) n

/-- The walk values `(H̄_i,B̄_i)` in Section 3.2, including both zeros at `i = 0`. -/
def paperWalkCode (i : ℕ) (x : ℕ → ℕ × ℕ) : ℤ × ℤ :=
  rawEndpoint i x

/-- The dual tree `T_n = 𝒯(P_n)` of Section 4.2, formed from the partition
given by the first `K_n` transpositions. -/
def paperPrefixTree {n : ℕ} (K : ℕ) (f : MinimalFactorization (finRotate n)) :
    BGW.PlaneTree :=
  (blackCornerDualTreeEquiv n (prefixPartition n K f)).1

/-- The tree value `H̄_i(τ)` in Section 3.2, summed over the first `i` black
vertices in lexicographic order. The prefix saturates at the number of black vertices. -/
def paperTreeH (t : PlaneTree) (i : ℕ) : ℕ :=
  (((evenDepthAddresses t).take i).map (childDegreeAt t)).sum

/-- The tree value `B̄_i(τ)` in Section 3.2, for the lexicographically
ordered black vertices. It is extended by zero past the last step. -/
def paperTreeB (t : PlaneTree) (i : ℕ) : ℤ :=
  if i ≤ (blackIncrements t).length then ((blackIncrements t).take i).sum else 0

/-- The law of `𝒯_n` in Theorem 3.6(i), on finite plane trees, with black
root and counts `n-K_n`, `K_n+1`. Off the range `K_n < n` use a leaf. -/
def paperTreeLaw (n K : ℕ) : PMF PlaneTree :=
  if h : K < n then
    (countPMF (paperOffspringWeights n K) .even (n - K) (K + 1)
      (LongCycleFactorization.borelCountNormalizer_pos h)).map (fun t => t.1.tree)
  else PMF.pure PlaneTree.leaf

/-- The law of `𝒯̃_n` in Theorem 3.6(ii), on the same count cell with a
shifted black root offspring row. Off the range `K_n < n` use a leaf. -/
def paperShiftedTreeLaw (n K : ℕ) : PMF PlaneTree :=
  if h : K < n then
    (LongCycleFactorization.shiftedRootCountLaw n K h).map (fun t => t.1.tree)
  else PMF.pure PlaneTree.leaf

/-- The probability in corrected Proposition 4.8 that the maximum of
`ℓ_i^{•,n}` over `i : Fin (n-K_n)`, divided by `n`, is at least `ε`
under `𝒯̃_n`. An invalid size has tail value zero. -/
def paperShiftedCornerTail (n K : ℕ) (ε : ℝ) : ℝ :=
  if h : K < n then
    ((LongCycleFactorization.shiftedRootCountLaw n K h).toOuterMeasure
      {t | ε ≤ (countCellBlackRightCornerMax t : ℝ) / n}).toReal
  else 0

/-- The `𝒯̃^n` count event probability in Lemma 4.16(i).
The count normalizer sums the unconditioned shifted-root weights. -/
def paperShiftedCountMass (n K : ℕ) : ℝ :=
  rootCountNormalizer
    (Function.update (paperOffspringWeights n K) .even
      (degreeShift (paperOffspringWeights n K .even)))
    (paperOffspringWeights n K) .even (n - K) (K + 1)

/-- The two-large-fringes event in Lemma 3.15 and (B3).
The descendants of each white child count both colors and exclude that child. -/
def paperTwoLargeChildren (a : ℝ) (t : PlaneTree) : Prop :=
  ∃ u ∈ evenDepthAddresses t, ∃ s, t.fringe? u = some s ∧
    ∃ i j : Fin s.children.length, i ≠ j ∧
      a ≤ ((s.children.get i).size - 1 : ℕ) ∧
      a ≤ ((s.children.get j).size - 1 : ℕ)

/-- The good black-degree event in Lemma 3.13 and (B2). -/
def paperBlackDegreesAtMostTwo (t : PlaneTree) : Prop :=
  ∀ u ∈ evenDepthAddresses t, childDegreeAt t u ≤ 2

/-- The real probability of an event on `𝒯_n` or `𝒯̃_n`, as used in
Lemmas 3.12, 3.13 and 3.15, with all subsets of finite plane trees measurable. -/
def paperTreeProbability (law : PMF PlaneTree) (s : Set PlaneTree) : ℝ :=
  (law.toOuterMeasure s).toReal

/-- The law of the scaled `B̄(𝒯_n)` or `B̄(𝒯̃_n)` path on `[0,1]`, as in
Propositions 4.8 and 4.15. The scale is a spatial denominator. -/
def paperTreePathLaw (law : PMF PlaneTree) (scale : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  ⟨(law.map (fun t => blackResidualPath t scale)).toMeasure, inferInstance⟩

/-- The padded law of `c B̄/n` in Theorem 3.6, on translated time `[0,2]`. -/
def paperPaddedTreePathLaw (law : PMF PlaneTree) (n : ℕ) (c : ℝ) :
    ProbabilityMeasure (D 2 ℝ) :=
  (paperTreePathLaw law (n / c)).map paperZeroPad

/-- The joint observation in corrected Proposition 4.15, pairing `B̄/scale` with the uniform error of `H̄/K_n`. -/
def paperTreePathClockLaw (law : PMF PlaneTree) (K : ℕ) (scale : ℝ) :
    ProbabilityMeasure (D 1 ℝ × ℝ) :=
  ⟨(law.map (fun t => (blackResidualPath t scale,
    whiteChildPrefixClockError t K))).toMeasure, inferInstance⟩

/-- The `(H̄_1,B̄_1)` law for `𝒯̃_n` in Lemma 4.16(ii). -/
def paperFirstTreeStepLaw (law : PMF PlaneTree) : ProbabilityMeasure (ℕ × ℤ) :=
  ⟨(law.map (fun t => (paperTreeH t 1, paperTreeB t 1))).toMeasure, inferInstance⟩

/-- The centered pair `(Ĥ^(n),B̂^(n))` in corrected Lemmas 4.12–4.13.
The arguments are the black normalization `σ•_n √(n-K_n)` and the white
normalization `D°_n`. The white path subtracts
`((n-K_n)/(K_n+1)) (σ•_n √(n-K_n)) Ĥ^(n)` before division by `D°_n`. -/
def paperCenteredWalkLaw (n K : ℕ) (Db Dc : ℝ) : ProbabilityMeasure (D 1 (ℝ × ℝ)) :=
  (paperPairSequenceLaw n K).map (jointCenteredPath (n - K) (K + 1) Db Dc)

/-- The `B̄` marginal on the bridge cell `H̄_(n-K_n) = K_n+1, B̄_(n-K_n) = -1`
in Proposition 3.7. The invalid cell uses the zero path. -/
def paperBridgePathLaw (n K : ℕ) (scale : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  if h : K < n then
    ordinaryResidualLaw (fun _ => paperOffspringWeights n K) (fun _ => n - K)
      (fun _ => K + 1) (fun _ => scale) n (Nat.sub_pos_of_lt h)
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
        (LongCycleFactorization.borelCountNormalizer_pos h))
  else ⟨Measure.dirac (realStepPath 1 0 1 (fun _ => 0)), inferInstance⟩

/-- The corrected bridge-cell `(Ĥ^(n),B̂^(n))` law in Lemma 4.13.
An invalid cell uses the zero pair of paths. -/
def paperCenteredBridgeLaw (n K : ℕ) (Db Dc : ℝ) : ProbabilityMeasure (D 1 (ℝ × ℝ)) :=
  if h : K < n then
    jointBridgeLaw (fun _ => paperOffspringWeights n K) (fun _ => n - K)
      (fun _ => K + 1) (fun _ => Db) (fun _ => Dc) n (Nat.sub_pos_of_lt h)
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
        (LongCycleFactorization.borelCountNormalizer_pos h))
  else
    let zeroPath := realStepPath 1 0 1 (fun _ => 0)
    ⟨Measure.dirac (pairedPath zeroPath zeroPath), inferInstance⟩

/-- The joint law of `B̄/D°_n` and the uniform `H̄/K_n` error, on the
endpoint cell of corrected Corollary 4.14. An invalid cell uses a point mass. -/
def paperBridgePathClockLaw (n K : ℕ) : ProbabilityMeasure (D 1 ℝ × ℝ) :=
  if h : K < n then
    ordinaryResidualClockLaw (fun _ => paperOffspringWeights n K) (fun _ => n - K)
      (fun _ => K + 1) (fun _ => K) (fun _ => paperWhiteScale n K)
      n (Nat.sub_pos_of_lt h) (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
        (LongCycleFactorization.borelCountNormalizer_pos h))
  else ⟨Measure.dirac (realStepPath 1 0 1 (fun _ => 0), 0), inferInstance⟩

/-- The unconditioned pair of rescaled paths in Lemma 3.11, restricted to
`[0,T]`, with the paper's `u K_n` centering and `σ•_n √n` normalization. -/
def paperFiniteHorizonWalkLaw (n K : ℕ) (T : ℝ) : ProbabilityMeasure (D T (ℝ × ℝ)) :=
  (paperPairSequenceLaw n K).map fun x =>
    let Db := paperBlackScale n K n
    let h := realStepPath T (n - K) Db (fun i => (x i).1)
    let drift := ofContinuous (T := T)
      (⟨fun u => (u : ℝ) * K / Db, by fun_prop⟩ : C(Set.Icc (0 : ℝ) T, ℝ))
    let b := realStepPath T (n - K) (paperWhiteScale n K) (fun i => ((x i).2 : ℝ) - 1)
    pairedPath ⟨fun u => h u - drift u, (isCadlag h).sub (isCadlag drift)⟩ b

/-- The unshifted inverse-Gaussian density `q_u` of `eq:defqu`. -/
def paperIGDensity (c u x : ℝ) : ℝ :=
  igDensity c u (x - c * u)

/-- The integer number of steps `⌊u K_n⌋ + j` in Lemmas 3.10 and 4.11.
Negative indices are zero for the finitely many sizes where they can occur. -/
def paperWhiteWindowLength (K : ℕ) (u : ℝ) (j : ℤ) : ℕ :=
  (⌊u * (K : ℝ)⌋ + j).toNat

/-- The law of the white-first lexicographic minimum of remainder count pairs
from `𝓕^{•,n}_k` in Lemma 4.16(iii). An impossible count cell uses a point mass at zero. -/
def paperForestRemainderLaw (n K k i₀ : ℕ) : ProbabilityMeasure (ℕ × ℕ) :=
  let weights := paperOffspringWeights n K
  let N := n - K - 1
  let A := K + 1 - i₀
  if h : 0 < orderedBlackForestNormalizer weights k N A then
    if hk : 0 < k then
      ⟨((orderedBlackForestPMF weights k N A h).map fun f =>
        ofLex (Finset.univ.inf' (⟨⟨0, hk⟩, Finset.mem_univ _⟩)
          (fun i : Fin k => toLex (A - (f.1 i).2.1.1, N - (f.1 i).1.1)))).toMeasure,
        inferInstance⟩
    else ⟨Measure.dirac (0, 0), inferInstance⟩
  else ⟨Measure.dirac (0, 0), inferInstance⟩

/-- The iid white-rooted two-generation packets for `ν^n` in Lemma 4.17.
The second coordinate is the number of white grandchildren. -/
def paperWhitePacketLaw (n K : ℕ) : ProbabilityMeasure (ℕ → ℕ × ℕ) :=
  twoCoordinateWalkSequenceLaw (fun _ => paperOffspring n K .odd)
    (fun _ => paperOffspring n K .even) n

/-- The walk `W̄^n` in Lemma 4.17, with increments distributed as `ν^n` shifted by −1. -/
def paperWhitePacketWalk (x : ℕ → ℕ × ℕ) (k : ℕ) : ℤ :=
  (paperWalkCode k x).2

/-- The first positive weak upper ladder time `T^n` in Lemma 4.17.
The empty infimum is zero. -/
def paperWhiteLadderTime (x : ℕ → ℕ × ℕ) : ℕ :=
  sInf {k | 0 < k ∧ ∀ j ≤ k, paperWhitePacketWalk x j ≤ paperWhitePacketWalk x k}

/-- The variance `σ_n²` of `W̄^n_1` in Lemma 4.17.
The step has mean zero on the offspring parameter range. -/
def paperWhitePacketVariance (n K : ℕ) : ℝ :=
  paperOffspringMean n K .odd * paperOffspringVariance n K .even +
    (paperOffspringMean n K .even) ^ 2 * paperOffspringVariance n K .odd

end

end MinimalFactorizationsLongCycle
