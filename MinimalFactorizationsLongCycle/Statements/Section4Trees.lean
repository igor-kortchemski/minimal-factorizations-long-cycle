/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
public import MinimalFactorizationsLongCycle.StatementDefs.Trees
public import MinimalFactorizationsLongCycle.Proofs.LocalLimits
public import MinimalFactorizationsLongCycle.Proofs.DeterministicConvergence
public import MinimalFactorizationsLongCycle.Proofs.BrownianRegime

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Laminations BGW.Skorokhod
open BGW.Multitype.TwoType BGW.ContinuumTrees.BrownianD
open BGW.Multitype.TwoType.LongCycleFactorization (limitingParameter limitingRows)
open BGW.Probability.BridgeConvergence
open scoped Topology NNReal Asymptotics

namespace MinimalFactorizationsLongCycle

/-- Proposition 4.5 (`prop:cvLamDeterm`), with completed-minimum (H1′).
The two Hausdorff distances use `paperCadlagSet`, the raw `L(Z)` in ℂ.
The path convergence in (B1) uses zero padding on translated time `[0,2]`. -/
theorem proposition4_5 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    {c : ℝ} (hc : 0 < c)
    (hB0 : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    (hB1 : Tendsto (fun n => paperZeroPad (blackResidualPath (paperPrefixTree (K n) (f n))
      (n / c))) atTop (𝓝 (paperZeroPad Z)))
    (hB2 : ∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n)))
    (hB3 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n))) :
    Tendsto (fun n => Metric.hausdorffDist
      (Subtype.val '' (forestCompact n (K n) (f n) : Set ClosedDisk)) (paperCadlagSet Z))
      atTop (𝓝 0) ∧
    Tendsto (fun n => Metric.hausdorffDist
      (Subtype.val '' (partitionCompact (prefixPartition n (K n) (f n)) : Set ClosedDisk))
      (paperCadlagSet Z)) atTop (𝓝 0) := by
  exact Proofs.proposition4_5 K hK f hc hB0 Z hZ hH0 hH1 hH2 hH3 hB1 hB2 hB3

/-- Lemma 4.6 (`lem:proche`). The degree and descendant bounds give an
eventual Hausdorff distance of at most `7ε` between the two finite compacts. -/
theorem lemma4_6 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    (hB2 : ∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n)))
    (hB3 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      dist (forestCompact n (K n) (f n)) (partitionCompact (prefixPartition n (K n) (f n))) ≤
        7 * ε := by
  exact Proofs.lemma4_6 K hK f hB2 hB3 hε

/-- Lemma 4.7 (`lem:approxJ1`), under the assumptions of corrected
Proposition 4.5. Interior chords correspond to limits of first level
successors of the discrete black path. -/
theorem lemma4_7 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    {c : ℝ} (hc : 0 < c)
    (hB0 : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    (hB1 : Tendsto (fun n => paperZeroPad (blackResidualPath (paperPrefixTree (K n) (f n))
      (n / c))) atTop (𝓝 (paperZeroPad Z)))
    (hB2 : ∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n)))
    (hB3 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n)))
    {s t : unitInterval} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    paperCadlagRel Z s t ↔
      ∃ i j : ℕ → ℕ,
        Tendsto (fun n => (i n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) ∧
        Tendsto (fun n => (j n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) ∧
        ∀ᶠ n in atTop,
          let tree := paperPrefixTree (K n) (f n)
          i n < j n ∧ j n ≤ n - K n ∧
          IsLeast {k : ℕ | i n < k ∧ k ≤ n - K n ∧
            paperTreeB tree k = paperTreeB tree (i n) - 1} (j n) := by
  exact Proofs.lemma4_7 K hK f hc hB0 Z hZ hH0 hH1 hH2 hH3 hB1 hB2 hB3 hs hst ht

/-- Corrected Proposition 4.8 (`prop:cvBH`). The shifted-root path has
scale `D°_n/√(1-γ)`. At positive density, the clock and the maximum
right-corner count over `0 ≤ i < n-K_n` obey the two stated probability bounds.
The corresponding path results in `bgw` are `tendsto_shiftedResidual_excursion`
and `tendsto_borelZeroDensityResidual_excursion`. The two bounds use
`tendsto_shiftedClock_and_corner` with the clock denominator adjusted from
`K_n+1` to `K_n`. -/
theorem proposition4_8 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperTreePathLaw (paperShiftedTreeLaw n (K n))
      ((1 / Real.sqrt (1 - γ)) * paperWhiteScale n (K n))) atTop (𝓝 brownianExcursionLaw) ∧
    (0 < γ → ∀ ε > (0 : ℝ),
      Tendsto (fun n => paperTreeProbability (paperShiftedTreeLaw n (K n))
        {t | ε ≤ whiteChildPrefixClockError t (K n)}) atTop (𝓝 0) ∧
      Tendsto (fun n => paperShiftedCornerTail n (K n) ε) atTop (𝓝 0)) := by
  exact Proofs.proposition4_8 K hK hγ0 hγ1 hsqrt hratio

/-- Proposition 4.10 (`prop:cvLamDetermBrownien`). The partition compacts
converge to the continuous coding under (D0), (D1), and (D2).
The library criterion uses its own compact convention.
Proved in `bgw` as `BGW.Laminations.LongCycleFactorization.tendsto_dottedCompacts_of_D0_D1_D2_of_C1`. -/
theorem proposition4_10 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (Z : C(unitInterval, ℝ)) (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0) (hC1 : C1 Z)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (paperPrefixTree (K n) (f n)) (scale n))
      atTop (𝓝 (ofContinuous (T := 1) Z)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (paperPrefixTree (K n) (f n)) (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (treeBlackRightCornerMax (paperPrefixTree (K n) (f n)) : ℝ) / n)
        atTop (𝓝 0)) :
    Tendsto (fun n => partitionCompact (prefixPartition n (K n) (f n))) atTop
      (𝓝 (paperContinuousCompacts Z)) := by
  exact Proofs.proposition4_10 K hK f hγ0 hγ1 hsqrt hratio Z hZ0 hZ1 hC1 scale hscale hD1 hD2

/-- Lemma 4.11 (`eq:ext1`, `eq:ext2`). The Gaussian local limits hold
uniformly on the black length window and the white integer offset window.
In the latter the walk length is `⌊u K_n⌋ + j` and the Gaussian variance is `u`.
The zero-density cases use `borelZeroDensity_blackLengthWindowLLT` and
`borelZeroDensity_whiteWindowLLT` in `bgw`. -/
theorem lemma4_11 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, u * (n : ℝ) ≤ (N : ℝ) → N ≤ n → ∀ k : ℤ,
      |paperBlackScale n (K n) N * (paperWalkSumLaw n (K n) .even N {k}).toReal -
        normalDensity 1 (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .even) /
          paperBlackScale n (K n) N)| < ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ (K n : ℝ) ^ (3 / 4 : ℝ) →
      let N := paperWhiteWindowLength (K n) u j
      ∀ k : ℤ, |paperWhiteScale n (K n) * (paperWalkSumLaw n (K n) .odd N {k}).toReal -
        normalDensity u (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .odd) /
          paperWhiteScale n (K n))| < ε) := by
  exact Proofs.lemma4_11 K hK hγ0 hγ1 hsqrt hratio hu hu1

/-- Corrected Lemma 4.12. The unconditioned centered pair converges to
independent standard Brownian motions. The black scale is
`σ•_n √(n-K_n) = Dbullet n (K n)`. The white centering uses that same factor.
The library formulation takes the scalar limits as inputs.
Proved in `bgw` as `BGW.Multitype.TwoType.jointWalkLaw_tendsto`. -/
theorem lemma4_12 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperCenteredWalkLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map (fun p => pairedPath p.1 p.2))) := by
  exact Proofs.lemma4_12 K hK hγ0 hγ1 hsqrt hratio

/-- Corrected Lemma 4.13. Under the joint endpoint conditioning the centered
pair with black scale `σ•_n √(n-K_n)` converges to independent standard Brownian bridges.
The library formulation takes scalar local limits and terminal control as inputs.
Proved in `bgw` as `BGW.Multitype.TwoType.jointBridgeLaw_tendsto`. -/
theorem lemma4_13 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperCenteredBridgeLaw n (K n)
      (Real.sqrt (paperOffspringVariance n (K n) .even * ((n - K n : ℕ) : ℝ)))
      (paperWhiteScale n (K n))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  exact Proofs.lemma4_13 K hK hγ0 hγ1 hsqrt hratio

/-- Corrected Corollary 4.14 (`cor:cvjointe`). The conditioned residual
scaled by `D°_n` converges to `X^br + √(γ/(1-γ)) W^br`, jointly with
the clock error converging to zero. The bridge coefficient at `γ = 0` is zero.
The library formulation takes the joint bridge limit as an input.
Proved in `bgw` as `BGW.Multitype.TwoType.ordinaryJointClock_tendsto`. -/
theorem corollary4_14 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperBridgePathClockLaw n (K n)) atTop
      (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath (Real.sqrt (γ / (1 - γ))))).prod
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  exact Proofs.corollary4_14 K hK hγ0 hγ1 hsqrt hratio

/-- Corrected Proposition 4.15 (`prop:final`). The ordinary conditioned
path with scale `D°_n/√(1-γ)` converges jointly with the vanishing clock error.
The library formulation takes the joint bridge limit and scale conditions as inputs.
Proved in `bgw` as `BGW.Multitype.TwoType.tendsto_ordinaryTreeExcursionLaw`. -/
theorem proposition4_15 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperTreePathClockLaw (paperTreeLaw n (K n)) (K n)
      ((1 / Real.sqrt (1 - γ)) * paperWhiteScale n (K n))) atTop
      (𝓝 (brownianExcursionLaw.prod (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  exact Proofs.proposition4_15 K hK hγ0 hγ1 hsqrt hratio

/-- Lemma 4.16(i) (`lem:tilde`). The probability of the two counts in the
unconditioned shifted-root tree is asymptotic to the stated multiple of `n⁻²`.
The limiting variances are those of the Borel rows at parameters `γ, 1-γ`. -/
theorem lemma4_16_i (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    let σb := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .even))
    let σw := Real.sqrt (LongCycleFactorization.variance (limitingParameter γ .odd))
    let rootMean := ∑' a : ℕ, (a + 1 : ℝ) * (limitingRows γ .even a : ℝ)
    (fun n => paperShiftedCountMass n (K n)) ~[atTop]
      (fun n : ℕ => rootMean / (2 * Real.pi * σb * σw * γ * Real.sqrt (γ * (1 - γ))) /
        (n : ℝ) ^ 2) := by
  exact Proofs.lemma4_16_i K hK hγ0 hγ1 hsqrt hratio

/-- Lemma 4.16(ii) (`lem:tilde`). The first-step pair of the shifted-root
conditioned tree converges in law on the discrete pair space. -/
theorem lemma4_16_ii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ law : ProbabilityMeasure (ℕ × ℤ),
      Tendsto (fun n => paperFirstTreeStepLaw (paperShiftedTreeLaw n (K n))) atTop (𝓝 law) := by
  exact Proofs.lemma4_16_ii K hK hγ0 hγ1 hsqrt hratio

/-- Lemma 4.16(iii) (`lem:tilde`). For fixed `k ≥ 1` and `i₀`, the
white-first lexicographic minimum of the forest remainder pairs converges
in law under the stated two-color total conditioning. -/
theorem lemma4_16_iii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (k i₀ : ℕ) (hk : 1 ≤ k) :
    ∃ law : ProbabilityMeasure (ℕ × ℕ),
      Tendsto (fun n => paperForestRemainderLaw n (K n) k i₀) atTop (𝓝 law) := by
  exact Proofs.lemma4_16_iii K hK hγ0 hγ1 hsqrt hratio k i₀ hk

/-- Lemma 4.17(i) (`lem:moments`). Uniform exponential moments of an
arbitrary sequence of centered real random variables give a uniform
quadratic exponential bound for small positive arguments. The proof uses
a bound for a single random variable with explicit uniform constants.
Proved in `bgw` as `centered_mgf_le` (private). -/
theorem lemma4_17_i {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ)
    (hY : ∀ n ≥ 1, Measurable (Y n))
    (hcenter : ∀ n ≥ 1, (∫ ω, Y n ω ∂μ) = 0)
    {a C₁ : ℝ} (ha : 0 < a) (hC₁ : 0 < C₁)
    (hmoment : ∀ n ≥ 1, Integrable (fun ω => Real.exp (a * |Y n ω|)) μ ∧
      (∫ ω, Real.exp (a * |Y n ω|) ∂μ) ≤ C₁) :
    ∃ C₂ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l : ℝ, 0 < l → l < η →
      ∀ n ≥ 1, Integrable (fun ω => Real.exp (l * Y n ω)) μ ∧
        (∫ ω, Real.exp (l * Y n ω) ∂μ) ≤ Real.exp (C₂ * l ^ 2) := by
  exact Proofs.lemma4_17_i μ Y hY hcenter ha hC₁ hmoment

/-- Lemma 4.17(ii) (`lem:moments`). The step of the centered white packet
walk has a uniform quadratic exponential bound. The library version takes
uniform exponential step moments as an input.
Proved in `bgw` as `step_ladder_uniformMGF` (private, step clause). -/
theorem lemma4_17_ii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l : ℝ, 0 < l → l < η →
      ∀ n ≥ 2,
        let μ := (paperWhitePacketLaw n (K n)).toMeasure
        let mgfIntegrand := fun x => Real.exp (l * (paperWhitePacketWalk x 1 : ℝ))
        Integrable mgfIntegrand μ ∧ (∫ x, mgfIntegrand x ∂μ) ≤ Real.exp (C * l ^ 2) := by
  exact Proofs.lemma4_17_ii K hK hγ0 hγ1 hsqrt hratio

/-- Lemma 4.17(iii) (`lem:moments`). The first weak ladder height, centered
by half the step variance, has a uniform quadratic exponential bound.
The library version takes uniform exponential step moments as an input.
Proved in `bgw` as `step_ladder_uniformMGF` (private, ladder clause). -/
theorem lemma4_17_iii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l : ℝ, 0 < l → l < η →
      ∀ n ≥ 2,
        let μ := (paperWhitePacketLaw n (K n)).toMeasure
        let mgfIntegrand := fun x =>
          Real.exp (l * ((paperWhitePacketWalk x (paperWhiteLadderTime x) : ℝ) -
            paperWhitePacketVariance n (K n) / 2))
        Integrable mgfIntegrand μ ∧ (∫ x, mgfIntegrand x ∂μ) ≤ Real.exp (C * l ^ 2) := by
  exact Proofs.lemma4_17_iii K hK hγ0 hγ1 hsqrt hratio

end MinimalFactorizationsLongCycle
