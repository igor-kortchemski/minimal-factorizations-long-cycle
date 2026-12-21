/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees
public import MinimalFactorizationsLongCycle.Proofs.LocalLimits
public import MinimalFactorizationsLongCycle.Proofs.BridgeLimit
public import MinimalFactorizationsLongCycle.Proofs.ExcursionLimit

@[expose] public section

open Filter MeasureTheory
open BGW.Skorokhod BGW.ContinuumTrees.BrownianD BGW.Multitype.TwoType
open BGW.Probability.BridgeConvergence
open scoped Topology NNReal

namespace MinimalFactorizationsLongCycle

/-- Theorem 3.6 (`thm:cvXexc`). Both the ordinary and shifted-root conditioned
tree paths, scaled by `c/n` and padded to translated time `[0,2]`, converge
to the padded excursion of every bridge law at parameter `c`. -/
theorem theorem3_6 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    let limit : ProbabilityMeasure (D 2 ℝ) :=
      ⟨igPaddedExcursionLaw c ν, by unfold igPaddedExcursionLaw igExcursionLaw; infer_instance⟩
    Tendsto (fun n => paperPaddedTreePathLaw (paperTreeLaw n (K n)) n c) atTop (𝓝 limit) ∧
    Tendsto (fun n => paperPaddedTreePathLaw (paperShiftedTreeLaw n (K n)) n c) atTop (𝓝 limit) := by
  exact Proofs.theorem3_6 K hK hc hscale ν hν

/-- Proposition 3.7 (`prop:cvbridge`). With the two endpoint constraints, the
`c B̄/n` path converges in law on `[0,1]` to the inverse-Gaussian bridge itself. -/
theorem proposition3_7 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    Tendsto (fun n => paperBridgePathLaw n (K n) (n / c)) atTop (𝓝 ν) := by
  exact Proofs.proposition3_7 K hK hc hscale ν hν

/-- Lemma 3.9 (`lem:ll1`). The black Gaussian local limit is uniform in
the walk length `un ≤ N ≤ n` and the signed site `k`. -/
theorem lemma3_9 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) (hKinf : Tendsto K atTop atTop)
    (hzero : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, u * (n : ℝ) ≤ (N : ℝ) → N ≤ n → ∀ k : ℤ,
      |paperBlackScale n (K n) N * (paperWalkSumLaw n (K n) .even N {k}).toReal -
        normalDensity 1 (((k : ℝ) - (N : ℝ) * paperOffspringMean n (K n) .even) /
          paperBlackScale n (K n) N)| < ε := by
  exact Proofs.lemma3_9 K hK hKinf hzero hu hu1

/-- Lemma 3.10 (`lem:ll2`). The white scale is asymptotic to `n/c`. The
local limit with density `q_u` is uniform in the signed site and integer
offset from `⌊u K_n⌋` of absolute value at most `n^(3/8)`. -/
theorem lemma3_10 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperWhiteScale n (K n) / (n / c)) atTop (𝓝 1) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ (n : ℝ) ^ (3 / 8 : ℝ) →
      ∀ k : ℤ, |paperWhiteScale n (K n) *
        (paperWalkSumLaw n (K n) .odd (paperWhiteWindowLength (K n) u j) {k}).toReal -
        paperIGDensity c u ((k : ℝ) / paperWhiteScale n (K n))| < ε := by
  exact Proofs.lemma3_10 K hK hc hu hscale

/-- Lemma 3.11 (`lem:cvnoncond`). The unconditioned pair converges to
independent standard Brownian motion and `X`. Local `J₁` convergence in law
is expressed on every finite positive horizon, where the limit has no
fixed-time jumps. -/
theorem lemma3_11 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (μ : ProbabilityMeasure DLoc) (hμ : IsIGLevyLaw c μ) :
    ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => paperFiniteHorizonWalkLaw n (K n) T) atTop
        (𝓝 (((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
          (fun p => pairedPath p.1 p.2))) := by
  exact Proofs.lemma3_11 K hK hc hscale μ hμ

/-- Lemma 3.12(i) (`lem:root`). The ordinary conditioned root has one child
with probability tending to one. -/
theorem lemma3_12_i (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n))
      {t | t.rootDegree = 1}) atTop (𝓝 1) := by
  exact Proofs.lemma3_12_i K hK hc hscale

/-- Lemma 3.12(ii) (`lem:root`). The shifted conditioned root has one child
with probability tending to one. -/
theorem lemma3_12_ii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperTreeProbability (paperShiftedTreeLaw n (K n))
      {t | t.rootDegree = 1}) atTop (𝓝 1) := by
  exact Proofs.lemma3_12_ii K hK hc hscale

/-- Lemma 3.12(iii) (`lem:root`). Total variation tends to zero, with the
supremum over all subsets of the carrier of finite plane trees. -/
theorem lemma3_12_iii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => ⨆ s : Set BGW.PlaneTree,
      |paperTreeProbability (paperTreeLaw n (K n)) s -
        paperTreeProbability (paperShiftedTreeLaw n (K n)) s|) atTop (𝓝 0) := by
  exact Proofs.lemma3_12_iii K hK hc hscale

/-- Lemma 3.13 (`lem:AtMost2`). With probability tending to one every black
vertex of the ordinary conditioned tree has at most two children. -/
theorem lemma3_13 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n))
      {t | paperBlackDegreesAtMostTwo t}) atTop (𝓝 1) := by
  exact Proofs.lemma3_13 K hK hc hscale

/-- Lemma 3.14 (`lem:Concentration`). The lower tail of the black walk is
exponentially small in `√n`, with exponent depending only on `u, δ, c`. -/
theorem lemma3_14 {c u δ : ℝ} (hc : 0 < c)
    (hu : 0 < u) (hu1 : u < 1) (hδ : 0 < δ) (hδc : δ < u * c) :
    ∃ A > (0 : ℝ), ∀ (K : ℕ → ℕ), (∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) →
      Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c) →
      ∀ᶠ n : ℕ in atTop,
        (paperWalkSumLaw n (K n) .even ⌊u * (n : ℝ)⌋₊
          {k | (k : ℝ) ≤ δ * Real.sqrt n}).toReal ≤ Real.exp (-A * Real.sqrt n) := by
  exact Proofs.lemma3_14 hc hu hu1 hδ hδc

/-- Lemma 3.15 (`lem:two`, `lem:PasDeuxGrandsSousArbres`). With probability
tending to one no black vertex has two children each with at least `ε n`
descendants, counted across both colors. -/
theorem lemma3_15 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n))
      {t | ¬ paperTwoLargeChildren (ε * n) t}) atTop (𝓝 1) := by
  exact Proofs.lemma3_15 K hK hc hscale hε

/-- Lemma 3.16 (`lem:phib`). The black-row log modulus bound holds on
`[-π,π]`. Zero characteristic function values satisfy the bound under
the extended-real convention `log 0 = -∞`. -/
theorem lemma3_16 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) (hKinf : Tendsto K atTop atTop)
    (hzero : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.pi →
      let φ := ‖stepCharFun (paperOffspring n (K n) .even) t‖
      φ = 0 ∨ Real.log φ ≤ -(K n : ℝ) * t ^ 2 / (8 * n) := by
  exact Proofs.lemma3_16 K hK hKinf hzero

/-- Lemma 3.17 (`lem:technique`). In the intermediate frequency band the
white characteristic function has square-root exponential decay with
constants depending only on `c`. -/
theorem lemma3_17 {c : ℝ} (hc : 0 < c) :
    ∃ A₀ ε κ : ℝ, 0 < A₀ ∧ 0 < ε ∧ 0 < κ ∧
      ∀ (K : ℕ → ℕ), (∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) →
        Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c) →
        ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, A₀ / paperWhiteScale n (K n) < |t| → |t| < ε →
          ‖stepCharFun (paperOffspring n (K n) .odd) t‖ ≤ Real.exp (-κ * Real.sqrt |t|) := by
  exact Proofs.lemma3_17 hc

end MinimalFactorizationsLongCycle
