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

open BGW BGW.Multitype.TwoType
open BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge

attribute [local instance] twoTypeTreeMeasurableSpace

/-- Lemma 3.1(i) (`lem:codeRW`), for nondegenerate black and white offspring laws: the BGW
probability of `N ≥ 1` black and `A ≥ 0` white vertices equals the probability that the grouped
`(H,B)` path has `H̄_N=A`, `B̄_N=-1`, and nonnegative black prefix sums before time `N`. -/
theorem lemma3_1_i (μBullet μCirc : PMF ℕ)
    (hμBullet : NondegenerateOffspring μBullet) (hμCirc : NondegenerateOffspring μCirc)
    {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A) =
      (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairExcursionEvent N A) := by
  exact Proofs.lemma3_1_i μBullet μCirc hμBullet hμCirc hN A

/-- Lemma 3.1(ii) (`lem:codeRW`): on a count event of positive probability, the finite
tree-coding `(H_i,B_i)` word has the law of the first `N` independent grouped increments,
conditioned on the tree-coding excursion event. Both sides are finite-path pushforwards. -/
theorem lemma3_1_ii (μBullet μCirc : PMF ℕ)
    (hμBullet : NondegenerateOffspring μBullet) (hμCirc : NondegenerateOffspring μCirc)
    {N : ℕ} (hN : 1 ≤ N) (A : ℕ)
    (hpos : 0 < finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A)) :
    ((finiteAlternatingBGWMeasure μBullet μCirc)[|treeCountEvent .even N A]).map
        (fun t (i : Fin N) => treePairCode t i.val) =
      ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairExcursionEvent N A]).map
        (fun p (i : Fin N) => p i) := by
  exact Proofs.lemma3_1_ii μBullet μCirc hμBullet hμCirc hN A hpos

/-- Lemma 3.2(i) (`lem:vervaat`): for `N ≥ 1`, the tree-coding excursion event has `1/N` of
the probability of the corresponding endpoint bridge event.
The weighted-normalizer form is proved in `bgw` as
`natCast_mul_countNormalizer_eq_twoCoordinateNormalizer`. -/
theorem lemma3_2_i (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairExcursionEvent N A) =
      (N : ℝ≥0∞)⁻¹ *
        (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ)) (pairEndpointEvent N A (-1)) := by
  exact Proofs.lemma3_2_i μBullet μCirc hN A

/-- Lemma 3.2(ii) (`lem:vervaat`): under the endpoint bridge conditioning, rotating the finite
`N`-step word at its first black-path minimum gives the law of the finite word conditioned on
the excursion event. -/
theorem lemma3_2_ii (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ)
    (hpos : 0 < (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
      (pairEndpointEvent N A (-1))) :
    ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairEndpointEvent N A (-1)]).map
        (fun p => discreteVervaat (fun i : Fin N => p i)) =
      ((pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))[|pairExcursionEvent N A]).map
        (fun p (i : Fin N) => p i) := by
  exact Proofs.lemma3_2_ii μBullet μCirc hN A hpos

/-- Lemma 3.3 (`lem:magique`): for all natural `n₁,n₂,n₃`, the joint endpoint probability
`H̄_{n₁}=n₂`, `B̄_{n₁}=n₃` factors as the black convolution at `n₂` times the white convolution
of length `n₂` at `n₁+n₃`.
Proved in `bgw` as `twoCoordinateNormalizer_eq_mul`. -/
theorem lemma3_3 (μBullet μCirc : PMF ℕ) (n₁ n₂ : ℕ) (n₃ : ℤ)
    (hn₃ : -(n₁ : ℤ) ≤ n₃) :
    (pairPathLaw μBullet μCirc : Measure (ℕ → ℕ × ℕ))
        (pairEndpointEvent n₁ n₂ n₃) =
      (sumMeasure μBullet n₁) {n₂} *
        (sumMeasure μCirc n₂) {((n₁ : ℤ) + n₃).toNat} := by
  exact Proofs.lemma3_3 μBullet μCirc n₁ n₂ n₃ hn₃

/-- Corollary 3.4 (`cor:probaGivenNumber`), black-root formula
`eq:probaGivenNumberVertexRootBlack`: the probability of `N ≥ 1` black and `A ≥ 0` white
vertices is the product of the two displayed convolution masses divided by `N`.
The weighted-normalizer form is proved in `bgw` as
`natCast_mul_countNormalizer_eq_twoCoordinateNormalizer` together with
`twoCoordinateNormalizer_eq_mul`. -/
theorem corollary3_4_i (μBullet μCirc : PMF ℕ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .even N A) =
      (N : ℝ≥0∞)⁻¹ * (sumMeasure μBullet N) {A} * (sumMeasure μCirc A) {N - 1} := by
  exact Proofs.corollary3_4_i μBullet μCirc hN A

/-- Corollary 3.4 (`cor:probaGivenNumber`), white-root formula
`eq:probaGivenNumberVertexRootWhite`: after exchanging the roles of the two colours, the count
probability is the two displayed convolution masses divided by `A`. -/
theorem corollary3_4_ii (μBullet μCirc : PMF ℕ) (N A : ℕ)
    (hN : 1 ≤ N) (hA : 1 ≤ A) :
    finiteAlternatingBGWMeasure μBullet μCirc (treeCountEvent .odd N A) =
      (A : ℝ≥0∞)⁻¹ * (sumMeasure μBullet N) {A - 1} * (sumMeasure μCirc A) {N} := by
  exact Proofs.corollary3_4_ii μBullet μCirc N A hN hA

/-- Lemma 3.5(i) (`lem:exist`), with `N=n-K` and `A=K+1`: there are unique positive real
coefficients `(a_bullet,b_bullet)` and `(a_circ,b_circ)` for which the Borel-form rows
`a*b^k*(k+1)^(k-1)/k!` sum to one and have respective means `A/N` and `N/A`. Summability of the
first-moment series is included so that both means are literal sums.
Proved in `bgw` as `exists_unique_row_coefficients`. -/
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
  exact Proofs.lemma3_5_i hK hKn

/-- Lemma 3.5(ii), general small-density regime (`lem:exist`): if `1 ≤ K_n < n` for `n ≥ 2`,
`K_n → ∞`, and `K_n/n → 0`, then the black variance and black Borel coefficient
`b_bullet,n = p_bullet,n * exp(-p_bullet,n)` are both asymptotically equivalent to `K_n/n`,
while the white variance is equivalent to `(n/K_n)^3`. -/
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
  exact Proofs.lemma3_5_ii K hK hKtop hKn

/-- Lemma 3.5(ii), positive-square-root regime (`lem:exist`): if `K_n/√n → c` for fixed
`c>0`, then the black variance is equivalent to `c/√n` and the white variance is equivalent to
`n^(3/2)/c^3`. -/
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
  exact Proofs.lemma3_5_ii_brownian K hc hK hKtop hKn hsqrt

end MinimalFactorizationsLongCycle
