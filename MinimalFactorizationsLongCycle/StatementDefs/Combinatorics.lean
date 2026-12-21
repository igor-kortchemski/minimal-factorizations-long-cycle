/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductions
public import BGW.Laminations.FactorizationBrownianRegimeComparison
public import BGW.Multitype.TwoType.JointBridgeLimitCoreAux
public import BGW.Multitype.TwoType.BorelOffspringRows
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MinimalFactorizationsLongCycle

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization
open BGW.Multitype.TwoType
open BGW.Probability.BridgeConvergence

local instance minimalFactorizationMeasurableSpace {n : ℕ} :
    MeasurableSpace (MinimalFactorization (finRotate n)) := ⊤

/-- The probability law of a uniform minimal factorization of the long cycle, used in
Section 1 (`prop:lawproduct`, `cor:marginals`). -/
noncomputable def uniformFactorizationLaw (n : ℕ) :
    ProbabilityMeasure (MinimalFactorization (finRotate n)) :=
  ⟨((uniformFactorizationPMF n).toMeasure), inferInstance⟩

/-- The first transposition of a factorization word in the paper's left-to-right order, for
Corollary 1.2(ii) (`eq:lawT1`). The identity is only the default outside a nonempty word. -/
def firstTransposition {n : ℕ} (f : MinimalFactorization (finRotate n)) :
    Equiv.Perm (Fin n) :=
  f.1.1.headD 1

/-- The smaller endpoint of the first transposition, as a natural label, for the uniform limit in
Corollary 1.2(ii) (`cor:marginals`). The value zero is only a default when there are no
endpoints. -/
def firstTranspositionLower {n : ℕ} (f : MinimalFactorization (finRotate n)) : ℕ :=
  (((firstTransposition f).support.sort (· ≤ ·)).head?.map Fin.val).getD 0

/-- The normalized smaller endpoint of the first transposition in Corollary 1.2(ii)
(`cor:marginals`). -/
noncomputable def firstTranspositionLowerNormalized {n : ℕ}
    (f : MinimalFactorization (finRotate n)) : ℝ :=
  (firstTranspositionLower f : ℝ) / n

/-- The event that the first transposition exchanges two labels at distance `i`, with the smaller
label written first, in Corollary 1.2(ii) (`eq:limit_length-first_transpo`). -/
def firstTranspositionGapEvent {n : ℕ} (i : ℕ) :
    Set (MinimalFactorization (finRotate n)) :=
  {f | ∃ a b : Fin n, firstTransposition f = Equiv.swap a b ∧
    a.val < b.val ∧ b.val - a.val = i}

/-- The transposition forest of a prefix word, whose connected components occur in Lemma 2.2
(`lem:observation`). -/
def transpositionForest {n : ℕ} (l : List (Equiv.Perm (Fin n))) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Equiv.swap i j ∈ l
  symm := ⟨fun i j h =>
    ⟨h.1.symm, by simpa [Equiv.swap_comm] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- The unit-circle points inside the closed disk, for the boundary assertion of Lemma 2.2
(`lem:observation`). -/
def unitCircleInDisk : Set ClosedDisk := {z | ‖(z : ℂ)‖ = 1}

/-- The normalized real uniform law on `[0,1]`, the limiting law of the smaller endpoint divided by
`n` in Corollary 1.2(ii) (`cor:marginals`). -/
noncomputable def uniformUnitIntervalLaw : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨(volume : Measure unitInterval), inferInstance⟩ : ProbabilityMeasure unitInterval)
    (fun x : unitInterval => (x : ℝ))

/-- The two colour-indexed weight rows attached to offspring PMFs in Section 3.1
(`eq:def_GW2`). -/
noncomputable def offspringWeights (μBullet μCirc : PMF ℕ) : VertexType → ℕ → ℝ≥0
  | .even => stepWeights μBullet
  | .odd => stepWeights μCirc

local instance twoTypeTreeMeasurableSpace : MeasurableSpace TwoTypeTree := ⊤

/-- The weighted measure on finite alternating trees whose atoms are given by equation
`eq:def_GW2` in Section 2.4. Events of prescribed finite colour counts have exactly the
unnormalized BGW probabilities used in Section 3.1. -/
noncomputable def finiteAlternatingBGWMeasure (μBullet μCirc : PMF ℕ) :
    Measure TwoTypeTree :=
  Measure.sum fun t =>
    (twoTypeWeight (offspringWeights μBullet μCirc) t : ℝ≥0∞) • Measure.dirac t

/-- The event that an alternating tree has `N` black and `A` white vertices, as in Lemma 3.1
(`lem:codeRW`); `root` records whether the root is black or white. -/
def treeCountEvent (root : VertexType) (N A : ℕ) : Set TwoTypeTree :=
  {t | t.rootType = root ∧ count t .even = N ∧ count t .odd = A}

/-- The `(H_i,B_i)` coding word of an even-rooted alternating tree in Section 3.1
(`eq:HB` and `lem:codeRW`). Values beyond the list of black vertices are unused defaults. -/
def treePairCode (t : TwoTypeTree) : ℕ → ℕ × ℕ :=
  fun i =>
    (((parityDegrees t.tree).1.getD i 0),
      grandchildDegreeAt t.tree ((evenDepthAddresses t.tree).getD i []))

/-- The independent sequence of grouped increments `(H_i,B_i)` defined by equation `eq:HB` in
Section 3.1. -/
noncomputable def pairPathLaw (μBullet μCirc : PMF ℕ) :
    ProbabilityMeasure (ℕ → ℕ × ℕ) :=
  twoCoordinateWalkSequenceLaw (fun _ => μBullet) (fun _ => μCirc) 0

/-- The hidden-coordinate total after `m` grouped increments in Section 3.1 (`lem:codeRW`). -/
def hiddenSum (p : ℕ → ℕ × ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (p i).1

/-- The uncentred black-coordinate total after `m` grouped increments in Section 3.1
(`lem:codeRW`). -/
def blackSum (p : ℕ → ℕ × ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (p i).2

/-- The centred black path `B_1 + ⋯ + B_m - m` in Section 3.1 (`lem:codeRW`). -/
def centredBlackSum (p : ℕ → ℕ × ℕ) (m : ℕ) : ℤ :=
  (blackSum p m : ℤ) - m

/-- The endpoint event `H̄_m = A` and `B̄_m = z` in Section 3.1 (`lem:magique`). -/
def pairEndpointEvent (m A : ℕ) (z : ℤ) : Set (ℕ → ℕ × ℕ) :=
  {p | hiddenSum p m = A ∧ centredBlackSum p m = z}

/-- The additional positivity conditions defining the tree-coding excursion event in Lemma 3.1
(`lem:codeRW`). -/
def pairExcursionEvent (m A : ℕ) : Set (ℕ → ℕ × ℕ) :=
  pairEndpointEvent m A (-1) ∩
    {p | ∀ i, 1 ≤ i → i < m → 0 ≤ centredBlackSum p i}

/-- The list of partial black sums used to choose the first minimum in the discrete Vervaat
transform of Lemma 3.2 (`lem:vervaat`). -/
def discretePartialBlackSums {N : ℕ} (p : Fin N → ℕ × ℕ) : List ℤ :=
  List.ofFn fun i : Fin N =>
    ((∑ j : Fin (i.val + 1),
      (p (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)).2 : ℤ) - (i.val + 1 : ℕ))

/-- The first minimizing index in the discrete Vervaat transform of Lemma 3.2 (`lem:vervaat`). -/
def discreteVervaatTime {N : ℕ} (p : Fin N → ℕ × ℕ) : ℕ :=
  let s := discretePartialBlackSums p
  s.idxOf (s.min?.getD 0) + 1

/-- The cyclic rotation at the first black-path minimum in Lemma 3.2 (`lem:vervaat`). -/
def discreteVervaat {N : ℕ} (p : Fin N → ℕ × ℕ) : Fin N → ℕ × ℕ :=
  fun i => ((List.ofFn p).rotate (discreteVervaatTime p)).getD i.val (0, 0)

/-- The coefficient `b = p * exp(-p)` in the Borel-form offspring row of Lemma 3.5
(`eq:mubn_mucn`), parametrized by `bgw`'s subcritical Poisson-tree parameter `p`. -/
noncomputable def borelExponentialTilt (p : ℝ≥0) : ℝ :=
  (p : ℝ) * Real.exp (-(p : ℝ))

/-- Nondegeneracy of an offspring law in Section 3.1: the law is not the point mass at one
(`lem:codeRW`). -/
def NondegenerateOffspring (μ : PMF ℕ) : Prop := μ 1 ≠ 1

end MinimalFactorizationsLongCycle
