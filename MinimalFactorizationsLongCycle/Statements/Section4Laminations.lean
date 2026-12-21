/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
public import MinimalFactorizationsLongCycle.Proofs.LevyLaw
public import MinimalFactorizationsLongCycle.Proofs.Bridge
public import MinimalFactorizationsLongCycle.Proofs.Regularity
public import MinimalFactorizationsLongCycle.Proofs.LaminationCoding

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace MinimalFactorizationsLongCycle

open BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Laminations BGW.Skorokhod
open BGW.Laminations.LongCycleFactorization (vertexAugmentedPrefixLaw)

/-- Lemma 4.1 (`lem:lamination`), with closure of the raw chord union. The standing
conditions and (H1), (H3) suffice. The coding includes the circle via degenerate chords. -/
theorem lemma4_1 (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH1 : H1 Z) (hH3 : H3 Z) :
    IsGeodesicLamination (paperCadlagCompacts Z) := by
  exact Proofs.lemma4_1 Z hZ hH1 hH3

/-- Addition supporting the definition of `L_c` by `eq:defl_cadlag`. For every
bridge law, the raw excursion chord union is almost surely equal to its closure
in the disk, viewed in the complex plane. -/
theorem lemma4_1_raw_ae {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ Z ∂igExcursionLaw c ν,
      paperCadlagSet Z = Subtype.val '' (paperCadlagCompacts Z : Set ClosedDisk) := by
  exact Proofs.lemma4_1_raw_ae hν

/-- Lemma 4.2 (`lem:hypoX`), with the standing conditions and the
completed-minimum version (H1′). -/
theorem lemma4_2 {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ Z ∂igExcursionLaw c ν,
      CadlagStandingConditions Z ∧ H0 Z ∧ H1' Z ∧ H2 Z ∧ H3 Z := by
  exact Proofs.lemma4_2 hν

/-- Lemma 4.2 (`lem:hypoX`), with the printed attained-value condition (H1). -/
theorem lemma4_2_H1 {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ Z ∂igExcursionLaw c ν, H1 Z := by
  exact Proofs.lemma4_2_H1 hν

/-- Lemma 4.4 (`lem:reductionKn`). The vertex-augmented partition at the
complementary prefix length and the one at the original prefix length have
the same weak limit. The complementary prefix can be empty. -/
theorem lemma4_4 (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hL : ∀ᵐ P ∂L.toMeasure, IsGeodesicLamination P)
    (hcomp : Tendsto
      (fun n => vertexAugmentedPrefixLaw n (n - K n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 L) := by
  exact Proofs.lemma4_4 K hK L hL hcomp

/-- Lemma 4.9 (`lem:reduction_FtoK`), with nonnegativity of the continuous
coding function. For deterministic minimal factorizations, convergence of
the dotted partitions to the coding implies convergence of the forests. -/
theorem lemma4_9 (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    (Z : C(unitInterval, ℝ)) (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZnonneg : ∀ t, 0 ≤ Z t) (hC1 : C1 Z)
    (hpart : Tendsto
      (fun n => partitionCompact (prefixPartition n (K n) (f n))) atTop
      (𝓝 (paperContinuousCompacts Z))) :
    Tendsto (fun n => forestCompact n (K n) (f n)) atTop (𝓝 (paperContinuousCompacts Z)) := by
  exact Proofs.lemma4_9 K hK f Z hZ0 hZ1 hZnonneg hC1 hpart

/-- Existence and uniqueness of the càdlàg Lévy law with exponent `eq:Levyc`. -/
theorem exists_unique_igLevyLaw (c : ℝ) (hc : 0 < c) :
    ∃! μ : ProbabilityMeasure DLoc, IsIGLevyLaw c μ := by
  exact Proofs.exists_unique_igLevyLaw c hc

/-- Existence and uniqueness of the pinned unit bridge law characterized by `eq:lawbridge`. -/
theorem exists_unique_igBridgeLaw (c : ℝ) (hc : 0 < c) :
    ∃! ν : ProbabilityMeasure (D 1 ℝ), IsIGBridgeLaw c ν := by
  exact Proofs.exists_unique_igBridgeLaw c hc

/-- The measure used for the excursion construction is a probability measure. -/
theorem isProbabilityMeasure_igExcursionLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) :
    IsProbabilityMeasure (igExcursionLaw c ν) := by
  exact Proofs.isProbabilityMeasure_igExcursionLaw c ν

/-- Companion of the construction of `X^exc` (Section 3.2): the paper's Vervaat transform is
almost everywhere measurable under the bridge law, so `igExcursionLaw` is the genuine
pushforward. (In Mathlib, `Measure.map` of a map that is not a.e. measurable is junk.) -/
theorem aemeasurable_paperVervaat {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperVervaat (ν : Measure (D 1 ℝ)) := by
  exact Proofs.aemeasurable_paperVervaat hc hν

/-- Companion of the definition of `L_c` (Section 4.1): the coding map `Z ↦ L(Z)` is almost
everywhere measurable under the law of `X^exc`, so `LcLaw` is the genuine law of `L(X^exc)`. -/
theorem aemeasurable_paperCadlagCompacts {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperCadlagCompacts (igExcursionLaw c ν) := by
  exact Proofs.aemeasurable_paperCadlagCompacts hc hν

end MinimalFactorizationsLongCycle
