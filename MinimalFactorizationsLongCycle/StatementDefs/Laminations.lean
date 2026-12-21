/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Levy
public import BGW.Laminations.FactorizationBrownianReductions
public import BGW.Skorokhod.Continuous
public import BGW.Skorokhod.UnitPathRegularity

@[expose] public section

open Set Topology MeasureTheory TopologicalSpace
open BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Skorokhod BGW.Laminations
open BGW.Laminations.LongCycleFactorization (dottedChordRelation factorizationChordRelation
  uniformFactorizationPMF)
open scoped BGW.Laminations

namespace MinimalFactorizationsLongCycle

noncomputable section

/-- The raw union of the chords indexed by a relation, as in Sections 1.2 and 4.1
(`eq:defbl` and `eq:defl_cadlag`). Each endpoint uses the clockwise boundary parametrization. -/
def paperChordUnion (R : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  ⋃ p ∈ R, chord p.1 p.2

/-- The finite chord union of Section 1.2 as a nonempty compact. An empty
family is represented by the singleton at boundary time zero. -/
def finiteChordCompact (R : Set (unitInterval × unitInterval)) (hR : R.Finite) :
    NonemptyCompacts ClosedDisk := by
  classical
  by_cases h : R.Nonempty
  · refine ⟨⟨paperChordUnion R, hR.isCompact_biUnion (fun p _ => isCompact_chord p.1 p.2)⟩, ?_⟩
    obtain ⟨p, hp⟩ := h
    obtain ⟨z, hz⟩ := nonempty_chord p.1 p.2
    exact ⟨z, mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hz⟩⟩⟩
  · exact ⟨⟨{boundaryPoint 0}, isCompact_singleton⟩, singleton_nonempty _⟩

/-- The forest compact of Section 1.2, using label `i+1` for `i : Fin n`.
The prefix saturates at the word length. An empty prefix is represented by
the singleton at boundary time zero. -/
def forestCompact (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    NonemptyCompacts ClosedDisk :=
  finiteChordCompact (factorizationChordRelation n K f) (by
    apply Set.Finite.subset (Set.finite_range fun q : Fin n × Fin n =>
      (labelTime q.1, labelTime q.2))
    rintro p ⟨a, b, _, _, rfl⟩
    exact ⟨(a, b), rfl⟩)

/-- The dotted partition compact of Section 1.2, using cyclically consecutive
vertices of each block of size at least two. The discrete partition is
represented by the singleton at boundary time zero. -/
def partitionCompact {n : ℕ} (P : NonCrossingPartition n) : NonemptyCompacts ClosedDisk :=
  finiteChordCompact (dottedChordRelation P) (by
    apply Set.Finite.subset (Set.finite_range fun i : Fin n =>
      (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i)))
    rintro p ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩)

/-- The vertex-augmented partition compact of Section 4.2, Lemma 4.4.
Singleton blocks contribute their vertex. At zero labels the compact is
represented by the singleton at boundary time zero. -/
def vertexAugmented {n : ℕ} (P : NonCrossingPartition n) : NonemptyCompacts ClosedDisk :=
  finiteCompacts P

/-- The joint law of the two Section 1.2 compacts in Theorem 1.3
(`thm:cvlam`). Both coordinates use the same uniform minimal factorization
and the same prefix; the cycle partition uses the paper's left-to-right product. -/
def forestPartitionLaw (n K : ℕ) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk × NonemptyCompacts ClosedDisk) :=
  ⟨((uniformFactorizationPMF n).map fun f =>
    (forestCompact n K f, partitionCompact (prefixPartition n K f))).toMeasure, inferInstance⟩

/-- The forest marginal in Section 1.2 and Theorem 1.3 (`thm:cvlam`). -/
def forestLaw (n K : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  (forestPartitionLaw n K).map Prod.fst

/-- The dotted partition marginal in Section 1.2 and Theorem 1.3 (`thm:cvlam`). -/
def partitionLaw (n K : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  (forestPartitionLaw n K).map Prod.snd

/-- The continuous coding of Section 4.1 (`eq:defbl`). The chord relation
is closed and its union is compact; the diagonal already includes the circle. -/
def paperContinuousCompacts (Z : C(unitInterval, ℝ)) : NonemptyCompacts ClosedDisk :=
  continuousCompacts Z

/-- Condition (C1) of Section 4.1. On every closed interval, at most
one interior time attains the interval infimum. -/
def C1 (Z : C(unitInterval, ℝ)) : Prop :=
  DistinctIntervalMinima (ofContinuous Z)

/-- The left limit of Section 4.1, with the convention `Z(0-) = 0`
used in (H0)–(H3) and `eq:defl_cadlag`. -/
def paperLeftLim (Z : D 1 ℝ) (t : unitInterval) : ℝ :=
  if t = 0 then 0 else Function.leftLim Z t

/-- The jump of Section 4.1, using the left limit convention of (H0)–(H3). -/
def paperJump (Z : D 1 ℝ) (t : unitInterval) : ℝ :=
  Z t - paperLeftLim Z t

/-- The standing conditions preceding (H0)–(H3) in Section 4.1. -/
def CadlagStandingConditions (Z : D 1 ℝ) : Prop :=
  Z 1 = 0 ∧ ∀ t : unitInterval, 0 < t → t < 1 → 0 < Z t ∧ 0 ≤ paperJump Z t

/-- Condition (H0) of Section 4.1, density of positive interior jump times. -/
def H0 (Z : D 1 ℝ) : Prop :=
  Dense {t : unitInterval | 0 < t ∧ t < 1 ∧ 0 < paperJump Z t}

/-- The printed condition (H1) of Section 4.1, counting attained values. -/
def H1 (Z : D 1 ℝ) : Prop :=
  DistinctIntervalMinima Z

/-- The strengthened (H1) for Proposition 4.5 and Lemma 4.7, counting interior
minima attained by a value or a left limit. -/
def H1' (Z : D 1 ℝ) : Prop :=
  ∀ s t : unitInterval, s < t →
    ∀ ⦃r₁ r₂ : unitInterval⦄,
      r₁ ∈ Ioo s t → min (paperLeftLim Z r₁) (Z r₁) = unitWindowInf Z s t →
      r₂ ∈ Ioo s t → min (paperLeftLim Z r₂) (Z r₂) = unitWindowInf Z s t → r₁ = r₂

/-- Condition (H2) of Section 4.1, including a positive jump at time zero. -/
def H2 (Z : D 1 ℝ) : Prop :=
  ∀ t : unitInterval, t < 1 → 0 < paperJump Z t →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 - (t : ℝ) → unitWindowInf Z t (t + ε) < Z t

/-- Condition (H3) of Section 4.1. At an interior local minimum attained
at a left limit, the last time below that level is a jump across the level.
The minimum window may be chosen inside the unit interval; the supremum of
the empty previous-lower set is zero. -/
def H3 (Z : D 1 ℝ) : Prop :=
  ∀ t : unitInterval, 0 < t → t < 1 →
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ (t : ℝ) ∧ ε ≤ 1 - (t : ℝ) ∧
      paperLeftLim Z t = unitWindowInf Z (t - ε) (t + ε)) →
    let s : unitInterval := sSup {u : unitInterval | u ≤ t ∧ Z u < paperLeftLim Z t}
    0 < paperJump Z s ∧ paperLeftLim Z s < paperLeftLim Z t ∧ paperLeftLim Z t < Z s

/-- The symmetric, reflexive relation in Section 4.1 (`eq:defl_cadlag`).
The return-time infimum is taken in ℝ. When there is no return, the real
empty infimum is zero and therefore yields no strict forward pair. -/
def paperCadlagRel (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  s = t ∨
    (s < t ∧ (t : ℝ) = sInf {x : ℝ | ∃ u : unitInterval, s < u ∧
      Z u ≤ paperLeftLim Z s ∧ x = (u : ℝ)}) ∨
    (t < s ∧ (s : ℝ) = sInf {x : ℝ | ∃ u : unitInterval, t < u ∧
      Z u ≤ paperLeftLim Z t ∧ x = (u : ℝ)})

/-- The paper's raw chord union in Section 4.1 (`eq:defl_cadlag`), as a subset
of the complex plane. -/
def paperCadlagSet (Z : D 1 ℝ) : Set ℂ :=
  Subtype.val '' paperChordUnion {p | paperCadlagRel Z p.1 p.2}

/-- The closure in the closed disk of the raw union in Section 4.1
(`eq:defl_cadlag`), used in the corrected form of Lemma 4.1. The diagonal
chords already give the entire unit circle. -/
def paperCadlagCompacts (Z : D 1 ℝ) : NonemptyCompacts ClosedDisk where
  carrier := closure (paperChordUnion {p | paperCadlagRel Z p.1 p.2})
  isCompact' := isClosed_closure.isCompact
  nonempty' := by
    obtain ⟨z, hz⟩ := nonempty_chord 0 0
    exact ⟨z, subset_closure (mem_iUnion.mpr ⟨(0, 0),
      mem_iUnion.mpr ⟨Or.inl rfl, hz⟩⟩)⟩

/-- The unit circle, the deterministic limit for `c = 0` in Sections 1.2 and 4.1. -/
def unitCircleCompact : NonemptyCompacts ClosedDisk where
  carrier := {z | ‖(z : ℂ)‖ = 1}
  isCompact' := (isClosed_eq (continuous_norm.comp continuous_subtype_val)
    continuous_const).isCompact
  nonempty' := ⟨⟨1, by simp [ClosedDisk]⟩, norm_one⟩

/-- The limit law of Section 4.1 for `c = 0`, a Dirac mass at the unit circle. -/
def L0Law : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨Measure.dirac unitCircleCompact, inferInstance⟩

/-- The finite positive `c` limit in Section 4.1, defined by pushing the
excursion law through the closed coding. The paper's L_c is the raw union
(`eq:defl_cadlag`); `lemma4_1_raw_ae` shows that, almost surely, the raw union
equals its closure. The pushforward interpretation uses almost-everywhere measurability
of the closed coding under the excursion law. -/
def LcLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Measure (NonemptyCompacts ClosedDisk) :=
  (igExcursionLaw c ν).map paperCadlagCompacts

/-- The limit law of Section 4.1 for `c = ∞`, the compact coded by the
standard Brownian excursion (`eq:defbl`). -/
def LinftyLaw : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  brownianTriangulationLaw

end

end MinimalFactorizationsLongCycle
