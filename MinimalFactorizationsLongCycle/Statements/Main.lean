/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
public import MinimalFactorizationsLongCycle.Proofs.MainTheorem

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace MinimalFactorizationsLongCycle

open BGW.Laminations BGW.Skorokhod

/-- Theorem 1.3(i) (`thm:cvlam`), at `c = 0`. The joint limit is the law of the
diagonal pair of unit circles. The prefix bounds start at the first size at which
a positive prefix is possible. -/
theorem theorem1_3_i_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (L0Law.map fun L => (L, L))) := by
  exact Proofs.theorem1_3_i_zero K hK hKinf hscale

/-- Theorem 1.3(i) (`thm:cvlam`), at finite `c > 0`. The same excursion-coded
lamination appears in both coordinates, for every bridge law at parameter `c`. -/
theorem theorem1_3_i_pos (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (ProbabilityMeasure.map
        ⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩
        (fun L => (L, L)))) := by
  exact Proofs.theorem1_3_i_pos K hK hc hKinf hscale ν hν

/-- Theorem 1.3(ii) (`thm:cvlam`). When both ratios diverge, the joint limit
is the diagonal law of the standard Brownian triangulation. -/
theorem theorem1_3_ii (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hleft : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop)
    (hright : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop atTop) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (LinftyLaw.map fun L => (L, L))) := by
  exact Proofs.theorem1_3_ii K hK hleft hright

/-- Theorem 1.3(iii) (`thm:cvlam`), forest marginal. A finite limit of the
complementary ratio gives the standard Brownian triangulation. -/
theorem theorem1_3_iii_forest (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun n => forestLaw n (K n)) atTop (𝓝 LinftyLaw) := by
  exact Proofs.theorem1_3_iii_forest K hK hc hscale

/-- Theorem 1.3(iii) (`thm:cvlam`), dotted partition marginal. The limit at
`c = 0` is the unit circle, and at `c > 0` it is the excursion coding for
every bridge law at parameter `c`. -/
theorem theorem1_3_iii_partition (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c)) :
    (c = 0 → Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L0Law)) ∧
      (0 < c → ∀ (ν : ProbabilityMeasure (D 1 ℝ)), IsIGBridgeLaw c ν →
        Tendsto (fun n => partitionLaw n (K n)) atTop
          (𝓝 (⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩ :
            ProbabilityMeasure (NonemptyCompacts ClosedDisk)))) := by
  exact Proofs.theorem1_3_iii_partition K hK hc hscale

end MinimalFactorizationsLongCycle
