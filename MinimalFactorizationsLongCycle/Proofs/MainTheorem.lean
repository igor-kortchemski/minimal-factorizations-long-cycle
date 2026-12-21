/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.MainTheoremCore
public import MinimalFactorizationsLongCycle.Proofs.MainTheoremPositive
public import MinimalFactorizationsLongCycle.Proofs.ExcursionLimit

/-!
# Theorem 1.3

Assembly of Theorem 1.3: the zero and Brownian regimes come from
`MainTheoremCore`, and the positive finite regimes combine
`MainTheoremPositive` with Theorem 3.6 (`ExcursionLimit`).
-/

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology
open BGW.Skorokhod BGW.Laminations BGW.Laminations.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs

/-- Theorem 1.3(i) at positive finite parameter. -/
theorem theorem1_3_i_pos (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (ProbabilityMeasure.map
        ⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩
        (fun L => (L, L)))) :=
  theorem1_3_i_pos_of_theorem3_6 K hK hc hKinf hscale ν hν
    (fun K hK _ hc hscale ν hν => theorem3_6 K hK hc hscale ν hν)

/-- Theorem 1.3(iii) for the dotted partition. -/
theorem theorem1_3_iii_partition (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c)) :
    (c = 0 → Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L0Law)) ∧
      (0 < c → ∀ (ν : ProbabilityMeasure (D 1 ℝ)), IsIGBridgeLaw c ν →
        Tendsto (fun n => partitionLaw n (K n)) atTop
          (𝓝 (⟨LcLaw c ν, by unfold LcLaw igExcursionLaw; infer_instance⟩ :
            ProbabilityMeasure (NonemptyCompacts ClosedDisk)))) :=
  theorem1_3_iii_partition_of_theorem3_6 K hK hc hscale
    (fun K hK _ hc hscale ν hν => theorem3_6 K hK hc hscale ν hν)

end MinimalFactorizationsLongCycle.Proofs
