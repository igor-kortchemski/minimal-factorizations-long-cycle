/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.CadlagLaw
public import BGW.Skorokhod.VervaatRotate
public import BGW.Multitype.TwoType.OrdinaryVervaat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal

namespace MinimalFactorizationsLongCycle

noncomputable section

/-- The density of the shifted inverse-Gaussian marginal in Section 3.1,
`eq:densiteXt`. At the support boundary the density is set to zero. -/
def igDensity (c t x : ℝ) : ℝ :=
  if 0 < x + c * t then
    Real.sqrt (c ^ 3 * t ^ 2 / (2 * Real.pi * (x + c * t) ^ 3)) *
      Real.exp (-(c * x ^ 2 / (2 * (x + c * t))))
  else 0

/-- The exponent Φ of Section 3.1, `eq:Levyc`, under the convention
`E exp(-λ X_t) = exp(-t Φ(λ))`. -/
def igLaplaceExponent (c l : ℝ) : ℝ :=
  -(c ^ 2 * (1 - Real.sqrt (1 + 2 * l / c)) + l * c)

/-- The law of the càdlàg Lévy process in Section 3.1, `eq:Levyc`. Stationarity
identifies the law of each increment with the marginal at its duration. -/
def IsIGLevyLaw (c : ℝ) (μ : ProbabilityMeasure DLoc) : Prop :=
  0 < c ∧
  μ.toMeasure.map (DLoc.eval 0) = Measure.dirac 0 ∧
  HasIndepIncrements (fun t (f : DLoc) => DLoc.eval t f) μ.toMeasure ∧
  (∀ s t : ℝ≥0, s ≤ t →
    μ.toMeasure.map (fun f => DLoc.eval t f - DLoc.eval s f) =
      μ.toMeasure.map (DLoc.eval (t - s))) ∧
  ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
    (∫ f, Real.exp (-l * DLoc.eval t f) ∂μ.toMeasure) =
      Real.exp (-(t : ℝ) * igLaplaceExponent c l)

/-- The unit bridge of Section 3.1, `eq:lawbridge`, with both endpoints pinned
at zero and with the terminal left limit also zero, as required for the
bridge in the definition of the Vervaat transform. -/
def IsIGBridgeLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  0 < c ∧
  (∀ᵐ f : D 1 ℝ ∂ν.toMeasure, f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) ∧
  ∀ (μ : ProbabilityMeasure DLoc), IsIGLevyLaw c μ →
    ∀ (u : ℝ) (hu : 0 < u) (hu1 : u < 1) (F : D u ℝ → ℝ),
      Continuous F → (∃ C : ℝ, ∀ g, |F g| ≤ C) →
      (∫ f, F (restrict hu1.le f) ∂ν.toMeasure) =
        ∫ f, F (DLoc.restrict ⟨u, hu.le⟩ f) *
          igDensity c (1 - u) (-DLoc.eval ⟨u, hu.le⟩ f) / igDensity c 1 0 ∂μ.toMeasure

/-- The right-most completed minimum of Section 3.1 (Mie01, Definition 1).
The set of minimizing times is nonempty and compact for a càdlàg path. -/
def paperVervaatTime (f : D 1 ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (sSup {t : ℝ | ∃ h : t ∈ Icc (0 : ℝ) 1,
    min (Function.leftLim f ⟨t, h⟩) (f ⟨t, h⟩) = ⨅ s, f s})

/-- The rotation used in Section 3.1 (Mie01, Definition 1), before setting the
terminal value. For a bridge the two seam values coincide with the paper's
modulo-one convention. -/
def paperVervaatRotation (f : D 1 ℝ) : D 1 ℝ where
  toFun t :=
    let g : ℝ := paperVervaatTime f
    let m : ℝ := ⨅ s, f s
    if g + t ≤ 1 then f (projIcc 0 1 zero_le_one (g + t)) - m
    else f (projIcc 0 1 zero_le_one (g + t - 1)) + f 1 - m - f 0
  isCadlag' := isCadlag_rotate f (paperVervaatTime f) (⨅ s, f s)

/-- The Vervaat transform of Section 3.1 (Mie01, Definition 1), with the original
bridge rotated on `[0,1)` and the value at `1` set to the rotated left limit.
On paths failing `f(0) = f(1-) = f(1)`, use the identity. -/
def paperVervaat (f : D 1 ℝ) : D 1 ℝ := by
  classical
  by_cases hf : f 0 = Function.leftLim f 1 ∧ Function.leftLim f 1 = f 1
  · let r := paperVervaatRotation f
    let g : unitInterval → ℝ := Function.update r 1 (Function.leftLim r 1)
    refine ⟨g, ?_⟩
    constructor
    · intro t
      change Tendsto g (𝓝[>] t) (𝓝 (g t))
      by_cases ht : t = 1
      · subst t
        have h : Ioi (1 : unitInterval) = ∅ :=
          Ioi_top
        simp [h]
      · have ht' : t < 1 := unitInterval.lt_one_iff_ne_one.mpr ht
        have he : g =ᶠ[𝓝[>] t] r := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with s hs
          have hs' : s < (1 : unitInterval) := hs
          exact Function.update_of_ne (ne_of_lt hs') _ _
        have hgt : g t = r t := Function.update_of_ne ht _ _
        rw [hgt]
        exact ((isCadlag r).isRightContinuous t).congr' he.symm
    · intro t
      refine ⟨Function.leftLim r t, ((isCadlag r).tendsto_nhdsLT_leftLim t).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < t := hs
      exact (Function.update_of_ne (ne_of_lt (hs'.trans_le unitInterval.le_one')) _ _).symm
  · exact f

/-- The excursion measure of Section 3.1 (following `eq:lawbridge`), for a
bridge law `ν` with `IsIGBridgeLaw c ν`. The pushforward interpretation uses
almost-everywhere measurability of `paperVervaat` under `ν`. -/
def igExcursionLaw (_c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ) :=
  ν.toMeasure.map paperVervaat

/-- The zero padding in Theorem 3.6. Source time `u ∈ [-1,1]` is represented
by `u + 1 ∈ [0,2]`, with value zero before translated time one. -/
def paperZeroPad (f : D 1 ℝ) : D 2 ℝ :=
  BGW.Multitype.TwoType.zeroPad f

/-- The law of the two-sided padded excursion in Theorem 3.6. -/
def igPaddedExcursionLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Measure (D 2 ℝ) :=
  (igExcursionLaw c ν).map paperZeroPad

end

end MinimalFactorizationsLongCycle
